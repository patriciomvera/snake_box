import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2394475 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825655861) (lf 1053968771944571042) (lf 3293511)) (node (lf 14429659287) (lf 56630687899719) (lf 68726792478797) (lf 3506557)) (node (lf 96218610196615) (lf 1695823) (lf 112434676557187076642734132) (lf 1876131)) (node (lf 1071953480082866342) (lf 103366625961301253300994070) (lf 1056865) (lf 15435874405))) (node (node (lf 13355901063) (lf 136901614297241) (lf 1612345848116297798) (lf 3342685)) (node (lf 10478164998020239958028) (lf 1035941177416278150) (lf 132507057627309) (lf 9664462864)) (node (lf 7046832169) (lf 1071971074416623758) (lf 66528306077753) (lf 15369355310)) (node (lf 91882494582086001678942224) (lf 66526963769431) (lf 3522841) (lf 138554169589866))) (node (node (lf 43431850270727) (lf 1024061) (lf 66527500755017) (lf 3342697)) (node (lf 10805772432) (lf 15638143177) (lf 62129722695761) (lf 15369175064)) (node (lf 95669055742114) (lf 132505178579089) (lf 1121531563521933496) (lf 138550679928886)) (node (lf 12081062050) (lf 1117012018962530504) (lf 3506479) (lf 12081062050))) (node (node (lf 82209907429028706310520840) (lf 1441222253529661472) (lf 9150666052578913616040) (lf 3424627)) (node (lf 1876137) (lf 7315497035) (lf 1085498367919390896) (lf 15435874332)) (node (lf 15906250925) (lf 16443416787) (lf 139104597278908) (lf 138552290541646)) (node (lf 31339772796951) (lf 16980353229) (lf 3350935) (lf 31339772796951)))) (node (node (node (lf 1543626759) (lf 66524279136297) (lf 827491) (lf 3359055)) (node (lf 12282159239) (lf 98530627489893313900199942) (lf 68727060930605) (lf 3408255)) (node (lf 100617059360903) (lf 52232104534031) (lf 1135043461982748852) (lf 16107044899)) (node (lf 1071952929991475342) (lf 119311441748167) (lf 3293443) (lf 16107044965))) (node (node (lf 92918464454791) (lf 1116994424628740248) (lf 128108608643239) (lf 3490145)) (node (lf 10738647182) (lf 5973286983) (lf 16175194347) (lf 131951059927056)) (node (lf 15637749927) (lf 53331750412361) (lf 13872528070710125199416) (lf 136351119769646)) (node (lf 132503030833297) (lf 53332287332377) (lf 3178789) (lf 132503030833297))) (node (node (lf 9961593089371192508422) (lf 8389107741) (lf 108807456308923179341512744) (lf 3457387)) (node (lf 417827) (lf 58829174317131) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 3288703019) (lf 1728595) (lf 1121530463204868280) (lf 1876035)) (node (lf 7852171315) (lf 1810635) (lf 3408183) (lf 7852171315))) (node (node (lf 7674638247921714299016) (lf 680003) (lf 1630362445917274154) (lf 3309941)) (node (lf 1026919682631073954) (lf 5436448781) (lf 7852548147) (lf 16912449564)) (node (lf 1433647) (lf 9003002018649834406036) (lf 25636634718) (lf 126458199326806)) (node (lf 1396146674501828630) (lf 53332555800657) (lf 3473729) (lf 1396146674501828630)))) (node (node (node (lf 4765048839) (lf 3825541145) (lf 1876195) (lf 3162451)) (node (lf 963870386017198214) (lf 113812943986823) (lf 139104396091627) (lf 3539327)) (node (lf 6715398561535624495238) (lf 12322848423588720590862) (lf 16712130775) (lf 16912449571)) (node (lf 3288719377) (lf 1108004270019068102) (lf 3449251) (lf 16912449637))) (node (node (lf 2885804043) (lf 172627352502314) (lf 9076870068535266394278) (lf 3309923)) (node (lf 2214830097) (lf 7047159881) (lf 16040943847) (lf 10200834072)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 136905775554777) (lf 117659958689846)) (node (lf 1080961228892078224) (lf 103972048106303450790821912) (lf 3309861) (lf 1080961228892078224))) (node (node (lf 13892722831) (lf 8389107741) (lf 132506789404873) (lf 3342701)) (node (lf 1466531) (lf 13893214411) (lf 132507192107241) (lf 11677319196)) (node (lf 7315267629) (lf 14430150867) (lf 14020102025498824900668) (lf 117661569302606)) (node (lf 12685058227) (lf 68725987057749) (lf 3211577) (lf 12685058227))) (node (node (lf 5570453523) (lf 1745097) (lf 1071986469458690218) (lf 3424633)) (node (lf 56628540153895) (lf 15906480331) (lf 203417436438578) (lf 12215148598)) (node (lf 1360113478899417126) (lf 48934106587159) (lf 8658067569) (lf 138552827412566)) (node (lf 135802102669479) (lf 106390194929471084095537232) (lf 3178821) (lf 135802102669479)))) (node (node (node (lf 10134610055) (lf 101717107974297) (lf 1892455) (lf 3490135)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 139104127639725) (lf 95667175669776)) (node (lf 3288670247) (lf 113813078204559) (lf 16577650871) (lf 113261375242286)) (node (lf 7583703085) (lf 1108003719927611542) (lf 3326217) (lf 136354877866086))) (node (node (lf 9887797121270329483274) (lf 1548349) (lf 1908841) (lf 3424615)) (node (lf 53328528744465) (lf 13490512009) (lf 16040911023) (lf 10201096216)) (node (lf 3154468875) (lf 114912858316945) (lf 136905641238745) (lf 126456051843126)) (node (lf 434227) (lf 119311441666201) (lf 3359023) (lf 434227))) (node (node (lf 113811198697607) (lf 4094042145) (lf 136905372803273) (lf 3457393)) (node (lf 1417379) (lf 128656686547147) (lf 132507057856689) (lf 14362001436)) (node (lf 11611234445) (lf 7852433491) (lf 139104664395965) (lf 126457662455886)) (node (lf 12685058197) (lf 68725987057693) (lf 3440955) (lf 12685058197))) (node (node (lf 47832446984211) (lf 1876181) (lf 1941613) (lf 3375485)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 8121131093) (lf 14362632278)) (node (lf 97318524510351) (lf 52232641470487) (lf 8658034785) (lf 15704342624)) (node (lf 1107986675685277846) (lf 106390194929469984315408416) (lf 3293509) (lf 1107986675685277846))))) (node (node (node (node (lf 1335431) (lf 3825655849) (lf 126459139874978) (lf 3342663)) (node (lf 100615582834823) (lf 56630687948871) (lf 68726792478765) (lf 3539325)) (node (lf 127005338443943) (lf 44535523139655) (lf 139104933028053) (lf 15435874339)) (node (lf 8781442908838841073806) (lf 12617996333166656897046) (lf 3162371) (lf 15436914790))) (node (node (lf 13356032135) (lf 136901614182553) (lf 1612345848116297766) (lf 3318163)) (node (lf 1319063) (lf 1035945575462789254) (lf 8855504637150434525356) (lf 15369109520)) (node (lf 7046897705) (lf 1071970524325265550) (lf 66528305946681) (lf 126455514972206)) (node (lf 132503030849709) (lf 53332287348761) (lf 3375389) (lf 136355548954736))) (node (node (lf 43433863553039) (lf 4094074909) (lf 66527500754985) (lf 3359083)) (node (lf 1335331) (lf 14564270217) (lf 62129722695729) (lf 126454038577176)) (node (lf 128654404575394) (lf 132505178546321) (lf 1121531563521802424) (lf 13825065027)) (node (lf 1482805) (lf 977398781112287384) (lf 3522863) (lf 1482805))) (node (node (lf 114909770817673) (lf 1441222253261226016) (lf 1925227) (lf 3473779)) (node (lf 1482925) (lf 5167996941) (lf 1085498367650955440) (lf 15704342556)) (node (lf 15906349229) (lf 14832836821) (lf 139104060407996) (lf 14362083414)) (node (lf 31339772698647) (lf 6510338135) (lf 3375425) (lf 31339772698647)))) (node (node (node (lf 2617368583) (lf 66524279136281) (lf 860261) (lf 3440975)) (node (lf 14429642887) (lf 98531217821732469624815622) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 127005875364007) (lf 52232104501263) (lf 1117027413064843444) (lf 16107462768)) (node (lf 1450033) (lf 135804116164807) (lf 3326211) (lf 16108003440))) (node (node (lf 110510650499207) (lf 1116994424628641944) (lf 135805190037703) (lf 3514795)) (node (lf 1318945) (lf 7047028807) (lf 16175194343) (lf 136349106503696)) (node (lf 12416589993) (lf 62128917192783) (lf 13872528070710125068344) (lf 138550143057966)) (node (lf 132503030800529) (lf 66526963769417) (lf 3195173) (lf 132503030800529))) (node (node (lf 9731956871) (lf 8389107765) (lf 108807751456828358694338600) (lf 3539307)) (node (lf 811043) (lf 58829174300683) (lf 13577380161132188991536) (lf 138548666662936)) (node (lf 4094009387) (lf 5839167571) (lf 2072701) (lf 15435874371)) (node (lf 4094107701) (lf 1728715) (lf 3424567) (lf 4094107701))) (node (node (lf 3422724115) (lf 811075) (lf 1630361895557480490) (lf 3342709)) (node (lf 1368103) (lf 7315628109) (lf 6644457523) (lf 11677319203)) (node (lf 26941189349415) (lf 1761367) (lf 2023663) (lf 128657222615126)) (node (lf 1396146674501730326) (lf 53332555800609) (lf 3506497) (lf 1396146674501730326)))) (node (node (node (lf 9597689991) (lf 8120639529) (lf 1908965) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 132507057873101) (lf 83572547584016)) (node (lf 8486322024707362447522) (lf 12322848423038629232654) (lf 16712130743) (lf 16912769148)) (node (lf 7583703087) (lf 972895731106496662) (lf 3482023) (lf 16913309820))) (node (node (lf 5033287691) (lf 21072674866) (lf 8781695141208057757862) (lf 3342691)) (node (lf 53328528777233) (lf 14027399367) (lf 16040943823) (lf 10939990040)) (node (lf 1400875) (lf 62128917192777) (lf 136905775554745) (lf 12214599734)) (node (lf 1466419) (lf 136903762043093) (lf 3326245) (lf 1466419))) (node (node (lf 113811198713999) (lf 12685050028) (lf 132506789404841) (lf 3285391)) (node (lf 1859747) (lf 129206509478091) (lf 132507192074417) (lf 12214255644)) (node (lf 7315365933) (lf 14363033811) (lf 14020102025498824769596) (lf 13825212494)) (node (lf 16443154611) (lf 53332555767837) (lf 3326265) (lf 16443154611))) (node (node (lf 1220629) (lf 1876169) (lf 1071986469458493610) (lf 3449251)) (node (lf 30239724199943) (lf 13758980237) (lf 203416228479026) (lf 13825064995)) (node (lf 1360113478899417102) (lf 52232775720983) (lf 8658067553) (lf 827488)) (node (lf 135802102669463) (lf 106390194929471084095537184) (lf 3195205) (lf 135802102669463)))) (node (node (node (lf 11208351879) (lf 136901614297269) (lf 57731273482311) (lf 3539287)) (node (lf 7969822190145161576584) (lf 127007486173319) (lf 130307900154029) (lf 100065222246416)) (node (lf 3825541159) (lf 1071971074416656582) (lf 1117028512710705334) (lf 117659421818926)) (node (lf 3288670225) (lf 1777753) (lf 3244301) (lf 138553901154406))) (node (node (lf 13691617421) (lf 499765) (lf 66528037642343) (lf 3457383)) (node (lf 6509830169) (lf 14564335817) (lf 16040714415) (lf 113259898847256)) (node (lf 7181033515) (lf 132505178595529) (lf 136905641238713) (lf 128655075131446)) (node (lf 3691405331) (lf 136903762043033) (lf 3408175) (lf 3691405331))) (node (node (lf 13892968591) (lf 3825606689) (lf 136905372803241) (lf 3482023)) (node (lf 1482915) (lf 1679437) (lf 132507057660081) (lf 786460)) (node (lf 15906218155) (lf 6241853525) (lf 139104127525053) (lf 128656685744206)) (node (lf 16443220149) (lf 68725718491165) (lf 3473723) (lf 16443220149))) (node (node (lf 47832446984199) (lf 125358554317000) (lf 68727060930667) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 8121131061) (lf 786467)) (node (lf 97318524477583) (lf 47834326425623) (lf 1056889) (lf 16107044960)) (node (lf 1107986675685179542) (lf 1859683) (lf 3342661) (lf 1107986675685179542))))) (node (node (node (node (lf 1327238) (lf 3825655833) (lf 128658163130530) (lf 3162443)) (node (lf 118207768879239) (lf 47834057990151) (lf 59930564993069) (lf 3359103)) (node (lf 100616656707719) (lf 52232238784587) (lf 139104933028021) (lf 15436374118)) (node (lf 1071953480082866318) (lf 12617996333166656798742) (lf 3187075) (lf 15704342629))) (node (node (lf 7305658333200028598407) (lf 833265998702641304) (lf 1612345848116068390) (lf 3375457)) (node (lf 1319055) (lf 1646665) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 11879653543) (lf 1712209) (lf 66527500640313) (lf 128654538260526)) (node (lf 132503030849705) (lf 66526426882073) (lf 3490077) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 8389107765) (lf 66528037642313) (lf 3391851)) (node (lf 319523) (lf 8560262142083443769480) (lf 62129722499121) (lf 128653061865496)) (node (lf 128654538793122) (lf 941365585509941392) (lf 9187586568371679461560) (lf 14362001475)) (node (lf 3825639475) (lf 14832787659) (lf 3211569) (lf 3825639475))) (node (node (lf 114910844559497) (lf 581699) (lf 1630362445917470794) (lf 3539315)) (node (lf 1876141) (lf 6241787981) (lf 1085497268139327664) (lf 16107044892)) (node (lf 15906218125) (lf 16443449557) (lf 1139544861982818492) (lf 14362124374)) (node (lf 30239992635415) (lf 6510338127) (lf 3408193) (lf 30239992635415)))) (node (node (node (lf 4764852231) (lf 3825639449) (lf 893029) (lf 3457359)) (node (lf 14429905047) (lf 118211393167559) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 127005338427527) (lf 12322848423588720623686) (lf 1135041811574325428) (lf 16643981347)) (node (lf 3288719405) (lf 118211661586583) (lf 3350935) (lf 16643981413))) (node (node (lf 900812294652502150) (lf 1116994424494424216) (lf 135805189808295) (lf 3539297)) (node (lf 2214830105) (lf 5973352521) (lf 16175194319) (lf 138548129792016)) (node (lf 15637815465) (lf 53331750412305) (lf 13872528070709319761976) (lf 12214362166)) (node (lf 797232803100295312) (lf 53332287234073) (lf 3227941) (lf 797232803100295312))) (node (node (lf 113809185431687) (lf 4094009373) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 1368227) (lf 12175202411205714526218) (lf 13577380161132188794928) (lf 286748)) (node (lf 7315234859) (lf 5839151123) (lf 68727329366109) (lf 16107044931)) (node (lf 7852204085) (lf 14765670602) (lf 3473719) (lf 7852204085))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 131407546245291) (lf 3252619)) (node (lf 30239724216359) (lf 14027432139) (lf 203417436569682) (lf 11678277678)) (node (lf 26941189316623) (lf 52232775721043) (lf 2015470) (lf 131955757547606)) (node (lf 1396146124410372118) (lf 53332555735073) (lf 3522881) (lf 1396146124410372118)))) (node (node (node (lf 11208302727) (lf 8120639513) (lf 1941733) (lf 3424599)) (node (lf 101715631349897) (lf 118210990497927) (lf 132507057873069) (lf 9663905808)) (node (lf 8486285992611741450374) (lf 114912858300615) (lf 16577781975) (lf 100067235512366)) (node (lf 62125695688721) (lf 1108004270019068054) (lf 3547567) (lf 128658296356966))) (node (node (lf 5033517067) (lf 21072674858) (lf 9076870068535266164902) (lf 3359079)) (node (lf 6509830173) (lf 14564270279) (lf 16040943791) (lf 95667712540696)) (node (lf 3154485291) (lf 62128917192721) (lf 136905775456473) (lf 12214640694)) (node (lf 3691421747) (lf 119311441764505) (lf 3162407) (lf 3691421747))) (node (node (lf 11745222791) (lf 4094107697) (lf 136904835915977) (lf 3375473)) (node (lf 10773348927599370633250) (lf 15772262603) (lf 132507191877809) (lf 548892)) (node (lf 11879686315) (lf 1744981) (lf 14020102025498287898684) (lf 13825253454)) (node (lf 12685090997) (lf 68725987057741) (lf 3359035) (lf 12685090997))) (node (node (lf 1237015) (lf 1745101) (lf 1062978719843958954) (lf 3187075)) (node (lf 56628540203047) (lf 14832771277) (lf 2007157) (lf 13825761358)) (node (lf 1360113478899384334) (lf 48934106488855) (lf 1056893) (lf 1876064)) (node (lf 828762948696850582) (lf 106390194929471084095471648) (lf 3227973) (lf 828762948696850582)))) (node (node (node (lf 13355835527) (lf 101717107875993) (lf 57731273482279) (lf 3211609)) (node (lf 51131384569877) (lf 127008023044231) (lf 139104396091597) (lf 113259361976336)) (node (lf 7046766631) (lf 936862535504150670) (lf 2039929) (lf 11677728814)) (node (lf 7583703081) (lf 53332287348821) (lf 3293455) (lf 131957099724906))) (node (node (lf 1171471) (lf 499757) (lf 62129454243913) (lf 3211625)) (node (lf 6509830161) (lf 15638077641) (lf 8855513644349823500462) (lf 117657945423896)) (node (lf 7181000715) (lf 114912858284177) (lf 136905641107641) (lf 131953610063926)) (node (lf 450611) (lf 136903762026649) (lf 3440943) (lf 450611))) (node (node (lf 927837190414786694) (lf 1441222253529727024) (lf 8855486620552901755048) (lf 3359091)) (node (lf 1417385) (lf 5436448843) (lf 1085498367919587536) (lf 827420)) (node (lf 12685025453) (lf 7852499029) (lf 139104597410012) (lf 131955220676686)) (node (lf 1499191) (lf 12839492372788570325020) (lf 3506491) (lf 1499191))) (node (node (lf 10268893319) (lf 1630279) (lf 62129722712141) (lf 3416479)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 8389566549) (lf 1335392)) (node (lf 131403384971431) (lf 52232641372183) (lf 8657969249) (lf 16643981408)) (node (lf 1107986125593821334) (lf 7181492323) (lf 3162439) (lf 1107986125593821334))))) (node (node (node (node (lf 1105927) (lf 8120639543) (lf 1876069) (lf 3244363)) (node (lf 118209782161559) (lf 56630687883271) (lf 68727060930637) (lf 3383707)) (node (lf 127005875314855) (lf 52232104534087) (lf 139104664330421) (lf 15704809578)) (node (lf 1071953480082833550) (lf 12617996332616565440534) (lf 3227907) (lf 15705350250))) (node (node (lf 9740205152083657170950) (lf 1116994424628740264) (lf 1612345298024710182) (lf 3408225)) (node (lf 1237135) (lf 5436416071) (lf 9298240007367613317292) (lf 128652524994576)) (node (lf 12416524455) (lf 53331750412365) (lf 13872528070710125199448) (lf 131953073193006)) (node (lf 132503030849681) (lf 66526963769429) (lf 3522845) (lf 138555109113976))) (node (node (lf 43433863536647) (lf 4094009373) (lf 66528037642281) (lf 3441003)) (node (lf 352291) (lf 1663051) (lf 62129454063665) (lf 131951596797976)) (node (lf 1417261) (lf 1080978823225868432) (lf 1121531562716496056) (lf 786499)) (node (lf 4094074931) (lf 1810643) (lf 3359031) (lf 4094074931))) (node (node (lf 114910844690577) (lf 614467) (lf 1630362445917470762) (lf 3277173)) (node (lf 1876149) (lf 7315529805) (lf 7852548179) (lf 16643981340)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 1056863) (lf 15369683030)) (node (lf 1396146674501828646) (lf 6376054863) (lf 3440961) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 8120639541) (lf 958565) (lf 3490127)) (node (lf 118209782145159) (lf 127007486189767) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 16712130791) (lf 16644333688)) (node (lf 3288719401) (lf 135804116066455) (lf 3416479) (lf 16644874360))) (node (node (lf 900812294652559497) (lf 4094058539) (lf 9076870068535266394310) (lf 3162467)) (node (lf 53328528777241) (lf 7047094345) (lf 16175194287) (lf 10200776728)) (node (lf 15637881001) (lf 62127843434513) (lf 136905775554793) (lf 113261912113206)) (node (lf 1080961229026328744) (lf 66526963769369) (lf 3260709) (lf 1080961229026328744))) (node (node (lf 11745239183) (lf 8389107757) (lf 136905372803303) (lf 3309933)) (node (lf 1400995) (lf 12175328511995280900106) (lf 13577380161131920359472) (lf 1335324)) (node (lf 4094042157) (lf 12470386349580669698066) (lf 14020102025498824900700) (lf 16643981379)) (node (lf 12416622771) (lf 1810525) (lf 3522871) (lf 12416622771))) (node (node (lf 5570224147) (lf 1679561) (lf 1071986469458690250) (lf 3375481)) (node (lf 56628003282983) (lf 14832738507) (lf 203417436569650) (lf 12214255651)) (node (lf 25841409253391) (lf 48934106587207) (lf 8658067577) (lf 136353804124246)) (node (lf 101717107957927) (lf 53332287299617) (lf 3547567) (lf 101717107957927)))) (node (node (node (lf 13355786375) (lf 94300641405253634983526424) (lf 2007269) (lf 3473751)) (node (lf 119309428072601) (lf 127008023109831) (lf 139104127639757) (lf 10939924496)) (node (lf 8486322021408760414342) (lf 114912858300559) (lf 16577781943) (lf 11677491246)) (node (lf 3288702993) (lf 1108004270018969750) (lf 3383707) (lf 131956831289446))) (node (node (lf 1155085) (lf 21072592938) (lf 9076870067985174806694) (lf 3408231)) (node (lf 2214797329) (lf 15638012103) (lf 16040911055) (lf 100065759117336)) (node (lf 7181017131) (lf 132505178595533) (lf 136905775456441) (lf 15369420854)) (node (lf 3691421747) (lf 136903762043081) (lf 3211559) (lf 3691421747))) (node (node (lf 13892706439) (lf 4094107681) (lf 136904835915945) (lf 3441009)) (node (lf 1384611) (lf 15772278987) (lf 132507057856721) (lf 13825064988)) (node (lf 12684992683) (lf 6241820755) (lf 139104664527069) (lf 15369617486)) (node (lf 16443187381) (lf 53332555702301) (lf 3391803) (lf 16443187381))) (node (node (lf 47832447000599) (lf 1876173) (lf 1071985919098699946) (lf 3219847)) (node (lf 56628003266567) (lf 15906513101) (lf 8389599349) (lf 14362001443)) (node (lf 1360112928808026126) (lf 52232641470535) (lf 8658034801) (lf 15435874400)) (node (lf 1107986675685277862) (lf 106390194929471083827036192) (lf 3260741) (lf 1107986675685277862)))) (node (node (node (lf 11208417415) (lf 136901614297257) (lf 57731273252903) (lf 3244381)) (node (lf 10478164998020239958036) (lf 963883583378350214) (lf 139104396091565) (lf 117657408552976)) (node (lf 3825606697) (lf 1071971074416656526) (lf 66528306077785) (lf 11677769774)) (node (lf 7583703057) (lf 53332287348809) (lf 3375377) (lf 136355146301546))) (node (node (lf 25839664226315) (lf 499741) (lf 62129454243881) (lf 3309929)) (node (lf 10805780625) (lf 14027399305) (lf 1974385) (lf 10201333784)) (node (lf 129204361732267) (lf 132505178595473) (lf 1121531563521933528) (lf 136351656640566)) (node (lf 417811) (lf 136903761928345) (lf 3457327) (lf 417811))) (node (node (lf 26939175854093) (lf 1441222253529727008) (lf 9150634525732254580904) (lf 3391859)) (node (lf 1482921) (lf 6241755211) (lf 1085498367919587504) (lf 1875996)) (node (lf 11879686285) (lf 14564368595) (lf 139104597409980) (lf 136353267253326)) (node (lf 31339772796967) (lf 16980353237) (lf 3522875) (lf 31339772796967))) (node (node (lf 12282175639) (lf 47834058006599) (lf 62129722712109) (lf 3441021)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 8389566517) (lf 1876003)) (node (lf 792729753094504590) (lf 12617996333166656897094) (lf 1056881) (lf 16912449632)) (node (lf 1515577) (lf 106993846205060452603936802) (lf 3211591) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea635081950e39 0x1a623d5c40d0919 0xc323d6c19f0326 0x10823d7c32b07ca) (w 0x108a3d8c26504d6 0x9ea3d9c0c50196 0xacc18f47b58576 0x19cc2de47b78646)) (q (w 0x1ddc21d877c8f73 0x1ef634385e28f77 0x1e8c3bd83af0d8d 0x17b62ca85ec8f7f) (w 0x179c3e0c6730ce1 0x19c433986568f87 0xee61dc827a8f8b 0x149a3e3c6870b71))) (q (q (w 0x1a142b447c98876 0x1a1c33747cb8b2e 0x1644338852a8f9b 0x1f4634386848f9f) (w 0xfdc3e9c5690c4a 0x1f5e34385d48fab 0x164c31d47d98c4a 0x19ba3eec4270fb7)) (q (w 0x1f7e2b487d18fa2 0x171a2dcc7bd0b71 0xb5c1e647cd8f9a 0x1f8e00c83208fc3) (w 0xc843f2c2ed0f69 0x1fa634386548fcf 0x15a426787eb8d0a 0xce419e827a8fdb)))) (q (q (q (w 0xc5c15f80248fdf 0xc5e336864c857f 0x17d23f8c48d0b5a 0xc5e136848d062e) (w 0x98a246c0f502e1 0x1a3c2b447f38326 0x1fd613e83228d1f 0x2a23fbc23f0dc9)) (q (w 0x2141cb47f980fa 0x1f9e3f383228ff7 0x133a3fec13b02e5 0x98c1fb87ff8a4a) (w 0x20062f186250caa 0x972401c20703cd 0x5c42dc88058482 0xaec1cb48078326))) (q (q (w 0x1f1426548098566 0x15bc23d843b0a5a 0xa8419b827a9017 0x1f5c2f1480d8566) (w 0x204624884dc901f 0x204e36b82d70dc5 0x151a40ac10b0861 0x124423748178776)) (q (w 0x19ec33e86269033 0x206e28a856c8c4f 0x1240ec6f90009 0x165c33c481f8de2) (w 0x18a631586289043 0x196c30648238bd6 0x183e315860e8c1b 0x16442e545c18b82))))) (q (q (q (q (w 0x19ec33e85e4904b 0x20a633e85d6904f 0x12415c5750efd 0x1bf4002482d8e26) (w 0x9b42c685fa905f 0x1a2c2b448318b66 0xed61da83b88d17 0x16fa1dcc10b0301)) (q (w 0x17a40ba88338b26 0x20bc1f1881c906b 0xf941f38762906f 0x1d4c02d871c9073) (w 0x1d4402d871a9077 0x1c7241dc83b07c6 0x1241ec71b07c6 0x20fe13d87018e02))) (q (q (w 0x7aa420c6870b8d 0x1df4399852b0f9a 0x7ac42085e29087 0x211628c81f89083) (w 0x211e20a84170ab9 0x184a30ac6730c29 0x196c34646138d0e 0x16fe2b485bf1093)) (q (w 0x16542e1484b82ea 0x1cc4103876e8b87 0x213e08581fc909b 0x7b2428c3e104f5) (w 0xe8439f4853837a 0x19ea42ac7330e62 0x81c3be48578cfa 0x16aa42dc73310b3)))) (q (q (q (w 0x174606a85d10cee 0x21763b386f901d1 0x157a42fc5f104d9 0x3a2430c415082e) (w 0x16ca389c7930e26 0x13c22c6c0d50b1a 0x9822d9c58f0cbe 0x3440fe48239046)) (q (w 0x12ec2b64863819a 0x1fc63f880d490cb 0xfe2433c8290b91 0x6f411946278c4e) (w 0x21ae1f183f490d3 0x21b62c0857b0ef9 0x1ba23dcc7b90b95 0x1a12437c241047e))) (q (q (w 0x1a162b482610f7a 0x8fc370487184a2 0x1b44128872a90e7 0x1e342e8821690eb) (w 0x21de37680048ba3 0x218e28c88630009 0x1de243cc6f50009 0x2034271487b87fa)) (q (w 0x4560668114901b 0x138426f82bd08bd 0x21fe0e981c090fb 0x220620984170a81) (w 0x220e15d82c109c5 0xc8c15d82ed068d 0x164c32c48858642 0x1c6c1d08728910f)))))) (q (q (q (q (q (w 0x55c0b184729113 0x105417b84a69117 0x223e27b852a911b 0x133432b85910ce2) (w 0x210a32bc47b0ace 0x7c4399807709ee 0x195c0c5818701d6 0x7fc2b3856b074a)) (q (w 0xf8c3a9805b0efa 0x1f14296467187ce 0x10b419047c58992 0x133426583250f76) (w 0x7ac2e385970caa 0x15ac07581f10e66 0xf8c3a981ff0ace 0x1f4002484387ce))) (q (q (w 0x6c2449c0a91123 0x61c0c4812b02aa 0x2fc350819f1086 0xe941b986bf1126) (w 0x16c37e877d0ad6 0x12fc1f383e30ea6 0x210e14d83208363 0x202c41783250eee)) (q (w 0x2fc350819f0cae 0x1bf40ff856b1126 0x61c095822a8caf 0x22562b58517085a) (w 0x49c0f88023022d 0x1ddc405818b030e 0x225437e81ff0ad6 0x1afc33883250642)))) (q (q (q (w 0x15ac23d81b10cae 0xf8c3a9805b0efa 0x68c0a141b187ce 0x24400f81870312) (w 0x15ac054889303e6 0x7c4086851a8123 0x175411a81330312 0x20bc12f85e30b2e)) (q (w 0x24405586db04a2 0x15ac02d81b10ef6 0x1d4c1b581ff0ace 0x1de43bf86fd07ce) (w 0x175411a409187c6 0x98c2f1813b0b2e 0x1a8436d819104a2 0x2ac0ff8567017e))) (q (q (w 0x7ce09d82348363 0x19c636d86578492 0x37c114480b8baa 0x19bc44742298456) (w 0x1afc1d2880b0b2e 0x7fc2b381b10457 0x1c743bc877f0efa 0x8aa0d8c3e30122)) (q (w 0x7fc2b381b11126 0x1de43bf86fd0efa 0x2461f180910e3a 0x98a0d8c19104c5) (w 0x8ae2b38191106a 0x244405c057106d 0xdac1f383e30ea6 0x20d633986608123))))) (q (q (q (q (w 0x56c252488f8bb2 0x138c26f818105ee 0x3ac07a877b0e3a 0x14a40f384390f76) (w 0x165c2c7866f0b92 0x15ac277865d0cbe 0x1ddc1fe87750ace 0x1df43bf84f70ef2)) (q (w 0x11ec26f877a912b 0x197244bc56b08f2 0x1a1e27785e30d0e 0x159c0c581bd100a) (w 0x1ddc1fe873303fe 0x1df427b87790a2a 0x225244cc7630a32 0x14543998899037a))) (q (q (w 0x7fc3b1877f0a32 0x11e426f48998122 0x137c17b84a49137 0x15ac070812f09c6) (w 0xbdc22f84e2913b 0x39c43e84a504de 0x14642b5889d044e 0x1ef4321489d8a2a)) (q (w 0x38c11347bd84be 0x14640a1889f81ba 0x7c40c348a1819e 0x5140aa889f00b6) (w 0x33c45087510286 0x22641f280910ad6 0x7c627b8552828b 0x97c2f2858f0cf6)))) (q (q (q (w 0x1b6443780b507b2 0x7fc2b3876f0ee2 0x1a1a450c8990122 0x98c27b81bd07fa) (w 0x1d7c3ac87610eb6 0xe4c1e583230e5e 0x49c0c581170046 0x159c2b58189030a)) (q (w 0x1a1e28a851903fe 0x201a451c12b0359 0x1d6c3ae80f50276 0x1cbc3ac87190ec2) (w 0x49c08948078ace 0x1414c8024914b 0x228c44e8807114a 0x22641f281ff0d0e))) (q (q (w 0x2ac44f8515028a 0x2a404b80bf012a 0x228428c82290102 0x35c06d8226812b) (w 0x228428c8095028b 0x89e02b8004812b 0x201a0a2c519028a 0x15402588a3113a)) (q (w 0xf940ff814510f2 0x227c28a80951132 0x89c3a841458a32 0x2540a282298df2) (w 0x24644c83e50122 0x9442a9882704bd 0x3d4115409587b2 0x159c05a8094828b))))))) (q (q (q (q (q (q (w 0x197c33e85c8812b 0x154c410865c8d0f 0x159c0de824909de 0x208614c8322900f) (w 0xf644034827800a 0x2266337852c900f 0x129244ec08b0009 0x10ec3e2489f882a)) (q (w 0xfe23e2c56708f6 0x227405447d98fb2 0x3d40c3871c9143 0x1fd2451c56b01d6) (w 0x18ec2328427058e 0x17342c785930c8a 0x225c45181eb0b92 0x159c40247f58ad6))) (q (q (w 0x229e0de81e8912f 0x79421348a983fe 0x22a41bc837d09e6 0x165c2e386350cba) (w 0x7fc0c588970bc6 0x225e2f1825e83cb 0x2ac31a85970482 0x1d41be80a9084e)) (q (w 0xff40f288a30fea 0x1de439987770ea6 0x7fc2b383e30efe 0x20e429b850f0a26) (w 0x8ca0f2c0910a22 0x1fd612f8537901e 0x2a40558241037a 0x224c35e48a98ace)))) (q (q (q (w 0x22ae37c80ab0176 0x178c2cb85c7114d 0x1d4455824104be 0x1d8c3b887311152) (w 0x144c0ff856703ca 0x8aa0f2c0910a22 0x1ee40f3422b817a 0x1ee60de813b02ee)) (q (w 0x3d4028822b0d3d 0x1da43b187510e62 0xf4287851303fe 0x22a628888391076) (w 0x18ec2798377084d 0x17342c785930cbe 0x20ba456c1e70b92 0x22c63a988af80ae))) (q (q (w 0x20e40f288a907c6 0x160a048c0910a22 0x35400085a90cea 0x22a627c852a83cb) (w 0x1d8a459c3af0a55 0x22541fe8511115a 0x5d40c587790832 0x79c2e585910b7a)) (q (w 0x1a9a44ac03d037a 0xf43ad80510456 0x16f40bb813b07ca 0x6f40f385cb0b22) (w 0x197a115c895007a 0x15441748958cfa 0x15443c48ad8e3a 0x1f340f348b58e32))))) (q (q (q (q (w 0x16c02b8876916f 0x22b41f288b51173 0x22b2115c22b115b 0x7a2115c22b01ea) (w 0x19bc2e4852b06e6 0x197432f85970b1e 0x1f3429543738ace 0x13c41bc836d03d2)) (q (w 0xdb60de856706e6 0x1d8c3be837389ee 0x1dfc3bb85150a1e 0x1c1411343798456) (w 0x1f361f285150eb2 0x8a245ac0571039 0xde43e683e307ca 0x143c3b7422b8456))) (q (q (w 0xde63b8876909ee 0x146437882270e5d 0x22ee1f2822b0f9b 0x8a245ec18b04c5) (w 0x22ee1f283e31176 0xddc0fa80eb084d 0x197427784ed0366 0x178c0d843778c6a)) (q (w 0x22c641c88b08c6b 0x8ac45d87330a32 0x13bc34381ec8457 0x163c31b84268d0f) (w 0x13bc343865f06fa 0x197c33e863686fb 0x1464288885a8d0f 0x22c611588b11177)))) (q (q (q (w 0x22fe3cc85150edd 0x22fc28785110ed1 0x1d7c3878226917f 0x8a2461c2071183) (w 0xf941f188c30a22 0x982115c22b1162 0x7d22dcc1730b72 0x231607588c38366)) (q (w 0xf8c11587cd0451 0x2114c8b107ca 0xa8a115c5850b06 0x22400245838566) (w 0xebc3e7867e8f9b 0xde445f85530416 0x18da33fc7710ace 0x108c11887cf9052))) (q (q (w 0x137c21c83fd037a 0x155423c847b0eda 0x22c62b3856b0cf2 0x22c42dd818b02e1) (w 0x17542eb85970b1e 0x22c609d80f5046a 0x7b2463c4f709e1 0x20cc0b8486790ce)) (q (w 0xc7a465c5db1193 0x9822c1c3230b06 0x159c0c88671101e 0x233e1fe846a919b) (w 0x23462ed85930c92 0x4cc1918235058e 0x1c740c381850046 0x2ac350882f119a)))))) (q (q (q (q (q (w 0x1bf42b58893017e 0x233612088390ea6 0x97c469c0ad0db5 0x7ac2e385970bc6) (w 0x233435f820500ee 0x1d8c2b388a30482 0x5540a148a38e66 0x23562ea8868919b)) (q (w 0x235e13085e30b2e 0x159c00f80a90156 0x16ea46cc82f0e66 0x232c33848db8cfa) (w 0x62438e80f50276 0x1bf42b588cd11b2 0x9040c587330ef2 0x1de43bf82291146))) (q (q (w 0x1df442d83728ce3 0x1ccc33887770a1e 0x7d21b9c7630efe 0x21f406f81050382) (w 0x62c23c847b0ef6 0x19e412082610aa2 0x2ac2cb882f0bc6 0xff43e680a906ee)) (q (w 0x145c3be877709ee 0x1de43b183730a26 0x15ac37e87750efe 0xdce11480910ace) (w 0x4cc0c581850e35 0x1a7c11a82610322 0x163c05f85d50bca 0x19e433d86bd0b2e)))) (q (q (q (w 0x13dc04a8553042a 0x144c3e6876f0152 0x22ac37c85670ad6 0xdde1ec824107c6) (w 0x61a338c8d50e61 0x64404c871b002a 0x2fc26f869f0a6a 0x11e423d86bd0eda)) (q (w 0x1cc42682050316 0x27c12f82610aaa 0x165c2d185e30cf2 0x159c2b580a90ce2) (w 0x61a039c7310482 0x1c6c04cc189119a 0x7c35e867f1162 0xddc398807300fa))) (q (q (w 0x1436c824107b2 0x1be43b580910ad6 0xdcc1f188ab0ee2 0x8e412f40738452) (w 0x33406781888123 0x15ac04c43738ad6 0x81c364409986e6 0x203c11a45a3840a)) (q (w 0x90433fc25f0ce3 0x13dc04a480f8ace 0x8fc3de846a9147 0x1e843cd86e907fa) (w 0x14442b385a3101e 0x203a3dec0730a2a 0x1d0439f86b7042a 0x1cc28885190f7a))))) (q (q (q (q (w 0x302455c1330f7b 0xb1c455818500ce 0x1414c83230642 0x15ac1b988a10156) (w 0x44a455c0730452 0x13dc4034113819a 0x1bc438286cf07fa 0x20bc002870f0e0e)) (q (w 0x1f143934807905a 0x1ca23e2c13b0e46 0x81c38a48b18276 0x1f1645887c50276) (w 0x1e7c27b85a30129 0x1ef43e2873b0dc6 0x1cc28a85110a32 0x216c3e2880e9163))) (q (q (w 0x144428c88b10ef2 0x1ef23e2c0730a2a 0x1f143d0872b0276 0xc9419f83930736) (w 0x2ac06082c70796 0xa6445083230642 0x15ac40380030116 0x145428885190452)) (q (w 0x228a3dec8ab00e6 0x1e3c36f8793040e 0xe4c1da87750e6e 0xa6419182d10796) (w 0x15ac3de8081100e 0x145428885190452 0x81c04a47bd80e6 0x25627b83e50dae)))) (q (q (q (w 0x1f1639983e50e5d 0x201e3be83e50ebd 0x228e3b083e50efd 0x1974455c1bd09dd) (w 0x2ac12f85e30b2e 0x1b6c45083fd04a2 0x1bf43bc885b0eee 0x1f1428a8567012a)) (q (w 0x144440384f70a32 0x1cc11487bd1146 0x25619d827a80e7 0x177a114c1bd046d) (w 0x11e42aa45958b2a 0x100c1ec824908de 0xa6c3b387710db2 0x159c2b583230532))) (q (q (w 0x7c440345df87c6 0x1b5c28883d90492 0x142ef87511146 0xf8c1f280730ace) (w 0xf6412485528bbf 0x13dc40347bd8ace 0x228c36b85110f7a 0x1cc2ef82d70ea2)) (q (w 0x19e406783e307ca 0x1d7a2efc5d50b2e 0x1af2458c7510a22 0x81c3af48cb840a) (w 0x15402b871891ab 0xf942ef80cf000a 0x100c16b846e91b3 0x5043c1875902b6)))))))) (q (q (q (q (q (q (q (w 0x23640b4817701ea 0xf94039856b0a2a 0x163c2dd8133019e 0x23662ef803d0bae) (w 0x56c27783fb08dd 0x3d416b814106f2 0x20ec3a8816902ee 0xf8c1f280730ad6)) (q (w 0x16ec0de8133019e 0x164433085d70b1e 0xde62ef803d0bb2 0xde22efc20b1165) (w 0xde6099822911b2 0x14410c05b1041 0xb5c237815b0282 0x145439b872f0806))) (q (q (w 0x20ee067856b0a32 0x50436c805b06ed 0x100c237815b0ee2 0x1d9c06787310a2e) (w 0x20ec3a882d70ad6 0x1cc1bc83e307ca 0xde607a842686ef 0x100c215880b0645)) (q (w 0x1be43a882d708ee 0xf94039856b0ece 0x100a41dc37707c6 0x19e2459c0d30822) (w 0x1ef411988d98fae 0x13dc36b81bd0492 0xb5c3e288a30ebe 0x144428a88b308ee)))) (q (q (q (w 0x1cc2b5883b0a32 0x17321bbc37707ca 0x10740f347bd8b26 0x1ddc42d85670a52) (w 0x20e428885150efa 0xd241e682d70ea6 0x154c27884ef079e 0x19bc33c85c90cc2)) (q (w 0x17642cb858f0b22 0x6f411985d50bae 0xddc3bf80730ace 0x136c0c3483b83ba) (w 0x22360ad8141111a 0xc7c23b846f0046 0x1d4c16b80570646 0x145c28c88b31072))) (q (q (w 0xddc37e80730ad6 0x11dc446846e91bb 0x8c14d84030ad6 0x1d4c16b8323063e) (w 0x1bf4039856b1072 0x1df2039c3770eea 0x1ca446c51109ee 0x223441c875300ae)) (q (w 0x92446e87331076 0xddc3bf86db105e 0xc9445e84e280e7 0x138415e834486ef) (w 0x22362b5883b89be 0x23763a983e30ea1 0x98a46fc83905ae 0x65426748e1840e))))) (q (q (q (q (w 0x14b2471c567066a 0x124423848e58876 0x1ea4099877b11cf 0x16442de817502ee) (w 0x1c7407a81e70b96 0x18222e5c0730ad6 0xed435f46098fd2 0x742e583930416)) (q (w 0x22cc01e804b00aa 0x1ddc288877d0eea 0xb5437e889d0a2a 0x1ccc0de882f0796) (w 0x61a2e5c8df0a32 0x8fc3fa47a98046 0x2ac42c87e98ace 0x1b6c0de85cb1142))) (q (q (w 0x1bf428c87330a22 0x1eec26545cb91be 0x4c1da809a8feb 0xb5410580050d76) (w 0xb5c3e288070eae 0x144428c889d0152 0x7fc2e583e511be 0x23a616b86f48137)) (q (w 0x1a7438c80b30289 0x1436b804b00aa 0xf416b87c50eb2 0x145428c809b0152) (w 0x172c1f288e9113a 0x8e42b0409b91be 0x177c119814589ea 0x165c2c7866f0bae)))) (q (q (q (w 0x23a62b385c70b92 0x1b5c475c1bd0fd1 0x237c28c87c511db 0x26c05585cb07ca) (w 0x172e248855c8137 0x201a04dc2d70135 0xb5c3e288ef840e 0x237c28c85110136)) (q (w 0x23c605288268137 0xa4417b8491068d 0xc8c18f88f388de 0x15ac3a9882f1166) (w 0x100c47948f58a1e 0x1be440e8323063e 0x23d41f187510ece 0x26c039856b014a))) (q (q (w 0x209a479c50f1072 0x15ac288870f1182 0x2fc47948279162 0x209c42688cb1163) (w 0x77404d83e507c6 0x14444584827840e 0x814413877d0d7e 0x144c3be4827840e)) (q (w 0x1444398484d8e66 0x146439f48b18a26 0x21341f188b10ede 0x17a411f82609183) (w 0x132432cc6590b26 0x1db421d8335033e 0x11e4248869f0db2 0x100c35e846f017e)))))) (q (q (q (q (q (w 0x1da43b386f9042a 0x159c2b585170a32 0x2304055809b00e6 0x1cba479c82707c6) (w 0x23cc39886f111e2 0x26c2b583e507c6 0x196426548f1904e 0x1b6c3bd87bb033e)) (q (w 0x2fc23c84910d42 0x85420186bf08de 0x1bf43ba87330a2e 0x1cc2b3856b11e2) (w 0x230428e80ab0136 0x1540024659904e 0x33c24c88a10282 0x15ac459847708de))) (q (q (w 0x22d444948278a2a 0x209c39886f91196 0x1d44039809b0cb2 0x196404d8073104e) (w 0x224a478c3e307ca 0x1d4410a86bd1016 0x77428c88c10df2 0x19641f283e311e2)) (q (w 0x224c02d81409017 0x1bf446082150d7e 0x224a460c8390ea6 0x230410286bf115e) (w 0x15ac23b846f0932 0x1bf432c809b00e6 0x196640588390ea6 0x100a449c50f0805)))) (q (q (q (w 0x224c42d88c18a2e 0x202c3ba86fd0cb2 0x50232cc80b1176 0xd1c03380050f52) (w 0x33c24c8491092e 0xc7c159847708de 0x2142405c56b0646 0x23c61e688bb87be)) (q (w 0x224c460842b0a35 0xc8c40580d30822 0xf8441f442b8ad6 0xe2c14c83cd07be) (w 0xc8c18f82b30856 0x26c039856b014a 0x202e14a80048857 0x19641f288eb0db5))) (q (q (w 0x10ac28c87c50156 0x196428c87c511da 0x237232cc42b0156 0x10ac32c88399072) (w 0xe3c01088368857 0x19664138838871f 0x15ac054838f0646 0x2376215809b00e6)) (q (w 0x10ac04d865900e5 0x15c41388368cb3 0x10ac04d80730cb2 0xd94285409b91ba) (w 0x196607a87b88857 0x15823dcc8db0cbd 0xfe42ef83cf09ea 0x209e1d786250cde))))) (q (q (q (q (w 0x20de1e6828d1175 0x192246ec56b0646 0x23b62ed865b8cb6 0x23ce09d822908d6) (w 0x23d62b181db0ab9 0x15ac0ad81610309 0x55c0ae818491ef 0x23e62b588f70ac6)) (q (w 0x142a47dc1250309 0x1c0446e48fd83a6 0x18ea380c2990716 0x1ef621381e70f7a) (w 0x3d446ec0990e39 0x1c0403948ff81d6 0x202e405827a9203 0x202a481c6fd0eea))) (q (q (w 0x240c1f286f50eae 0x24041e683df07c2 0x142a1c5c38b00e6 0x1bd62b1855d03b6) (w 0x1d5c1e4827505e2 0x144404d807305b2 0x109c3e782289017 0xff407a813b0f9f)) (q (w 0x1c141b986ed1203 0xa6400287070de2 0x146404d83e51016 0x240e1c5827d0a2a) (w 0xff401188f311b9 0x1de43998777105e 0x26c1c582c71206 0x23aa1c5c5150a32)))) (q (q (q (w 0x1b6c45080ab10b2 0x144428c86fd0e66 0x164c2ed88689143 0x8e423c84650c92) (w 0x1f941b285610aba 0x1cc423808b0726 0x22841f2880b0642 0xe2c16383c90796)) (q (w 0xdcc43b48dd8ad6 0xdce47988dd000a 0x61439248dd858e 0x79c0a184db01ea) (w 0x82c47481630946 0xd9436285610aba 0x6f41c983b50fca 0x1c1c3cf88e9913a))) (q (q (w 0x211c288809b11ba 0x202c19082d100e6 0xf241e588a107ca 0x1e5246ec56b0716) (w 0x145404d88dd06e6 0x4ec2344373858e 0x6142c987230c92 0x8cc0a184db0bb6)) (q (w 0x8e423c81630946 0x1f941b285610aba 0x1c1444e81bd0726 0x211c28a809b07fa) (w 0x202c19082d100e6 0xf241e588a107ca 0xdcc2b5838b058e 0x1e7c474879486e7))))))) (q (q (q (q (q (q (w 0x144404d83730e0e 0xb4403988470a2a 0x22841f2880b0642 0x15ac1c583c90796) (w 0x11a4476823486e7 0x1c542ed81f291bb 0x136c32481850b26 0x58c25184650286)) (q (w 0x15842ae823908f2 0xff41c987e506ca 0x1cec3788739113a 0x202c168832106e6) (w 0xf2c42388a107ca 0x26c039856b0792 0xb1c1c585150a32 0x1f9633e864486e7))) (q (q (w 0xf9443c480b8b92 0x352474c82f1143 0x16a427d8443026e 0x16142ef852d0452) (w 0x163c2fe866f0bae 0x171c2e482890b2e 0x9407581e70f7a 0x1aec15282c30416)) (q (w 0xf841cd83b504f6 0x159c1e6839306c6 0x1d0c379800706d6 0x1d641fe87570eaa) (w 0x15ac191851507ca 0x8fc1194585837a 0x13cc33085910bb2 0x6f42c285df8692)))) (q (q (q (w 0x1d6c3ac86d707fa 0x145404d807307ca 0x144440385190f8a 0xdcc19188e90116) (w 0x157a2c2c56b0716 0x13bc11c847909ea 0x191432f823308ca 0x1724183858f0bae)) (q (w 0x6f447f81e70f7a 0x1ddc42c875307fa 0xc8c3e285850ef2 0x26c039856b06e6) (w 0xe2c28a85110a32 0x18dc1fe842686e7 0x4ec11b85d70b1e 0x2643b4871b01ea))) (q (q (w 0x2074011829b037a 0xc8c04d876b04fa 0xe2e1b988390ad6 0x161611a88ed08cd) (w 0xff438d865f8276 0x1da411c84790132 0x145c2b0855d0046 0xd4c3988361103a)) (q (w 0x1d9c45d83cd0716 0xacc04d80730ed6 0xdcc41c8323063e 0xff432f438b8ad6) (w 0x11e404c87770e3a 0x1574011829b0472 0xd4c1b080050ac2 0x1dd43bc88bb079a))))) (q (q (q (q (w 0xacc1c583e30dfa 0x1cc2b58323063e 0xe2e1b988390136 0x164c2ed823f0469) (w 0xff4235865f8c92 0x1b6c3bb838b058e 0x1de404c871d0276 0x14011829b0136)) (q (w 0x1ef61b988390dfa 0x1c7442cc13b11b9 0x50c25184db030a 0x157411c847902c6) (w 0xb4416380730ac2 0x1de43ba86fd0716 0x20e43de83210136 0x11a246ec3730ad6))) (q (q (w 0x1c7409d865f8cbe 0x127c26d8143030a 0xb1c039856b08f2 0x26c3bc86fd0716) (w 0x1ccc42d836c8dfb 0x3740ae887d0a2e 0x1dd437e856304a6 0x1df428386db09ea)) (q (w 0x1ef419088dd0a06 0x1cc1b988390ad6 0x145c3dd436d87c6 0x195412e84cf10b6) (w 0x8d42ea85970bc6 0x23e438e813b0326 0x26c3bc80730ace 0x20e43de8321064a)))) (q (q (q (w 0x94c11c856b06e6 0x1eec28b87328dfb 0x19542ed84c90452 0x190c32485970b26) (w 0x23dc38e813b08d2 0x1bf42b184790946 0x141c281836d0ef6 0x1de43ba82c70ace)) (q (w 0x1ef419088dd064a 0x26c41c82d10ad6 0xdcc1c583e300e6 0x1ddc1fe88f286db) (w 0x1c7428e850f109a 0x128c07188f70a16 0x20e41c582d1058e 0x26c3bc877506e6))) (q (q (w 0x23fc1fe837c8a0f 0x143c4268777037a 0x158c0ed850b0a3a 0xdb413d833b0a0e) (w 0x1ef419088dd09ea 0xe2c16880730ad6 0x1de43ba83731072 0xc821b6c09b07c6)) (q (w 0xf241b6437d8676 0x136c251436d8716 0x4ec46788be8a0f 0x264192871b104e) (w 0x141c7801f0642 0xb1c03985670ad6 0x1cc404d876b0ec6 0x1be444886bd0f9a)))))) (q (q (q (q (q (w 0xdcc1b6838b1072 0x163c32285c70b2e 0xff445f438f8b92 0x3d410588be8b8f) (w 0x8d2321c853114e 0xe3c2c782390bae 0x1c6c09d86430b92 0x1b6400f80af0132)) (q (w 0x224439886bd000a 0x1dac3b180750f9a 0xdcc1b686f90136 0x190e23c8562871f) (w 0x175c11a84690472 0x141c47a46fd8c8a 0x8c080832101d2 0x1c6c04c88f9030a))) (q (q (w 0x1dac2b581330276 0x21723dec6f90ece 0x1f3604c88f90202 0x64435e80bf0d3d) (w 0x171c12f8261042a 0x15740ed87cd0e36 0x1924235846908f2 0x8e411a85db0b26)) (q (w 0x179405480ab0ace 0x143de86fd0b1e 0xf2441c82d10df2 0xdcc1b6876b071e) (w 0x1cc1c582c70136 0x158c23c865e871f 0x1436c87bd071e 0xdb43b586f90792)))) (q (q (q (w 0x20e41c582c705a2 0x1ce04d807306e6 0xdb633086730c8d 0x13721b9c5950461) (w 0x236c322438b88a2 0x1cc45a8838871f 0x1bc411387c48bcb 0x198623c84648cbf)) (q (w 0x89e1f282270eb5 0x158a378c18b09c5 0x89c3bc46f986ce 0x1ddc1f28758844f) (w 0x15c47786590dfb 0x144401e8227000a 0x1cc28c865f0a2a 0x81c32c42278136))) (q (q (w 0x89c38787070e0a 0x1cc01e809b0cbe 0x179428a85110a32 0x89e33a86108137) (w 0x26c45645e58be2 0x19d4302409b80e6 0x9b416685f10c0b 0x20e41f188ae859b)) (q (w 0x1ce04d836b00e6 0x1aa204dc0570ff1 0x64c2f8c7270322 0x1eb42f8461182d2) (w 0x19662b388e48be3 0xa8232fc47b0aa9 0x1ef61cc8395056a 0x18e42358307084d))))) (q (q (q (q (w 0x16f42c785910c8a 0xff409d81770b76 0x16463398638860f 0x16f600f80230731) (w 0x18e602d84bb063d 0x191600d80230639 0x1374270812d08bd 0x19ce256856c88bf)) (q (w 0x13b23e6c2990731 0x19761fe85970cba 0x11d43fcc4b11165 0x151c0eb850c904f) (w 0x1074233484d8a7e 0x16ec32484cb02e2 0x165c2c785930caa 0x8d42ea85d70bb6))) (q (q (w 0x4ec2b3824908f6 0x164e168831c8b1f 0x165e0ff84390a8d 0x14fc2a1812f08b9) (w 0x175616b831a8b77 0x175e25d805b0645 0x12324c1270229 0x6ec0f246b38d66)) (q (w 0x35c00241b5836a 0x20c641880d481af 0xf32429c3650ab9 0x64438c489186be) (w 0x22b62f884ad0d3a 0x1de2200c4110801 0x1c72457c75b07ca 0xfca45ac71907ca)))) (q (q (q (w 0xed43fd48bf9046 0x14de29b82608ff7 0x150a2eac4b30ba9 0x1a2467c53f025e) (w 0x14aa17dc2f505f6 0x13dc295c5690fa2 0x236e3e983f28fa3 0x10d2201c5150805)) (q (w 0x157246ec2bd0566 0xb641e648e582c6 0x15d4128825e91db 0x129617c84a491e7) (w 0xb247bc47b08c9 0x138a15cc0170572 0x143c2a048ff889e 0x241621c84e29207))) (q (q (w 0x854131852d0316 0x13740b084a4920f 0x6dc41844a589c6 0xa5c1cc49098696) (w 0x12ec47d81889217 0x243610a852c91f7 0xb4c487c49708dd 0x244605f80a885a7)) (q (w 0x1322489c4ff0aa1 0x132248ac43d0666 0xca41fb49178656 0x246e34485689233) (w 0x1a2248ec3d911b5 0x19ee2b4867b0cfa 0x17ec136467d8a9e 0x1a2633c85508bf7))))))))) (q (q (q (q (q (q (q (q (w 0x10842b488490c75 0x186231dc7270876 0x165434846198c56 0x247e2b482371093) (w 0x92411988d90aa9 0x173e2f785ce9243 0x248e2b481e90d22 0xe52105c0770416)) (q (w 0xc6a492c3910042 0x1a62493c31f003a 0x92411949298096 0x249415083909257) (w 0x24b602886988543 0x24be18d89270545 0x4523efc7df0f91 0x24c60fb81f9003e))) (q (q (w 0x10823f5c7eb0ad1 0x49c2a349338876 0x9b249ac4570862 0x8c14f45f58bea) (w 0x10da49bc42f0862 0x113c29f49398536 0x1bb6376889c9277 0x154a44ec12908b9)) (q (w 0x17e4136493d89ea 0x24fe0a883168bf3 0x1084213811d0899 0x24b605e892c9283) (w 0x9b24a1c0b50da1 0x21242b445e58bca 0x25163ef87269093 0x1c8a31dc63b0e45)))) (q (q (q (w 0x21241194945928a 0x251e2ae872a9093 0x1eba4a4c43909bd 0xa5c1c8494b8506) (w 0x253e22784dc929b 0x10024a8c20504c5 0x3440e0440181a6 0x44606681108383)) (q (w 0x1432285c4170a15 0x34c202450d882e 0x5060678140880b 0x45a0a1c0cf0285) (w 0x105c2844117819a 0x128e20a84a28a13 0x118222ec41308b9 0x105425344618826))) (q (q (w 0x21fe068887e894f 0x10aa452c0cd1149 0x34c449442b882e 0x233606788cc9127) (w 0x23f2460c0d31181 0x34c20148fd882e 0x24ee287893a8807 0x1f22485c5151215)) (q (w 0x102c22447c98aee 0xa2e132828a8893 0x112a167c267059d 0x102c226444b8816) (w 0x14062078500889b 0x123a07cc0c501f1 0x1034245448f881a 0xd3e134834e8917))))) (q (q (q (q (w 0x3ea07ec0c501f9 0x99414440fb818a 0xffe06583fe8513 0xafa283c4150a0d) (w 0x1c3c00242bf8522 0x24d628789348e1f 0x22fa2e8c70d0ba1 0x15d443848bf8b02)) (q (w 0x20062bd880090e3 0x2484c2691211 0x162c00045898b12 0x62c380008b17) (w 0x3522c3c5a901a9 0x16b406a45a98b56 0x16b62d780d48b57 0x9b206ac5b101a9))) (q (q (w 0x17dc13645af8be6 0x16c6348856884db 0x16922b4c68d0ad1 0x17bc2d045a58c56) (w 0x169e2f785a68b43 0x17f22f7c6750c5d 0x19d42da45f38cea 0x16a633b85a88b6b)) (q (w 0x22d7c6770b5d 0x19b42d540018cda 0x17d633685f48b57 0x9b22d6c6530b59) (w 0x188c2ce426d8ca6 0x17de31186008b3b 0x17e22c4c6230b11 0x17842cc45f98c46)))) (q (q (q (w 0x174e2f085d28b33 0x122c5c5e10b15 0x36c00240cd819a 0x34e069800481b7) (w 0x12061c0c30009 0x34400240cf819e 0x36606c800481a3 0x122f0c7050009)) (q (w 0x1b3c00245fd8e16 0x188e38380048c03 0x3a2002c6970009 0x9ac1ff40038006) (w 0x104420240e98812 0x10161b088fc87ff 0x2012283c2f70a0d 0x324484462b8aea))) (q (q (w 0x194e13e831a8c5f 0x97a336c00301a1 0xbe42704675847e 0x110422188308cef) (w 0x192632481fc8d1b 0x1332348c7cb0bc5 0xb4449746978fd6 0x1c1625b856c8d9f)) (q (w 0x227a383c4ab0ad9 0x1c2e26e84e302c2 0x1c9c47b865b0ad1 0x58c25148058e4a) (w 0x163244fc5610947 0x1a4413148fd849e 0x254e2f182609213 0x14b24aac18b04c1)))))) (q (q (q (q (q (w 0x21da3e1c2630f86 0x4dc41849578006 0x155446c823492b3 0x129622784a492b7) (w 0x1b4234bc47b0d2d 0x4940fb495d91e6 0x182e41a860a92bf 0x13824b0c4b10ad9)) (q (w 0x215c0c5855508f2 0x15b2438c91b10e2 0x56c25349638966 0x3324b2c46f08ee) (w 0x13d427649678036 0x25ae2fc863e92d3 0x15b24b6c58b0c81 0x25c6255896f8a2e))) (q (q (w 0x25ce24585f90c9d 0x25d62d4863d0891 0x2a240dc4ab1035 0x249443b49778096) (w 0xb5c259832292f3 0x25f61a8897892f7 0xf2c4bfc92710ed 0x21604288769303)) (q (w 0x2a24c1c0890151 0x20c24c2c03d00ea 0x1322243c489090e 0x11ec26447eb8fd6) (w 0x227e44f855c930f 0x140c2ae49898a06 0xd2416383cc9317 0x18543078387061a)))) (q (q (q (w 0x25924c6c68b0d1e 0x50423b496585ae 0x264627a8542931f 0x251a4c9c2410d09) (w 0x158a4a3c4f509ee 0x76c285499583b6 0x255a4cbc55d0ac6 0x2d445f49578e42)) (q (w 0x36006828a917f 0xa2e29381230891 0x250c1fa44498a56 0x19424cdc32b1333) (w 0xd8c429499d8b1a 0x6ac0d4895690a7 0x26864298996933f 0x14a24d1c0bb04bd))) (q (q (w 0x47e22384cf023e 0x153c2a981530915 0x122e326848a934b 0x12ac28a8451085d) (w 0x21c08849a78526 0xadc15984dc9353 0x138415e84de9357 0x26be0408396935b)) (q (w 0x36187800d0619 0xa141c280090625 0x124424e88ec850b 0x3524d9c3011363) (w 0x11040e585f9049e 0x1f4429385510246 0x26cc39583d509ee 0x1bac38b871f08f2))))) (q (q (q (q (w 0x246c42b87c1079e 0x18541bf83570692 0xc324d9c2830d16 0x23b24dac2e505be) (w 0x267c1a249b78952 0x9d44db84dd09be 0x149c21c899704e2 0x158c2ae84f503b6)) (q (w 0x1042c5499f8e52 0xc4418686990066 0x26dc26e83250686 0xc04375871704de) (w 0xa1407c84268083 0x1c9416383fd040e 0xc9422f84a9079a 0xd2420c87290e42))) (q (q (w 0x1c6c141888906fe 0xcc004858a936f 0x26da004c311061a 0x1bc00483490082) (w 0xa0c444838506fe 0x16dc38b86eb0e36 0x10e422085af0bf6 0x13dc3e885270246)) (q (w 0x26cc4da899f0e56 0x183c1bf834906ae 0x1a3c30a85910f82 0x1c5c38f82830d16) (w 0x1c6c1e787290602 0x84c06a40419112 0x98413181c3049a 0x1c7c0c581ab12ae)))) (q (q (q (w 0x13a4233406f8dd6 0x84c0d081490462 0x13d42b0823904c2 0x138c21c85270a5a) (w 0x171430f83dd00de 0x1c7c2d785f50bf2 0x12ac25f83cf0e2e 0x10ba037c54b0d32)) (q (w 0x78413e87150a2e 0x13c41c1837f08a2 0x13e41ab88a904f6 0x1c941ff806f06aa) (w 0x1c8424f8491093a 0x16542f687230956 0x1f0441a86150b62 0x11e448d87e50d16))) (q (q (w 0xa2c3e8406f864a 0xf442d7863d09ee 0xcb41f6806f0e56 0x1c5c38f8329064e) (w 0x12fc444871b0e52 0x10634587c10082 0xdfc1c2834d0011 0x187c31085f504fe)) (q (w 0x250c1fb400987ba 0x104347862900df 0x1f0422440419112 0xd844cb41a18d16) (w 0x68213fc99f0aba 0x1b420d0c5af0c7a 0x1126395828b87b2 0x22241e7830104fe))))))) (q (q (q (q (q (q (w 0x106020868b0f82 0x1224266814f0aa1 0x3a427781c501aa 0x149c22285f90c62) (w 0x20d427b87d1023e 0x246c42b868b0f82 0x149a08fc569110e 0x47a0a7c4c90a9a)) (q (w 0x1bac38b871f08c6 0x133412d87d0838b 0x714392848988f6 0x10ec3938569110e) (w 0x1f041ea83d1029e 0xfdc2b488870d16 0x1c9c195868f0c52 0x71612d84cc829f))) (q (q (w 0x2d4004454d85d6 0x2637587170e3e 0x185400483d70da1 0x18a41fb860f0d16) (w 0x53c393832b0d1e 0x1ca438d88890082 0x17d430f83dc8013 0x1c5428b81f8829f)) (q (w 0x1d427881b303c2 0xe0c4a2852b03fe 0x20d4004835706ba 0x2224020868b0c2a) (w 0xd3a004c7290e36 0x10627784ed00e2 0x1c624982d508dd 0x172c4cb836512f9)))) (q (q (q (w 0xca403741e18922 0x1c5c38f84f70342 0x106425f868f0c52 0x1be1e883d50e52) (w 0x93c2a8815104c1 0x1c7c1f6820f01aa 0xcc167424f8dd6 0xff4167c311061a)) (q (w 0x89c12780410836 0x17d42fc885f0c0e 0x13dc29384430882 0x17b438b871f0fa2) (w 0x1a2c3e088350b62 0x1a3c307891b10ae 0x684127c3d107aa 0x1c5c38f83290656))) (q (q (w 0x68627b83d107aa 0x1ca4037824f0e45 0x47a037c00906d6 0x1bc39387c90912) (w 0xf4427b81a107ee 0x1bac38b871f07aa 0x1f04004836b0e52 0x221c34786290d16)) (q (w 0xac012406f8ad2 0x21dc045804b052a 0xc0c34c842701d6 0x53c05a83f7065a) (w 0x13b423284f90592 0xa944d3872307fa 0x23b41a4835104f6 0x124424e872507fe))))) (q (q (q (q (w 0x1c7c390827f08f2 0xf3c39483010e2e 0x1f0441a85910012 0x18a448d87e50d16) (w 0xae037872b0d1e 0x111405a854d029d 0x1c5c38f852b0a4e 0x15a4443868b0f82)) (q (w 0x47e347862907ee 0x35421d85f70019 0x2d40a782df0332 0x13242668447088a) (w 0x47c27d894708f2 0xf3c37587170e3e 0xfdc2b488870c1e 0x3634786290656))) (q (q (w 0x22a44cb84790389 0xcac1fb800d06aa 0xf3c394802b0e4e 0x1a2c3e0800906d6) (w 0x15a4443868f0c52 0x2042006c06f0e56 0x269c13d402b8952 0x7844cb83ff093a)) (q (w 0x21da037c5150e42 0xe6c0408397053a 0x1c8c28a83af0d6a 0x47e0048729001a) (w 0x132426782eb127d 0x55c0a041a18876 0x12442b18471038b 0x118c0d087270952)))) (q (q (q (w 0xf3c39487170e3e 0x93e20c88b30e56 0x13d429180910ac1 0x1c7c42f82270082) (w 0x1192048c3fd0e2e 0x1ca213fc2eb05be 0x16c42f6836b0122 0x9fc392868b106a)) (q (w 0x47c127872507fa 0x246c2b487e5110e 0x241e7828b0e56 0xfa41f583a70756) (w 0x236a004c729001a 0x246004800d9286 0x269208fc58d0c81 0x2662127c5f90c9e))) (q (q (w 0x1c7c231824f064e 0x12fc1d383ab0e2e 0x1794020434f89ee 0xd3c39283fd0902) (w 0x20d442b86290a9e 0x1c8c345891b0d1e 0x1c5c38f84f71036 0x241d383a10756)) (q (w 0xd3e39480911112 0xe5c21a81251351 0xa4c22889ad0ff6 0x14540f088bb07c2) (w 0x78624884a90e42 0xe4a1eec1c50ac5 0xf7445d89ab010a 0xf144cb43dd8e42)))))) (q (q (q (q (q (w 0x11bc23883dd06a2 0x12a424881e11166 0x22ec4be806e83c3 0x1be3908515134e) (w 0xe5a1e2c39b12f1 0x147c210827d010a 0xe6c1e2834909da 0xf761fe83af0d6a)) (q (w 0xe4c1a481bd09e5 0x147c210827d010a 0xf7428c87151156 0x20d4037872307fa) (w 0x1c941ff868b0b22 0x1ad4444839b03c2 0x1cac3948091075e 0x18a44cd406f869e))) (q (q (w 0x1bc39380090d1e 0x10dc15b84308013 0x21611f88be80df 0x24628a829d072d) (w 0x78615d82c10055 0x13c21a7c19901a9 0xd4c47643dd8692 0x26004871c87d7)) (q (w 0xfb6295814504bd 0x15b220dc62910d5 0x111e25484458a1e 0x1a3c314828b07e9) (w 0x21c2244c32508a3 0x1cac43a86d107b2 0x1cac38e84890952 0x1c9c19584508913)))) (q (q (q (w 0x1cac38e848908a3 0x1b440de892a8913 0x20a42b685130e2a 0x1cac25480091236) (w 0x148e28789608927 0xa0c4c689850621 0x15a430685230e46 0x2ac24987270656)) (q (w 0x122638e80090912 0x21da249c1ff04bd 0xe1c03a80a90096 0x18fc05f894109ce) (w 0xcb42fc824f0d32 0xe7c1fa86b5064e 0x215c31483a3073a 0x1a3c46d86150b22))) (q (q (w 0x1c8c141868b1236 0x1c5c38f84bf088e 0x93e23180090a3a 0x1c9c195841b0d1d) (w 0x1cac1e78943049e 0x15b2127c71d0912 0x111e288841b8952 0x22c04844898012)) (q (w 0x1cac24484508a57 0x2a4059892888a3 0x2ac43b808b0da2 0x1f4c1fa445188a2) (w 0x93c228871a8913 0x148c004424f8e3a 0x9ec4aa89ac88a3 0x11bc281823905aa))))) (q (q (q (q (w 0x124425485cb0ac6 0x181442f454d8e42 0xa0c16f85c5859e 0xd6c195894b073e) (w 0x40df84f08bcb 0x16ec019860709ea 0xa543d78311059e 0xf5c1cb834904fa)) (q (w 0x1c368808b124a 0x179438d851110ee 0xcac1fa83f70736 0x18a42f6854d0e4e) (w 0x1a3c2d888350c1a 0x1c8c459868b0ad2 0x1c5c38f872108a2 0x250c00484630dd6))) (q (q (w 0x1c9c22c802a859f 0xfd2228c3250656 0x1a3c3148451016a 0xb3c1e788bb0da2) (w 0x1c740048721049e 0xb3e2878706849f 0x154c0ff856b1321 0x1cac43a88f310e2)) (q (w 0x16c42f6891b10ae 0xa2c46d839b0da2 0x1c9c004872b064a 0x18a414583f50656) (w 0x250c38e872b0d1e 0x8c088428b8e3a 0x153624e855c88a3 0x13bc1a484f511da)))) (q (q (q (w 0x7fc33a45e589e6 0x144c04481f90beb 0x1b4443b81bd0e2a 0x20d42f685e50366) (w 0x1c8c1fe868b0b62 0xc041958727059e 0x10ba2f2c0090e4a 0x702228c43108a2)) (q (w 0x17de0fe81fb039e 0x20c2302c089021e 0x132426681210562 0x91c121856308f2) (w 0x1c540de82330472 0x21dc36883d70c0a 0xd6c2b684ab0e4e 0x221c31483f507ee))) (q (q (w 0x246c2b4868f1052 0x143c37587170e3e 0xa0c38d42438012 0x3ac0118427072e) (w 0x1c54289808903fa 0x13ba123c1b3037a 0xe6c1238233028a 0x20a431483f710ee)) (q (w 0x246c3478591106a 0x90c39183fd0d16 0x250c00487250bca 0x516127871d0516) (w 0xcac39384ab0949 0x2662121c721064a 0x24121868f0c52 0x91c4954243879e)))))))) (q (q (q (q (q (q (w 0x236c1cd88770da2 0x1a2c2c8872b0012 0xff44a1891b1052 0xf3c39282430e46) (w 0x91e1cd85428487 0xa2e12f88db03fe 0x155c0ff88bd09c9 0x98a252c53f0a8e)) (q (w 0x62c2a485e583fe 0x15ac26e84e30aae 0xe6c3938459094a 0xfd446d83250656) (w 0x1a3c3148009079e 0x1b4405a85b10bda 0x93c0a282431176 0x9ea004c71d0e42))) (q (q (w 0xecc13d414588b2 0x11542174243876e 0x10bc15a8936849f 0xefc1de827a894b) (w 0xd8c17a87b48c0f 0x9c422c884c8c3f 0x18c61a983cc8c43 0x1ebe24c888b0ac5)) (q (w 0x9823dac24104bd 0x25c422847d38482 0x143c255844f126a 0x141410d85408ff7) (w 0x206e1ab85fa9023 0x1c9a438c2d5121d 0x21d621c84590992 0x18c23fcc7f90ad9)))) (q (q (q (w 0x20d4276488b858e 0x4ac2a348a98d16 0x1244254845b09be 0x117406f850c9157) (w 0x22fe19284e2917b 0x1284479c1a909c9 0x249623c855e921f 0x24a617c82f10799)) (q (w 0x1ad41d180bb07ed 0xcac4c3492b8442 0x24fe3128998926f 0x194a4a3c49f0abd) (w 0xd7c3184653858e 0x244b1871892ab 0x25f605786d092c3 0xeec35a898591b6))) (q (q (w 0xa5c21749878736 0x24b418f442f896e 0xefc1de827b05a2 0x1c64390897d0d6a) (w 0xfc419288db0012 0x26361cd87cb0c4a 0x119c27e80350599 0xcc440280358a9e)) (q (w 0x1c9c1fe847b0666 0x263425b84ad0e46 0x189433c87e507e2 0x1c5c38f87cb1236) (w 0x1c941cd80090e32 0xb3638e872b12c2 0xefc1de86cf04f5 0x25f41f886b5064a))))) (q (q (q (q (w 0x1c843e588db0c4a 0x13f61cd80090e32 0x263618d82b5125d 0x13f24c8c35f0fc1) (w 0xb342b5850f0a22 0xb4431842cd8e3a 0xef445d827b09fb 0xe6c4c243bd877e)) (q (w 0x1c844c383bd0d6a 0xb3438e80090e32 0xef60ad8140859b 0x1f8e14c87e3072d) (w 0x261613885030b75 0x14024c3c8b308dd 0x72627684f30392 0x24ac4cdc1bd0e29))) (q (q (w 0x13b427984f50a86 0x243828718933f 0xd9c1b087e0934b 0x26264c4827a86cf) (w 0x21da27ec27509f9 0x1bb41cb47e38fc6 0x1c6c210827d0ddb 0x201423d80349353)) (q (w 0x19e400487170e3e 0x1c9448d87e50f96 0x16444d440358e4e 0x20dc1c849b38d16) (w 0x13d416384ed0692 0x10e4260853f08ca 0xccc01a872b1366 0x1f8c25687270662)))) (q (q (q (w 0x20d43f28999064a 0x1f2c345891b0c4a 0x1c6c4b1872507fa 0x1f8e00487190e42) (w 0x20de45d898b04f5 0x131411c894304c1 0x11e42f1893f0abe 0x16ec16e8874927f)) (q (w 0x245427a80350a7e 0x1c84402847b0a9e 0x1f2c33c865507fa 0xd639387250e46) (w 0x1a6419a80b307e9 0x1c6418e86d100a2 0x9f43e586250012 0x21d63e5893e8a9f))) (q (q (w 0x7dc38a80f10c5d 0x14ec27684ef0366 0x11f423f887509ea 0x3ac2a782c708ca) (w 0x10e421084230502 0x20d42c883fd0e3e 0x21d648d87e50d16 0xfd4263c4c704c5)) (q (w 0x7fc3e586250bc6 0x153c21086d1016a 0x8aa2a7c68b0b22 0x1bac38b8287027a) (w 0x18bc4958714827b 0x4f4210843f0982 0x11f423f82a510be 0xb44232846b04f6)))))) (q (q (q (q (q (w 0xd2c1a6854f058e 0x151c27a84ed09de 0x1cac4c288750a7e 0x15b42568727006a) (w 0xff438b871f0e42 0x20d42c887cb0c4a 0x1c9448d87e50d16 0x1c6439187e312c6)) (q (w 0x266c27740358012 0x14fc2a384f51256 0x267c1b784210872 0x20d401a832507e2) (w 0x1f2c34586250b22 0x1f8c4b1872507fa 0x2438c89a50e46 0x151201ac2cd0e3a))) (q (q (w 0x152209ec4f503fe 0xb5c4bf428789ea 0xc8c04d82a28a9f 0x1ad43d6892d067a) (w 0xfc41fa83a30156 0x1f2c4438625099a 0x15ac00487190ad2 0x1c9c19285110e36)) (q (w 0x11bc23c809b8a1e 0x224c004871905ae 0x25723d6c56b0e42 0x2f41fa862d0bda) (w 0x1cac1b3854903fe 0x124426b869904f6 0xbdc3d6833f0676 0xb5c237854f064a)))) (q (q (q (w 0x224c2b580090e32 0x1c7416680350e42 0x244bf871886cf 0xdbc33381c88a9f) (w 0x13041ce842104da 0xa944a183f507e6 0x1cac23c847d106e 0xb1c168880508ca)) (q (w 0x1c7c39087270a9e 0x147400487190e2e 0x20d42c883fd0e36 0x189448d87e50d16) (w 0x153e39287230f96 0x1b442a480b50bc9 0x203438585570316 0x9c422c89ab0c62))) (q (q (w 0x24bc18d892704de 0x6dc277470b8e42 0x12042fc80d509fe 0x3c414083550e56) (w 0x108c210827b106e 0x53426e843908b2 0xb44232846b08f2 0x1c842a7870b058e)) (q (w 0x1c6437587170e3e 0x16441fe871b0012 0x246c3f2868b106a 0x1c9439185b10bda) (w 0x1b440598698836f 0x22ec19ec33d0903 0x19a40e48349079a 0x11ec23e872b0bf2))))) (q (q (q (q (w 0x1c5c38f87210136 0xff428e80090e32 0xe7c1fa868b106a 0x189419283f1073a) (w 0x1c6c28787230f96 0x20da04dc7270a22 0x11943958479067a 0x26c16382d1100a)) (q (w 0xff400487190e42 0xc941fa891b0fca 0x143c39187cb0c4a 0xcfc240409b8e4a) (w 0x6dc19283f50136 0x1c541b387cb0c4a 0x15ac28785130a22 0x2438c82cd006a))) (q (q (w 0x214c1e040358e3a 0x264204dc49103c2 0xef423b41b786c6 0x12cc16b82cd88de) (w 0xc8400d8876867b 0xa221b3c297096e 0x108c2d780110bfe 0x10ec199833109f2)) (q (w 0x1c7c393863b128a 0x164439180090e2e 0xed437643bd8d16 0x1ad4390831b05a2) (w 0xa6443b448192fa 0xfc41de84ad0902 0xff4004871911b6 0x1ca439187cb0c4a)))) (q (q (q (w 0xcc42d743bd86d6 0x147c4d444818bfe 0xe6c1e2834909da 0x16441fe83bd078b) (w 0x1ca4391868b106a 0xf141f843bd86d6 0xff41b583bd064a 0x20d42c887cb0c4a)) (q (w 0xef639487230d16 0x11fc265814908cd 0x108c2fc811b01aa 0xcc427c84fb0a5a) (w 0x1c9c4a2843b0666 0xff437587170e3e 0x16443e5866f0caa 0x1c8c48d87e50d16))) (w 0x22241f88673078b 0x18940048719077a 0xef639287290f96 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(1,1026919682631073927),(2,9664774160),(4,783696710215524398),(6,52592995956620085821112366),(21,1139543212648366288),(26,9187262245417572335662),(32,13652112894997371207764),(55,9076870067985174831270),(56,1085498367852429517),(57,2023519),(66,3579091739248066691101),(72,1040450275608019079),(74,8892357580805304344780),(76,1112517762566373518),(77,9335169526511544508630),(97,1097763),(102,1368198),(103,1400966),(104,1466502),(105,1859718),(106,14905419600110310195234),(107,1384582),(108,1417350),(109,1482886),(116,194620672491619),(124,10846928735012546469894),(125,10847144907794660253702),(126,10847144912192706764806),(136,819750800968704134),(137,1035927981531660455),(138,1035923583082487942),(139,1035927981128999046),(143,13318999609771288756258),(158,9187586561773535141945),(160,11678351531),(161,15704883371),(162,9187564044325960188108),(167,307039356319737415769300418588),(208,33615965075103633936962293803352315611877976113218),(216,11806492698715896414225),(218,2028404385074964498368057458114566),(219,129207180632271),(224,1474739),(226,12685000875),(228,112443752373287389384835154),(240,1139543212648243401),(242,2028404384168011861222355525255174),(248,14020102025499160313916),(249,172630506700847),(261,38690090763120168722120729),(275,3187027),(276,21072633898),(277,14351864145614343323654),(289,1121521666105204940),(291,1121531563521540185),(295,75264709141078651300290758),(310,14794739153262386675778),(319,1630361895557636173),(322,846851935645522180025751257095),(323,1121523865061097589),(324,12027664488512367419398),(325,53174170760528192708294816623531360288),(336,74357424381469331744735432),(348,109412682498185),(351,63174011941252126548869255),(358,1071985919098699950),(359,16712081639),(361,9335124487216131858637),(381,8154384215269987958920),(387,32342566131855913054945294),(395,2515288693821595292415957181939756),(414,129207784562862),(423,122105677195626758332022818),(435,69823399119559063571324974),(438,3039595),(441,238048294354986),(443,792354471704970241916692529184),(444,13208332681418425950255),(446,8892402614052262035598),(453,8892402629997193986249),(455,2973999),(474,1026940026482163865),(476,8781690611216795689130),(478,41211057921520348411171571458693103662),(482,326709291078435961515587402179829629067310),(494,203423812059186),(501,8634067136076064604364),(502,6490997537324055928356931486810144),(511,1917155),(512,15705358563),(513,135804988711127),(514,136355885244595),(525,16510755051),(533,136355885293748),(535,9076843046387410723023),(546,16712057063),(547,136905372819671),(548,1135002770119303214),(549,13282196222757367775272),(550,13282196226605859799080),(552,609138438975003871658447847592),(558,1080992019110232232),(559,614091106047893552814687387848),(560,1117024664621220008),(576,809646941536828523148902727746),(579,20771479616325677961960456857401491490),(580,4722803383716721328160),(581,14610325769466728251436),(582,11142297321521979711530),(583,13429788193594314162220),(585,1441253594174554144),(593,1080994218401956029),(594,609138438975003871660796985550),(595,1135039063399170220),(611,96718788444617691311308832),(638,120960642048205),(640,13724936103172250435636),(643,1067481768574460076),(644,138555110105268),(645,136355885252788),(646,138554908508340),(657,16712032487),(661,127008090284167),(667,576493741008093216),(678,1139544862318362829),(692,28455207006),(705,71939572733228475556675718),(706,486447590205259818),(707,14315123789751604543522),(708,14942159955973048975366),(709,15089733908562725388294),(710,15089887040847405711394),(711,309519165923816336764453642269),(712,3449191),(713,936862535705477262),(714,3547451),(715,1121531561641844793),(716,3350793),(718,3318031),(720,3547417),(721,136349642858551),(722,3514653),(723,3547421),(724,14499591230488700059682),(725,14647165183078376472610),(726,14794739135668052885538),(727,14499591248083033849922),(728,28992077918),(729,229255959691314),(730,3186983),(732,38687840053155602192662542),(733,616568497505117774933978185928),(734,1108003719927357575),(735,20335034462),(736,2744623),(737,3547439),(738,454634856505791655805331191643960242651202),(739,1112455085839638614),(741,1139544862318485724),(743,3547447),(744,614054529363309102598229131288),(745,3350841),(746,129206576603334),(747,113813011087535),(751,116005053808669),(752,15436136550),(754,1441253594174455840),(758,3547457),(759,3187043),(760,131953073455153),(761,3187015),(762,1441253594174324765),(763,135252212498582),(764,14942313105852063088706),(765,15052993570294320398402),(766,16107225200),(768,1097756),(770,135255433863303),(771,1121521666105114777),(772,3023183),(773,3039567),(774,3481935),(775,3514703),(776,131951059410991),(777,3383639),(778,3449175),(780,3514711),(783,125359158403281),(784,76171514222288360150073545),(785,15704572010),(787,115154907121676045832028192),(788,3514721),(789,175930249510960),(791,2028456387020017684954729966567464),(792,120960642089162),(794,15200693608278453911569),(796,114363102478511),(797,4868347809887468241382469941116974),(801,139102986403949),(802,936862535503896711),(804,609136019389154500300470665350),(809,1071971074415616071),(811,1414199009652105245),(812,113643491664804369251631160),(813,3481963),(814,1860050424959918162),(815,114852675792884724251983932),(816,1630433364417462346),(822,1026919683100868776),(824,21542436906),(825,16510755023),(826,1441222253261094941),(827,8892402621749313249456),(829,25569525854),(830,4722929496601989464156),(831,576493741410697248),(834,576512433376854048),(835,3039591),(836,15200693646216236204092),(837,28186771550),(838,20106703344301110340738612848971055138),(839,28723642462),(840,21542994014),(843,38690238422652149052342320),(857,10201645080),(871,71939572733229025648550088),(888,1085498367650955313),(890,9335169523762295701716),(892,1139545411738575036),(894,126457662455903),(896,76473671750585440714416270),(898,16510673103),(899,16510755047),(903,16644096120),(905,1135006073687965820),(980,8781546492180361756807),(981,13429788191944845393964),(983,9335124487215729164461),(984,196819561537603),(985,196819561537571),(986,1441222257891803168),(987,1071970524325290126),(988,3039535),(989,1117019159009239136),(990,74357424376962983069401222),(991,1117024659184681049),(992,3449209),(993,38690090808156714818732064),(994,113261912252470),(995,3383599),(996,13872496542763753201752),(997,27717009502),(998,9076766473647597731975),(999,3800470670434248245286),(1000,4722929499349828960312),(1001,1441222257891737632),(1002,4722803383716452892704),(1003,3383611),(1004,95207631098034664449376288),(1005,3481959),(1006,1914086473058533414),(1007,38690090862213657397018712),(1008,129207381934287),(1010,3416427),(1011,71939498959765728715653262),(1012,427872754281480221),(1013,4722875449008146071632),(1014,4722875446808451612720),(1015,1026937277300465809),(1016,2515288693821595256373964144181282),(1017,11806492730052581908512),(1018,911198830800934786122939891760),(1019,16107044925),(1020,16510705891),(1021,9187564043226314375342),(1022,1360145914559586318),(1023,911162559004888571988586995760),(1024,1020099166546597750554042433568),(1025,1396182408629731366),(1027,136353267253343),(1028,1108003719860527254),(1029,2974007),(1031,563002183982071840),(1032,9335174032859749343413),(1033,111607544397852),(1034,74357719601440902302064815),(1035,9187586561773468582041),(1036,9335137999664885547210),(1037,123314123368387317909225538),(1038,14362394710),(1039,12214911030),(1040,8781618566818642124935),(1041,1589841041232887840),(1042,3449143),(1043,1076490069085864106),(1044,3416379),(1045,16912490592),(1046,16912531580),(1047,1097824),(1048,2028448957264014187371642338213922),(1049,3481903),(1050,3449203),(1051,9335174027361922941128),(1052,14362984543),(1053,72846562344923268971364496),(1054,117659421892654),(1055,116561924391046),(1056,1445686270402805782),(1057,8781690624962771140743),(1058,968375087236792470),(1059,16980418780),(1060,70375052902450),(1061,4722789847626051534862),(1062,76171514222283412347748564),(1063,9076838516396282732694),(1064,1139536064883097800),(1065,139104060383445),(1066,1117010367546597430),(1067,3416445),(1068,486447588594647087),(1069,136351656443961),(1070,963869287847886934),(1071,14315123807345938333762),(1072,16980418748),(1073,118209782136966),(1074,16510476463),(1075,1418664122547224598),(1076,21072674871),(1077,106390194929469984248299552),(1078,2031745),(1079,2064445),(1080,1139541563380875469),(1081,15435874365),(1083,11678040110),(1084,13825523790),(1085,128649773473888),(1086,614091106047893552814687125672),(1087,2007219),(1088,136905708314808),(1089,1085498366644265136),(1090,72544330804451768110547086),(1091,3481969),(1092,9150548926544216793134),(1093,120960642089035),(1094,74660061754809654990733456),(1095,3039547),(1096,120960843423946),(1097,136905775415523),(1098,3416435),(1099,1855553419247812640),(1100,15200693644016407478328),(1101,1085498367650693229),(1102,8855486620552901755047),(1103,9335151511563212128460),(1104,113258691043423),(1105,138552290541663),(1106,1035929631336022183),(1107,170428060852246),(1108,576524530555273298),(1109,76473745677192017913512105),(1110,1076455978117480497),(1111,128656685744223),(1112,136905774252086),(1113,1884387),(1114,113261375381550),(1115,1697887849535651878),(1116,13892706350),(1117,139103523545288),(1118,76171366621309774797111496),(1119,1085498367650693201),(1120,135804988711095),(1121,828762947891413043),(1122,828762946816860199),(1123,1666400589724663858),(1124,1914056233065988134),(1125,963853888912826423),(1126,15704924331),(1127,1121531563521802409),(1128,1418692713406611498),(1129,6442721305),(1130,1117005962520502327),(1131,576493741343637536),(1132,3121467),(1133,4722803383716721393696),(1134,9076870067984033980582),(1135,129206979223647),(1136,11806492734450561318944),(1137,111225344837134236367839249),(1138,1139544860908822701),(1139,9335137999664885547178),(1140,13825523807),(1141,427872754617024541),(1142,1053963273178300620),(1143,1117005963661353015),(1144,1139536064144818376),(1145,8892393620597372199057),(1146,139104060407989),(1147,13356005721448725102666),(1148,9335165011363018154126),(1149,932341341543014542),(1150,123617277192007761833295906),(1151,9187564047074940551344),(1152,481941789675544623),(1153,1121530463204991160),(1154,1085498366040080489),(1155,62480206769723252257257019832696832025),(1156,576512433108418592),(1157,1040449725517127830),(1158,13872528070709319761945),(1159,8892375593004521857169),(1160,84122707042446),(1161,14020102025498287636533),(1162,111225898279994892151955529),(1163,111225898279994892219064399),(1164,871548476862227118711013711904),(1165,27918336094),(1166,38690238350587407785787421),(1167,70375052820522),(1168,4722929492202868850717),(1169,4722789852024635015190),(1170,139104597016685),(1171,1071971074416656519),(1172,15906521293),(1175,71939572733229025648525512),(1176,74357424237336549335089320),(1177,13208413754460270772294),(1178,9187550532427432263849),(1179,911162559152462534475478999119),(1180,74357719596934552620417159),(1181,1121530463808970968),(1182,14020628948305098539068),(1184,7302553858654636807934968194465862),(1185,95664021553185),(1187,1139544862318100653),(1188,1085498367919128681),(1189,100949475365906288218857546),(1190,9076838534540707905743),(1191,9187564047075276284112),(1192,11806492698166207709209),(1193,1855553419247747104),(1194,990911229396148426),(1195,810743601982406702),(1196,17780452892580513814275791073520713762),(1197,4722929492202868932650),(1199,9076626847213796335785),(1200,9076856525843633782830),(1201,16510705871),(1202,76171182144862937690005708),(1203,1368207),(1204,203426093613138),(1205,13318999627365622546498),(1206,13318846477486608433158),(1207,15973802167),(1208,16175128759),(1209,2271899778577775247328590166507564),(1210,2271889873848535090615370251567138),(1211,87970997739655),(1212,9076770979996205695022),(1213,129206509420686),(1216,8781600552970223992878),(1217,100616052523143),(1218,626472924587552504399890415829),(1219,1071986469458723018),(1220,626472924366164552817562976456),(1222,71939572746743123132670154),(1223,8781708649256549990572),(1225,576529478088785952),(1226,1139545411738632373),(1227,1139547061006074068),(1230,13466573562360965169186),(1232,1139547061006074073),(1233,11806492721256757395481),(1234,9076838511445124300846),(1235,1085494518957662409),(1238,1085498367919333552),(1239,1108004270018969753),(1240,9335137999114122969294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394475,get4 s2394475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa221f8c5af0bfd 0xef223fc3f50902 0xd438e8961134a 0x2419e8718877b) (w 0x100e1de87210806 0x12060cc819d0b19 0x108c008894308fd 0x1c7c393863b0876)) (q (w 0xff41b580090e2e 0x1a2c2c887cb0c4a 0x1c8c00683a70756 0x3c4211447f8a2a) (w 0x77c29440f18886 0xddc1fa454f8846 0x10e429289430ad6 0x18942f184ef0a9e))) (q (q (w 0x342c8847f0cde 0xff43e5868b106a 0x146438a85150e46 0xf4030869886ef) (w 0x52418d8323067e 0x119c16382dd05c6 0x1664242802708ca 0x17fc30185af0b52)) (q (w 0x108c13e80110512 0xddc27d851f0842 0xe9c1d7847f01e2 0x16443f2800d0756) (w 0x1f2c345891b0b3e 0x1c8c201872507fa 0xdac28c85150e2a 0x1c6437587170e3e)))) (q (q (q (w 0xd4394871d0012 0x32013c3bd0ad6 0x1c7401a80271112 0x108c0088288801b) (w 0xd619b8094804f 0x12440f0885304f5 0x9bc13a83c080c3 0x3c616083c0812b)) (q (w 0xfda0f0c5f90cd1 0x22e419142e38742 0xdde14d8322866f 0xef638e84490019) (w 0x265a1e0c10f1271 0xcda201c275093a 0x1c6414b84b705ae 0x23408844498012))) (q (q (w 0x11fe28a890b0b7a 0xd4413d82d1066d 0xa5c25b872108fe 0x10dc1b38129057a) (w 0xa5c22483ff085e 0x2438c84b70a2a 0x12dc147824e857b 0xa3e19287d4849f)) (q (w 0x22e443b829b0642 0x2438c84b70e3a 0x4460928110866f 0xcdc444850f0e09) (w 0x2438c871d057a 0x130426e8726857b 0x11e413e84210872 0x22e423283250642))))) (q (q (q (q (w 0x18943f2859107ee 0xff43e5891b0d16 0xf343f082c70e4a 0x1c6400683cf0e3a) (w 0xcde15e87230012 0x18941fb83251301 0x8e413043678f96 0x119423c84c50ac6)) (q (w 0xf3c1a483cd058e 0x7840e4442f87fa 0xccc21784ed06ba 0x22541fb827f078a) (w 0x246c2f186250fca 0x1c9439383fd0f96 0x1c5c38f84b3095a 0xef42a5800d0e3a))) (q (q (w 0xaf439180090e32 0xb5c3d7898e83c3 0x2438c800d079e 0xf1615e88b3077a) (w 0x1c740f08367066d 0x9ea0f0c0090e32 0x144c38a433785ee 0x13bc39480410c5e)) (q (w 0x13d431d822709da 0x4742ae84dd10be 0x53423c84390562 0x11ac2328421084e) (w 0xc7c19082c704fa 0x2438c87170e3e 0x246c44a87e507fa 0xd9e391868b0b22)))) (q (q (q (w 0x10428f80270841 0xeac42f85f3044e 0x1c7c38d85110e52 0xafc4c440278e2e) (w 0xb4407584bf00fa 0xf34213894110ee 0x19a40e4834906de 0x22242fc86b50c7e)) (q (w 0xdac1d0839f0746 0x22e42b68367004e 0x1f9444a859104fe 0x1c941fe891b0d16) (w 0x1c5c38f8721078a 0x1c642a583cf0e3a 0xaf439183bd0012 0x9e00681e106b6))) (q (q (w 0xa3431d85bb0e51 0x13b418e84f504fa 0x1c844bc83490796 0x151a020c0090e32) (w 0x108421c84c30bca 0xb1c0e4846506de 0x26142fc86310cd2 0x1c6c44483a1073e)) (q (w 0x152c38b871f0e42 0x1c8c1fe87270736 0x157417b84a2844f 0xd2427684f50ac2) (w 0x22e411389790082 0x1f9444a859104fe 0x1f2c48d868b0bc6 0x12cc256872507fa)))))) (q (q (q (q (q (w 0xe6c1ad80270ad6 0x1c6415e872303c2 0x341e7871d0012 0x83c2c64009877a) (w 0xfdc263852c801b 0x1f2c31487c10bc6 0x26ba013c68f0d16 0x250c0044041876a)) (q (w 0x8e434240098e3a 0x89e282854283c3 0xa362ae861f0a7d 0xaf62ae85310ad9) (w 0x23b215fc5950469 0x221b3c27b06be 0x1372004c71d0b02 0xdbe24e855d0a72))) (q (q (w 0x2a21dec5130ad9 0x14405443c580fe 0x11262898546885f 0xe5a23fc01f0199) (w 0x85439f44858532 0xebc04086b68947 0x1552260c73f10aa 0xf2c19144c38492)) (q (w 0x13ee3e68299098f 0xa641cb835f0fcd 0x92c12f45318f9a 0x63c2c3454f841e) (w 0x19c43e94599831a 0xb9c247459f8482 0x8ec106825e8bcb 0x6340c780d48be7)))) (q (q (q (w 0x1f2c11f89528bff 0x18be109858c8c07 0x44600d817b0221 0x6120bdc003103d) (w 0x45c0c4463b834e 0x7442b046b591f6 0x1bb601181888dd7 0x1c160c388cd0311)) (q (w 0x15ac385c05b0641 0x15ac0d388828e3f 0x5ee39b817a8e53 0x1eb6287851510a9) (w 0xebc1d188b10e7d 0x64c21d87c28f5f 0x10b621681168f87 0x1afa3f0c15d09c1))) (q (q (w 0x1f8e102885b0776 0x10da402c0eb0311 0x1cc2b6480d87fe 0x195c46c865e90eb) (w 0x20d44b448898492 0x233611c86470ac2 0x236614c804d0639 0x23ee14c804d0641)) (q (w 0x197a485c0730ce5 0x16ea313c3350c4e 0x1512426c84d117a 0x1cc43248bd89ea) (w 0x24b623f83969257 0x24fe06e81a310f9 0x982176c2ed0689 0x210412f49438ce2))))) (q (q (q (q (w 0x21062b3823f040a 0x2a44a2c08b11d1 0x15447449539072 0x25724b0c95312bb) (w 0x12ec474495d8976 0x52c0f2497990ea 0x158414a88ba8297 0x13bc1a484f50732)) (q (w 0x23da4bec3fd09e6 0x221c32d84cd060a 0x92423d82330bb6 0x141412943058ace) (w 0x1bd42ae856302ba 0x22ec16c82751252 0x62c18288a311e2 0x16f41cc817f052a))) (q (q (w 0x12bc3bd87530eea 0x22c1fe81bd0db6 0x1cc41c895d12f2 0x12e437e84b5115e) (w 0xff42ef88750976 0x22bc25c86fd037a 0x21d425d86db096a 0x6cc0ff87e8860b)) (q (w 0x1f1408481fd03f6 0x25840558073060a 0x20e44bc808b0db6 0x7f2182c8750976) (w 0x1fa604580730382 0x119c4be847b1145 0x176c2ec865b106a 0x8de0de823707fa)))) (q (q (q (w 0x38c0ab87e90f8a 0xc14099817d0286 0x1dec45789790116 0x12bc25a88390dfa) (w 0x1dd443a84bb0972 0x55c11b417d80e6 0x1bf43ae88af0286 0x1cc25c84af096a)) (q (w 0xf8c3a8808b0eae 0x8de099817d07ca 0xc160de85df0b79 0xf942efc23f0dad) (w 0x5fc0c5853702fa 0x22bc1fe81bd060a 0x12e425a82370dfa 0x159c02a86d710ea))) (q (q (w 0xf8c1f2875100e6 0x5fe4b080ab02fa 0x5fe0bf88a102f9 0x1fa211bc4af0ad9) (w 0xc160fe81fb039e 0x23403988e90212 0xf943a8817f0f8a 0x7ea0bec17d07c6)) (q (w 0x24ac0be417f8216 0x33c066818882fb 0x1fa60de81e68a6f 0x2102324c6491089) (w 0x2c41304841815a 0x1f8c39948a1847e 0x1f341af83968fc7 0xcfc350492b8532))))))) (q (q (q (q (q (q (w 0x25760c981910ef6 0xb5c417805706ed 0xa6c4174377896e 0x1ddc25b8377101a) (w 0x1c74075807301ea 0x15c4c1437782fa 0x1cca4b0c82f101b 0x210a1bbc96106ee)) (q (w 0x210435f4843896e 0x15c054807500fa 0x2584399882f0db6 0x7f43e2437786ee) (w 0x1f5c11981b3037a 0x64445088418bc6 0x12c00d823f0d42 0x159c47480a70db6))) (q (q (w 0x254c0be871d00e6 0x219c114437786ee 0xe3c2344867837a 0x4ec11f85b8871f) (w 0x1431180bd0c02 0xf41bb85671172 0x12cc456805700a2 0xddc1f2817d00a2)) (q (w 0x22b442082608b73 0x12c00d80b5047e 0x16e405388e90dae 0xf940be80730ace) (w 0x1b622dcc87506ee 0x23ac3e24841847e 0x23ae2dc80a8915b 0x159c09d823f0cfd)))) (q (q (q (w 0x20e443a84b30ed6 0x2bc1f1817d0e36 0xf8c465487586ee 0x21d436c48cb86ee) (w 0xf8c03e86bd1196 0x2074044873106ee 0xdde475837707c6 0x178407a813b10cd)) (q (w 0x15b425984b70c46 0x23403a8877103e 0x23ac1bb89530116 0xdde2dc817d00e6) (w 0x1f3a2dcc2d708ed 0x12cc311813b07fa 0x13ca3e7c0f50ada 0x17641cc88350692))) (q (q (w 0xff43e7822904fa 0x12dc31185e10276 0x218c40f81bd0966 0x131e263839890cf) (w 0x9f414b87cf0bc1 0x218c40f8867098e 0xf6449044c790ee 0x49c0e081f88f9f)) (q (w 0x219e2fb811501be 0x21d60be81930e39 0x79607b80ef03c9 0xddc051817d098d) (w 0x223c27644c780e6 0x5c420e8877846a 0x13b220ec8330276 0x238c20e866307fa))))) (q (q (q (q (w 0x197432a441d832a 0x223c278441d883a 0x197639d81bd0466 0x6f4276888f0465) (w 0x1c5638a866387fa 0x1c5420e86630d35 0x14f40e081f90cba 0x1bd411c81db09ea)) (q (w 0xce417b85630aba 0x1076259884704f6 0x1e1c3c986570dbd 0xce42f1827b0fae) (w 0x25c060886f04be 0x2ac2b3884503fe 0x1976039880906ee 0x8cc09d81bd0e75))) (q (q (w 0x9842f187d7046a 0x2222331c86f0326 0x1a54356871587b2 0x163c36f48898d4e) (w 0x9ec0c987870f26 0x1f5c119458f8672 0x98432e85e30366 0x2ac2b3886f0cc6)) (q (w 0x163c444819506ee 0x202420e84b30ace 0x13ec1e383cb063a 0xa641cb87cd0692) (w 0xddc05184c71256 0x1a622c7c07302fa 0xf6413d86270672 0x1cac39087250492)))) (q (q (q (w 0x159c20e858f0da2 0xd2449580ab02fa 0x12cc1e383970736 0xf2c18e880909f6) (w 0x1cc26382990f9a 0x13c219cc3770146 0x211441a8739037a 0x14f411a81c10bb2)) (q (w 0x1bd411c84f503b6 0x1c543cd85630aba 0x1b8413d813b05ee 0xce439187830f2a) (w 0xe5c495817d0ace 0x12dc25983c70692 0xf2c18e880909f6 0x1cc26382990f9a))) (q (q (w 0x21da0edc3770146 0x158c2ae823909ea 0xf643ec86568673 0xff417b83390f4a) (w 0x1c9c372827b0276 0x76c3c5879d0f2e 0x12dc18e83251012 0xf2c1e384b3095a)) (q (w 0x2ac0be856709f6 0xe6c3e683491256 0x28c2638299072e 0x167a0edc07306ee) (w 0x21d41bb80ab0ace 0x10760be871d0276 0xff440483370671 0x1dfc1e583c7063a)))))) (q (q (q (q (q (w 0xd24495813b083a 0x5f438e82990f9a 0x12b43bd84b30ef2 0x1dd429884b70eee) (w 0x1cc26383770146 0xfc414440a383b6 0x170c0b841db84ca 0xcde0c989508513)) (q (w 0xfc63ab83e50ee9 0x2ac2b3823f11ad 0x1bf220ec6db06ee 0x3ac07a8025053a) (w 0x131e0be80a3116a 0xc1a20ec8750839 0x12ac45786fd01ea 0x1d4c0be88b50952))) (q (q (w 0x22d403980430ada 0x19fa278c75302fa 0x2fc35f823f040a 0x2ac2b384f10d42) (w 0x22ba278c6db06ee 0x167e09d858f8836 0x1cc20e877b09e2 0x1076051817d116a)) (q (w 0x5f445a80730b3d 0x11ac3f2863689e3 0xff41858309084e 0x5f445a80eb060e) (w 0x12a44578305060f 0x13c44b8856d0dfa 0xc1603988e90ea6 0x1fd2184c0730bed)))) (q (q (q (w 0x22742ed8541110e 0x129c124826f0466 0x158423a88a308f2 0x38c0e881d30282) (w 0x159c0d981c103de 0x21d41f8817d00e6 0x201a0f7c8b30ef6 0x2ac2b3821b0f86)) (q (w 0x7fc0be88b506ee 0x228c099880e8617 0x14f424d855d08ea 0xc2c001822d0486) (w 0x7bc0fc81ff012e 0x1dec1f883770156 0x24b41cd86fd020a 0x43c03988b30046))) (q (q (w 0x4ec18340978612 0xf2c1e38097115e 0xc2408785bd0dfa 0x1b6c20e87c5060a) (w 0x5f445a80730ea6 0x15b204bc0a311d2 0x7be0be8073097a 0x228c0fc81ff101d)) (q (w 0x55c07185630382 0x5f4039814108da 0x256a182c3770156 0xc1e2b383d90492) (w 0xc2c42284050dd5 0x126424b80030486 0x11e418387610617 0x4141f8830508ea))))) (q (q (q (q (w 0x8c496839b0dfa 0x22cc0f782cd0eba 0xc2408780730b7a 0xc2a182c17d07ca) (w 0xe2185c39b07e2 0x1ac19a80010b36 0x27c11983f905d2 0x169c2ca86290142)) (q (w 0x9242aa86830d02 0x11e418588a307b2 0x4cc09a813908ea 0x159c3ae81ef060a) (w 0x5f445a83770156 0x4143798743000e 0x8c496839b0dfa 0x43c03985bd1166))) (q (q (w 0xb32000c3e50612 0x23343b040398952 0xf9418384670b0a 0xc94034869c80d7) (w 0xfe40c5805f006e 0x18a40b881770142 0x176c2ee88330b4a 0x228c1ec82490cae)) (q (w 0xff403584790672 0x401c88af0276 0xf2c1e3839b1166 0x16f449686fd0692) (w 0x3ac00a810f0046 0x2ac03985670612 0x23a40be88b506ee 0x28c04b83e50dae)))) (q (q (q (w 0xff438386fc8003 0x8a42ec883509e6 0x5f445a80730276 0x1cc1a4858f037a) (w 0x12a448088ae806f 0x9f414e86fd0ada 0x22d403980370732 0x196201bc7c502fa)) (q (w 0x17e40388ef116e 0x1a742ed81951191 0x5040aa82fb0452 0xb5423a83cd0266) (w 0x6f402f82431252 0xfc40be88b51166 0x131c05186fd0736 0xe5414e801703de))) (q (q (w 0xdc3ae80730732 0xf9447480010f8a 0x11d202fc0a3012e 0x15040a0850d092e) (w 0x44c44e80df01ba 0x228a035c8b3114a 0x159c23c84970f9e 0xbfc031802e813f)) (q (w 0x11d40a0815901ba 0xedc0358025013e 0x1cc1c482430776 0xf2c1f8837702fa) (w 0x7bc0de8351078e 0x23a400087c5006e 0x22cc04b83e50dae 0x11d2017c0a300be)))))))) (q (q (q (q (q (q (q (w 0x213404f8563038a 0xbc1cb829504f6 0xd441e383f100e6 0xdc0f788b3037a) (w 0x17c1e586d711d2 0x25c1f280010f8a 0x22b2017c17d0146 0x1064017803791de)) (q (w 0xf9436b83770156 0x28c00087c5012e 0xddc0558036805f 0x1f1404b83e50dae) (w 0x22b201bc0a30002 0x1f141bb80ab040a 0x24401b83bb0d76 0x1b5c000802f0dfa))) (q (q (w 0x28c474809707ca 0x17da000c0a3128a 0x2017c8670036 0x1f4a000c377014a) (w 0x5f441e40378322 0x22440e405f8002 0x11e419284cc80c7 0x12cc46f8473124e)) (q (w 0x8d4099813b0ed6 0x178c2f487d7110e 0x1b6440e823f04c2 0x64c41c80ab0ace) (w 0x41bb805f07c6 0x1ce11f86da80d7 0x21d44a1409180d6 0x2441bb80ab00d6)))) (q (q (q (w 0x29418f40978ace 0x11cc23c84cd064a 0x4ec3bc84b311be 0x17a444380970266) (w 0xddc055856704c2 0x21d402f80011072 0x34202fc09100d6 0x1ae0fd81f70112)) (q (w 0x43b683e30ef5 0x3d43bb405f80be 0x20e4485805e8123 0xa441be40018002) (w 0x113c218405f895a 0x27e19d82a2812f 0x210a050c3251209 0xff423340a380ae))) (q (q (w 0x4160e881c0814b 0x1372089c2b50545 0x5f6256815988b2 0x133a0cac2830621) (w 0x24439941c5865e 0x12a424a84708123 0x7be2be891683a3 0x904114c3730b61)) (q (w 0xa5602a80a88523 0x3340c0429d80fa 0x602151c003019e 0x24fa174c18512ce) (w 0x12bc0c042fb895e 0xc1602a80da85ff 0xc1e09581270301 0x142a184c0bf12ed))))) (q (q (q (q (w 0x4fc382430b8df2 0x127c17d43398312 0xc2e185850886e7 0xdde19683350eb9) (w 0x1aba1bec08d10c5 0x15b21c4c6e7075e 0x4242fb43f18972 0x10161ff843087f3)) (q (w 0x1220ec49109bd 0x218a236c055009e 0x100223ac08d0096 0x1ce2200c4a90956) (w 0x10c34d449587fa 0x126e09381868933 0x129e00c801f030d 0x74225ec8bb0ac5))) (q (q (w 0xb0444e41d1827e 0x151a263c5410a86 0x14341b28271113a 0xa0c4a044f1898e) (w 0x142e19583f48a13 0x143606e8143060d 0x64c2b3c43b0995 0x12444ca85ca8b0b)) (q (w 0xe2e255838a8b1f 0x166e22784ab09bd 0x11222cfc0010d21 0x12442af45a5843e) (w 0x176626b855c8b4f 0x9ea2edc5050ab9 0x11ec3f545dd8686 0x4ec23346278ae2)))) (q (q (q (w 0x115e22b84308c6f 0x158a2e0c5c102e9 0xb5c18f4657879e 0x197625684e28cb3) (w 0x15a2331c5811055 0x1c3a33fc3fd0fba 0x1afa340c6b3074a 0x1df2341c3a1074a)) (q (w 0x1a6634186c90746 0x1b463b183af0d79 0x1a1e210868709e5 0x1dba37ac4b50ad9) (w 0x1d4237cc6990da2 0x207237ec6bb0746 0x21fc0fc470790c6 0xe4415b82a08e2b))) (q (q (w 0x1c860e081f68e3b 0x4a60968129030d 0x14441c882b70a8d 0x104c1e1853e8723) (w 0x1c8e139841704f2 0x19541e786430999 0x1cf4195872e8c87 0x1c9e03e881e8e4b)) (q (w 0x224a395c2530ac5 0x104446047438822 0x141e0b085068f8b 0x1c23e7c4131139) (w 0x144c40840718952 0x93e287824e8faf 0x18a3ecc4ab129d 0x8c2164063811a)))))) (q (q (q (q (q (w 0x1eb628b87ac885b 0x1c9a341c6830da1 0x15d43e946d180fe 0x1f4e1a0890e8e4f) (w 0x7c20bec33b02f9 0x15c432f41f18ade 0xc2603e83088cbf 0x10721b9c0e506e5)) (q (w 0x9cc310441d8952 0x153e2b7854e8c43 0x1612285c57d0a15 0x16044d145858aee) (w 0xe461db83908fbb 0x24da3f5c2791309 0x12ec35a47f58afa 0x192628c86488d6b))) (q (q (w 0x1f7a263c881098d 0x15bc3e847df8aee 0xa161f382848fa3 0x121a367c26f0d9d) (w 0x3140f24487881a 0x1a36205868c83cb 0x2532403c57b120d 0x15f448a48098a2a)) (q (w 0x142e1f2850a901f 0x1812408c4b312c9 0x15d401b46058a2e 0xbee07282fa806f) (w 0x264a19bc57f066d 0x15d4148482b8aea 0x1f0e2bf87c28523 0xc420d0c5770341)))) (q (q (q (w 0xf8c141832d0086 0x20f649284cc9073 0x20c2421c2d70e09 0xff4211484d82a6) (w 0x21de00880f890eb 0x21fe3b0832d0d59 0x222634a832d0dad 0x223e0c0815b0285)) (q (w 0x175a449c2830849 0x33204fc639013e 0x105426f489d8212 0xa0c3cd48a38826) (w 0xee417d48a58ec2 0xbee257816302ae 0xfc2082c10503ed 0x1bc23043b98a2e))) (q (q (w 0x10ec3d3406f8862 0x50423843f18f36 0x47e08f844a88c3 0x17a456c1250e41) (w 0x227403548af80ae 0x22d60448536913b 0xcbe350832f0ea5 0x5fa45bc1c103e9)) (q (w 0xc387417f8a2e 0x2242fb48c18f1e 0x232e1ff806e9193 0xea466c8bb0ac1) (w 0x14c03442fd85fa 0x127c185894691af 0x1e3c27b87928617 0x1c3c27b882c8f27))))) (q (q (q (q (w 0x34a3c9c7930006 0xc8a46fc4110006 0x1ea62b580590f52 0x11ca471c43b0a51) (w 0x840fd4827904e 0x23ae24085fa91d3 0x1ba477c4af0779 0x19ec0f8406f825a)) (q (w 0x224359412d8ade 0x1b0400186b28cf7 0x239647285608d83 0x24063c380030c45) (w 0x21e2482c003019d 0x1ff243cc7570006 0x13ba1c7c13b071e 0xdb61fe863706da))) (q (q (w 0x113c2284907837a 0x13bc3dc81709217 0x18dc40581e68f73 0x202e0de83fd01ea) (w 0x1134170835912d5 0x13cc27782ab0242 0x5c4211842708d6 0x20cc1fe813b1016)) (q (w 0x22542e6865b0fb6 0x3d40de81e70b92 0x173625488e68b93 0x1222405c13b0e75) (w 0xc417490f8af2 0x245e2bc87d4922b 0x248600d81430309 0x178248ac7751229)))) (q (q (q (w 0x1fa23c1c7830006 0xb1c234492581ea 0xa242d8492d88f2 0x24de19f865c8513) (w 0x52a49fc5710ad1 0x52e0ba81710062 0x7b24a2c19304c1 0x141443641bb8376)) (q (w 0x13d4123494d8cc6 0x105c209853e848f 0x24261038908929f 0x196231dc04f0c75) (w 0xf442fc46598966 0x254e10a87dc92a3 0x2132125c24b11f9 0x23f626784cb0662))) (q (q (w 0x17ec19881a107e9 0x17e24adc3a70756 0x245c23e83a70756 0x11f62b488870992) (w 0x13261ea83d10bf5 0x254248cc3ab1231 0x43449c495187aa 0x2054085806e9273)) (q (w 0x5cc00580fc80df 0x3c07d40fd82e2 0xe9c27c852681f7 0x8ec31748fd91fa) (w 0x64c13087f3047a 0x161c2da80fc8c5f 0x3f41ae87c892cb 0x170c1d385b511b6))))))) (q (q (q (q (q (q (w 0x8f42d885fb0b0e 0x83c130813b0c5e 0x196207ec7f30426 0xcd43a8869f00a6) (w 0x108a3e4c3250656 0x21de21d893310ee 0x119a18bc2eb062d 0xf6436c49678cb6)) (q (w 0x164084818692d7 0x25f616b892692f3 0x115a4bfc44f1205 0x16ac24541038206) (w 0xafe15f85b088af 0x122e0d281a310b9 0x71244dc4391135 0x129c40e41c5833e))) (q (q (w 0x10fc4a880d4903b 0x1fd623d87f5101e 0x195a4c0c4530839 0x18a426683f508f2) (w 0x17a62f485eb110e 0x22ea475c33111d5 0xd642804983935a 0x26162da85868a03)) (q (w 0xff42b684b90ed1 0x127c42e45c78b8e 0xf7627a83dc9317 0x1d8a40ec81d0151) (w 0x6f4424498f8b02 0x8fc39889918002 0x442447318db2 0x1cc64c787309327)))) (q (q (q (w 0x14324cac5570a7d 0x262c09784af083a 0x238e2bb88e2825f 0x1b624c5c1931055) (w 0x9044344997816a 0x16c42f6828a9333 0x109c155844c8517 0x4ec11442ab8846)) (q (w 0x113628180348453 0x1406277850109e5 0x16342f7866b01d2 0x4d40b845ef8b0e) (w 0x124425484e09337 0x1dbc4b5812c933f 0x1dc412087630002 0x86c10f885c92d7))) (q (q (w 0x16bc30e83b09347 0x5540b084728763 0x138c250814488e7 0xd042ee414589c2) (w 0x8c20a2c1450943 0x24f414545dd8276 0x16c176428b8b02 0x1cc41de896a8c3b)) (q (w 0x7dc25380d0927b 0xa2a4d2c10b02fe 0x9042c087cb0cf2 0x66448987f48517) (w 0xa2c41586550cf2 0x1d443b5847b0f96 0x12ec25a876d0ed2 0x1d943a284af0972))))) (q (q (q (q (w 0x1d8c2c080010dee 0x4ec15f428b8482 0x43b684a90ed6 0x1c6c12087630b02) (w 0xa2c38d898b0516 0x144c3b88001127a 0x264a145c73112d6 0x6cc3b182410b02)) (q (w 0x144c110807f03f2 0xa2c05d86bd0e62 0xa2e3b1877112d6 0x217418581a305f5) (w 0x157a17dc219043a 0x201a3fac1d703aa 0x1dbc35e86f9051e 0x16043e5866f0bc6))) (q (q (w 0xbec147c0010ec6 0x62c45f42fb8e62 0x148428f82630faa 0xff421184ef0872) (w 0x5fc0d980eb0ed2 0x164403f81f903f6 0x1a2c14785e3112a 0x106c3b587cb1236)) (q (w 0x1cc43b185810002 0x163a147c2fb0ede 0x187217dc48b0792 0x21f44d68129009e) (w 0x11bc17d899f083a 0x1f1428b87670922 0xc0c3ea41298e62 0x108c04f85250ea2)))) (q (q (q (w 0x3ac08482c70cfe 0x1cc423c888f08ca 0x164448d87e507fa 0xbee3b4876b0d16) (w 0x26b406f82530979 0x97c0c582fb10fa 0x178c36c823f0c06 0x145c1b981290f96)) (q (w 0x1cc43b3876f051e 0xa2c3b185810002 0xf3c47241298eda 0x97c2f5862907ea) (w 0x14ec19286d9047e 0x122c09784df09c2 0x16040ff821b1346 0x21436c412f8e62))) (q (q (w 0x163c2a183cf0736 0x144c0c5848b0a0a 0x1c441b40858e62 0x2144d289ad1166) (w 0x1cc428987670922 0x8e42b24085825e 0xe6c46d8685079e 0x1f5c28284d90a86)) (q (w 0x1db42c0818b0916 0x223a147c7310a26 0x16442ae842301d6 0xff446d868b079e) (w 0x141421c85430736 0x144c4d287690fae 0x252217dc76b0e62 0x164442e8423093e)))))) (q (q (q (q (q (w 0xff434580eb01fe 0x26943b482fb0e42 0xa3c3b587310a26 0x1db40978581010a) (w 0xa2c3b180010252 0x4a62cf8262810b 0x16040ff812f8316 0xf3c46d428f8ec6)) (q (w 0x75410c85610df2 0x1604000873103ae 0x16344ad42198ec6 0x14b40ce81990476) (w 0x1954337826304be 0x10ec3e585e30c4a 0x1bdc3b287450ed2 0x152c3b185810002))) (q (q (w 0xbee3b7846303fe 0x87437c87c90fa9 0x60409f821910ba 0x160400082fb0216) (w 0x4fe398828f0ec6 0x1cc4286810b1195 0x8ec4c288768433 0x97c1fe819d0332)) (q (w 0x1a2c2f1859104c6 0x1bdc3b287690f96 0x1dbc2c0873103ba 0x87428b8218843b) (w 0x40ff813f0ed6 0x12fc398828b0ec6 0x1fc209fc71b010a 0x98c2b383310426)))) (q (q (q (w 0x1954400823d0476 0x16043e586850bc6 0x118c37b87650433 0x1af437c890c851f) (w 0x1a7c027881d017e 0x1f2c0c5819f0cde 0x145c3b4843b051e 0x1d8c2c080010ada)) (q (w 0x1dbc398871b0a96 0x200419988fc851f 0xff443b42fb8d0a 0x1d940cc85a90b6e) (w 0x84c39881dd0dee 0x43458591041e 0x19bc17d87630b02 0x1f2c109820f0caa))) (q (q (w 0x1d143b4821d0876 0x160400086f70eca 0x1ba0ccc76f0ec6 0x1cc425f89a507fe) (w 0xa3c3b581990a2e 0x2141458731027e 0xef4398406f8e36 0x11741608542810b)) (q (w 0x4fe28987d70a0a 0x1f5446d83311035 0x11240dc839b0b1a 0x10fc0a384ef1152) (w 0x217427a8439087a 0x3ac07f84c70846 0x1bdc3b287450e42 0x22543988513097e))))) (q (q (q (q (w 0x1da434585911236 0x1be042806e8333 0x21642e815d0615 0xa3e24887f50256) (w 0xfd427a83cf0b95 0x17ac3e086290a52 0x12f411c825f0bce 0x10744d683250872)) (q (w 0x1d9c248828f133e 0xa3e0ff876f0b02 0xa3c3b686910fe5 0x1d8c2c0800103fe) (w 0xbee0a088e6851f 0xa2c0b480e31166 0x55c185430380de 0xc0c45988e70282))) (q (q (w 0x506145806f02d2 0xe2a181c7671175 0x6b4181838b8686 0xc9448743038922) (w 0x163c1e78303133e 0x1d8c00080df01c6 0xc0e145806f02d2 0x1cc428b828f1159)) (q (w 0x10a43904085810a 0x217425e815711ce 0x21420e8981135a 0x12440a085170606) (w 0xa3c3b787310ece 0x862042c28b00de 0x1bdc2a584630326 0x1db43b787690eca)))) (q (q (q (w 0x1d8c145806f010a 0xd5c1f941418002 0x3a427c83a71152 0xcc419986330bf6) (w 0x178c31288010c5e 0x64c0a084190f96 0x1d1423180850eda 0x160400086f70eca)) (q (w 0x2163b7806f0ec6 0x3f20a0c99d091d 0x3f640083310666 0x11ac10cc2e1091d) (w 0x124a147c7e50c6e 0xa432581310bda 0x237414f83fb0c6e 0x24dc218843508f2))) (q (q (w 0x114c08384df09c6 0x21040f940298a2e 0x160400085b10b2a 0x1a12083c76b0ec6) (w 0x19bc07e41318326 0x64c2c087cb0bc6 0xa7e163831c81fb 0x2160378085020d)) (q (w 0x41e2c088410d09 0x26b434f8341106d 0x41c0c58191133e 0x502083c7670922) (w 0x11ac0b882e101de 0x15a43f288330c6e 0x8f411d83fd1236 0x152c37b87650d0a))))))))) (q (q (q (q (q (q (q (q (w 0x123a181c13b097e 0x1634214c2e10ca2 0x6e421ac63708d6 0xff448d82290fca) (w 0x12fc2a586f70eca 0xc0c0c6818f0276 0xff4147891a88a7 0x114c11d858d0ca2)) (q (w 0x4ec181818f031a 0x1d943b481070ed6 0x12fc2a585810dee 0x5c40758404851f) (w 0x4ec13085e30f8e 0x127c014885c880b 0x62c0c8859b0d3e 0x113c3eb8513080a))) (q (q (w 0x41c420876b0e62 0x1d8c2c08001051e 0x41e2c086848053 0x782147c84104c1) (w 0x19ac28041e18b02 0x7942c681bf080b 0x1ff40b8811b0066 0x2254419826308d6)) (q (w 0x246c2b485e30fca 0x1d943a283fd0f96 0x8f411d813b0dee 0x14742a587690d0a) (w 0x114e3b5876d0326 0x1db44208193020d 0x403780850052 0x1fb2014c28b0ec6)))) (q (q (q (w 0xf4054406f8876 0x11aa042c5c30ffa 0x11761fe891b0fca 0xa63b189970051) (w 0x8e43e586430911 0x1d440c9832b020e 0x12a4259871b0eda 0xd3a083c581096a)) (q (w 0x1a14109820f08fa 0x1d4410e832b0876 0x12e425d876d0ed2 0x1d943a2871b095e) (w 0x8763b785810dee 0x11742c684290c6d 0x6343f281b907fa 0x8a4342891b031e))) (q (q (w 0x1d943a2876901fa 0x160439881dd0dee 0x1db207ec13b0ede 0x87407e84ab0262) (w 0x1dac2a588410b02 0x3f60008763020e 0x19540cc85051079 0x98c0ff87cb0b8e)) (q (w 0x14742c081e10bd2 0x3fc39041e18656 0x171c282819881ff 0x97c0ff85430333) (w 0x1f2c3ea85e30736 0x12e428e876b0b02 0x1d4411c876d0656 0x41c07e84af0976))))) (q (q (q (q (w 0xa2c014856b0002 0x7fc0cc421d8ec6 0x178c1e7825f0ac2 0x14742c087cb0912) (w 0x11e440785fa8333 0x8ec13f85630902 0x19543f283cf06b6 0x246c24487d50332)) (q (w 0x1d943a287cb0b8e 0x1da428e85810dee 0x1d4419581e1043a 0x12bc25c84bb0eda) (w 0x43b181070ed6 0x666145802901fa 0x7942c686410555 0xb2c0df81b90b22))) (q (q (w 0xff422e82290d16 0x6343b684ad0ea2 0x1da43428193031e 0x160437b87650e8a) (w 0x1c6c09d80fd0a3a 0xa4083876b0332 0x8e400087630516 0x1db40c9894283c3)) (q (w 0x160411c81e10956 0x1dac0cc871b0276 0x1d8c1458029020e 0x50431b41e18002) (w 0x8a416487e50372 0x8fc1fe845d1236 0x1d440c7818d0db2 0x114c25f84ad0606)))) (q (q (q (w 0x152c37b87650ed2 0xa3a10ec76b0276 0x1d440c9832b0bd2 0x87425584b70eda) (w 0x3f40cc871b03c2 0x1d8c2c08001020e 0x1d8c4cb80290516 0x3f6289841a8053)) (q (w 0x1d7a083c0eb0e41 0xfcc1fa83a1065a 0x5ec22d873c8333 0x994134838683c3) (w 0x5b40c38008843b 0x5b60c5803d01d6 0x166a145c28306f1 0x6220b1c16302ba))) (q (q (w 0xe84355428f80b2 0xb8a0ccc19907e6 0xb8a165c6e71112 0xb2c1ec87a710fe) (w 0xcac35441998332 0x18d2165c3770d3a 0xb041e142e38f96 0xc0e2a1854106c6)) (q (w 0xcfc22d81ab09c5 0x168c25186b6869f 0xde607a884a86ef 0x1f52214c12508a1) (w 0x81c34d44518656 0x98412f81910d56 0x11f606681f688a7 0x122e1eb83d30bf5)))))) (q (q (q (q (q (w 0x652247c1ff0a8d 0x149a249c0f50b82 0xbb2251c40f0816 0x113c2a3451f935a) (w 0x159600180048a77 0x11f20b3c23902cd 0x16fc0bb447d81a2 0x15ec0c989088b1f)) (q (w 0x4c62bf81308b3f 0x168e05a80bd0d29 0x109a2dbc0f51125 0x235439745bf8506) (w 0x5ec10388c08b83 0x179e05a86028b8f 0x179a2f4c0b50dad 0x1d3441845e78b02))) (q (q (w 0x2412301c7090f12 0x4ec3cf461d82aa 0x118620a84608c5f 0xc0e28283030ac1) (w 0x1d7a31ac2830f2d 0x1a4a321c6bb075e 0x190c19686ab075e 0x89a348c3f307ea)) (q (w 0x1a8c2b242278436 0x1b2c1d787a68acb 0x1b5c1ec87608d3f 0x1b2c1d187708d7b) (w 0x190c19587be8db3 0x1b0a37bc3f307ea 0x12a417d471b8746 0xe6401187bc85f7)))) (q (q (q (w 0x1f443d2439983f6 0x1d8e09d87a08ea3 0x1d962fb802310cd 0x33214bc297072d) (w 0x1f2c44c476b8006 0x1c823dec43b0edf 0x13c6289888109e2 0x24c208ac0230229)) (q (w 0x33c23b47bf8382 0x21fc1ec88888f8b 0x1b1c1d1876c8f8f 0x11f4087806a8edb) (w 0x1f26044897680d7 0x11d623a808d0151 0x178438787bd0bf9 0x1aac021875e8fdb))) (q (q (w 0x5960b282fc9037 0x205217ec07f0cf5 0x12bc31d467b8972 0x205628888168c77) (w 0x7120cac3e70329 0x12ec14741c58afe 0xd3e256834e851f 0x24621f3c57f0fe5)) (q (w 0x12e44d243e587ca 0x159e2bb85668fe7 0xc2a08fc40b023d 0x10344b9430b81c6) (w 0x2076287890a902f 0xc5a22bc40d08ad 0x10340a04317881a 0x6d606481b48283))))) (q (q (q (q (w 0xe620a2c0e50289 0xf8c0cc43998a32 0xf8e25d870a8333 0xf9233dc5170cf5) (w 0x145c3f943e58af2 0x1fce255881c8e17 0x1a5a40ec57b1211 0x6a40a246978ae2)) (q (w 0x1ae28b806a828b 0x7d20adc15b1209 0x20e43ae41a981d6 0x11ec3bc48318f2e) (w 0x133c3048194907b 0x2106275846a8c13 0xfc2340c6810fd9 0x1d121f8c76f0fa2))) (q (q (w 0xfc43a8421d843a 0x1c8409287be87e3 0xe261c486da8ea3 0x24c207fc0df01fd) (w 0x50c0c047ed92be 0x23041d089149097 0x8543e1487790ba 0x21f610a86b28f87)) (q (w 0x11b243fc19302e1 0x21f4340446d817a 0x1fc23680a88d03 0x21c383487d8156) (w 0x222602789108e0f 0xfbc05a806f0dc1 0x103442643ef8326 0x1ec43d98213041e)))) (q (q (q (w 0x16441f385850662 0x4c42f186551002 0x10ec0c987cb0d16 0xe9c27c87de87cf) (w 0x64c037833307ce 0x13e62b581fa87cf 0xe8401485190729 0xf9c2f0484d8736)) (q (w 0x18c43143e78012 0xfbe1f7800890c7 0x8ca447c07f0d65 0x170c2ca8175118a) (w 0x1ef42d881ff04ae 0x2a42f0803d0326 0xfbc05d888f0156 0x1b1a1f3c3e70012))) (q (q (w 0xf9c2fe43ef817e 0x1a140a9856687cf 0xd742fd84810b1a 0x1ef43ef8213041e) (w 0x195421d87b10f66 0x19bc251868b0b22 0x236c19883330f96 0x12ec19147b1922e)) (q (w 0xa438386b28f67 0x1ec4359c3a1075e 0x21f434047078bc2 0xa21f3c70707ce) (w 0xf9e2fe83e710c6 0x17cc3b7823d0d19 0x1f2c2f1821512a6 0xf9e1f3870e8d03))))))) (q (q (q (q (q (q (w 0x32606480cb09e5 0x1a02383c4ad0645 0x1d417e821d0186 0xc2a061c68f0c32) (w 0x87617d85cd02ae 0xfb63e585e307d9 0x1a062e6815705f5 0x1baa2adc55b1305)) (q (w 0xd418d46eb83a6 0x7fc06681f48637 0x30c424825f0366 0xf4c1eb823f0bc6) (w 0x178430088db0f96 0x1ec60ea82528187 0x30e359837d0185 0x30e06180b50c01))) (q (q (w 0xffa0d4c1ff0351 0x12dc14d843712c6 0x2282087c10f0a26 0x1c1214dc23f0ce2) (w 0x42402c84378976 0x23c28c83f88ce3 0x118607284608d67 0x14da2eec86f0bb9)) (q (w 0x18c2424c4bb00b6 0x8b2178c27505e2 0x34423e81fd00fe 0x33606d80d7019a) (w 0x8b6209841509b9 0x218e476835f07d5 0x1a4a43ec5170199 0x20444446938162)))) (q (q (q (w 0x2b405b8694911f 0x1a4e34986ae9127 0x1a4a44ac78b04f5 0x43e546939126) (w 0x15dc2b787a48f97 0x1d4c05e869c8adf 0x407a858e9133 0x11cc17a86768b1f)) (q (w 0x116c2d242f585de 0x16964a785ba88e7 0x26b22ddc83d0ef5 0x161a33bc4910952) (w 0x64c12e483d841e 0x40e25c8102915b 0x1cf22ddc5bb0efd 0xbd245fc79701ea))) (q (q (w 0x17a43a942f58952 0x230624884bc8bd3 0x116c26e48c590c2 0x41bf48cb8952) (w 0xfde00083f686ff 0xfd21f9c00107e5 0x41c243f58002 0xe1e0008386870b)) (q (w 0xe021c1c0010705 0x440043818002 0xc3e000830e9003 0xc32188c0010621) (w 0x4189430d8002 0x235600088da8627 0x248a3e8c0010fa1 0x410548db8002))))) (q (q (q (q (w 0x16c600085b08417 0x246a345c0010d15 0x434748dd8002 0x15a600085688d1f) (w 0x1712473c001123d 0x400445c58002 0x20ae000882a8013 0xa423eac0010fa9)) (q (w 0x431342918002 0x19fe000867e8c4f 0x1222454c0011151 0x43ef44898002) (w 0x19f6000867c8fbf 0x2072096c0010259 0x448b481d8002 0x2426000890e91fb))) (q (q (w 0x8a2485c001127d 0x434b42298002 0x2436000898a8d2f 0x1172342c0010d09) (w 0x4144445d8002 0xde600083788513 0x5b2249c0010925 0x415f416d8002)) (q (w 0x1a460008690857f 0x179a37bc0010ded 0x42cf45e78002 0x4c600081308b3f) (w 0x1ef21f8c00107e1 0x43b747bd8002 0x243e000891c8edf 0xb8a061c0010185)))) (q (q (q (w 0x41f342e38002 0x1146000845087cf 0x1ba013c001004d 0x41f6406f8002) (w 0xfb630c83848003 0xb12474c02311d1 0x45a009c01d0026 0xfd200dc1850036)) (q (w 0xeb42fd401d9046 0x1c2c00441858752 0x251412f81ff0316 0xbac26643a984c2) (w 0xcc4312865507ea 0x12160478484875b 0x5c2385c12b01fd 0x12ac47f48238236))) (q (q (w 0x1f8624f87e091ff 0x23fa488c5031275 0x1eaa0b0c7d902c2 0x47a47fc13b0e4e) (w 0x208c4b2411f8246 0xadc3e781fa9047 0xeec11083970892 0x80411d825c856f)) (q (w 0x4d409c858901aa 0x5d40b980ed01e6 0x2372079c5ed0b86 0xb0c016417590ae) (w 0xb0e09d88e6805b 0x1f3e15d82b50ba9 0x1112489c109051d 0xffc25244458972)))))) (q (q (q (q (q (w 0x5421682c4894b 0xc29b4117822e 0x245e0b28068885b 0x245246bc1a711ad) (w 0x14fc4a689198b02 0x198c0be8459093e 0x16042bf877a9237 0x1cca48fc673123b)) (q (w 0x1d1c3bb87790b92 0x242e4c5810ee6 0x38407289189247 0x1444436493781ce) (w 0x16043bb491f923e 0x24fe2c08778927b 0x7fc28e85130b91 0xc1c00d82fe9293))) (q (q (w 0x12fc28989490012 0x116c095865c8037 0xc1e0ea891885ff 0x24f24adc6630fc2) (w 0x29649f813b014a 0x24624afc5810e65 0x198c2b188f50fc2 0x150c472830692d7)) (q (w 0x140c1ef8561119e 0x11644ca43078cc6 0x233e4a788bb02fa 0x116448d82ff0a8d) (w 0x233c31882d104f6 0xc1c4a78663006a 0x14344914307923a 0x75448c850d83fe)))) (q (q (q (w 0x15ac28e84d70a92 0xc1c28784bf0a26 0x20dc4728561123e 0x172c49b827504e2) (w 0x198c48e886d0a06 0x116c17f854884eb 0x7641e5836889af 0x24bc26b891903b3)) (q (w 0x140c2b088e504ea 0xc1c287856b04e2 0x198c48e886d123e 0x4e009805e84eb) (w 0x4c06d80d71231 0x9ec0be8459093e 0x9d4318803505a2 0x198c48e893710da))) (q (q (w 0x18e40d64013923e 0x127c2ab84d70cba 0xcec436845902fa 0x24dc33180131176) (w 0x4e00983c9123a 0x256a13ac57b0f3d 0xc1e43684ad05fe 0x24fc02d838f0011)) (q (w 0x11e4441818b058e 0x1f9c01e82c109ba 0x9cc138891d095a 0x4c15a82bb0baa) (w 0xad448e84ad0636 0xda6009827104e6 0x15c02d80d70359 0x127c25683210cba))))) (q (q (q (q (w 0xda413d866310a6 0x6b6009893705a2 0x50c42c82e90011 0x136c16b893f058e) (w 0x127c23c84ad035a 0x22ec2b0823910a6 0x24dc13d83650cc6 0x6b6009836905a2)) (q (w 0x6b4174c5350ad9 0x6b64368013095a 0x36c00480230e09 0x11e413a825310b2) (w 0xd942b0823910a6 0x62400442758cc6 0x24fc0a18859071f 0xc1c4bf81130046))) (q (q (w 0x6b418a831904ea 0x158423c849f0472 0x22ec13d836510a6 0x4c48f84ad126e) (w 0xb44163866306d2 0x23c2089c91d05ae 0x4c48f88bb12aa 0x24dc089866306d2)) (q (w 0x87c10d89188027 0x235c00441138b92 0xf340b282c710b2 0x69c0c1416588f2) (w 0x24016801500a6 0x11e4256885902ca 0x9f402887e6805b 0xe6c1a4835f06fe)))) (q (q (q (w 0x11943238615005a 0x263c4c68143058e 0x11e442386070486 0x24fc1fe8239093a) (w 0xc1c4bf893d0922 0x127c48c894d0ac2 0xd3c33184ad12d6 0xb64368013123a)) (q (w 0x13448b80170641 0xb42a484d901b6 0x24644a68561060e 0x12b41a7896b093e) (w 0x198c009886d123a 0x4c19f891c802f 0x15244a48008805b 0x19740158557034e))) (q (q (w 0x233c22c817d0a1e 0xb400986631176 0x247425f893710da 0xc6a009c02d002e) (w 0x127413d82b50792 0x4c1b189370cc6 0x24740168017095a 0x5c17484dc802f)) (q (w 0x21b448e84ad0026 0x16043a94013805a 0x16043b940178026 0x172411b8008805b) (w 0x7fc09589190fae 0x13742718541093e 0x21b448e84bf0a3a 0xdbc1b340538cc6)))))))) (q (q (q (q (q (q (q (w 0xa2c24c41659176 0x191c2e185910ffa 0x69400480a50c96 0xff400b891d0356) (w 0x60e0c5893f127a 0x314134834d12d9 0xdfc4a080450016 0x18542c887fd02e2)) (q (w 0x29432586470b86 0x12fc436851d0276 0x24fc1fe802d123a 0x2e00b893d0506) (w 0x29603a83050151 0x47431e81370b51 0x109c4a08467018a 0x185c3ed865b0842))) (q (q (w 0x1ca406080a5070a 0x144c0c189190386 0xb448e84bf0a3a 0xa0c1df893f07fa) (w 0x2c0048017127a 0x62c43683b7131e 0x14a016c39b054a 0x127c1f5802d0aae)) (q (w 0xb040ac83b708f2 0x59413782711106 0x247443680130cc6 0xbbc4c3402d926e) (w 0xb4030849106de 0x24dc48e886d0cc6 0x14e2ab83ea805b 0xac24e82430949)))) (q (q (q (w 0xb4287844f0fb2 0x247443680130cc6 0x7fc089402d926e 0x12fc436851d0a82) (w 0x2425484ab0ad6 0x14c052c91d095e 0x12a40098663093e 0x5740524113923a)) (q (w 0x13940c5800a823b 0xb041db898f0226 0xe6c1378271054a 0x2425484ab10da) (w 0x2e48e802d095e 0x157447284d10149 0x24dc48e86631176 0x6cc3f6895e814b))) (q (q (w 0x1274483836d09ca 0x140c29c853d04f6 0x21b433180a509ea 0x12ac49e856b126e) (w 0x12bc00484a9127e 0x2e005891d005a 0x14e416088510ab9 0x247449b886d09ca)) (q (w 0x198c005847910a6 0x198c08e855e814b 0x1ee2089c91d09a6 0x257a08ec0f5037a) (w 0x2409d811d0ea2 0x59649e83fd0316 0x5c602185810d41 0x21b4282853d02c9))))) (q (q (q (q (w 0x11e408984f50cc6 0x12a449f80a50016 0x15ac48e84ab095e 0x5c400b400b805a) (w 0x136c26a82bc805b 0x187c331886d123a 0x23b2052c9370016 0x12841a0835f00c2)) (q (w 0x187c48e80130cc6 0x7ca089c9370016 0xff427686650b2a 0x24fc1a4823909ea) (w 0x1c41e684bd0aba 0xd1417b82ed126e 0x596331891d0026 0x1a0411a813b127d))) (q (q (w 0x5a448e86630472 0x24f4459816482e3 0x44c1a282f70b36 0x24744368013014a) (w 0x2c15d89370c3e 0x1d0c3fc83fe814b 0x6942ed89188307 0x247443686630346)) (q (w 0x137c29c854c8357 0x44c1a282f70356 0xaec0528009095e 0x247449b800b0c3e) (w 0x2e009866310da 0xe42052c077114d 0x1c7429f411383fe 0x158c46881708357)))) (q (q (q (w 0x24fc49e849d0276 0x106c255840111da 0xf3416380130ada 0x51428f41ad8cc6) (w 0x140c12987e102ba 0x198c2ae88f50ac6 0x6b400441c38026 0x26c40e1856b095e)) (q (w 0x6b63318013079a 0x2a416283430181 0x17dc0178023002a 0x88448c80d90112) (w 0x14140ff85c908e6 0x12bc29f85470012 0x12fc2b584ab0952 0x6b445d84590a3a))) (q (q (w 0x56331800b126e 0x15220e1c02d0925 0x2c331894d0fea 0x263c0e1893c83e7) (w 0x242a383910a1e 0x116400581a50256 0x4720e1c18b123a 0x1fec09d893d07fa)) (q (w 0x2400583ff127e 0x13bc305830e823b 0x209c1fd82c704eb 0xb427a811d0b9a) (w 0x5740aa80090abe 0x6f40e189190346 0x257c19283430316 0x541de8159135a)))))) (q (q (q (q (q (w 0x6b445d845903e6 0xd244368663126e 0x45c0c4428b923a 0x6c004830509b6) (w 0x14340a185c91232 0x15242b5851303fe 0x6e2ab893b0a7e 0x1164145849f0922)) (q (w 0x147449b81ad1176 0x2c331834910da 0x6a08bc91d097e 0x116428e84bf093e) (w 0x6e331886d0016 0x68c2af84f50239 0x62c0e1891902ba 0x26b44af83250686))) (q (q (w 0x7cc00a83bd02b2 0x6b445d84590036 0x198c436891d126e 0x12a40c1846e802b) (w 0x21b448e80150922 0xfec13a40158cc6 0x173427a81bd005a 0x68c0aa855f0012)) (q (w 0x257c0e1891902ba 0x7cc1de83250686 0x1244254802b0cee 0x24dc0d688bb08b2) (w 0xb1c331886d123a 0x6b41f082d9002a 0x4c331891d10da 0x1ec42a44015802a)))) (q (q (q (w 0x9ec45d85030ac2 0x198c49b886d0016 0x14fc28883528037 0x6c138886d0016) (w 0xb6331849f093a 0x24f44af89070011 0x14444d38473046e 0x13d428280531232)) (q (w 0xffc00d8271005a 0x11e4436800b0026 0x124449f849d093e 0x6f4343401b8cc6) (w 0xff44af898f0506 0x9ec49e83bd06a2 0x10e422c844f09a2 0x1274248893f0036))) (q (q (w 0x24dc4368117123a 0x5c200dc0150cc6 0x2427686650b2a 0x14bc49f823707fa) (w 0x1534038856309ea 0x20dc45d88b3127a 0x24dc4368459089e 0x594004402d8cc6)) (q (w 0x24f427284df095e 0x158c0b1815d1166 0x21b413783e10fa6 0x23411240538cc6) (w 0xfac1cb85470082 0x137c33b82b30ad6 0x4c2b1815d09ca 0x9c406e81f30016))))) (q (q (q (q (w 0x21b43318053106e 0x1caa005c3c7126e 0xb40f9800b078e 0x247408b80150036) (w 0xa8a005c66310da 0x22ac1ff40138936 0x5628784ab126a 0x5a00dc5d90a91)) (q (w 0x195c1fa400b8016 0x1c640d885eb0c52 0x1a743a988990346 0x5140b1859b064a) (w 0x2c43c849f02c2 0x141400a84ab1222 0x143c29d81ff1276 0x1274127883e802f))) (q (q (w 0x5843ec88df0006 0x105c2828017006a 0x5e49d8911002a 0x255c46e87e50c6d) (w 0x2f4094402d8016 0xff401681a7000a 0xc4808783122a 0x127c0ff82ff0a0a)) (q (w 0x151c29f818b08f2 0x2c32e802b09ba 0x1192015c4ad045a 0x16443f284210ca6) (w 0x1e0c1fe868b11ba 0x11e424f84911202 0x116c21c84ad0016 0x2ec48a402d8056)))) (q (q (q (w 0x7fc11082630d82 0x108c07a81e108fa 0x1f2c34585e30b22 0xc21c800b12ae) (w 0x2f448a403587fa 0x188c11b803480a7 0xc48287830b9a 0x116c11684bf11be)) (q (w 0xb4270818b0056 0x233c2b14035895a 0xb425680350fc2 0x150c0ea88cc805b) (w 0xac22c802d0a0a 0x19fa015c4ad045a 0x1784311881f01ea 0x9ec28184d6805b))) (q (q (w 0x12b4116805f0006 0x14dc0168008806b 0x2c190827d006a 0xac28886cf0a26) (w 0xde2016c491095a 0x178440f80050322 0x15c02880090016 0x144c016803d00b6)) (q (w 0x36c016c0170056 0x22ec0ec88cc806b 0xd4457892704f6 0x1b3c116802d0a0a) (w 0x12b400b802b0a22 0xd60be8836805b 0x1b3c01a849f0059 0x8b400b802b0a22))))))) (q (q (w 0x122448a402b895a 0x1222016c325093e 0x19d436d4035864a 0x1f2c44b405f8016) (w 0x113208bc00b01b7 0x62c00e411d882e 0x228c1e78239017a 0x211c3ba88610d46)) (w 0xcec45d401d8016 0x12b4192833f003a 0x2c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76472675234545006165819424),(1,1026919682631073927),(2,9664774160),(4,1425454),(5,129),(6,123617129618052972596756514),(9,589328374297665096689170874510),(10,9335174030110903435433),(11,9335174030110903435342),(13,626472924513770026206316077240),(14,9335137999664482222160),(19,38690090848694061414940704),(20,1753174),(21,76473745654660274069299278),(22,5132046388459374532481045641265184),(23,9076834012796386721935),(26,941322697374924832),(27,1441220603389673489),(28,1085496717980811438),(32,9076825023191331684505),(41,810742502201237521),(47,175928303353888),(48,9335137998015148269772),(49,12282159190),(53,15503655095),(55,4722911480553876881456),(56,132506923581645),(57,786493),(66,15975601026243404103727),(72,1035927976296177703),(74,136354006221005),(75,75264709154593298808848550),(76,1112517762566373518),(77,9335169526511544508630),(79,72846267097939447437975686),(80,1085498363892015185),(81,127007553347719),(82,1396163716999208985),(97,8486326506314072531041),(100,24830951459),(102,136355952124038),(103,1400966),(104,1466502),(105,1859718),(106,14905419600110310195234),(107,1384582),(108,1417350),(109,70372771168288),(116,194620672491619),(120,1117020815256895700),(121,71947061667895796197190565478015320078),(124,10846928735012546469894),(125,10847144907794660253719),(126,136905372819639),(127,1107986675685253289),(129,9187586561224450891945),(130,1107989424531497126),(131,1107986675685294119),(135,1121523314701295751),(136,100067437764751),(137,1121514518809747513),(138,1035937327380496551),(139,4026990624),(142,9335174032310597722319),(143,297137347494716231541116469282),(148,70372502667296),(150,68727597662268),(151,97315369451552),(152,62126433886240),(158,9187586561773535141945),(159,626472924366146514227314466984),(160,307042983687456028022492430370),(161,15704883371),(162,9187564047073665196177),(165,3367548648892260790728930442054176270729756678),(167,307039356319737415769300418588),(172,9187564047075276095689),(173,1067478468093370536),(176,1139543211708653775),(179,8707655931444491026493),(182,130845172359183),(186,3121280),(189,819754099772031030),(190,1121528814205788361),(191,1040432681274695830),(194,123314123386405014953541657),(202,12322888959833724805134),(204,7140032177226189344142080374136864),(208,4103505916690493054526937070523963172245274690),(212,824256598410469415),(213,616568497505072731240250622158),(216,11806492698715896414225),(218,247607957162471252242194317318),(219,129207180632271),(221,1396146123604934675),(224,1474739),(226,1657386792259280913),(228,112443752373287389384835154),(232,1085496717980590253),(237,247614002861602096447494873094),(242,2089335797133173826439968242941962),(247,13577312604388730871887),(248,1711436585998450748),(261,4722911466257004249113),(268,13429788193594314154028),(270,9335169526511544582318),(275,9335174032858675601589),(276,576519580202450991),(277,14351864145614343323654),(278,132507124932816),(283,16510754991),(289,1121521666105204940),(291,1121531559494459481),(293,15089999657227509891106),(295,1121523315976560841),(310,14794739153262386675778),(319,1630361895557636173),(322,103375480398456633684475911),(323,1121523865061097589),(324,576487143736950822),(326,626472924587570522097203314897),(327,932341341542989959),(328,8389017642),(330,96218006077575),(331,9076838534540707881110),(333,576487143401299985),(334,96218006102151),(335,936862535235256395),(336,74357424381469331744735432),(341,891425031574052344718489354278),(347,616568497357498778098670444694),(348,109412682498185),(351,8590426154),(353,70375925235759),(357,1080977169931051089),(358,1071985919098699950),(359,16712081639),(361,9335124487216131858637),(369,576491541783379985),(376,130306893594829),(378,1085496717645291693),(381,9335137998015013699756),(382,12282159128),(385,626472924587435387716881522840),(388,10268844167),(389,1139547061341356205),(390,1504246261309063238),(391,1504246261309063182),(392,1504246261309030414),(393,1504245711217672206),(395,307042076882487431396084695084),(407,927820695659610193),(411,11806425144171730042905),(412,1071952930192801934),(414,129207784562862),(439,626472924403076050965243756749),(441,9335169526511208620205),(443,136351656902713),(444,4722830383871055749134),(446,14429905030),(447,1540279456911474758),(448,12617969311018801217558),(449,1540279456911474710),(450,1540279456911376406),(451,1540278906820018198),(452,136349643120668),(453,1085497268072161425),(455,1071950180943773742),(460,69521167673662056447795350),(468,96722588789161495926112288),(470,124524082295749764014538784),(472,2434136767347830231678982132613144),(474,1026940026482163865),(476,15503646895),(478,16712057015),(480,74357719596934552620556423),(482,100616052613262),(494,203426094538802),(497,114363102445743),(498,12987052816778052313120),(499,74962256289190918019350625),(501,8634067136076064604364),(502,1932092624492609558),(503,1080952430986657816),(504,623996742056120819229735452728),(505,12987084341976316444704),(506,12987084341976316379168),(507,12987084341976047943712),(508,1107986125392363655),(511,1917155),(513,1139547061341618381),(514,123324084749819051956928562),(526,1139543212648366256),(532,4990062092083231716626004968849575),(533,136355885293748),(534,71939498793112199188775054),(535,113810192122001),(538,4036603679599397980529884248872991224387403810),(539,1053956124003582094),(546,16711999663),(547,136905372819671),(548,1121523865061097655),(549,13282196222757367775272),(552,4722875442959758254112),(553,792356585258722914493660520480),(555,277331515939561726010775109666),(558,576519583088328746),(559,614091106047893552814687387848),(560,1071985919300223150),(566,96216864792609),(569,1121528812863414441),(570,118209782218897),(574,135252279746694),(575,1368215),(576,15089945614031377539106),(578,9076770979996004442247),(579,2535581007851665260734022372622370),(580,576514084792041504),(581,123314123386407213708361757),(582,11142297321521979711530),(583,1121531562716495929),(586,1035927977034801206),(592,1085492868750647441),(593,1693423836756484184),(595,1071953480082710663),(606,1139540463399272636),(608,9150404798711757217846),(609,14020102025498287898653),(611,75264709168105197135134887),(612,123315045737123898500644930),(632,76171514195260712118837428),(636,1076461478293586070),(637,74357719524866509396623495),(638,120960642048205),(640,112443752373287389384572978),(643,130307833077937),(644,59822521210098784730603259450071048264),(645,12987016787981905813536),(657,16712032487),(661,127008090284167),(664,609138438827357851027225297031),(667,130853628919942),(669,9187586566722344911032),(678,1139544862318362829),(679,1441220608355901472),(685,76473450493250893776396464),(690,810742502202146832),(691,13577348635934797389872),(692,3473536),(695,138554572284025),(705,71939572733228475556675718),(706,13577348635934797389871),(707,14315123789751604543522),(708,14942159955973048975366),(709,15089733908562725388294),(710,15089887040847405711394),(711,4722830383870988599310),(712,3449191),(713,936862535705477262),(714,3547451),(715,1121531561641844793),(716,14315123789751940145186),(717,1121528814205984944),(718,3318031),(719,544997681010171936),(720,3547417),(721,9664471073),(722,75264709168105197135397064),(723,1139544862318485692),(725,14647165183078376472610),(726,14794739135668052885538),(727,14499591248083033849922),(728,3539072),(729,229255959691314),(730,3186983),(731,108202698242195238399959087),(732,1071985919098740906),(733,1135039063197065312),(734,1108003719927357575),(735,13208332681419566997542),(736,1117005969499996217),(737,3547439),(738,55497419007051623021921723318199173186),(739,9150404814659709632569),(741,1139544862318485724),(742,1139543212648317098),(743,3547447),(744,614054529363309102598229131288),(745,3350841),(747,113813011087535),(750,1414268828640493615),(751,13825065021),(752,15436136550),(754,13429788193594314203180),(755,6509953053),(756,13825064993),(758,3547457),(759,503638508511075218679651362702857299361826),(760,131953073455153),(761,1441222253059768345),(762,1441253594174324765),(763,135252212498582),(764,14942313105852063088706),(765,15052993570294320398402),(766,16107225200),(767,14905419600110645796898),(768,1097756),(769,594245071879327059109264850984),(770,15503646855),(771,1121521666105114777),(772,2596428235152164041324071425015822),(774,3481935),(775,3514703),(776,131951059410991),(777,3383639),(780,3514711),(782,1026919682966642856),(783,125359158403281),(784,9298280544712934490313),(785,15704572010),(787,563012083009781840),(788,3514721),(789,175930249510960),(791,1117021358501781547),(792,120960642089162),(794,8855473044873370263623),(795,1630362445917470767),(796,114363102478511),(797,132502896590993),(801,9150512885652569923662),(802,936862535503896711),(804,69521167552049472674644102),(812,129206576603278),(813,3481963),(815,14020088508102268911676),(816,1630433364417462346),(822,1026919683100868776),(824,1053956124540526727),(825,16510755023),(826,1441222253261094941),(827,1139543212648112304),(829,1044962122311065775),(830,576529479565672540),(831,576519583088295974),(832,9335137998015013822638),(833,117657945710681),(834,70372771102752),(836,15200693646216236204092),(837,3440768),(838,2454431560583041301546289728946210),(839,3506304),(840,7140022261010161706786314215194656),(841,10201727009),(843,563012083009585200),(844,136349643120727),(847,9298275989428407902297),(857,118209782341767),(858,69520872399639044158505094),(862,1135020362305347662),(872,10268893238),(876,9298122867041077305433),(885,139102986346675),(886,8781546491630270398599),(888,1085498367650955313),(890,16510705839),(891,7140022271288023457899419850735648),(892,136353804386393),(894,7896134288640320413774),(896,76473671750585440714416270),(898,1071985365920039054),(899,1085481323207377038),(901,1107986125526786217),(903,16644096120),(905,1135006073687965820),(906,1108020210857074838),(909,8486186877131357364311),(910,74357535124984718876623054),(911,1112503471062958255),(912,1107986675685294246),(913,1121531562515153048),(914,8855364996965891448886),(915,175930249445408),(920,14362787926),(929,16712130787),(945,1135035757279698987),(946,9076834021593083920534),(949,1026919682631073959),(950,8855401009271242760281),(951,576527279736946744),(961,1035926881885814886),(969,9298276004824792498293),(980,9113623928597871190151),(981,13429788191944845393964),(982,135805188907062),(983,9113511280876987007001),(985,932356186829086862),(986,1441222257891803168),(987,1071970524325290126),(989,1117019159009239136),(990,4722911480553876947000),(991,74357424237336549469307048),(992,3449209),(993,36574175471422334178689049),(994,1071985919098699910),(995,9298086833844199858257),(996,100616052547719),(997,3383424),(998,9076766473647597731975),(999,129207180583113),(1000,68727597629496),(1002,576514084523606048),(1004,1121528814205984976),(1005,3481959),(1006,1441205211099496473),(1007,544999334170386520),(1009,977399328853983289),(1010,3416427),(1012,170428060852262),(1013,76473745677191467822153941),(1015,1026937277300465809),(1016,2515288693821595256373964144181282),(1017,75264524642109965081100456),(1019,16107044925),(1022,1360145914559586318),(1023,911162559004888571988586995760),(1024,124523824041332732282142752),(1025,1396182408629731366),(1026,1071952929991278631),(1027,7626978365444732941555844298047513),(1028,1040450275608510671),(1029,1053942371987087403),(1030,113811735707783),(1031,13577312604388663763017),(1032,9298240006267967496396),(1033,111607544397852),(1034,1121523864993988761),(1035,277331515939597768003812868140),(1036,9335137999664885547210),(1037,9150512881256066572303),(1038,66524144861216),(1039,12214911030),(1040,8781618566818642124935),(1041,411078048925822023393198867443441444667426),(1042,3449143),(1043,129758144315562),(1044,3416379),(1045,8389001248),(1046,16912531580),(1047,1097824),(1048,6774919088359350094986369808326673),(1049,3481903),(1050,3449203),(1051,9335174027361922941128),(1052,100949106403997718168330257),(1053,72846562344923268971364496),(1054,117270269065076169429549090),(1056,13355924640160543039530),(1057,8781582535820787892366),(1058,968375087236792470),(1060,13892968582),(1061,8781704118167319969958),(1062,7748456752161313529945),(1063,9076838516396282732694),(1065,139104060383445),(1066,1117010367546597430),(1067,3416445),(1069,136351656443961),(1070,963869287847886934),(1071,14315123807345938333762),(1072,16980418748),(1073,8634067137725466263756),(1074,16510476463),(1075,9076834012796386721926),(1076,21072674871),(1077,106390194929469984248299552),(1079,2064445),(1080,1139541563380875469),(1081,15435874365),(1082,1612347497450889254),(1083,9150548929847785488473),(1084,927840490828922958),(1085,128649773473888),(1086,136354945491078),(1087,1360149213027319846),(1088,136905708314808),(1089,1085498366644265136),(1090,72544330804451768110547086),(1091,3481969),(1092,96217536315537),(1093,120960642089035),(1094,74660061754809654990733456),(1095,118209245290641),(1096,120960843423946),(1097,9663946777),(1098,1080980472493310064),(1100,113259361976353),(1101,1085498363892047977),(1102,135252279746735),(1103,9335151511563212128460),(1104,1441222252724199441),(1105,132507124932784),(1106,9298194954321929101383),(1107,170428060852246),(1108,70376529608786),(1110,11806492730052850417711),(1111,132505044328583),(1112,136905774252086),(1113,1884387),(1114,1071957328373407886),(1115,828762948831068310),(1116,13892706350),(1117,139103523545288),(1118,9187586561773535690869),(1119,8855473083357954695207),(1120,9335137998015148130492),(1121,828762947891413043),(1122,1139543212648104124),(1123,1666400589724663858),(1124,135252212498567),(1125,9187564045975697359017),(1126,1139544861445783740),(1129,6442721305),(1130,576514084792107040),(1132,7933036814230610911367),(1133,576491542320398358),(1134,3408000),(1135,124806650757288),(1136,11806492734450561318944),(1137,13872496542763753201720),(1139,8590344234),(1140,1107994922089635975),(1141,18777373921608059924081185396179214370),(1143,136905372393647),(1144,1139536064144818376),(1145,8892393620597372199057),(1146,139104060407989),(1147,13356005721448725102666),(1148,9335165011363018154126),(1149,8781618567368733237383),(1150,544988887132012576),(1151,7383589410300383383489207360380960),(1153,1121530463204991160),(1156,544988887400448032),(1157,28455182449),(1158,68727060422688),(1159,4722929486155286315037),(1161,932345739925078151),(1168,71939720136026685193904263),(1170,1396172513092231215),(1171,1071971074416656519),(1172,15906521293),(1173,9076766475296865173639),(1174,1630433370859986986),(1175,71939572733229025648525512),(1176,74357424237336549335089320),(1177,13208413754460270772294),(1180,74357719596934552620490887),(1184,7302553858654636807934968194465862),(1185,576493740873826336),(1186,11806492730052850343968),(1187,1139544862318100653),(1189,100949475365906288218857546),(1192,122408351372412926619615298),(1193,1441218407722090521),(1196,17780452892580513814275791073520713762),(1198,941366128016760879),(1200,113811735707744),(1201,16510705871),(1202,411078048925814595148352666896638757109794),(1203,1914089222441812010),(1204,203426093613138),(1207,15973802167),(1208,16175128759),(1210,2271889873848535090615370251567138),(1212,8781582524825738797191),(1213,129206509420686),(1214,1071985917890781319),(1215,1121530463808970936),(1218,10884029392041627942946),(1220,626472924366164552817562976456),(1224,8590426167),(1225,8590426162),(1228,21073207351),(1229,1360113478899441702),(1231,1139543212648169648),(1232,1139547061006074073),(1238,1085498367919333552),(1240,9335137999114122969294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb20b1c11d0ac1 0x2c06b800500a6 0x45a016c49f067e 0xc0b2c2230d26) (w 0x8e4192801d005a 0x58c00d81d503fe 0x12b408e855d093e 0x4a016c161067e)) (q (w 0x14cc2ae849f09b6 0x47400d81d50ada 0x592009c4ad00b6 0xb8a0b0c1ff0472) (w 0x2c001800500a6 0x7fc0ea849f02c2 0x2408e801b0aba 0xb41e781630026))) (q (q (w 0xcfc19284ad003a 0x2dc17140138056 0x7628982268037 0x2b44a3823901b5) (w 0x7fc11086bb0dae 0x7443c85130a86 0x6c34e402b88e6 0x12a40e881450e32)) (q (w 0x63c0778288805b 0x18dc23582e10282 0x14e46e87e50276 0x51436b88930ce9) (w 0x6e40298719095e 0xb43ad83fd09de 0x1f2c34585e3106a 0x51c37984bf0a96)))) (q (q (q (w 0xac27a85031166 0x11cc00e88790eb2 0xbd40ab8562805b 0x1c6205bc49f0b9a) (w 0x1d6c1fe8053046e 0x112422c827b016e 0x152c01681ff041a 0x1d643ab86f3097e)) (q (w 0x22cc28181470a26 0x7443c800b0056 0xb600b801308e6 0x1a2c2c881070845) (w 0x9ec05b875b07fa 0x884224843908b2 0x1d643ab802d0d76 0x11cc00e88790a26))) (q (q (w 0x5c01588b30a06 0x1572015c0130016 0x17d42a4402d9362 0x22ec22c86d70bd2) (w 0x13cc27a8349005a 0x20d43ab81bd09de 0x1cbc3e585e30d16 0xae00580130056)) (q (w 0x7fc19286f10251 0x1d4c2f485490912 0x2c1e788bb08b2 0xd2016c0130eae) (w 0xd60ac87530bd2 0x4c3ac83fd0055 0xb42e5402b802e 0x4c015875b0952))))) (q (q (q (q (w 0xbbc01a827a805b 0xd63ab800b079e 0x12840c588990d09 0x21e422d88cb083a) (w 0xd42b1823902ae 0x11bc01685050a06 0x124400587570b9a 0x4c015875b0952)) (q (w 0x1952009c0171166 0x1aea00bc4cf0f96 0xa04210402b842a 0x4a444387fe805b) (w 0x18641c340358ad2 0x2de005868e80a7 0x2372083c1930251 0x2c342411d8b66))) (q (q (w 0xcfc25684e0828b 0x58e32d856882c3 0x11ec2b887cb0d11 0x5c63e5862482cb) (w 0x41a0c1c00b06f1 0xcac1fb41078afe 0x70e00587ca835b 0x25d20e8c2390289)) (q (w 0x77c15541d58242 0x78610380da83b3 0x44621981110641 0x15520f9c0510641) (w 0xe7c2fd417582ea 0x19bc4034223873a 0x15ac42142258bc6 0x7c010832300b6)))) (q (q (q (w 0xa6a00fc05b0ad6 0x1b4c033869b0016 0x61c099818b0cb2 0x7c054856b051e) (w 0x8c4bd422780b6 0x1222113c05b044e 0x23d211bc57307b2 0x23e40bd89210a0e)) (q (w 0x4062b587050202 0x4043a082370e65 0x1c7c1e483250da6 0x15ac38280230646) (w 0x16c00f80a90156 0x51200fc81f044e 0x5ee0588101847e 0x89e14183ed0d1d))) (q (q (w 0x2da137c2490259 0xff42e242758c32 0x67c2c8860f1282 0x18f4450868b0d1e) (w 0x189443583d70b5e 0x1a6c19687cb0bc6 0x1adc14180bf0da6 0xe741cf83a10e72)) (q (w 0x1cb439a87ad0f5e 0x1ccc005801f0e5e 0x2ac3ea82818156 0x1cbc399800b065a) (w 0x267c0a1428b803e 0x62c19288f90c76 0x1f543a083cf0e7a 0x243c46a84510bce)))))) (q (q (q (q (q (w 0xa2c34d804f0da6 0x7c39780ab0502 0x1cf20a1c7330016 0x129c3d781a708a2) (w 0x1b4c40f86b7015e 0x15ac02780a90da2 0x1ccc005801f0e5e 0xa2e00587d48503)) (q (w 0x50c140869b065a 0xa3e399801f0e5e 0xa6e39980b30da5 0x1adc151c29d103d) (w 0x1a6c14d828f0f5e 0x50e0a187330502 0xfdc19682810d35 0x2c00f872f015e))) (q (q (w 0x1ccc15186b70f5e 0x2c36987cb0c4a 0x1adc11f89528503 0x66c006428f817e) (w 0x122c4508675032e 0xa3c34d832d07ea 0x1f2c2f1862507ca 0x2c377872d0e6a)) (q (w 0x22c439f87330156 0x50c140801f0e5e 0x9040ba400d8da6 0x65c0cd883c803f) (w 0x44a0a1c26104be 0x145c42741138692 0x58e0b1846a82eb 0x6ba0cdc00b0251)))) (q (q (q (w 0x115a0d7c0d901ae 0x143c29d428185d6 0xa6e0de88e6851f 0x4a151c5710d1d) (w 0x12cc3db42ab80c2 0x145414b42b385ae 0xaee16a8826852f 0x1dda15ec32b0d2d)) (q (w 0xbcc01d42c190f6 0x25e25580968077 0x2da162c76d0ef5 0xcbc3bd42d587da) (w 0x88439142cb8596 0xf0a16cc5131102 0x25fc14783651106 0x1dc1c242e98956))) (q (q (w 0x16c45a42ed8746 0x140c46642ef8976 0xe841f942f384e2 0xbfe1d083f685eb) (w 0x56a081c50f0205 0x1464242415b882a 0xc1e1f08402860b 0x251218ac5750f69)) (q (w 0x9e417943198afe 0x6b62be81ac84f3 0xbc2061c5790185 0x15f41d642f185f2) (w 0xbe6116845e85e7 0x75218dc8610979 0x15cc48741d58816 0x1be2bb806e865f))))) (q (q (q (q (w 0x44219dc57f0751 0x16040134111896e 0xade28c82b6804f 0xfc21a0c14d11fd) (w 0x15ec00043458ade 0x98600582608003 0x7a1a7c5770f79 0x86c09f401f8aea)) (q (w 0xd8e2be8450827f 0xd1215bc087056d 0x6340ea43458a3a 0xd9e0c886a083ab) (w 0xda63ea87c711a9 0x1e8a1b6c6eb0cd9 0x1e8a1bcc73d040e 0x5c437b438786c6))) (q (q (w 0x1d7c32187c28723 0xea63ac875d0d76 0xdfa0b8c00b02e1 0x56c23b43ad8506) (w 0x18d43ae415b88de 0x3ac07a838e877f 0x2c4350438f8ad6 0x17121e1c5a30db6)) (q (w 0x99e18682df04ce 0x1322186c5f10d09 0xf361f983f70652 0x14640ff808d03f1) (w 0xfc627b816487db 0x1e7a200c43b0c11 0x1d6a201c73b11c2 0x6440bd441b8276)))) (q (q (q (w 0x10ce09d82be883b 0x1df2224c1930999 0x1df21c3c75f070e 0x2f4355444d816a) (w 0x266c2c344518efa 0x116e10082030b32 0x117e09c80450b1d 0x11920ddc0790375)) (q (w 0x108a16ec2dd05ce 0x19f208dc1230236 0x2d435f44778ae6 0x125439d44858d5e) (w 0x12561d087d48927 0x9ea24cc13b0919 0x16c20dbc1b70f9e 0xa74067449b8016))) (q (q (w 0x183c18944a58c76 0x166c09287f28627 0x15ac2dc4125812e 0xcb405c87d4894f) (w 0x12f6055880c8173 0xf0625b85170781 0x119c00481331225 0x1dec3bc82c10892)) (q (w 0xffc1e0800b0b76 0x249c32284f88783 0x8618e802109a3 0x66010801909a1) (w 0x1da43cc82ff0eed 0x7fc2f881288043 0xce416c800285ff 0x1c2c25d80590212))))))) (q (q (q (q (q (q (w 0x16408481870a26 0x23a44bd40038976 0x1c1428980030436 0xe02c81090976) (w 0x36c09481930fed 0x86e0ff80090016 0x232416cc715098d 0xc10d85130112)) (q (w 0xce625683bc8437 0x1a8a171c2e30d41 0xb4413d8895066a 0x144c49583250032) (w 0x86c18283b7011e 0x2c3ea810f0672 0xce410d83050736 0x5a400582ff021e))) (q (q (w 0x164c44a40198672 0x4a43ea8193064a 0xa64495839b076e 0x144c0058305011e) (w 0x86c00c804d0672 0x59a17fc10f0672 0x59e131825f0316 0x13e217fc1ff05fd)) (q (w 0x144c047853105b2 0x86c0268339021e 0xbfc2898880809b 0x43c00c82ff009a) (w 0x19419040198672 0x23c14c8885004a 0x4240c38003060a 0xe19c84bb00b2)))) (q (q (q (w 0x24ac3f782d111b1 0xc14121808f0a26 0xc00480190eea 0x13d42b083c0804b) (w 0x22a411c86550cb6 0x1f2c2b483250c3e 0xb4418e83fd061a 0x2c44284b30ef2)) (q (w 0xa6408787770672 0x643ba83050486 0x1f341a480030012 0x15c012808f0a26) (w 0x12f408783390436 0x6625d89788007 0x25f2012c08f0f99 0x131400f404d8966))) (q (q (w 0x23f2032c82b0912 0x180201ac193006a 0x20c1fc410f8112 0x1dac46f80968437) (w 0x20b448685fc812f 0xb6638d877685a3 0xa4217fc5130e1d 0x196c23d846709d2)) (q (w 0xc3612081651216 0xb9418682af12b1 0x18ac34b84cb0406 0x16c42f6890b110e) (w 0x7c120816506ba 0x844094401f88f6 0xb9c3f84129831e 0xc3633b88c08423))))) (q (q (q (q (w 0x7e6110851303f1 0xd8c19583750621 0x73e0e781748623 0x92c0b281cd01b5) (w 0x92c0f040db8902 0x37c071836c83c3 0x20c08488b703ea 0x12d416b88208107)) (q (w 0xc76005876e8497 0x1ff216ac3a505a9 0x12bc00443398c22 0xafc12c828886db) (w 0xede2878430874b 0xa7a1bdc37b0e61 0x26b418d429f84fa 0x143c21483b68637))) (q (q (w 0x10a641a85ee8783 0x1212104c209090d 0x2c456407780ee 0x5e0058016890f) (w 0x972131c00b04c5 0x2c1fb425d8016 0xfce00583f287ef 0x149a25ec00b0a59)) (q (w 0x2c29444c78016 0x133600584cc89a3 0x1542265c00b0995 0x2c1fa44d38016) (w 0x1356005855287eb 0x133a12fc00b04bd 0x2c46a44cf8016 0x136600588da89af)))) (q (q (q (w 0x1a2a105c00b0415 0x2c46e44dd8016 0x1386005856889bf 0x2282274c00b0be5) (w 0x2c33f44f98016 0x143600588a88a0f 0x264a244c00b0911 0x2c114451f8016)) (q (w 0x1176005845c8453 0x128a144c00b0511 0x2c0d844a38016 0xafe00582be8363) (w 0x1a420ccc00b0331 0x2c4c845278016 0x130e00584c28a53 0x3ca1f3c00b07cd))) (q (q (w 0x2c00d40f38016 0xa6e005829a8037 0x114a296c00b0ce9 0x2c0a144538016) (w 0x89e00582268287 0xbd20b1c00b02c5 0x2c1b442f58016 0x476005811c86d3)) (q (w 0x10021c8c00b0721 0x2c16144018016 0xf3600583cc8587 0x117a201c00b0805) (w 0x2c097445f8016 0x4a60058128825f 0xb8a219c00b0865 0x2c01042e38016)))))) (q (q (q (q (q (w 0x19600580648043 0xd200fc00b003d 0x2c22440358016 0x59e00581668893) (w 0x250a05cc00b0171 0x2c06d452f8016 0x78600581e081b7 0xe9224ac00b0929)) (q (w 0x534246400b8016 0x17e431f80d50896 0x112426782eb0562 0x1d3c38688871066) (w 0x7020a6c1930f1a 0x1eec0e2401d803a 0xbae1cd8544838b 0x259a1d2c1bd09b1))) (q (q (w 0x126a224c4e107fa 0x141c370444b8b86 0x10ec43a45318dc6 0x101624084048a67) (w 0x23aa09fc0df027d 0xf3c26b45358666 0x14ee0de82c28a73 0x1cf2057c0af065d)) (q (w 0x8fc098853f860e 0x8340c681408a83 0x45c2f381290892 0x12fc24e81250e72) (w 0x1cec16d823f0dde 0x202c05a854107fe 0x14ba2a2c7410012 0x1adc2a2873d0326)))) (q (q (q (w 0x2d42a083bb0a22 0x202c3a086d3047e 0xaea297c7330012 0x23d42b1825302ae) (w 0x1ccc05a8539092e 0x1d04369839b0a5e 0xf4c29a853e82af 0x179c26b828b041e)) (q (w 0x1bbc39a873f022e 0x2d411f839b0e5a 0x12bc1b742bb8da6 0x83429a83250e7a) (w 0x1cd408b85e70516 0x8fc1cd872d0dde 0x1b4c1e983cf016a 0x135c15d83bb0d6e))) (q (q (w 0x1ccc369839b016a 0x45a0abc74102ae 0xed43998377016a 0x1b4c11f87370486) (w 0xe6c05a832e8577 0x1ccc15d81570da6 0xaee1b1873c82af 0x18c21dac3d904dd)) (q (w 0x139c1bf44979122 0x10e424584c7054e 0x62c0a484e30b1a 0xb1c130846908ca) (w 0xd7c2b088f10472 0x19bc192827106ca 0x196c05b86190386 0x4107821309c2))))) (q (q (q (q (w 0x124a0a4c3cf0736 0xad444184650222 0x18c413d80f1058e 0x196c43184ad0292) (w 0xffc24d84e10bda 0x268404d84790e76 0x1bbc39a873f012a 0x55c39887370e5a)) (q (w 0xfdc19286d3079e 0x124c33040958736 0x9ec163824f02b2 0x12b427e87370c62) (w 0x124a04dc3ff0e76 0x11940ff818b05d2 0x11e408b8261058e 0xd7c429823911e2))) (q (q (w 0x196c04d827104f2 0x1cec0e184e10bc6 0x1cdc27e81b70c0e 0x124c284409b82ae) (w 0xbc42c887d90e72 0x1cc439a886309ba 0x1cbc28e873d02ae 0x184254836e81e3)) (q (w 0x17e431f80f080c3 0x1cd404d872f0652 0x1841e983d70e5a 0xfdc192873d012a) (w 0x1cdc1e786d30736 0x13140e8856280c3 0x124c163846508f2 0x2624138824f0c62)))) (q (q (q (w 0x1cec27e84bf0e6e 0x256270865b07fe 0x14d42c6824d0289 0x1cfc0138213041e) (w 0x122c27e81b7012a 0x1840d683330e5e 0x1cb4377873507ee 0xf3c0ab839b0e6e)) (q (w 0x1860b886d307a6 0x25634d8309103d 0x18636980b500c1 0x1b4c1cd80b509ad) (w 0x252030c73300c2 0x2bc19786b70166 0x1d04369839b0e66 0x70c2f1406180c2))) (q (q (w 0x2d4399409584ba 0xa34272409b8da6 0x22ec2ad84590ad6 0x251c0ae849f01ca) (w 0x151c0ff8166815f 0x13942b5861d02be 0x38c244832502b2 0x17b422c80e501ba)) (q (w 0x123c09740b38936 0x127c0ac84e50ad6 0x10c0c140dd88b2 0x38e0c581a30012) (w 0x151c00481ff0361 0x38c18d888d095e 0x1ddc06e84a10d42 0xf841ef80130166)))))))) (q (q (q (q (q (q (q (w 0x22ec0be84590ab2 0x127c07283cf015e 0x4ba057c49b0bda 0xfcc27286bf040a) (w 0x2bc1cd861f0c0e 0xf3c45d845907c2 0x70c31280e5093e 0x2ce1a188f2815f)) (q (w 0x116405983c3015d 0xb3c24f80e51176 0x2ce11c8528815f 0x2be057849f0ac6) (w 0x2be05780b30615 0x14a2059c44d0dcd 0x76428040dd847e 0x16b42c686670c82))) (q (q (w 0x17a071c2010406 0x3ec0f340f190b6 0x2ec46940fb83d2 0x2d43704111890a) (w 0xd74286412f8eee 0xabc01641498696 0x55e29e842a805b 0x95c099880503cd)) (q (w 0x137441288690536 0x5660de84df1052 0x57602a846d105d 0x26c39782bb0e65) (w 0x296052873282bf 0x20ba0b3c83509b9 0x17ba0b8c005017a 0x1bf43a9417d847a)))) (q (q (q (w 0x6de103825e8347 0x2da0e8c4b91271 0x215c26f405380a6 0x94436f41d98cbe) (w 0x936099829a83d3 0x157c07280e704a5 0x14d2127c415082e 0x1e2c1f9828b07a2)) (q (w 0x62c2a488a30736 0x51431281ff0402 0x101c20b81c3022e 0x15ac3a486ff0826) (w 0x39c12787130eea 0x144c39b80e501c2 0x394127871303d2 0x1d5a0f4c0e701c2))) (q (q (w 0x56c163894b1022 0x15ac13b841102b7 0x93c270860d0eea 0x9463c580e101ce) (w 0xb1c195892f0ead 0x9443c383fd11ee 0x1dd42b582730f16 0x1f9442e87830e26)) (q (w 0x384073824f09be 0x822128c32501ca 0x238c0f884770396 0x1f0442b83e9074e) (w 0x1e4c26e84df0fbe 0x93c38987490dfe 0x1e3c07380e501c2 0xc94116878b0666))))) (q (q (q (q (w 0x3843c187750ad6 0x8260f480e701ca 0x39c28a849510b9 0x1e3c3ba80e501c2) (w 0x110c268425383d2 0x146439b85c703c2 0x1f043b383ab0bf6 0x125414583d107aa)) (q (w 0x1e0c3c9890909ba 0x1d2437f840704a6 0x1e3c12787130eea 0x39407380e103d2) (w 0x1454104873683c3 0x171a104c1e10a32 0x1c4c12887d10a2e 0xc94116878f049e))) (q (q (w 0x39407388770ad6 0x7a40f0820901c2 0x7a605a86de83c3 0x7860f082098eea) (w 0x20aa116c1ff0129 0x62c0d386a3017a 0x1c4c3ba84af1146 0x94607380e501c2)) (q (w 0x1dd43c783b50dbd 0x39c07280e10e26 0x94c116888084a7 0x384389824103c2) (w 0x228c0c580e701ca 0x12a42198786845b 0x9041288009045a 0x39407380e10e26)))) (q (q (q (w 0x10cc004422d849e 0xf9c04783f884a3 0x78420984110cf6 0x7fc278822d0eea) (w 0x1c4c48683150012 0x1e2c0e185e3049e 0x39c07080e5045a 0x2f423a856484a7)) (q (w 0x39c07082530156 0x1cda129c77501ca 0x1c4c12082530a52 0x39c07080e5049e) (w 0x36c40784c884a7 0x1d2437f840708f6 0x8b43c5819d0eea 0x1e1c25a815a84bb))) (q (q (w 0x2434393800904ba 0x1dd413b841100ca 0x8b43c582a30c1e 0x394070824f0e26) (w 0x94c42e81e901ce 0x1e0c0e185e30caa 0x39c07280e10eea 0x1044258846082b7)) (q (w 0x240c2e341e982b6 0x126c2e781e703fe 0x39c07280e1082e 0x784258843101d6) (w 0x6f439b84110826 0x10440f4867b0e6e 0xfda0f4c15b0826 0x82429a81ff05d6)))))) (q (q (q (q (q (w 0x3ac0de801f03ce 0x12e433d84310e6e 0x104c20384170822 0x56c0f087490dfe) (w 0xfc43c780b70c52 0x173c0b284ff07a2 0x7a43c381d90936 0x1dd4116878b0482)) (q (w 0x394070824f0e26 0x7a43c3825101ce 0x38412787130482 0x133200fc0e501ce) (w 0x1faa070c335033e 0x7fc08340e58a26 0xe8c05d828a81cf 0x18c04482fd105e))) (q (q (w 0x16920ecc32502b7 0x11f20f0c27106c2 0x1a2073c56b01ce 0xc8418f82b90076) (w 0xcd4002805101ce 0x17f40d7815b0176 0xbf441780d901ae 0x1fc177800903b2)) (q (w 0xbfc0fb403b8112 0x43a034c1ff042a 0xfcc3ee8093013a 0x184c2f685a10c4a) (w 0x1d413e83810c36 0x2ec03183a30692 0x11fc17e80d100d2 0x6c00240938112)))) (q (q (q (w 0xec256809303e6 0x34403488490012 0x6e044847f05fa 0x1431685ed0361) (w 0x6c192833f07ee 0x241d180bb00d2 0x212423f82fd01a2 0x20bc01d80630112)) (q (w 0x7841a940058112 0x207c29d86228037 0xf2c4bd85d70012 0x1be201dc005014e) (w 0x18641c1839b0036 0x22c03e8731016e 0x1c1c2b584b70076 0x141a480750646))) (q (q (w 0x1cc200dc0a70796 0x6c13e838d00a6 0x16002834900ea 0x22ea00dc01f04f5) (w 0x7c41b403b803e 0x18e00f824280a7 0x102034c01f0c0d 0x7c4784041803e)) (q (w 0x24e00f842c80fb 0x1fba04ec01f0c39 0x7c15540a7803e 0x36600f830c81af) (w 0x20a04bc01f012d 0x1414b401f803e 0x8fc36a40839012 0x13cc332859510d2))))) (q (q (q (q (w 0x39e134826b037a 0x6dc0c5823901b1 0x1382087c20704c6 0x6be213815b8fb6) (w 0x13ca0d8c2b300f9 0x9d41bf416782ce 0x59a0ecc26904ca 0x59e0d9826904d6)) (q (w 0x1d3c35c807f03f2 0x1cb40ec83a10746 0x9940d741d981ce 0x25c43a641af84d6) (w 0x1c5c073872d020e 0x3ac0d7874b02ea 0x59c42281fd03fe 0x7643a28519011a))) (q (q (w 0x39c39686d5016a 0xf2447a40e78e8e 0xb5c380832282cf 0x12cc02b84fa835f) (w 0x64c0c7814083b3 0x2b4296414182a2 0xc641bc8116815b 0x41a0a8c1c30bc6)) (q (w 0x1cca0f0c75d0b82 0x1cfc39c806f0656 0xd6c0a641e98326 0x216c1c3832b0a16) (w 0x72c0f4859f0406 0x2dc31484e1020e 0x8aa0a6c1e102a2 0x11e0738047008a)))) (q (q (q (w 0x1664023822f02ed 0x79c40e806d038e 0x22fc3d1837903d6 0x5343c487090e7a) (w 0x20cc26e882503c2 0x131a036c15109c2 0x53622084210552 0x3fe289821f01fd)) (q (w 0x31406585bf0e05 0x71e16c876882ef 0xfda0f0c4950ebd 0x1fdc08b41e78746) (w 0x7ce22587fc83d3 0x16220fec3fd0f39 0x39c2c5420981ce 0x68607381a0843f))) (q (q (w 0x9b20a7c0e7029d 0x39c2fc422d81ce 0x93e073885e8487 0x8aa128c0e70bf5) (w 0x39c0f2422b81ce 0x94e073868c83cb 0x254212ec0e7102d 0x39c0a5426581ce)) (q (w 0x9a607384c88297 0xc5a0dac0e70369 0x39c245426b81ce 0x616073818484db) (w 0xec2079c0e701e5 0x39c111427181ce 0x9ce07385348447 0x1b92073c0e70799))))))) (q (q (q (q (q (q (w 0x75c0ab40b18162 0x9628c802482af 0x49204bc50f012d 0x15ac2fb41258a1e) (w 0x9d60c8817283af 0x93a13bc0d30f89 0x183c05b424f8456 0x644021817284f3)) (q (w 0x56e0ad887484f7 0x2272146c86f0a51 0x1e9c36c85130442 0x243b884950516) (w 0x1dc419682791072 0x230a13cc28d0e82 0x97e12f823303fe 0x9da047c08f09f5))) (q (q (w 0x1a7213bc04d05ae 0x2da14bc04f00b6 0x1cf2151c2830626 0xac408f42a7837a) (w 0x98413181ad0396 0x5fa08fc5e30c4a 0xf3c00041cf839e 0xc3c16f84888003)) (q (w 0xaa605b860f064e 0x133c2668153023d 0x4d409c81b48557 0x165411982bf036b) (w 0xa4c00d42af8936 0x7ce0f987788527 0x1dda025c04b0785 0x2a205ec6a5017a)))) (q (q (q (w 0x12e04580ab0096 0x272045c7050011 0x4ae0c381890256 0xdf430080dd0135) (w 0x18ec004404b8096 0x14a412b83a481bb 0xac62c682508313 0x1b1a0d3c1a70011)) (q (w 0xe6c3f186bb06c6 0x7fc0258547102a 0x4d40ef8230856b 0x3cc023858708b6) (w 0x96c101820104ae 0x2d437141df8b86 0x16c00280a884b7 0x47421c8286800b))) (q (q (w 0xa2c050831c850f 0xae60ff81168143 0x208a000c00109ad 0x8f413042bb847a) (w 0xb6620f8776859f 0x21a20eac1d5098d 0x5f413042df84aa 0x1d641b1879685d7)) (q (w 0x137c414899885e3 0xbfe42a815e85fb 0x1d7a095c12b02fd 0x3ea0bfc50b05ea) (w 0x128c3c640fb930a 0x42c0e7812a8617 0x73e10a80ac8257 0xc3639f89990f4d))))) (q (q (q (q (w 0x21e32180870bed 0x2002187c6f50011 0xa2189c19f066a 0x20e1cd83a10106) (w 0x47e195811f099d 0x132a095c4b90255 0xfd218bc40b081a 0x39a18cc32707aa)) (q (w 0xc64106858d030a 0x4b414084d2830b 0x83617e8760825b 0x47a140c2fd0f4d) (w 0x86c35d411f8caa 0x86e0ff821508fa 0x1d7c1d080870051 0x21c10d8026810f))) (q (q (w 0x145c3af875d0216 0x8ec0ce80fa804f 0xb3c08f4087847a 0x5fc3d1411f8bc6) (w 0x10340f7421b85ea 0x21c0db41ef8816 0x9441d380e6810f 0x8c2073c31907ca)) (q (w 0x8fc36942cf826e 0x43404c81d08637 0x2104161405980b2 0xd2409d807d058e) (w 0x31443f870880fb 0x23e28c808e8133 0x682086c6b307cd 0xd8c28583e5074e)))) (q (q (q (w 0x7920d0c1ef0656 0x167c04341d1837e 0x1ce40de881d040e 0x178c3cb87810e06) (w 0x21e26e88250386 0xd541d5827f03b5 0x29c14584951212 0x220edc301064a)) (q (w 0x16fc01441e5886e 0x7d60fa884501d6 0x4de09b848308cd 0x8bc233821902c5) (w 0x1634328866b0a02 0x137441a823b047a 0x48408c815a82c7 0xff408b819b02c6))) (q (q (w 0x149400782268243 0xa0c283842101f2 0x4ec21a400f87fa 0x1b8436686dd07fa) (w 0x54c10840f98dc6 0x84c12a8567099e 0x193a0adc43b041e 0x56c08342118486)) (q (w 0x19c400442198262 0x9de1928276863f 0x30c0738007043d 0x6600c8008800f) (w 0x98a073c5030035 0x1bd210fc203033a 0x10e409e42638a26 0x9043138165062a)))))) (q (q (q (q (q (w 0xbec0aa80d8827b 0xa8206cc6810b9a 0x220aac3510766 0x21c441d4165888a) (w 0xbf43d042fb8922 0xc9e148879a8647 0x70c32a82ab0289 0x16941a489688557)) (q (w 0xad2150c5110542 0x1fa421182050872 0x209406280cb0e06 0xcd628884dd0b22) (w 0xd2444f89290ab9 0xd0e27784f309ea 0xd44149434b87fa 0xa4e28a8395072e))) (q (q (w 0x1de21a8c6f50679 0x1bb435a425b84b6 0x11721a9c4bb0f66 0x914114435d858e) (w 0x16c0d842458372 0xb2a002c2d7000a 0x6c61c88489111e 0x142c14181ef04cd)) (q (w 0x99e1cf839d0656 0x6ba0d5c5110355 0x22cc28d833d00b6 0xacc1a341af8966) (w 0x18e202dc05b0c72 0xcf4237881105ee 0xbde16b84b30567 0x2202dc2d700b5)))) (q (q (q (w 0xf64261434790ca 0xcbc12384d486bf 0x70c33c83d90492 0x92613b828a848f) (w 0xcf4253824b019d 0x2e436b424b92c6 0x2e635786950712 0x2e434f83d90a4d)) (q (w 0x6f41a140b986d2 0xd0e25a800884ef 0x22084c1090011 0x5a402e405580aa) (w 0x6060c0800880bb 0x220c3c1870011 0x42c00441a5834a 0x13e02780088217))) (q (q (w 0x220bcc1790011 0x175c00443618976 0xe60b4803886cb 0x219a166c1690599) (w 0x5a4324436982d2 0xde629b800886df 0x22017c169005d 0xdcc004429d853a)) (q (w 0xe063d4800886e7 0x221c1c3e30011 0x5a4498409f813e 0xe360b487f28713) (w 0x1d921c8c1690f7d 0x5a410e43a582d2 0xcf60b4833c843b 0x2206cc16901b1))))) (q (q (q (q (w 0x5a408a41038206 0x24e0498008822b 0x22006c00d0011 0x223c004417582ea) (w 0xeae4448008874f 0x492177c2ef0011 0xee4004412582d2 0xece25280088763)) (q (w 0xf0200fc01f0011 0x564004416982d2 0xed6424800882b3 0x220aec15d0011) (w 0xa5400443b99096 0xa5e14b8008852b 0x22086c10d0011 0x6c40044005800a))) (q (q (w 0xf0647780088363 0x2207fc0ff0011 0x164004412b8256 0xd4e1a9800880b3) (w 0x22013c0270011 0x98c00443cd8d66 0x2602d800884c7 0x178202dc04b0051)) (q (w 0x39c2a143d18612 0x6bc1a840e788aa 0x22e40c341af9166 0x62c40180eb01ea) (w 0x126c40e80870b9e 0x61a1a8c1bd03ba 0x1fa40cd80eb0316 0x6ba1eac49b0b9e)))) (q (q (q (w 0x15406741af83ba 0xd0c0c583d50302 0x81c0ee806d103a 0x126c2e7880301d6) (w 0xeac0b84181837a 0x4ba0b8c0ab052a 0x16c03b817101ea 0x81c26c80750302)) (q (w 0x6f424d85cf1006 0x1aaa097c1af00ef 0x66c1ea819f009e 0x8f421e826a82e3) (w 0xb7c0a28017099a 0xd0c1ad81710303 0x77403683870912 0x1d7c195879908c6))) (q (q (w 0x70c32a87a30efa 0x4bc059849b0b2a 0x1732036c54b035e 0x1b6459806d049a) (w 0x9aa059c15d06f1 0xecc2d1412f82a6 0x5c605580bb090a 0x1e6a0d7c4b306a1)) (q (w 0x1e943bf87610342 0x70c12086250caa 0x118c0d78207022e 0xb6418e41af80da) (w 0x1a0c0f583850176 0x2a414e8075090a 0x12c05588b9076a 0x126c2e7820700b6))))))))) (q (q (q (q (q (q (q (q (w 0xd12025c0b70c32 0x2ee103805b0742 0x12c05d80910fd1 0x81c0ee849b0b9e) (w 0x822025c1af00da 0x12c03b40bb80f6 0x1de0dd81de8097 0x12e036804b0501)) (q (w 0x45a0d7c8b30679 0x77e103806d10de 0xb5c1a981330469 0x1ec0da800a8413) (w 0x173c221880303d6 0x1e6c07a849b063a 0x2e103805b0f22 0xaba0dac2070fa1))) (q (q (w 0x173c07a81eb00f6 0x81c04a818f0936 0x1b40da800a812b 0x77c0b8805b0742) (w 0xa74417400b8096 0x254088804b8156 0x1dcc3bb877f0482 0x1b40ef805b0016)) (q (w 0x2c03682808017 0x1b60b681948017 0x25607a82070fd1 0x151c2a183dd0e39) (w 0x2fc00441958a22 0xd0c3a182d3000a 0x1aba002c00b061e 0x81400282df0bce)))) (q (q (q (w 0x126c2ca834307aa 0x1cc0a240059172 0xf540efc2df036b 0x16541a188b9000a) (w 0xc4414b40058936 0x1fa41ea819f02da 0x126c2e7819b114e 0x10920b6c0b70c1e)) (q (w 0xe6c1ba8371050e 0x78c1d582cb0516 0x7fc26e859100ea 0x7ae126838e83c7) (w 0x16542ef82df0289 0x1894133424d8936 0x2dc30781c30caa 0xb7c08f426b86c6))) (q (q (w 0x118c126826b02ee 0x126c2ca81c30a3a 0x1cc40b684dd0b22 0x5b61a181dd0a22) (w 0xf540f181eb03d9 0x17f417680550d8e 0x6f40b68797077e 0x77428887310686)) (q (w 0x2dc30c849b0b9e 0x77c02f416d8016 0x178c2ca800502da 0x1618781c30936) (w 0xd0c059c29d0165 0x1600281110156 0x6ec063807b0295 0x52e07a848d03da))))) (q (q (q (q (w 0x1d0c19e416d845e 0x12cc00580050ada 0x52c38185ee83bf 0x41c0e581bd047a) (w 0x178c0c98131043e 0x126c2e785c30386 0x13ba0a5c4dd106a 0x16aa0f1c40f0812)) (q (w 0xb9c3d5864d066a 0x5c265840d02a6 0x77428882b50872 0x64c0e186550a96) (w 0x16dc3aa41538396 0x1cc40a5840b0f02 0x4c410f810702a6 0x152c28e81dd066e))) (q (q (w 0x13742c881c30bc6 0x7ae1dd819482a7 0x6ec03dc07b0455 0x81436381eb0e62) (w 0x7b422d845f03fe 0x22fc3ae82a70fd2 0x54c38487890f2e 0x126c2e785c303ba)) (q (w 0x118c0ef84dd106a 0x17ba0a9c00b000a 0x8f43f4823b01da 0x121c4928703037a) (w 0x8c409a85ee81db 0x7b403d858683d7 0x6f40dd813503c6 0x31c49282030402)))) (q (q (q (w 0x3d40c1848d0062 0x8040f540318326 0x6f407682570406 0x118c01887030f02) (w 0x16c2a5800b0a3a 0x1d7403b87e88063 0xc43848789117e 0x170c0e185e303ba)) (q (w 0x20d424d85950b9e 0x54c02d800509ba 0x95c119400583be 0xc60de81e301da) (w 0x109408e84391179 0xe5c1ca827d0692 0x126c2e781ed00ea 0x1de28884dd0b22))) (q (q (w 0xbda03dc2d70565 0x1ab208ec8b3000a 0x66c1ea819f009e 0xd8c285835b0302) (w 0x1e6c3d287610656 0x165408e82fd0efe 0x70c24d86250caa 0x4761a1800508c6)) (q (w 0x1cc403bc3bb00ed 0x52c36580f5026b 0x243419b81ff0f36 0x178c28e81dd020e) (w 0x137441a81e30386 0xbf43d24153837a 0x2c231811d02a6 0xbf4374411d800a)))))) (q (q (q (q (q (w 0xbf43bf40b5816a 0x1608e8005016a 0x82205ac2410465 0x126c2ca88b910de) (w 0x12a416980d6823b 0xcf4459811d0602 0x2c00288b303ba 0x72c101816c81af)) (q (w 0x170c0a2819b091a 0xe0208ec49b0b9e 0x196404f846f09b6 0x12a418782d70496) (w 0x14142d3409f9172 0x8c40d2809d0472 0x173402981330cee 0x6a029c0710922))) (q (q (w 0x1444031862102aa 0x27605f83b28037 0x229435682ed0d96 0xbf43bf879b04f2) (w 0x165430c8053041a 0x1cc4459849b016e 0x2c0de81dd088e 0x292029c0d7000a)) (q (w 0x5c40258485040a 0x16c0ee849b0b9e 0x116a025c00500a6 0xa8c3f481bb008e) (w 0x1d84388879b01ea 0x6ec05d81ec808f 0x31c09c816b0bfe 0xc54148882b0402)))) (q (q (q (w 0x178c0de81e3008e 0x126c2e785c30386 0xb3416384dd106a 0x774038801b0e62) (w 0x36406b800b0952 0x2e02580051166 0xb3416382fd008d 0x170c25481bd03c6)) (q (w 0x137441a849b0b9e 0x12c45980d900b6 0x16005800501ae 0x8ec08c80c501f5) (w 0x45c0cd87e9047a 0x20d40f1849b0b9e 0xbaa005c1bd09ba 0x80c10082df0e1a))) (q (q (w 0x78c17e800b040e 0x13742f18595106a 0x118c0de81c30936 0x121200dc0050832) (w 0x16c055820b0166 0x13c0ac4047837a 0x6c258804708a2 0x81c0f4401b800a)) (q (w 0x10a2023c01b0b3e 0x13741018201047a 0x1e8c083890d0262 0x118c023870d0f1a) (w 0x6f400d80050832 0x9640b780f2808f 0x78c062851f0536 0x173c41a80790fd2))))) (q (q (q (q (w 0x16c24d84dd09b2 0x14e103804b837a 0x6f402582570a3d 0x11e00d804700f3) (w 0x178c087886f036d 0x6342f740a58386 0x14b42f382030402 0x1064231854b0dce)) (q (w 0x20d40f181c30bc6 0xc3438681bd09ba 0x126c2ca80a50efa 0x11c00d800503ba) (w 0x169c11c851e814b 0x137441a84ef09ea 0x6c06c83fb037a 0x2d43d34047808e))) (q (q (w 0x6f424d859500a6 0x6e052801b008e 0x143c03480e70a8d 0x14e0c984ca808f) (w 0x1600285230035 0x4c410f820102f9 0xd2c409401b820e 0xd94439823f0792)) (q (w 0x22c1da80230a52 0x6f400284dd106a 0x1a645c83610602 0x1e7c3ad81a10f29) (w 0x195431287790f3a 0x86c39840a58386 0x20d413b40b38362 0x21c3cc40bb89ba)))) (q (q (q (w 0xf3c05980f0810f 0x29404383fd0176 0x70c31285e303ba 0x21e00280690a96) (w 0x6540ff852d0dc5 0x6b41cd82670e62 0x1de43ce875b0f2a 0x70c32a86250bc6)) (q (w 0x137441a80b70c1e 0xdc40e688a6814b 0x6ac33487310a02 0xb74156839b0486) (w 0x13d41e7848909ae 0x13bc05d834906b2 0x126c2e781dd09e6 0x6f40f184df0fca))) (q (q (w 0x14742a584dd106a 0x1b0c1e886a48167 0x1d6408f8205033e 0x32c1fe87970016) (w 0x2ce28e81c30166 0x17c08082010809 0x1bec3bd82c10db6 0x21c28e80a50166)) (q (w 0x78c0e185e303ba 0x1426e8835037a 0x1a614680690a96 0x57405480750311) (w 0x1a603480878156 0x4d2052c1fd0f2d 0x1b140a580f503fe 0x7743ce879501da))))))) (q (q (q (q (q (q (w 0x78c2e781c30bc6 0x13740348835037a 0x1e7c28e80050936 0x178c3ce859f066e) (w 0x2ce00280690386 0x3d424c82550fd1 0x21cc05dc1bd0452 0x170c0de80b30452)) (q (w 0x152c034849b0b9e 0x1e5404a80308167 0x173c0e185e30f3a 0x137441a849b0b2a) (w 0x2cc2a58069000a 0xc9a018c0690a76 0x2560de813b0176 0x6f404a80b50f41))) (q (q (w 0x173c2ca80690062 0xc6002849b0b86 0x81c294823f0dcd 0x594005c4190016) (w 0x262034c0870062 0x64c2014095818e 0x178c0ee853b0f3a 0x6c3ce40998386)) (q (w 0x6f40f181c30bc6 0x170c04a84dd106a 0x26428e853b0936 0x1a4018854b0832) (w 0x1774191401b800a 0x126c2ca81bd0036 0x1a403c800500d2 0xc605886a88037)))) (q (q (q (w 0xee202cc0590769 0x2074034c0eb0316 0x6c1b680051006 0xff4071812080f3) (w 0x1e43cf870d0f32 0x152c25f8529047a 0x164424d85cf015e 0x20d40f184df0fca)) (q (w 0x6c00281bd09ba 0x21ca005c0870016 0x203cc117124a 0x5ac14d40018742) (w 0x207424d85cf0fd2 0x1e7a04cc2070016 0x1404c80b18a76 0x12c00540998016))) (q (q (w 0x2c05882070132 0x18c174400b800a 0x127400a8127008e 0xedc092838d02d2) (w 0x561ff844f0956 0x66a023c2cf01c5 0x2bc00287e900d2 0x6c1b6849b0b9e)) (q (w 0xb7c2f386e280d3 0x126c2ca80050ef2 0xff40b180468133 0x1f942c8849b0b2a) (w 0x20d40de81e309be 0x21a2023c20309ba 0x152c25f804710e6 0x2c24d85950a3a))))) (q (q (q (q (w 0xdea023c0690036 0x1ac428381ed00ee 0x11c06280c90e06 0x1a40ff82050132) (w 0x126c2e781dd037a 0x11e00584dd106a 0x14143f481ff12fd 0x40c1db809701d6)) (q (w 0x113c1b680af07fe 0x126c2e78005008e 0x1e2023c00b0036 0x1a6023849b0b9e) (w 0x1cc408e82550465 0x3d405d86c500ee 0x16542e785c303ba 0x20d40de81e30936))) (q (q (w 0x1de10281ff09ba 0x1a403b82c30f29 0x11c0058005037a 0x140ee8047002a) (w 0x21a005c00b0036 0x21a00ac00b0096 0x6f400a82570452 0xa34005800504b6)) (q (w 0x2e006830e800b 0x19642c180670031 0x2a41b082d70012 0xc3c28c88b905de) (w 0x2c459836105a6 0x22cc1b0807b000a 0x9f40ed83828013 0x10ec210869b0022)))) (q (q (q (w 0x1cec24983130a66 0x1cf4399873f0e72 0x16440e180050e6a 0x2426f87e509ba) (w 0x14cc07581e48023 0x1dec3bb877d0ef2 0x22e4008831f07ce 0x2600484dd0b22)) (q (w 0x4aa005c0050015 0x2445c800b05de 0x441ff80588023 0x342b640098012) (w 0x5600283610023 0x540048513068d 0x57417780a88013 0x14004809b0156))) (q (q (w 0x6618f83b48013 0x64459809f0011 0x145c1a34009802a 0x862004c009002a) (w 0x6bc0044015921a 0x24069833c8033 0x124019845c8037 0x1ff42ce87330626)) (q (w 0x8ec11e85c301aa 0x70c24d80f701de 0x1cec0a881930512 0x1cf4405873f0e72) (w 0x1437787350136 0xce00c80090602 0x4ec22e8325053d 0x1de40c9806f1266)))))) (q (q (q (q (q (w 0x1dec3be87770582 0x2426e85910032 0x1e7400a8794808f 0x2540e186550f0a) (w 0x11a00ac49b0b86 0x52024c03307ce 0x18440b9862f0ffa 0x64024803d00a2)) (q (w 0x12e004849b0b86 0x29c14586110369 0xe6c1e58645064a 0xc14012892b1192) (w 0x9604480090a32 0x16608381a910fd 0x52401682110bc9 0x1643cb80a50892))) (q (q (w 0xb0c120823d0366 0xc2c172813b046a 0x11c1d082f5092a 0x6400a80250052) (w 0x70c33780b70c52 0x164424d85950b86 0x22402b800909ba 0x16200ac04b0066)) (q (w 0x18bc3cf82c30366 0x12c04480150f46 0x64004849b0b86 0x6cc16140158066) (w 0xce2012c08d06de 0x188c024803d00a2 0x2400c849b0b86 0xcc00a80ab101a)))) (q (q (q (w 0x1b4c11f8432802b 0x1cc2016c009000a 0x9f435b83850102 0x23f41928321044a) (w 0x70c39f84ad0982 0xce03a80b70c32 0x1400d802d0e75 0x8e446287408037)) (q (w 0xb634d8453006e 0x1ccc25688550491 0x12b4016833f11f6 0xb645781c30bc6) (w 0x12b4493892d05f1 0xe4c1e58706806f 0xa2c398839b0532 0x15c39f8033092a))) (q (q (w 0x1a6c0c882890122 0x1cec01b8325067e 0x1f94457802d1016 0x2400284df0036) (w 0x30c387401b802a 0x941ae8582805b 0x12b43bc87770276 0x6c00c802d002a)) (q (w 0xd9c0f940258012 0x18bc13a86aa8067 0xf40288032808f 0x6400d802d004a) (w 0x14640ec40258012 0x5ec37340498112 0xcfc24a86ab0322 0x134012404b864a))))) (q (q (q (q (w 0x8e4462877e809b 0x12c4ae81451056 0xa44578009009a 0x54012801b0092) (w 0xc0403e88128093 0x249c26f87e5115e 0x1654011825f047e 0xdfc0e185e30936)) (q (w 0x12c190827d0742 0x12b4044808f0052 0x18640128057002a 0x136004801b016e) (w 0x1e843cd876308b9 0x90449382c7009a 0x12c190802304be 0x178c24d85950052))) (q (q (w 0x22400480490386 0x542568057011e 0x1e7a026c0250036 0x12c026862f006e) (w 0x15c0478029115e 0x1f940128015095a 0x6c004804909be 0x8f40e88288806f)) (q (w 0x4ec161803f041e 0x1a8401982e3028a 0x257401087790ee6 0x15c0478325067e) (w 0x18a40128015095a 0x24024801b016e 0x1cc12f4021806e 0x22401083210046)))) (q (q (q (w 0x9400a84ad00ae 0x126c2ca81c30bc6 0xdc3be80370036 0xb40558960802b) (w 0x5404d80ab101a 0xb9c1a04015800a 0x13bc2908053002e 0x8bc319865101d2)) (q (w 0x170c41a89650b1a 0x8f410985e30caa 0x70c24d84dd0476 0x6e0c98131020e) (w 0x41c2e1823b0575 0x860c9849b0262 0xa2c19280a3103d 0x1439f80150106))) (q (q (w 0x12dc4b780050e66 0x1fc2174015802a 0x26c05583c30222 0x4c200ac005002a) (w 0x1439e86d3047e 0x4ec31140258012 0x7fc39080eb10fe 0x144c00185fd020e)) (q (w 0x126c2e18025027e 0x6600c80150012 0x9400182d10011 0x92001c019002a) (w 0x5400184b7077a 0xc0403080128007 0x1b4a009c005002a 0x1a6c0b0847906be)))))))) (q (q (q (q (q (q (w 0x20ac33c818b0322 0x1ccc00987410386 0x4e0018009000a 0x4c28986730005) (w 0x144c4b14003802a 0x10cc11f86008027 0x4c055880d0c46 0x5400180050136)) (q (w 0xd6c0a740038012 0x1a6c1d386b68013 0x70c0af8313075e 0x1439e873f05fe) (w 0x42c2fb40138006 0x5628c810d011a 0xb2c1a783090055 0x7841d0875907ce))) (q (q (w 0xa4001875f004e 0x51200cc013002a 0x67c070882b025e 0xe7c03f83ab0d56) (w 0xd8c24a86f9073a 0x19540bf80190656 0xa400181c30c4a 0x662318013002a)) (q (w 0x22402a81d70115 0x961d883e70212 0xb2c10a83090d8d 0x1e8c2fe849503d2) (w 0x5401480250032 0x66a009c0030026 0x199c24081c90226 0x9c4128822d09d2)))) (q (q (q (w 0x124c13f82a1054a 0x1cf439a86ef0a3a 0xd6c1b5873b00c2 0x137441a81c30bc6) (w 0xc00284df0fca 0x12242f1813d02ca 0x184009815f0386 0x1c94005873b001a)) (q (w 0x56002873d0006 0x1fac00cc88b1295 0x594030873d0e72 0x183c1e7813d0e82) (w 0x70c05b84890bc6 0x2c39d80150052 0x1843978725001a 0x4c00180050e7a))) (q (q (w 0x2c13180128017 0x1fc1d586ac801b 0x563cd86cb04f2 0x5411b82670dc1) (w 0xa2c24481e70d7a 0x183c0e186550c4a 0x1af40324025816e 0x9e001832b0ec2)) (q (w 0x2c015c3cd06f9 0x1fc00e81f88067 0xe6c37e86bd003b 0xde001828b0912) (w 0x35201fc07f0755 0x9cc121819b0236 0x1aec26b84e90292 0x21e40a3803f0346))))) (q (q (q (q (w 0xccc1988027027e 0x1d641fe80370596 0x3fc3ad86f30eaa 0x70c2f1800b0762) (w 0xcc01484dd0b22 0x360098003001a 0x39400e8019038d 0xa405b860f0762)) (q (w 0x67406d40198736 0x9400a82bd04d2 0x79c1cf83cf0032 0x5dc1b1850b03de) (w 0x19542c8800d0656 0xec40e184dd0c4a 0x4c00180330052 0xb14113400d8016))) (q (q (w 0x17dc00ac07500fe 0x98c3ce850701d6 0xc3ae8797077e 0x144c006802b0052) (w 0x2c1d8800b0026 0x1401587328017 0x1afc10a84bc801b 0x1eec350803f0d32)) (q (w 0xcea009c77d038a 0x14399801300e6 0x19bc32a85e30ea6 0x1dec00680290386) (w 0x20ba00cc00b0006 0xa0c28380eb1192 0x144c00187530eee 0xec43bc80050e66)))) (q (q (q (w 0x34014801904c6 0x2e002800b0e66 0x64c0838597002d 0xd439f80610a22) (w 0x1cf4001800b0e4a 0xbcc158400d800a 0xe7c0e58123047a 0x4c400b81c3073a)) (q (w 0x34014815f020e 0x1cd439e87250326 0xc00580050dde 0x231c299815a801b) (w 0xe5c1cd838705e2 0x4c41cc81150692 0x6cc26e88350b22 0x70c32a831707da))) (q (q (w 0x126c2e180950326 0x41c0ff81fb01d6 0xdf200cc08d0a32 0x37c00c801d8c0a) (w 0xc08383ed0382 0x21ba00cc00b001a 0x21140e0806b027e 0x2c083813103fe)) (q (w 0x6600c800d011a 0xb2a012c0030835 0x2c0f083a90612 0xf9c00c80290006) (w 0x8f42e84027801a 0x5c09181cb0746 0x41c0988363006a 0xa400280270656)))))) (q (q (q (q (q (w 0x9e00581930032 0x1d54010813b0035 0xc002875f0de6 0xd438682aa8037) (w 0x106400d832b0326 0x177a00dc00b004e 0x8600581310006 0x88c21f85d3042d)) (q (w 0xd8c00b81e70556 0x4c40e582f30656 0x70c32a8317020e 0x170c04a80210326) (w 0x147405b849b0c52 0x1400c80290036 0x254c1f740178016 0xe6c47e87f70596))) (q (q (w 0xbc01180a9072e 0x70c2f187a307ce 0x14642fb80030016 0x74006808d002e) (w 0x254c3634019801a 0xb2c2fe83090fee 0x178c00c8029092a 0x5c00187a30386)) (q (w 0xf4c0c686028033 0x1fdc3728329028a 0x18c14584d705b6 0x4a427483970736) (w 0x70c36380230bc6 0x1d7400582b706d2 0x5c04685f70006 0x7400680190a26)))) (q (q (q (w 0x13ac28f401b801a 0x109c16287f7075a 0x17dc1b480eb0612 0xefc41886a9002a) (w 0x183c289875d0f2e 0x13742c880b70c32 0x17f200ac0030052 0x6400d80150c0a)) (q (w 0x3600b800d0016 0x343bd80730261 0x154068400b8016 0x1afa006c12b02ea) (w 0xe9c00ac6db039e 0x71400986a10052 0x70c44385ed0cde 0x1ccc3be84e10936))) (q (q (w 0x4e0018753000a 0x17f200bc0890529 0x33404d40198f92 0x33c238401b800a) (w 0x161423c801b0ad6 0x1df445981c30caa 0x1f241f380130eee 0x14005809b0156)) (q (w 0x5740c984008037 0x2f416583c5007a 0xc44c869308a2 0x2c04d805b0156) (w 0xb54242401d800a 0x64c042807500fe 0x1ddc009849b0506 0xf9c12d87530efa))))) (q (q (q (q (w 0x2ac00e87c90036 0xc002809b00b6 0x21f404d40138016 0x2ac3e4800b000a) (w 0x14005809b0026 0x1a4c03f800c8037 0xf14302805c801b 0x4c00680030156)) (q (w 0x6c00580050136 0x6c349800a801b 0x2ac00c400d801a 0xc4002800b0136) (w 0x11f2006c00d0016 0x1f2408885130442 0x1404d83c30156 0x2e005800d0027))) (q (q (w 0x9040f882650bfd 0x2a006c82b0a9e 0x6340c240198782 0x2a00dc82b062a) (w 0xebc050401d81fa 0x1ccc39f83770d6e 0x372010c00b000a 0x2740108109019e)) (q (w 0xdb40d3804f030e 0x1400840218016 0x9e005836d0023 0x5e40d281670125) (w 0x124440c85cd05f6 0x2c1b6800306e6 0x65c22b84d2805f 0xf6c27b854f0426)))) (q (w 0x17c350826104de 0x1bec3be86db0efe 0x178c31286790332 0x2c25f80030386) (w 0xac014803190de 0x22cc0178463004e 0x2f8042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9334597490184097824800),(1,207),(2,55),(3,3925244245127582940688796003679074381147029514),(4,37480390175751945039970332),(5,240),(6,63144820480378256014640613232382066720),(7,487333201014065487681190789789440178241576),(8,15973400622),(9,2039841),(10,175932061982816),(11,100616052465710),(12,16711606318),(13,479170744280061570975029401504305687822361),(14,16712032439),(15,76472675486780674521751598),(16,136349173006368),(18,128648095326251),(19,1490990),(20,1753174),(21,14429904942),(22,1117019163707097185),(23,1117021915639562272),(24,9298275985029153349664),(28,1085496717980811311),(29,16980353224),(32,1108003719524958361),(35,91283050019886548323262478),(47,175928303353888),(48,14564114486),(49,136903762043084),(54,827015881129322230406025977895),(56,132506923581645),(62,13356582230029784211503),(77,12214255649),(86,175925618778137),(91,428),(92,871585959134056320822714048544),(97,1035928528602734689),(105,1859718),(108,1139543212648316975),(124,60152313462604596643764338625538752540),(128,3221487645),(130,1107989424531497126),(139,4026990624),(144,60150082125197759355537472044329615392),(148,25841274978329),(150,517249969361719401759643784000809778610210),(155,1630371791766306861),(160,37480722140563735369343010),(161,960738189015586722443776229393),(162,4026925088),(164,53882311598165),(166,113652235457531251960594505),(171,16443449529),(177,60150082125197759355523960146271469602),(187,1612415116274950179),(194,479138343840596640478122039811007288967193),(204,871585959134056316421513338912),(225,413),(231,175929980854297),(234,511804786775564539324742125436405281054754),(241,24831107122),(248,1711436585998450748),(250,886420685468344603951462367311),(270,9335169526511544582191),(275,463919145969901590),(276,58827899027503),(289,1824012830304206920),(290,68726657818671),(291,75264708897825988647583773),(295,247613398103517339262421909510),(297,299613227610234533879222730786),(302,33853944816845430664527916),(304,175925887369248),(310,15052993577442286829597),(317,1360130521329647633),(319,1630361895557636173),(322,103375480398456633684475911),(325,53332220182560),(327,1121528813870317752),(329,1040450275608461462),(337,463918595677175822),(340,436892599731879950),(348,12415631392),(351,491562),(352,128658296299616),(353,7181058095),(378,12987052816778924843040),(385,626472924587435387716881522840),(387,139104865886413),(388,10268844167),(389,206724829847640),(396,12987070831176561827872),(397,12214313014),(407,563003285641101341),(431,1711436585126076445),(436,9076834012794775978031),(438,16175194158),(443,136351656902713),(452,74357424237336549335040047),(453,1085497268072161425),(456,74357424237336549469257775),(466,9076834021593083723823),(470,12618036865563303231567),(472,15503646766),(481,1179681),(498,12987052816778052313120),(501,8634067136076064604364),(526,3154354193),(537,7181140015),(548,59380809392170),(558,58830784905258),(569,1121528812863414441),(585,1053968768856514614),(586,544988887064903712),(587,120960843432138),(589,432),(618,1711436585662906428),(619,53332488683552),(622,420),(624,424),(628,175925417476121),(636,175925081907217),(643,58830784872486),(655,491570),(661,127008090284167),(662,175925618802717),(664,1053968761339822108),(678,1139544862318362829),(679,1441220608355901472),(710,15089887040847405711394),(714,3547451),(730,3186983),(734,1108003719927357575),(735,13208332681419566997542),(737,3547439),(751,13825065021),(755,6509953053),(763,135252212498582),(767,14905419600110645796898),(774,3481935),(780,3514711),(788,3514721),(791,1117021358501781547),(795,1630362445917470767),(813,3481963),(862,1135020362305347662),(906,1108020210857074838),(912,1107986675685294246),(996,100616052547719),(1005,3481959),(1029,1053942371987087403),(1037,9150512881256066572303),(1045,8389001248),(1047,1097824),(1050,3449203),(1058,968375087236792470),(1062,7748456752161313529945),(1066,1117010367546597430),(1079,2064445),(1081,15435874365),(1086,136354945491078),(1101,1085498363892047977),(1106,9298194954321929101383),(1112,136905774252086),(1113,1884387),(1150,544988887132012576),(1156,544988887400448032),(1193,1441218407722090521),(1208,16175128759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d6c353832d0929 0xf3c00f40338f3e 0x417a80c303fe 0x141a00fc1c30c4a) (w 0xa0c2f3832d00da 0x1d7c3cc86e70d56 0x2c1b68033003e 0x7e00184e10c1a)) (q (w 0x84c0a185b5001d 0x17c3bc86a1047e 0x1d4c3be86db0eee 0xa400f87730df6) (w 0x70c2f180050056 0x9c00184e10fb6 0x7e0d981f4801f 0x5e06080170059))) (q (q (w 0x9c00b80150ef9 0xbc00781c30bc6 0x18940cc400f8042 0xac01480030386) (w 0x94c2104015804e 0x7c409b827f0292 0x1de4120854f0506 0x1df43bb877f0582)) (q (w 0xa400a86fb0ea6 0x19e42f180270056 0x138432d87db0386 0x84017800f0006) (w 0x561078140801f 0xb84369852d0bce 0x1cec405863708d6 0x343a0821d0926)))) (q (q (q (w 0x189433c865b07ca 0x1cfc0e184e10bc6 0x1bbc39a87330e5e 0xc459800b000a) (w 0x86184802c802f 0x1af400389530d95 0x135c0638139037e 0x213415f82330616)) (q (w 0x22401c886f0796 0x178c05b86290186 0x126c2ca81c30cde 0xc459800b01b2) (w 0x4a400d40078042 0x1c343af86c90f4e 0x84003801b8f1a 0x70c2f180b70c52))) (q (q (w 0xc459800b01b2 0x63c0c6812c800f 0x20ac12084f70a9e 0x12fc37d877d0efe) (w 0x70c33c85e30016 0x14641d280408057 0x1c403f80310052 0x2c06c802b000e)) (q (w 0x3c00b84631166 0x18a401580070172 0x2c23180d9016e 0x3c00b80031166) (w 0x1b8c0e786c4800f 0x1abc09480f88057 0x10cc0dc823d047e 0x2c25f802b0586))))) (q (q (q (q (w 0x138432d81c30bc6 0x504130402f8a96 0x13a423581630592 0x18bc1fe84490252) (w 0x1d7c3cc86c90f3e 0x152c017878d0e1a 0x70c2f1800b097e 0x8400184e10cb6)) (q (w 0x21bc219802a805f 0xbc00d81c30bc6 0x178c05b86290042 0x40200dc0030386) (w 0x152c36d805f002a 0xd5c12140158df6 0x1354276814d0bfe 0x91427b882b0482))) (q (q (w 0x11ac16480150efe 0xb043bc86370276 0x1bec3a9877d0eee 0x19e433785e30ee6) (w 0x138432d87db0386 0x5600184dd106a 0x86353841d0dc5 0xae34e841d0dad)) (q (w 0x14b411881ff003d 0x1a9434a83fd047e 0x8409d802b04f6 0x16542e181c30bc6) (w 0xc27087db0936 0x5400d80c30112 0x206c023401f802e 0x5400d801f0006)))) (q (q (q (w 0x5c003849b0b86 0xec40084007801e 0x3e00580070956 0x98442a81b903a9) (w 0x13d411c852b09de 0xec2ae856301a6 0x36424883fb0716 0x1840038419097e)) (q (w 0x1d0426e88350cde 0x2dc31483e5001a 0x1cbc0e186790bc6 0x1cd4399800f0006) (w 0x2c002873f0dde 0x5604082928023 0xd5413082430bfd 0xf3c10783eb0636))) (q (q (w 0x125417a800105ca 0x343a083070052 0x178c05b862907ca 0xc39781c30cf2) (w 0x1bbc39a8733001e 0x4400580050e7e 0xddc05686b68003 0xc1c00080150da6)) (q (w 0x19e41f2800d0e82 0x2dc0e186290bc6 0x1ccc397873f00c2 0xc00286ef0e6a) (w 0x600780070016 0x1c006c9710015 0xf9400440018002 0x20ac27c88fd1212)))))) (q (q (q (q (q (w 0xcb42f186250552 0x1a6c0e180430322 0x1cd4399872f0e7e 0x40068003000a) (w 0x20ba000c007001e 0x2ac1e187c90186 0x21f2003c0050136 0x26c05583c30f92)) (q (w 0x1df2004c001000a 0x1f24004802d000e 0x1404d80ab0786 0x6401340018002) (w 0x48437140078002 0xe7c1ce825c8013 0x1d04197831906be 0x2c25f846301b2))) (q (q (w 0x19e431280030e5e 0x8fc0a2818d0386 0x1082006c0050136 0x1cec40584671136) (w 0x22c4141800d0926 0x1cbc459800b0ad6 0x138432d87db0e72 0xc11f81450316)) (q (w 0x13b2006c0050136 0x364249873b00fa 0x91c27a84590e82 0x2c00685430a8e) (w 0x138432d80611166 0x45c0ff84dd106a 0x26c00086d3047e 0x143998005000e)))) (q (q (q (w 0xe240e98390801b 0x144c00584730a86 0x460ab8714801f 0x7fc42281b30a3d) (w 0x442a6886f022e 0x16f41cb83c700c6 0x2341b485f70046 0x400685130016)) (q (w 0x6e40a04011800e 0x18dc114845d05c2 0x1d6c01285e707fa 0x1bcc3ac86d70bbe) (w 0xc270865b0ea6 0x41403f8302802b 0x5e28981fb0e42 0x14b436e80090dc1))) (q (q (w 0x138432d81c30bc6 0x1143c2824e8013 0xa8c283834d06ae 0x163200cc283075a) (w 0x8a40c7818d0372 0x1b843ca826d028a 0xa1400c878110e6 0xb941948497058e)) (q (w 0x183426b828b079e 0x1f6c0bb80b70c32 0x661cd802909c2 0x6e3bb82c10b7d) (w 0x3c00b80eb0032 0x540bb800903fe 0x1f6c28e84bf0a96 0xa4005801d09c2))))) (q (q (q (w 0x1b5c19787608013 0x6143bb40158ea6 0x89c36181e30f36 0x7dc03a807f0366) (w 0x141a00bc1ff03f6 0x663cd87a1114a 0x7e37082830a61 0x6400f832f0035)) (q (w 0x540bb801701d6 0x6340ff800f0736 0x21bc0a28117031e 0x189400880290012) (w 0x20d427087db0386 0x144c00e800309ba 0x4c0008007001a 0xae414740038002))) (q (w 0x1403086d3047e 0x25c400140058016 0x400180050016 0x10026) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h29 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have good : Claims4 f s2394475 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1395 32),(R Z2537 u97 97),Z3649⟩,⟨(R u79 Z545 79),Z1754,Z2761,Z3878⟩,⟨Z949,Z1958,Z2991,Z4004⟩,⟨(R Z1177 u95 95),Z2192,(R u63 (R u32 Z3274 32) 63),Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1430,(R (R Z2615 u55 55) u59 59),Z3749⟩,⟨(R Z695 u13 13),(R Z1795 u97 97),Z2795,(R Z3909 u112 112)⟩,⟨(R u18 Z983 18),(R Z2009 u111 111),Z3086,Z4027⟩,⟨Z1205,Z2229,Z3439,Z4161⟩⟩,⟨⟨Z307,(R u32 (R u29 Z1504 29) 32),Z2655,Z3800⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u98 Z1839 98),Z2871,Z3933⟩,⟨(R (R Z1070 u69 69) u93 93),Z2053,(R Z3119 u128 128),Z4049⟩,⟨(R (R (R Z1286 u73 73) u93 93) u121 121),(R Z2270 u112 112),Z3542,(R (R (R Z1286 u73 73) u93 93) u121 121)⟩⟩,⟨⟨Z376,(R u32 (R Z1630 u31 31) 32),Z2699,Z3837⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R Z2909 u128 128),(R Z3955 u78 78)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z4113⟩,⟨Z1344,(R u109 Z2363 109),Z3613,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1403,(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨(R u79 Z555 79),Z1768,Z2768,Z3882⟩,⟨Z960,Z1973,(R Z3013 u121 121),Z4009⟩,⟨(R Z1181 u95 95),Z2198,Z3325,Z4145⟩⟩,⟨⟨Z173,(R Z1443 u96 96),Z2624,Z3762⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1801 34),(R u127 Z2834 127),Z3914⟩,⟨(R u82 Z1000 82),Z2016,(R Z3093 u59 59),Z4032⟩,⟨Z1224,Z2236,Z3488,Z1224⟩⟩,⟨⟨(R Z322 u15 15),(R u29 Z1510 29),Z2670,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R Z2880 u55 55),Z3938⟩,⟨(R u18 Z1077 18),Z2064,(R Z3123 u128 128),Z4088⟩,⟨(R u18 Z1297 18),(R u109 (R u77 Z2311 77) 109),Z3574,(R u18 Z1297 18)⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),(R u57 Z2921 57),(R Z3960 u78 78)⟩,⟨Z1129,Z2166,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4118⟩,⟨(R (R Z1364 u31 31) u59 59),Z2446,Z3617,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1411 32),(R u98 (R u82 Z2577 82) 98),Z3697⟩,⟨(R Z562 u73 73),Z1779,Z2781,Z3886⟩,⟨Z964,(R Z1983 u55 55),(R u127 Z3050 127),Z4015⟩,⟨(R u32 Z1190 32),(R Z2217 u111 111),Z3333,Z4151⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2642,Z3773⟩,⟨(R u32 Z791 32),(R u34 Z1813 34),(R u127 Z2843 127),Z3920⟩,⟨Z1021,Z2025,Z3100,Z4039⟩,⟨(R Z1234 u96 96),Z2247,Z3495,(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1516 32),Z2679,Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1880 109),Z2886,(R Z3943 u78 78)⟩,⟨(R u18 Z1089 18),(R u109 Z2091 109),(R Z3199 u61 61),Z4103⟩,⟨(R u82 Z1319 82),Z2341,Z3582,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1736 98),(R Z2748 u125 125),Z3860⟩,⟨Z926,(R u98 Z1937 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3984⟩,⟨(R (R Z1151 u31 31) u55 55),Z2174,(R u63 Z3266 63),Z4123⟩,⟨Z1376,Z2456,Z3632,Z1376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1423,Z2594,Z3722⟩,⟨Z615,Z1790,Z2788,Z3900⟩,⟨(R u18 Z971 18),Z1997,(R u127 Z3063 127),Z4022⟩,⟨(R u32 Z1197 32),(R Z2222 u111 111),Z3359,Z4156⟩⟩,⟨⟨(R Z270 u2 2),Z1500,Z2647,Z3787⟩,⟨Z795,(R u98 Z1829 98),(R u127 Z2850 127),Z3926⟩,⟨(R u29 Z1037 29),Z2041,Z3111,Z4044⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2258,Z3536,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z345,(R u32 Z1620 32),Z2690,Z3829⟩,⟨(R u82 Z902 82),(R (R Z1901 u69 69) u97 97),Z2898,(R Z3950 u78 78)⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3222,Z4108⟩,⟨(R u82 Z1331 82),Z2345,Z3593,(R u82 Z1331 82)⟩⟩,⟨⟨Z528,(R u98 Z1742 98),Z2753,Z3873⟩,⟨Z938,(R u98 Z1948 98),(R u57 Z2968 57),Z3996⟩,⟨Z1158,Z2183,(R u63 Z3270 63),(R Z4136 u112 112)⟩,⟨(R Z1390 u95 95),Z2461,Z3639,(R Z1390 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1399 32),(R (R Z2538 u97 97) u121 121),Z3651⟩,⟨Z546,Z1763,Z2762,Z3879⟩,⟨Z950,Z1959,Z3003,Z4005⟩,⟨Z1178,(R Z2193 u59 59),Z3317,Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1440,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u79 (R u77 Z751 77) 79),(R Z1796 u97 97),Z2802,Z3911⟩,⟨(R u18 Z985 18),(R Z2010 u111 111),Z3087,Z4028⟩,⟨Z1212,Z2230,Z3451,Z4163⟩⟩,⟨⟨Z310,(R u29 Z1506 29),Z2656,Z3801⟩,⟨Z830,(R u98 Z1840 98),Z2872,Z3934⟩,⟨(R (R Z1074 u69 69) u93 93),Z2056,(R Z3120 u128 128),Z4079⟩,⟨Z1288,(R Z2271 u112 112),Z3543,Z1288⟩⟩,⟨⟨Z397,(R u32 (R Z1631 u31 31) 32),Z2700,Z3839⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R Z2910 u128 128),(R Z3956 u78 78)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),(R Z4115 u112 112)⟩,⟨Z1349,(R u63 Z2388 63),Z3614,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1404,(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨(R u79 Z556 79),Z1770,Z2776,Z3883⟩,⟨Z961,Z1976,(R Z3015 u121 121),Z4010⟩,⟨Z1182,Z2210,Z3327,Z4146⟩⟩,⟨⟨Z174,(R Z1445 u96 96),Z2634,Z3763⟩,⟨Z777,(R u34 Z1802 34),(R u127 Z2837 127),Z3916⟩,⟨(R u82 Z1007 82),Z2019,(R Z3094 u59 59),Z4033⟩,⟨Z1227,Z2240,Z3489,Z1227⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1513 32),Z2671,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R Z2881 u55 55),Z3939⟩,⟨(R u18 Z1081 18),(R u57 Z2067 57),Z3177,Z4091⟩,⟨(R u18 Z1299 18),(R u109 (R u77 Z2320 77) 109),Z3575,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z917,(R u34 Z1922 34),(R u57 Z2932 57),Z3981⟩,⟨Z1130,Z2170,(R u127 Z3257 127),Z4119⟩,⟨(R (R Z1366 u31 31) u59 59),Z2448,Z3618,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1412 32),(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨Z588,Z1780,Z2782,Z3895⟩,⟨Z965,(R Z1984 u55 55),(R u127 Z3051 127),Z4016⟩,⟨(R u32 Z1191 32),(R Z2218 u111 111),Z3335,Z4152⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z2643,Z3774⟩,⟨Z792,(R u98 Z1826 98),(R u127 Z2846 127),Z3921⟩,⟨Z1023,Z2028,Z3101,(R Z4041 u112 112)⟩,⟨Z1235,Z2252,Z3496,Z1235⟩⟩,⟨⟨Z336,(R (R (R Z1547 u78 78) u93 93) u96 96),Z2680,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,Z2892,(R Z3944 u78 78)⟩,⟨(R u18 Z1094 18),(R (R (R Z2114 u73 73) u97 97) u121 121),(R Z3200 u61 61),(R Z4105 u112 112)⟩,⟨(R u82 Z1323 82),Z2342,Z3587,(R u82 Z1323 82)⟩⟩,⟨⟨Z459,(R u98 Z1737 98),(R Z2750 u125 125),Z3861⟩,⟨Z934,(R u98 Z1938 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3993⟩,⟨(R (R Z1153 u31 31) u55 55),Z2177,(R u63 Z3267 63),(R Z4133 u112 112)⟩,⟨Z1377,Z2458,Z3633,Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1424,Z2597,Z3724⟩,⟨Z616,Z1791,Z2789,Z3901⟩,⟨(R u18 Z972 18),(R Z2005 u111 111),(R Z3068 u121 121),Z4023⟩,⟨(R u32 Z1199 32),Z2223,Z3375,Z4157⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u32 (R u29 Z1501 29) 32),Z2652,Z3789⟩,⟨(R u32 Z796 32),(R u98 Z1836 98),(R u127 Z2852 127),Z3928⟩,⟨(R u29 Z1038 29),Z2043,Z3112,Z4045⟩,⟨(R u29 Z1247 29),Z2259,Z3538,(R u29 Z1247 29)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1623 32),Z2691,Z3830⟩,⟨(R u82 Z903 82),Z1905,Z2901,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3223,Z4109⟩,⟨(R u82 Z1332 82),Z2349,Z3594,(R u82 Z1332 82)⟩⟩,⟨⟨Z532,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z3874⟩,⟨Z940,(R u98 Z1949 98),(R u57 Z2969 57),(R Z3999 u112 112)⟩,⟨Z1161,Z2185,(R u63 (R u32 Z3271 32) 63),(R Z4137 u112 112)⟩,⟨(R Z1392 u95 95),Z2488,Z3641,(R Z1392 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u32 Z1400 32),(R (R Z2539 u97 97) u121 121),Z3661⟩,⟨Z547,Z1764,Z2763,Z3880⟩,⟨Z951,Z1960,Z3004,Z4006⟩,⟨(R Z1179 u95 95),(R Z2195 u59 59),Z3318,Z4143⟩⟩,⟨⟨Z139,(R Z1441 u96 96),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u79 (R u77 Z752 77) 79),Z1799,Z2804,Z3912⟩,⟨(R u82 Z997 82),Z2011,Z3091,Z4029⟩,⟨Z1215,Z2233,Z3456,Z4164⟩⟩,⟨⟨Z316,(R u29 Z1507 29),Z2664,Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2875,Z3935⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2059 u112 112),Z3121,Z4081⟩,⟨(R u18 Z1290 18),(R u109 Z2307 109),Z3546,(R u18 Z1290 18)⟩⟩,⟨⟨Z398,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R Z2911 u128 128),(R Z3957 u78 78)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),(R Z3229 u128 128),Z4116⟩,⟨Z1355,(R u63 Z2390 63),Z3615,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1406 32),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u79 Z557 79),Z1777,Z2778,Z3884⟩,⟨Z962,(R Z1979 u55 55),(R Z3016 u121 121),Z4013⟩,⟨(R u32 Z1184 32),Z2211,Z3328,Z4149⟩⟩,⟨⟨(R Z191 u66 66),(R Z1446 u96 96),Z2640,Z3764⟩,⟨(R u32 Z789 32),(R u34 Z1810 34),(R u127 Z2840 127),Z3917⟩,⟨(R u82 Z1009 82),Z2020,(R Z3096 u59 59),Z4036⟩,⟨(R Z1229 u96 96),Z2241,Z3491,(R Z1229 u96 96)⟩⟩,⟨⟨Z333,(R u32 Z1514 32),Z2673,Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1874 u45 45),(R Z2883 u55 55),(R Z3941 u78 78)⟩,⟨(R u18 Z1083 18),(R u57 Z2080 57),Z3194,Z4095⟩,⟨(R u18 Z1303 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3577,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2730,Z3854⟩,⟨Z922,(R u98 Z1932 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3982⟩,⟨Z1135,Z2171,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4120⟩,⟨(R (R Z1367 u31 31) u59 59),Z2450,Z3619,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1413 32),(R u98 (R u82 Z2586 82) 98),Z3719⟩,⟨Z608,Z1781,Z2783,(R Z3896 u78 78)⟩,⟨Z966,Z1985,(R u127 Z3061 127),Z4017⟩,⟨Z1192,(R Z2219 u111 111),Z3339,Z4153⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z2645,Z3784⟩,⟨(R u32 Z793 32),(R u98 Z1827 98),(R u127 Z2847 127),Z3922⟩,⟨(R u29 Z1025 29),Z2031,Z3105,Z4042⟩,⟨(R u29 Z1236 29),Z2253,Z3498,(R u29 Z1236 29)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1617 32),Z2681,Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1886 109),Z2895,(R Z3947 u78 78)⟩,⟨(R u82 Z1103 82),Z2117,(R Z3201 u61 61),Z4106⟩,⟨(R u82 Z1325 82),Z2343,Z3589,(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R u98 Z1739 98),(R Z2751 u125 125),Z3866⟩,⟨Z935,(R u98 Z1942 98),Z2965,Z3994⟩,⟨(R (R Z1154 u31 31) u55 55),Z2179,(R u63 (R u32 Z3268 32) 63),(R Z4134 u112 112)⟩,⟨(R Z1388 u95 95),Z2459,Z3635,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1428,Z2598,Z3726⟩,⟨Z690,Z1792,Z2793,Z3906⟩,⟨(R u18 Z974 18),(R Z2006 u111 111),Z3071,(R Z4025 u112 112)⟩,⟨(R u32 Z1200 32),Z2224,Z3388,Z4158⟩⟩,⟨⟨Z300,(R u32 (R u29 Z1502 29) 32),Z2653,Z3794⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2855,Z3929⟩,⟨(R u29 Z1043 29),Z2044,Z3113,Z4046⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2265,Z3539,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 (R Z1628 u31 31) 32),Z2696,Z3833⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2906 u128 128),(R Z3953 u78 78)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),Z4110⟩,⟨Z1341,(R Z2354 u45 45),Z3595,Z1341⟩⟩,⟨⟨(R u79 Z543 79),Z1746,Z2756,Z3875⟩,⟨Z941,(R u98 Z1950 98),(R u57 Z2971 57),(R Z4000 u112 112)⟩,⟨Z1168,Z2188,(R u63 Z3272 63),(R Z4139 u112 112)⟩,⟨(R Z1393 u95 95),(R u57 Z2499 57),Z3642,(R Z1393 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R u32 Z1401 32),Z2541,Z3665⟩,⟨Z548,Z1766,Z2767,Z3881⟩,⟨Z952,Z1969,Z3010,Z4008⟩,⟨(R Z1180 u95 95),(R Z2196 u59 59),Z3321,Z4144⟩⟩,⟨⟨(R Z165 u2 2),(R Z1442 u96 96),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u79 (R u77 Z761 77) 79),(R u34 Z1800 34),Z2805,Z3913⟩,⟨(R u82 Z998 82),Z2013,(R Z3092 u59 59),Z4030⟩,⟨Z1218,Z2235,Z3458,Z4167⟩⟩,⟨⟨Z319,(R u29 Z1508 29),Z2665,Z3805⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2878,Z3936⟩,⟨Z1076,(R Z2063 u112 112),(R Z3122 u128 128),(R Z4085 u112 112)⟩,⟨(R u18 Z1293 18),(R u109 (R u77 Z2309 77) 109),Z3572,(R u18 Z1293 18)⟩⟩,⟨⟨Z399,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R u57 Z2920 57),(R Z3959 u78 78)⟩,⟨Z1126,(R u98 Z2160 98),(R u63 Z3235 63),Z4117⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3616,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨Z558,Z1778,Z2779,Z3885⟩,⟨Z963,(R Z1982 u55 55),(R u127 Z3049 127),Z4014⟩,⟨(R u32 Z1187 32),Z2216,Z3331,Z4150⟩⟩,⟨⟨(R Z193 u66 66),(R u29 Z1452 29),Z2641,Z3765⟩,⟨Z790,(R u34 Z1811 34),(R u127 Z2841 127),(R Z3918 u78 78)⟩,⟨(R u82 Z1011 82),Z2021,Z3099,Z4038⟩,⟨(R Z1230 u96 96),Z2242,Z3493,(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1515 32),Z2678,Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1877 u45 45),(R Z2884 u55 55),(R Z3942 u78 78)⟩,⟨(R u18 Z1087 18),(R Z2086 u45 45),(R Z3198 u61 61),Z4099⟩,⟨(R u82 Z1316 82),Z2329,Z3579,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),(R Z2747 u125 125),Z3858⟩,⟨Z924,(R u98 Z1936 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3983⟩,⟨Z1141,Z2172,(R u63 Z3265 63),Z4122⟩,⟨Z1369,Z2453,Z3620,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1418,(R u98 (R u82 Z2587 82) 98),Z3721⟩,⟨Z610,Z1789,Z2787,Z3899⟩,⟨Z967,Z1988,(R u127 Z3062 127),Z4020⟩,⟨(R u32 Z1196 32),(R Z2221 u111 111),Z3341,Z4154⟩⟩,⟨⟨Z247,(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z2646,Z3786⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),(R u127 Z2849 127),Z3923⟩,⟨(R u29 Z1032 29),Z2040,Z3106,Z4043⟩,⟨(R u57 Z1239 57),Z2257,Z3500,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1618 32),Z2682,Z3828⟩,⟨(R u82 Z901 82),(R u109 Z1892 109),Z2897,(R Z3949 u78 78)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3220,Z4107⟩,⟨(R u82 Z1329 82),Z2344,Z3591,(R u82 Z1329 82)⟩⟩,⟨⟨Z522,(R u98 Z1740 98),(R Z2752 u125 125),Z3868⟩,⟨Z936,(R u98 Z1943 98),(R u57 Z2966 57),Z3995⟩,⟨(R (R Z1155 u31 31) u55 55),Z2181,(R u63 Z3269 63),(R Z4135 u112 112)⟩,⟨(R Z1389 u95 95),Z2460,Z3637,(R Z1389 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1429,Z2604,Z3745⟩,⟨(R Z694 u13 13),(R Z1794 u97 97),Z2794,Z3907⟩,⟨(R u18 Z981 18),(R Z2008 u111 111),Z3085,Z4026⟩,⟨(R u32 Z1202 32),Z2228,Z3392,Z4160⟩⟩,⟨⟨Z303,(R u32 (R u29 Z1503 29) 32),Z2654,Z3799⟩,⟨(R u79 Z808 79),(R u98 Z1838 98),Z2859,(R Z3931 u112 112)⟩,⟨Z1053,Z2047,(R Z3118 u128 128),Z4048⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2269,Z3540,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨Z356,(R u32 (R Z1629 u31 31) 32),Z2697,Z3835⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R Z2907 u128 128),(R Z3954 u78 78)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128),Z4112⟩,⟨Z1343,(R u109 Z2361 109),Z3596,Z1343⟩⟩,⟨⟨(R u79 Z544 79),Z1751,Z2757,Z3876⟩,⟨Z948,Z1955,(R u57 Z2972 57),Z4002⟩,⟨(R Z1176 u95 95),(R Z2191 u59 59),(R u63 (R u32 Z3273 32) 63),(R Z4140 u112 112)⟩,⟨Z1394,Z2511,Z3644,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
