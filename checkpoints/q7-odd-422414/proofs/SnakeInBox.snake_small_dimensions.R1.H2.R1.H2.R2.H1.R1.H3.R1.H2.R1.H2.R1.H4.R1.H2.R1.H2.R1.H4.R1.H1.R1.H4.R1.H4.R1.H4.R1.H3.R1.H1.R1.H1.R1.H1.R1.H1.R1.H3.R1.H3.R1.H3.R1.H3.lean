import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 401453) (lf 663629) (lf 3129438)) (node (node (lf 9731956875) (lf 128658296356966) (lf 9731956875) (lf 9731956875)) (lf 100617260679318) (lf 12765570287405265141786) (lf 3195205)) (node (lf 10404368996933625331722) (lf 68723570810909) (lf 1612345848116297766) (lf 3539315)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 202317387923504) (lf 113260167282716))) (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 133605361377491) (lf 3326217)) (node (lf 5570224147) (lf 94300641405253634983526424) (lf 8389369933) (lf 3277139)) (node (lf 8043618171440365453450) (lf 139100905971869) (lf 8121032745) (lf 3408255)) (node (lf 12416524455) (lf 99739700883462732043010058) (lf 134156727763122) (lf 1335363))) (node (node (node (lf 110511187370119) (lf 119860592590926) (lf 110511187370119) (lf 110511187370119)) (lf 133603213598867) (lf 14832803989) (lf 3359023)) (node (lf 1237015) (lf 7084382990303170461848) (lf 1135028616360984732) (lf 3539297)) (node (lf 1286289) (lf 581699) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 90068884532266470469812234) (lf 6241787981) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 16443154581) (lf 712729) (lf 3391803)) (node (lf 118209782145171) (lf 102816283967642) (lf 8929260084949279064226) (lf 3457387)) (node (lf 1384611) (lf 1876181) (lf 8389500973) (lf 117657945423896)) (node (lf 12684992683) (lf 12322848423588720623630) (lf 16712007864) (lf 133053121708086)))) (node (node (node (node (lf 1597575) (lf 119859653066816) (lf 1597575) (lf 1597575)) (lf 532529) (lf 114912858284177) (lf 3227907)) (node (node (lf 13892722831) (lf 133056611369066) (lf 13892722831) (lf 13892722831)) (lf 66524279136309) (lf 120410684874907) (lf 3342661)) (node (lf 14698127515) (lf 106115557187765) (lf 128108608643271) (lf 3252619)) (node (lf 819747502366670982) (lf 7047094345) (lf 64329148424243) (lf 15369207836))) (node (node (node (lf 13355786375) (lf 1876163) (lf 13355786375) (lf 13355786375)) (lf 63225878470707) (lf 8043744303020015894674) (lf 3490065)) (node (lf 10403094675) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 51131384569869) (lf 9298010295745849426076) (lf 128108608430249) (lf 3539327)) (node (lf 15637815465) (lf 129207314784459) (lf 66528306159701) (lf 14362001443))) (node (node (node (lf 900812294652559497) (lf 128656685744206) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825639475) (lf 12617996332616565440534) (lf 3506479)) (node (lf 47832446984211) (lf 33539064487979) (lf 6376087639) (lf 3342691)) (node (lf 1581201) (lf 1630403) (lf 130307900334251) (lf 133050571571216)) (node (lf 837764100167843978) (lf 14832738507) (lf 9298262528114529304756) (lf 16912769148))) (node (node (node (lf 1155085) (lf 133055537627226) (lf 1155085) (lf 1155085)) (lf 1396146674501828646) (lf 696345) (lf 3522875)) (node (lf 118209782145159) (lf 35738222026781) (lf 860261) (lf 3244397)) (node (lf 1482921) (lf 56630687883271) (lf 1135037413930598604) (lf 126454038577176)) (node (lf 11879686285) (lf 114912858300559) (lf 68726792364093) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 4362477609) (lf 63228026216531) (lf 3326211)) (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 31339772715033) (lf 120410617757850) (lf 3244363)) (node (lf 120409073885339) (lf 103916399665309) (lf 15504007335) (lf 3449251)) (node (lf 1384489) (lf 15638012103) (lf 1666395641519685682) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 15705071722) (lf 11208417415) (lf 11208417415)) (lf 102816619602099) (lf 696403) (lf 3195173)) (node (lf 12013723795) (lf 101717107875993) (lf 121510733389981) (lf 3244381)) (node (lf 14832607389) (lf 1441187618913452080) (lf 1117020815994978472) (lf 10939924496)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 112434528969722038816768052) (lf 1876003))) (node (node (node (lf 2885804043) (lf 119861129461846) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 14430126230) (lf 3408183)) (node (lf 10268893319) (lf 1414163272303001626) (lf 193520355475536) (lf 3457383)) (node (lf 319523) (lf 11953940565911115726914) (lf 15772246187) (lf 10200834072)) (node (lf 1417261) (lf 15906513101) (lf 8121131065) (lf 13087719478))) (node (node (node (lf 918828891648401546) (lf 15704342629) (lf 918828891648401546) (lf 918828891648401546)) (lf 101717107957927) (lf 12691900401952093700120) (lf 3375425)) (node (lf 12416393367) (lf 33539064438813) (lf 1908965) (lf 3457393)) (node (lf 1876149) (lf 113812943986823) (lf 1925327) (lf 138548666662936)) (node (lf 8707709976289488486540) (lf 13893165199) (lf 1711436585126035516) (lf 119859250413626)))) (node (node (node (node (lf 1543577607) (lf 13825065027) (lf 1543577607) (lf 1543577607)) (lf 97318323159184) (lf 120410953392339) (lf 3482023)) (node (lf 11879456911) (lf 66524816023605) (lf 8389369947) (lf 3457359)) (node (lf 14698111115) (lf 139100906021021) (lf 8121032807) (lf 3391869)) (node (lf 7046832169) (lf 1663051) (lf 134706483585203) (lf 12482723875))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 133603213615283) (lf 7852499029) (lf 3326245)) (node (lf 14161436819) (lf 136901614280857) (lf 1135028616763703500) (lf 3440993)) (node (lf 1237135) (lf 12953559225) (lf 59930564976683) (lf 9664225296)) (node (lf 58827831877675) (lf 1679437) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 16443154611) (lf 712789) (lf 3211577)) (node (lf 118207768879239) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 1400995) (lf 1679561) (lf 7315742797) (lf 105563317338136)) (node (lf 7315267629) (lf 1695823) (lf 16712106216) (lf 12214640694))) (node (node (node (lf 1140973575) (lf 16643981413) (lf 1140973575) (lf 1140973575)) (lf 828762948696850582) (lf 50033349713947) (lf 3506497)) (node (lf 32437539397643) (lf 68723839311925) (lf 57731273482279) (lf 3359091)) (node (lf 6912548903) (lf 118211393151111) (lf 7315529777) (lf 102265050841116)) (node (lf 166029477330958) (lf 5436465229) (lf 139104597409980) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (lf 4362477609) (lf 663625) (lf 3162371)) (node (node (lf 113809185431691) (lf 133056342933606) (lf 113809185431691) (lf 113809185431691)) (lf 1515577) (lf 121510733439179) (lf 3227973)) (node (lf 10537361555) (lf 95507501207548606221221916) (lf 1612345848116068390) (lf 3277173)) (node (lf 100616656707719) (lf 598087) (lf 202317119488048) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 14631329882) (lf 4764917767) (lf 4764917767)) (lf 63225610018867) (lf 120410953375891) (lf 3211535)) (node (lf 3422773267) (lf 94300641436780481642561560) (lf 6241755165) (lf 3424599)) (node (lf 1286173) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 11342766217) (lf 99740291233316286277107722) (lf 133605831098546) (lf 1597603))) (node (node (node (lf 756688309946753158) (lf 13825253454) (lf 756688309946753158) (lf 756688309946753158)) (lf 6863008549520194945170) (lf 1761367) (lf 3408175)) (node (lf 30238247673875) (lf 9150418326558640242840) (lf 778331) (lf 3162467)) (node (lf 1581213) (lf 614467) (lf 1630361895557480490) (lf 9664503824)) (node (lf 102815948431499) (lf 7315529805) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 9002857885867424759956) (lf 8120885321) (lf 3440955)) (node (lf 12282159239) (lf 1548349) (lf 8929278099347788546210) (lf 3506539)) (node (lf 1417379) (lf 1026937276964864194) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 11611234445) (lf 12322848423588720590862) (lf 136905574121656) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 401425) (lf 114912656949392) (lf 3260675)) (node (node (lf 13892706443) (lf 136355146301546) (lf 13892706443) (lf 13892706443)) (lf 35737953558569) (lf 120960977617098) (lf 3162439)) (node (lf 102814874558611) (lf 106115557187757) (lf 15638257863) (lf 3375481)) (node (lf 1035927981128999074) (lf 860233) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 63225610002451) (lf 8929188018558074372242) (lf 3522833)) (node (lf 12013707411) (lf 106115288719529) (lf 139103053766869) (lf 3391835)) (node (lf 10537361557) (lf 9298023808193998979228) (lf 136904835670185) (lf 83572547584016)) (node (lf 12416524425) (lf 120410282221707) (lf 66528306159669) (lf 14362632278))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 4094074931) (lf 118211661586583) (lf 3522863)) (node (lf 47832446984199) (lf 33539064487963) (lf 6376087631) (lf 3359079)) (node (lf 12953297049) (lf 1663171) (lf 130307900137643) (lf 136349106503696)) (node (lf 1053944578930204834) (lf 15906480331) (lf 9298276040562678857908) (lf 102266795671606))) (node (node (node (lf 24740957921293) (lf 136354072559706) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501828630) (lf 991305) (lf 3277117)) (node (lf 7896026202252887867526) (lf 68723839311931) (lf 893029) (lf 3285391)) (node (lf 1876137) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 128653061865496)) (node (lf 15906250925) (lf 13893198023) (lf 1711436585663037532) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 133053792796736) (lf 1597587) (lf 1597587)) (lf 4362477585) (lf 63228026183699) (lf 3350935)) (node (node (lf 10035389090457605750796) (lf 138555109113976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 66524279136297) (lf 1810525) (lf 3359055)) (node (lf 12550627475) (lf 139100906021045) (lf 15503777959) (lf 3187075)) (node (lf 3288670247) (lf 15638077641) (lf 1666395090623021106) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 100617462112403) (lf 7852433491) (lf 3227941)) (node (lf 14161207443) (lf 136901614297257) (lf 139103053766813) (lf 3318163)) (node (lf 8117414155484147122316) (lf 175926223011896) (lf 1925227) (lf 100065222246416)) (node (lf 1400875) (lf 8043708269824413548682) (lf 112434676543674628493180980) (lf 1335397))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 118211594469526) (lf 3424567)) (node (lf 12282175639) (lf 1414163272302936090) (lf 1859683) (lf 3506535)) (node (lf 352291) (lf 1646787) (lf 1062978719843958954) (lf 10939990040)) (node (lf 4094009387) (lf 15906611405) (lf 8121032761) (lf 113261912113206))) (node (node (node (lf 918828892453732493) (lf 15705350250) (lf 918828892453732493) (lf 918828892453732493)) (lf 101717107957911) (lf 1794139) (lf 3408193)) (node (lf 828746454143238280) (lf 68723570860077) (lf 1941733) (lf 3482023)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 1892559) (lf 10469269532)) (node (lf 2886000655) (lf 936862535504150670) (lf 139104664395965) (lf 12483076154)))) (node (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (lf 105564995944592) (lf 133605092925651) (lf 3514795)) (node (lf 7674638247921714299016) (lf 35737953443865) (lf 6241869853) (lf 3490127)) (node (lf 14698373275) (lf 139101174472885) (lf 7047274569) (lf 3416479)) (node (lf 7046897705) (lf 58829174317131) (lf 133605898215603) (lf 12483584058))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 102816619585683) (lf 14832804051) (lf 3162407)) (node (lf 954848893111279762) (lf 136902151184553) (lf 995415378645057692) (lf 3473761)) (node (lf 10403111055) (lf 12953526449) (lf 58830516477995) (lf 13087408144)) (node (lf 3959775243) (lf 5436448843) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 12685090997) (lf 8120885333) (lf 3277113)) (node (lf 118209782161559) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 1466531) (lf 1745097) (lf 7315742765) (lf 10201096216)) (node (lf 7315365933) (lf 44535523139599) (lf 136905574121656) (lf 15369420854))) (node (node (node (lf 5301739535) (lf 16644874360) (lf 5301739535) (lf 5301739535)) (lf 101167352135846) (lf 12765570287955625001034) (lf 3522881)) (node (lf 50031738724379) (lf 35738221912093) (lf 57731273252903) (lf 3391859)) (node (lf 3691307015) (lf 127008023044231) (lf 7047094321) (lf 105563585773596)) (node (lf 166029074677774) (lf 663631) (lf 139104597278908) (lf 133053390143546))))) (node (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (lf 401449) (lf 663569) (lf 3187075)) (node (node (lf 9731956871) (lf 136354877866086) (lf 9731956871) (lf 9731956871)) (lf 35737953558581) (lf 121510733439131) (lf 3260741)) (node (lf 10537361547) (lf 95509714816837451367415836) (lf 1612345298024710182) (lf 3309941)) (node (lf 127005875314855) (lf 7047028807) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 10134560903) (lf 1876035) (lf 10134560903) (lf 10134560903)) (lf 63225878454323) (lf 133605092909203) (lf 3244303)) (node (lf 5570256915) (lf 106115288719541) (lf 8389369885) (lf 3490135)) (node (lf 51129237069837) (lf 9298023808194401697948) (lf 136904835915977) (lf 3473791)) (node (lf 15637749927) (lf 120410416455883) (lf 2007157) (lf 13825064995))) (node (node (node (lf 900803498022609030) (lf 15369617486) (lf 900803498022609030) (lf 900803498022609030)) (lf 8929043885775664726162) (lf 5839151175) (lf 3440943)) (node (lf 30238247673863) (lf 9150449853405299277976) (lf 778327) (lf 3260771)) (node (lf 1253521) (lf 680003) (lf 15906726115) (lf 126453501706256)) (node (lf 129205167038635) (lf 7315628109) (lf 136905641074869) (lf 16644333688))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 8120885273) (lf 3473723)) (node (lf 14429642887) (lf 35738222026805) (lf 1876069) (lf 3539307)) (node (lf 1482915) (lf 1630279) (lf 139104127639757) (lf 10201374744)) (node (lf 15906218155) (lf 12322848423038629232654) (lf 2072701) (lf 138550679928886)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 4362477613) (lf 1728595) (lf 3285391)) (node (node (lf 13892706439) (lf 138554169589866) (lf 13892706439) (lf 13892706439)) (lf 35737953558553) (lf 120960977617050) (lf 3211591)) (node (lf 120407060603027) (lf 106115557187741) (lf 15638257831) (lf 3408249)) (node (lf 1035920284480454790) (lf 598025) (lf 1666395641519816786) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 15436636262) (lf 11208351879) (lf 11208351879)) (lf 63225878437907) (lf 8929206032956583854226) (lf 3277083)) (node (lf 14161191059) (lf 106115288719513) (lf 121510733455517) (lf 3473755)) (node (lf 14832345243) (lf 1581121) (lf 1117020816129425608) (lf 85771570872336)) (node (lf 15637881001) (lf 129207314800843) (lf 68727597867093) (lf 14630469667))) (node (node (node (lf 2885787659) (lf 136353267253326) (lf 2885787659) (lf 2885787659)) (lf 7852171315) (lf 14430126278) (lf 3277107)) (node (lf 10268893331) (lf 33539064422427) (lf 6376054863) (lf 3408231)) (node (lf 12953264273) (lf 1728707) (lf 15772442827) (lf 138548129792016)) (node (lf 1053936882281627786) (lf 13758980237) (lf 2039929) (lf 105565330604086))) (node (node (node (lf 86321394720907) (lf 138553095848026) (lf 86321394720907) (lf 86321394720907)) (lf 1396146674501730326) (lf 598041) (lf 3326269)) (node (lf 1677910025) (lf 33539064504349) (lf 958565) (lf 3375473)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 1135037413527748780) (lf 133051108442136)) (node (lf 15906349229) (lf 113813078204559) (lf 1711436585663037500) (lf 113262180548666)))) (node (node (node (node (lf 873787397950750854) (lf 136352327729216) (lf 873787397950750854) (lf 873787397950750854)) (lf 106114751733905) (lf 102157552558725185994768402) (lf 3416479)) (node (lf 10035389090457605750792) (lf 66524279136281) (lf 6241869909) (lf 3408207)) (node (lf 14698111123) (lf 103916399599773) (lf 1044962122311188646) (lf 3219847)) (node (lf 3825541159) (lf 15638012041) (lf 134706483716307) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 16241942642) (lf 13356032135) (lf 13356032135)) (lf 133602945179827) (lf 761941) (lf 3260709)) (node (lf 12013756563) (lf 136901614297241) (lf 139103053717661) (lf 3375457)) (node (lf 1269911) (lf 175926223011888) (lf 59930565173323) (lf 102264245534736)) (node (lf 3959791659) (lf 8634004080183119200394) (lf 112434676557187076642734132) (lf 1876131))) (node (node (node (lf 2885902347) (lf 15369683030) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 14430027926) (lf 3473719)) (node (lf 14429659287) (lf 1414162721943142426) (lf 63229100089443) (lf 3539303)) (node (lf 811043) (lf 1679555) (lf 1941613) (lf 100065759117336)) (node (lf 7315234859) (lf 14832738445) (lf 1693419988130267192) (lf 117659958689846))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 101717107859607) (lf 51133398278171) (lf 3440961)) (node (lf 1269787) (lf 68723570860061) (lf 2007269) (lf 3506545)) (node (lf 1368103) (lf 118210990497927) (lf 15705358542) (lf 10940022812)) (node (lf 166029477363750) (lf 1712209) (lf 139104127525053) (lf 15369453626)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 105564995911824) (lf 133605361361107) (lf 3547567)) (node (lf 1204243) (lf 66524816023593) (lf 68725718605853) (lf 3539279)) (node (lf 120409073868947) (lf 139101174472877) (lf 7047274537) (lf 3359103)) (node (lf 7046766601) (lf 58829979639883) (lf 134156727894226) (lf 12885426211))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 133603213631667) (lf 16443416787) (lf 3162411)) (node (lf 954862087250813074) (lf 136902151184537) (lf 1135028616763703452) (lf 3490145)) (node (lf 10335993998) (lf 106115490054320) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 7181131819) (lf 6241755211) (lf 139104664576213) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 16443187381) (lf 712777) (lf 3326265)) (node (lf 12282159251) (lf 103366643761306) (lf 133606435250403) (lf 3359083)) (node (lf 1859747) (lf 1745101) (lf 68726792478765) (lf 13087473688)) (node (lf 7315234829) (lf 43435743043599) (lf 16712106168) (lf 126456051843126))) (node (node (node (lf 5301723147) (lf 16912449637) (lf 5301723147) (lf 5301723147)) (lf 101167352135830) (lf 12765570287955625000986) (lf 3547567)) (node (lf 50031738707987) (lf 68723839311917) (lf 56631493189671) (lf 3424627)) (node (lf 6912663591) (lf 8486430125394151096454) (lf 202317388120144) (lf 10469531676)) (node (lf 1450033) (lf 5436465169) (lf 139104060407996) (lf 136351925076026))))) (node (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 4362477585) (lf 114912858316945) (lf 3195139)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 31339772813337) (lf 121510733373595) (lf 3293509)) (node (lf 12550643867) (lf 95509714830349899516968988) (lf 15638257891) (lf 3342709)) (node (lf 127005875298439) (lf 663625) (lf 64329148555315) (lf 10469810204))) (node (node (node (lf 11208302727) (lf 1597541) (lf 11208302727) (lf 11208302727)) (lf 32439284424723) (lf 133605361344659) (lf 3326223)) (node (lf 5570453523) (lf 101717107974297) (lf 68725718556701) (lf 3211609)) (node (lf 51131384569883) (lf 9298023808194401632412) (lf 136904835915945) (lf 3506559)) (node (lf 12416589993) (lf 113813212455051) (lf 68727597867123) (lf 13825761358))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 8929061900174174208146) (lf 5839052823) (lf 3457327)) (node (lf 47832447000599) (lf 1531963) (lf 778319) (lf 3309923)) (node (lf 1581209) (lf 811075) (lf 15906726059) (lf 128652524994576)) (node (lf 129205167022219) (lf 7315496973) (lf 9150688575524852891828) (lf 16912449571))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772796967) (lf 991317) (lf 3506491)) (node (lf 14429905047) (lf 35738222026797) (lf 827491) (lf 3178861)) (node (lf 1417385) (lf 56630687948871) (lf 139104127639725) (lf 15369175064)) (node (lf 12685025453) (lf 14027448523) (lf 68727329366077) (lf 105565599039546)))) (node (node (node (node (lf 1597579) (lf 126456722931776) (lf 1597579) (lf 1597579)) (lf 3288702993) (lf 63228026200147) (lf 3293443)) (node (node (lf 927820697673220230) (lf 136355683172466) (lf 927820697673220230) (lf 927820697673220230)) (lf 66524816023607) (lf 120960977551514) (lf 3162443)) (node (lf 102814874558603) (lf 139101174472891) (lf 15504007367) (lf 3424633)) (node (lf 1035927981061849222) (lf 7047028745) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 15704342595) (lf 13355835527) (lf 13355835527)) (lf 92487031319405306755432466) (lf 8929206034056095482002) (lf 3178789)) (node (lf 10403111059) (lf 136902151184567) (lf 139103053766861) (lf 3490139)) (node (lf 14832345237) (lf 35738222010417) (lf 1049465172316979368) (lf 9663963152)) (node (lf 15637749897) (lf 120410416439435) (lf 68727597867061) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 138552290541646) (lf 1812062219) (lf 1812062219)) (lf 4094107701) (lf 118211594469526) (lf 3359031)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 761937) (lf 3424615)) (node (lf 105563586494608) (lf 1859779) (lf 15772442795) (lf 85772107743256)) (node (lf 1053944578863022218) (lf 14832771277) (lf 8121131113) (lf 12214362166))) (node (node (node (lf 918820095555379338) (lf 15436914790) (lf 918820095555379338) (lf 918820095555379338)) (lf 1396146124410372118) (lf 991257) (lf 3350935)) (node (lf 3825410071) (lf 68723570860085) (lf 1876195) (lf 3408241)) (node (lf 1876141) (lf 118211393167559) (lf 1925351) (lf 136349643374616)) (node (lf 15906218125) (lf 13893197967) (lf 1711436585662906428) (lf 117660227125306)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 105564995944616) (lf 102158438002440724053245970) (lf 3449251)) (node (lf 9731956873) (lf 35737953542169) (lf 6241869901) (lf 3440975)) (node (lf 12550627467) (lf 139100906021037) (lf 1908841) (lf 3375485)) (node (lf 3825606697) (lf 1044949476249747592) (lf 134706483716275) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816485367955) (lf 958549) (lf 3309861)) (node (lf 14161240211) (lf 136902151184565) (lf 139103053652125) (lf 3408225)) (node (lf 1269903) (lf 175926222979120) (lf 59930565173291) (lf 105562780467216)) (node (lf 7181017131) (lf 8634058123378647646346) (lf 139104933028083) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 118211594469526) (lf 3522871)) (node (lf 100615582834823) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 1368227) (lf 1745091) (lf 8389501035) (lf 102264782405656)) (node (lf 4094042157) (lf 15906480269) (lf 136905641238713) (lf 119858981978166))) (node (node (node (lf 1140973579) (lf 16242221170) (lf 1140973579) (lf 1140973579)) (lf 100617327796375) (lf 51133398212635) (lf 3473729)) (node (lf 32437539397651) (lf 35738221977629) (lf 1892455) (lf 3539313)) (node (lf 3691323431) (lf 127008023109831) (lf 7315726385) (lf 100066027552796)) (node (lf 166029477363726) (lf 5436465229) (lf 139104597410012) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 120410819158163) (lf 3383707)) (node (lf 3422740499) (lf 66524816023577) (lf 8389369941) (lf 3162451)) (node (lf 120409073868939) (lf 139101174472861) (lf 8121032777) (lf 3383707)) (node (lf 11879653543) (lf 58829979607051) (lf 134156727894194) (lf 12886237248))) (node (node (node (lf 9740205152083657170950) (lf 117661569302606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 133602945163411) (lf 16443482325) (lf 3309867)) (node (lf 954862087519248530) (lf 136901614182553) (lf 1135028616763637916) (lf 3514795)) (node (lf 1286297) (lf 1597507) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 7181000715) (lf 7315497035) (lf 139104664576181) (lf 16241279011))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 16443220149) (lf 991319) (lf 3359035)) (node (lf 14429642899) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3391851)) (node (lf 10773348927599370633250) (lf 1876173) (lf 8389501005) (lf 113259898847256)) (node (lf 11879686315) (lf 12322848423588720623686) (lf 136905574121656) (lf 128655075131446))) (node (node (node (lf 9961593089371192508422) (lf 16913309820) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 101167352037526) (lf 12765570287955624935450) (lf 3178821)) (node (lf 50031738707979) (lf 68723839311901) (lf 1612345848116297798) (lf 3473779)) (node (lf 6912532487) (lf 8486466154191170060422) (lf 202317388120112) (lf 13087506460)) (node (lf 4362477613) (lf 5436465169) (lf 1139544861982818492) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a44ac4210899 0x82439b489789d6 0x131c1ef48998416 0x13fa44ec3fb1137) (w 0x140244fc341068e 0x1132450c15102aa 0x1c7c36548a386ca 0x229e3888644914b)) (q (w 0x1464454c46f0ed1 0x22b638f86709157 0x19ea457c0af05b5 0x22a444248b18c3a) (w 0x1c3e388870e9153 0x1802459c71f0c81 0x22d630d87278e4e 0x22de30f871d0c01))) (q (q (w 0x180435a871f0e39 0x22ee38f865e9173 0x18da45ec4050e89 0xd440af86870d66) (w 0x230630c86d0917f 0x68413e48c38a0a 0x19064568640918b 0x1bb2456c4210915)) (q (w 0x1c7638e88c78e3e 0x232628c86010b06 0x101e203840906c5 0x18cc465c7090dd1) (w 0x1a0a466c15f0ac6 0x158e1a885631196 0x1bd4314c6bf0c51 0x233e0be81f49197)))) (q (q (q (w 0xb62468c8b30dd9 0x82419b48d3847a 0x90408982da91ab 0x236606c845491af) (w 0x236e26184c510a1 0x1ff246ec1bd03ed 0x160a46fc7ef08be 0x1bb419b88e18ba6)) (q (w 0x90400a48e38ce2 0x39c09e48e582b6 0x23a6175833091cf 0x17b2475c25d0b95) (w 0x15fa476c5af05de 0x1b2a477c2050a42 0x144c22a46cb918e 0x23c612a8242918f))) (q (q (w 0x23ce0f081e50bf1 0x7e247ac8bb0ce1 0x168247bc6190c8e 0xc343ff48f98b6e) (w 0xc643f348fb902e 0x1ada47dc8fb063e 0x23f626887190e36 0x23fe40f87ab0029)) (q (w 0x19e4480c6bf0d79 0x1a62482c4d11207 0x1afc34d49078de6 0x194a484c6490d37) (w 0x1c6c339490b8c2e 0x1c7c354490d8e32 0x199a488c6b5121f 0x1c6c330461b8c36))))) (q (q (q (q (w 0x186e30d86ae8ccf 0x1ebe41187af0029 0x244e3e4883d0029 0x2456401879f0029) (w 0x1e6e3f5879b0029 0x2012391c7230c01 0xe9424747eb875e 0x22c4204917895e)) (q (w 0x186432349198f5e 0x23de47b86769237 0x1eac41f808b0029 0x247626384c5103e) (w 0x9b248fc8b30e2d 0x131440349218506 0x1ed63da80149247 0x249608a81190029))) (q (q (w 0x249e1a5834d0915 0x21b2494c4c310c5 0x1c7c327492b8986 0x9b4497c671125b) (w 0x13cc27a85f69263 0x1a8e38886a29267 0x24d62c1861d0ded 0x22dc338467b8cf6)) (q (w 0x5249cc335126f 0x1c923cbc7d10f2e 0x191e30086470de6 0x1874325493b83f2) (w 0x1f54147885c927b 0x12bc1b1493f900e 0x1f5422f87e29283 0x251638d87189287)))) (q (q (q (w 0xb424a3c1a502e5 0x2526338861f0cbe 0x57c32c87150c61 0x196615a827c8c63) (w 0x18d4117860d0c99 0x21543d58172845f 0x193633f83508c1b 0x1eae27984f50bf1)) (q (w 0x1f2643f87c902e5 0x184e0af86130c71 0xb6231cc5b70bb9 0x252e185833d03be) (w 0x178427a85bb128d 0x167a4a3c1570bba 0x253e277894d89ea 0xb624a8c30f05b5))) (q (q (w 0x13424a9c2db00c2 0x17417048b99172 0x255e26187ae92ab 0x1fba4acc11b0279) (w 0x108c228495b898a 0x257e045891492bb 0x25860ab815b0501 0x46c08b81130f5d)) (q (w 0x257e4af880492c7 0x25961a4834d08ad 0x167a4b3c6670ca1 0x87c16d49698b6e) (w 0x25b647b833492d7 0x1aaa349c71f0d25 0x16dc2ec46ab8e36 0x229e453865292df)))))) (q (q (q (q (q (w 0x122a1bfc34906fd 0x10444324971875e 0xba43c949739106 0xbfc49c497585d6) (w 0x1fdc174878a92ef 0x2024208881292f3 0x1e3417f888c92f7 0x25fe28c850292fb)) (q (w 0xa824c0c6cb0b05 0x52318c8790c62 0x524b0c96512c2 0x16723d3c81b0f4e) (w 0x6324c1c4ef09ea 0x8c416c418d82ae 0x13d42ed49858612 0x8ec13e498789e2))) (q (q (w 0x18643784989819e 0x1b7638f86dc9317 0x263617a81bd05a5 0x263e0b3816d0585) (w 0xcda4c8c207066d 0x12424c9c20711ee 0x265e1cc8995881a 0x1be237ec7110df9)) (q (w 0x187438046f98e3e 0x62e0d0818a8e3f 0x26663eb817d10c9 0x19424c9c17d1325) (w 0x13024cdc6fb0e36 0x37c00a499d879e 0x96c16d499f81ca 0x251438649a184aa)))) (q (q (q (w 0x268e33883328e1b 0x9a24a4c9490665 0x8a40de81fb114e 0xb840f081cc934b) (w 0x1c4c30149a785b6 0x26a60af80010c5e 0x1bea0dbc1b7037e 0x6f40fd41bf8e36)) (q (w 0x163c4cd826e9357 0x26be0a3875e935b 0x51c3b049b1900a 0x222c14788109367) (w 0x7dc3208334936b 0x26e610382eb136f 0x213cc21f04f1 0x1b32301c6050c06))) (q (q (w 0x251437746058cce 0x16424dec5f11377 0x187c4d149bf8b4e 0x190a4d1c26d0c9e) (w 0x270e33089c18e36 0x1dba4e2c43b0981 0xb4a4e3c28d051e 0xca419e48f591ea)) (q (w 0x27260de87fc8653 0x1f4a4e5c4c71095 0x131c42649cd898e 0x2746263884e939f) (w 0x21024e9c11b0919 0x9b24eac4c3098e 0x8a416a49d782fa 0x276e0be81fa93b3))))) (q (q (q (q (w 0x17ba30ec61d0cd1 0xbd42f746698b4e 0x30409e49dd894a 0x27860be850493bf) (w 0x13860ae84ef09c1 0x17aa4f1c8bb0e2d 0x186432a49e5894a 0x9a44cd859093cf)) (q (w 0x27ae262883e93d3 0x160a4f6c28f066d 0x19da4f7c4050416 0xba44a449f18c32) (w 0x1bc64f886f09293 0xb8c2fd49f1866e 0x8a44a449f38b4a 0x2506255894093eb))) (q (q (w 0x27aa4fbc4c71035 0x24bc13549eb898e 0x5f44d249f98666 0x1bee4e086fa934b) (w 0x1b424fdc6f30dc1 0x141413489e793ce 0x141430289d893fb 0x13540be81bd13ff)) (q (w 0x280e11482d09403 0x1e9a502c71b0dbd 0xa544d94a07898e 0x10aa4d9c265127e) (w 0x15542fe4a09887a 0x283630e82ce9417 0x1b7a507c8d103ed 0x1b7e2a181f71382)))) (q (q (q (w 0xb824e0c4c70fd9 0x130c48c4a118236 0x24664ea83d9011a 0x44c509c4c30fe1) (w 0x130c4324a15822a 0x28662618866942f 0x286e1a5834d0921 0x26c250ec4c7108d)) (q (w 0x273c1478295098e 0x1a7e389869e9363 0x1c4c3474a1f8cfe 0xd441d0867f0d1f) (w 0xb840ac89a68cff 0x288618785fa934f 0x2452511c5570be1 0x122c24780b70232))) (q (q (w 0x289e14a8814944b 0x2012514c03508a9 0x10842484a2b898e 0x28be2ab8580945b) (w 0x632367c7110d9d 0x130c4044711918a 0x28c617a877a918b 0x28ce016803507e5)) (q (w 0x135432b871f0b25 0x2344af471f84de 0x1bec2c9495f900a 0x28d61f58a2a8df7) (w 0x4f251bc3c90919 0x1fac4044a39822a 0x15fa3f5c4c3098e 0x14de0fa85010a6e))))))) (q (q (q (q (q (q (w 0x201a51dc4571245 0x48426480b708ae 0x122451d44c99012 0x132651a80630992) (w 0x231251ac37908ad 0x46c4624a3b8212 0x132609e8a3b0992 0x9b451dc8a703e9)) (q (w 0x13261f784c8947b 0x130c404842312bd 0x13262648a2a947f 0x1722515c4551245) (w 0x29062ec85e104ba 0x15fc0fa84f90a7d 0x186437686430dc2 0x1984332861f0c2a))) (q (q (w 0xbd42ab82d30cbe 0x59c10d4615837a 0x28fc248421b843a 0x1e7c1bc8925027a) (w 0x130c40484c91006 0x248c51584c7100a 0x13260728a24843b 0x12cc520846f1029)) (q (w 0xd8c1c98409029e 0x112c21d83f3079e 0x3543ac808b101a 0x1fac2648119145a) (w 0x20143cf8803133e 0x464248821d098e 0x1e7c401899f0fd6 0x87c170421d843a)))) (q (q (q (w 0x203c26a88108993 0x1b864b3826a8cbf 0x1e7e3cf8803133d 0x17823f5c5a50bb1) (w 0x259e14189258a2e 0x1bb432286d10a6d 0x195430f86170c32 0x1464136864f0ca6)) (q (w 0xb0229bc17d052a 0x874462461784aa 0x17740d6852e843b 0x1b2c28146198bb2) (w 0x82c29b46538b06 0x87610e89228d97 0x17c2368c9fb0a81 0x6f42ab81f7123e))) (q (q (w 0x192e49a864a918b 0xa0248fc1a10319 0x1d4c00a49238e22 0x8a437047538eba) (w 0x1c5c2f846e193b2 0x89c4d4475d8c3e 0x260428049358442 0x524c0c51902fa)) (q (w 0x13d4520416182c2 0x8f4140499f8bb2 0x28ae11e82e0944b 0x1f5251fc30b05b9) (w 0xb8c2fe4a438502 0x219c29b886a948b 0x220a523c76310ca 0x9b41148a4982fa))))) (q (q (q (q (w 0x19c430f864f04d6 0x28ec137461f866e 0x5f43b4464f82fa 0x292e29585d89477) (w 0x29362f9825f0655 0x212226fc4ef09bd 0xd7425f4a4f898e 0x1afc37a44bd897a)) (q (w 0x1bd62108450897f 0x294625783a9091d 0x1234529c43f0b39 0x6b42ee4a55883a) (w 0x24bc19b41ad8bb2 0x8bc0af492f84d6 0x7760ee88be845f 0x168a51bca370921))) (q (q (w 0x8cc13e4a57847a 0x296e355872094b3 0x126452ec60108f6 0x18c1da4a5f8986) (w 0xcca530c48d0916 0x16642e34a6385fe 0x46c16d4a6584b2 0x11ec3ae86a894cf)) (q (w 0x1d762ab853c8d53 0x115a45ac8b50d5d 0x12fc35e4a6986ee 0x1af6108857e897f) (w 0x15f2535c23d0b3d 0x1af2536c51b0806 0xb8c16e46bd8a42 0x29c61fd857c94df)))) (q (q (q (w 0x1802539c1c71455 0x1c6e38d87218e42 0x29d62f587198e32 0x4f2344c68906a1) (w 0x1c943004a778116 0x1a92379c6f30e4b 0x71c47246a58d7e 0xb5430e872894f3)) (q (w 0x278c2f84a7b8c02 0x298a4f1c2f505a2 0x19f432b4a7d9162 0x180413587290caf) (w 0x1134019845094ff 0x2a0e17a82d09503 0x2a16540837d0899 0x9fa543c3fb09a1))) (q (q (w 0x1602544c0350066 0xc40c64a8b87f6 0x1342546c27b04fa 0x23f42f84a8f880a) (w 0x1c7638e860091fb 0xd42548c51909fd 0x26ec2f546838d06 0x1c6c3304a938afa)) (q (w 0xb6a38dc2d30cc3 0xabc13f4a9584be 0x2a662db85f6952f 0x178454dc1a50a5d) (w 0x1a1e3438350953b 0x16742d182590b95 0x7660ec8562953f 0x1aba50fca1f06a1)))))) (q (q (q (q (q (w 0x47c24846af8d7e 0x1a6637986988d7f 0x22e2330c66105a1 0x296c23e46f38926) (w 0xd9c44e4a5b8c02 0x2a8e1bb844c9543 0x4f2552c0e508a9 0xd941f14aa7811e)) (q (w 0x2aae14683369553 0x2ab613e803104f5 0x1382557c2af0bb9 0x57426f44e1869e) (w 0x91e0ad824689bf 0x63a0c4c1570311 0xd34214418f82ae 0x171e27a85c68853))) (q (q (w 0x138a2e4c4f50b91 0x56c12244e382ba 0x10b61a6842c848b 0x72a0e4c1590391) (w 0x5640e641cb82b2 0xece1a583b2839b 0x10ba215c34d0855 0xd241be442f869a)) (q (w 0x90e0ad824286fb 0x172a475c4f511d5 0x5640e745cb89ea 0xede1a583b6839f) (w 0xed22b5c4f30ad5 0x13c429643b58696 0x14be278852e8a5b 0x15b2298c4f10a61)))) (q (q (q (w 0x13cc2b4456d89e6 0x23c60ad88f08ad3 0x62a558c32d1131 0xd34504418b82ae) (w 0x299627a8a649413 0xdb22d9c4ed0b65 0xd0c1d1436d8682 0xe861a183a08747)) (q (w 0x148a0e0c1530381 0x13b42da452389d2 0x16c627685b08b6b 0x105a20ac3450829) (w 0x5440c04417868a 0xdae1a0836a8303 0x135a26cc15509b1 0x55426d44d782aa))) (q (q (w 0x26ce4d9885c89b7 0x6da318c7c30c61 0x183c00041b782a6 0x184630880008c1f) (w 0x2303c6070001 0x182c00046098c12 0x182e317815e8003 0x57a317c63302bd)) (q (w 0x18dc0af46338c6a 0x18d6340835082bf 0x18021a8c68506a1 0x19f431546018e52) (w 0x18de38986c28c57 0x18ea33ec7130d15 0x1c4c31e463b8e26 0x181e38a86068c7b))))) (q (q (q (q (w 0x182231ac7150c69 0x1c2431746098e12 0x1a0638486828c5f 0x2341c6eb0d89) (w 0x1bac31940018dd6 0xd4637583508c67 0x1a1a307c6b30c1d 0x19bc31046858d66)) (q (w 0x189e33786268c43 0x19b232ec66f0cb9 0x19bc308466d8cde 0x55e0ab80148c23) (w 0x520b2c1650029 0x56400a415d82ba 0x56e0ad801482b3 0x520b1c1630029))) (q (q (w 0x1ecc00a466f8f42 0x1a2e3dc80148d0f 0x52359c7c10029 0x1f1400a46c38eea) (w 0x1bae3de80148d8b 0x5ca00ac7310029 0x340b94007800e 0x460088172801b)) (q (w 0x13620b9c7a302e5 0xd1c26b44d9868e 0x136e1a384da89af 0x135a26cc4e709b1) (w 0x139c26d44d789ce 0x1c2641487b489b7 0x138a389c34f09bd 0x10f453244e389de)))) (q (q (q (w 0x5761a7815c8e2b 0x1a1a19fc33f0cdd 0x20a40b9466f904e 0x1a1e416868a82e7) (w 0x1b0a345c8350d65 0x20e436246b38efe 0x1b1641886ea8d87 0x1a1200ac73b0029)) (q (w 0x2a0a22dc46308b6 0x9cc478446381f6 0x17b419785d48dd7 0x262c4a2870b0afe) (w 0x1ca63928721116e 0x1cc6006800702b5 0x167a3bac39d14b9 0x22fa3bfc4290172))) (q (q (w 0x1840e64387870e 0x1405989228f43 0x1ece0f081cc8f47 0x1ed600580b7134d) (w 0x16023dcc71d0b01 0x5d413f47bd8de2 0x46c1d5848e8f83 0x209e21d8a528f8b)) (q (w 0x20a62cf843d0b45 0x20c62fd81ed0ad5 0x184a41ac10705b5 0x3740ae4a5385fa) (w 0x1c742be4a5d81c6 0x2a0e49b833694cb 0x73234cc69907c1 0x1ef419a4ab380ba)))))))) (q (q (q (q (q (q (q (w 0x2ad620685a08f7b 0x22fa55bc0050241 0x37413e4ab98372 0xc3c2fe4abb847e) (w 0x1ee62ab87b8957b 0x123255fc3cb0bf9 0x1aa2560c0f5081a 0xcca354c557073a)) (q (w 0x241c1f24ac3926e 0x2b1e1718938958b 0x1632564c2830679 0x46c2474acb8b4a) (w 0x2b3e01089a8959b 0x2b462b0855f117d 0x17da569c5570af9 0x2b562e088319062))) (q (q (w 0x177256bc5c10bed 0xbac49c4ad98b4a 0x19ee33d833695b7 0x171a56ec0b90f45) (w 0x3d44b54adf84be 0x17dc56f85fc92d7 0x105e50f841695bf 0xf8444e802106d9)) (q (w 0x287e06a845086db 0x2b8625a84b706c5 0x14842c181970ba9 0x2b962ab85ea95c7) (w 0x2b9e1b2840d0899 0x10b2574c89d08f6 0x2bae22a844d0166 0x287a576c3fb1171)))) (q (q (q (w 0x35422a4a1f881a 0x23661bd88d895df 0x167a578c0db08a9 0xef41ef4af38b7e) (w 0x743084af58782 0x2bde1f183df00a6 0x12a257cc3cb0769 0x1052254c6810d62)) (q (w 0x29e2c7858d014e 0xf8c1ef80530745 0x160c1e281d88747 0x1152340c5190afa) (w 0xef429e46b186ca 0x184c36d453d878a 0x2bf60f081c895f7 0x123a57fc5a715c9))) (q (q (w 0x2c0e08f8b018762 0x2c1617083170399 0x1152583c30f05b9 0x95c1224b0986f6) (w 0x2c361708b0b85ba 0x2c3e0e3810f05b9 0x17ba588c0b504f9 0x2c5617a8b138e32)) (q (w 0x2c5e108829d11d1 0x10ac58cc0b90f69 0xa7410883309637 0x17bc2d785ad15a2) (w 0x71416e4b1d8be2 0x157c2be4b1f8616 0x16421fcc3f91643 0x2c9610f8b23881a))))) (q (q (q (q (w 0x9ea593c3b5091d 0x184c3834b29847a 0x12c425683629657 0x12c60728b08895b) (w 0xe8e1d1868f0c99 0x2b62347c2af0679 0xbd447e4b2d8506 0x95412348fd894a)) (q (w 0x61c597c28104fe 0x1d45544b3181c6 0x2c22554c13d08aa 0x17242ee4b3381d2) (w 0x2cde1758332966b 0xcd2086c10d0919 0x9d40c44b3985d6 0x115428a80310342))) (q (q (w 0x9e614182789677 0x2cf62e182a90bb5 0xdcc59dcb3b0bc1 0x159c18b85fc967f) (w 0x170c18985fa9683 0xb7405a82449687 0x15bc2704b4585b2 0xd6c1c98a40968f)) (q (w 0x2d2e2bc85f09693 0x2d3639186fd0b19 0x140a5a7c23b0501 0xaa42ee4b518a2e) (w 0x2d5612f85c896a7 0x149c5abc2b30bc1 0x2d6e30d847c96b3 0x2d7629781690b91)))) (q (q (q (w 0xb625a9c5bb16a5 0x168a5afc23d038a 0x243c5744b61884e 0xf2c2454ae98d26) (w 0xf3c1b14b6387a6 0x2d9e11e82da96cb 0x1682569c3fb15a5 0xb725b4c5bb0472)) (q (w 0xbe41994b6b8236 0x17e418c84ba96db 0x16725b7c5b71532 0xc2c19e477f8efe) (w 0x17162e285dc96e3 0x2dce1ad85c10c31 0x16342c9824d0b69 0x2dde2b385f896eb))) (q (q (w 0xd8a56acad506c5 0x177a56bc94115ae 0x12b42474b798506 0xd6c1b78aea895b) (w 0x2df61b28aee96f7 0x12ea5bfc6350d19 0x8443094b8186b6 0xc3c16c4b83841a)) (q (w 0x1a1438285b0970b 0x1c9c357847e970f 0x2e2e59585b09713 0x2e361298437170d) (w 0x2e3e21280e108a1 0x2e4620d85b90b39 0x2e362f88b8d0bd5 0x17625c9c42508a1)))))) (q (q (q (q (q (w 0x107c2464b958a4a 0x436213810c883f 0x2e5e05b80af14d1 0x2e6629382b30bb5) (w 0x160a5cdc35d0ad5 0x14642c14b9d897e 0x2e8630d82d2973f 0x2e8e210836f0899)) (q (w 0x17ea5d2c5c30bb9 0x7ac2fc4ba78b7e 0x2eae0fe833c9753 0x2b425d6c25f0bb5) (w 0x11f22d6c5af0b5a 0x2cc0ab4baf81f6 0x39409e4bb18062 0x2ed61bc84549767))) (q (q (w 0x2ede305863d0381 0x7da5dcc1410e65 0x22dc4714bbb8366 0x2efe1748938977b) (w 0x12425e0c1490e65 0x2f0e211845707da 0x1d525e2c29f0fc5 0x241459c4bc781aa)) (q (w 0x11bc5e349058932 0x17c25e3c7e31286 0x14845684bc985ea 0x71c1704bcb8a3e) (w 0x2f3e3788a2e979b 0x57a5b6c29916d9 0x12420ffc1ff0406 0x95c1704bd18236)))) (q (q (q (w 0x343cb4bd385ba 0x184a5eac7db0022 0x1c5ea4bd7853a 0x2f6618c82dc97ab) (w 0x2f6e24780b70915 0xb62190c3210bf5 0x44c3cb4bdd8472 0x1f6c5ea4bdf822e)) (q (w 0x2f8612082da97ab 0x2f8e11c85bb0b3d 0x15025f2c5cf0bd5 0x2d416c439b8736) (w 0x82c0fb4be785ba 0xfa41cb4be9837a 0x12bc24883b507da 0x12321f4c48d1282))) (q (q (w 0x2d7430c43ed9282 0x155429f4a419482 0x2fae2d285de96bb 0x1a425f6c2590489) (w 0x266c13646918c5e 0x17842d282830b1a 0x2ec422a499b8bb2 0x2c42284bb1889a)) (q (w 0x279e4f3850497df 0x7e25f8c93d03ed 0x6f4507464b8c96 0x37c51c4a0f945e) (w 0x23d647a83349473 0xcaa4fcc28d13f1 0xa344974bf384ae 0x24c64988336925f))))) (q (q (q (q (w 0x2d925fac0b102b5 0x2d96248848f0876 0x168c2ce82590485 0x2fe62ae85ec97ef) (w 0x268e174828d1345 0x168a5fdc4210b45 0x2ff6210859d04b2 0x168a5ffc1d31351)) (q (w 0x30062108bfd0486 0x25724ddc9bb1445 0x454503495d81be 0x2ce2601c9d50232) (w 0x273a5e7c213179e 0x268c3c04c0588de 0x268e0a48141100a 0x24c2603c5a310d1))) (q (q (w 0x279c1374931851a 0x37c3d749e789aa 0x6ec3074c0981ca 0x187419882d303fe) (w 0x1b5411382211162 0x7fe0be850513fa 0x87c11482811399 0xb84184824493fb)) (q (w 0xf4c2b64c0b85ba 0x270e4e182ce981b 0x5f44ed88a704dd 0x303e202873e914f) (w 0x30463b080df0ea5 0x217c17484b30f05 0x21640de89b9136e 0x81c248848d075a)))) (q (q (q (w 0xdec0ff8a1c9373 0x300422b84d306ca 0x5c4fa89cb0842 0xd8a0ffc2e9139a) (w 0x5f434349f586e6 0x6f426a89fe9827 0x27fe0be85710d8a 0x115c37e840d0b25)) (q (w 0x27fc4ec83650cc6 0x1b1434381bd09aa 0x1e5c11485710ae6 0x2584600868b12c2) (w 0x46408a815d0f36 0x278a4ecc0f50236 0x91c13e49e3894a 0x6340b481a113ff))) (q (q (w 0x1ac45004c15965e 0x219c50b8c150fae 0x3d42c285710ae6 0x255c08b84c30fe2) (w 0x115260bc13513b2 0x82c3294c19826a 0x21ac3a08519080a 0x167c10e85b70292)) (q (w 0x263410f82e91256 0x130c0de82d505a6 0x306e0a4821c931b 0x307610582090e82) (w 0x2634332891b03ea 0x6f40be8c1906ca 0x15cc43384df142e 0x4d44b280f50ae2))))))) (q (q (q (q (q (q (w 0x1fc408287850986 0x45c09a89d90986 0x5244f78740983f 0x2524332821d1316) (w 0x9fc10f828305aa 0x130c09a80f50502 0x263430285029293 0x6f407a894902ea)) (q (w 0x21ac2db86188c0b 0xd941b786050a32 0x307430a892b1252 0x11542618a1701ea) (w 0x15c42b9886709be 0x305c4348c1f0fae 0x259426187850fe2 0x27644ab8117020a))) (q (q (w 0x5e44d44605826a 0x15c4433461582fe 0x301a4a4c4c31257 0x25242998a0109be) (w 0x115c1b284c30fae 0x2d405b8a171246 0x27643028b97142a 0x137e09a896501ea)) (q (w 0x17ec2fc83d30975 0x4d45da84de8c0b 0x2636105873489bf 0x7d413781b30991) (w 0x7e403c81b68993 0x155c43349d983ea 0x169428b8a930ae2 0x129420285dd0bc2)))) (q (q (q (w 0x50c0a487850e82 0x28bc4954a018986 0xa0c13686551316 0x5243a084051402) (w 0x3543b18931043a 0x21ac26180c1183a 0x21b43b1817d08de 0x137c09e80d50986)) (q (w 0xc0431e860a9257 0x16944ee85ef0382 0x14742b080770bb2 0x16040fc84e90a2e) (w 0x246c4a289ef145e 0x54c32a86511316 0x5f42028a3d04da 0xd045bf836a8603))) (q (q (w 0x194c275855f00f2 0x169428b8a930c96 0x11b423485dd0bc2 0xc04141863d880a) (w 0x82c1ec844302fa 0x195c49049dd8182 0x1e3451786f70c7a 0x24c410e81430ae2)) (q (w 0x10144ee817d0416 0x18f606083d90886 0x6cc0de8c0b0e69 0x9241158ace9243) (w 0x9b42828201040a 0x1b340fa81fb04de 0x14fc50286430ca2 0x155c3a484d51242))))) (q (q (q (q (w 0x12c1d78747145a 0x1d0c39780150ae2 0x1b360be81490e72 0x874397c2091261) (w 0x18f4490c17d0d9a 0x18f607280df0182 0x6cc3b585550aa5 0x25140fa8a230be2)) (q (w 0xcd433886731166 0x87c32749dd8412 0x1d5c16e82db0366 0x8244ee82e305d6) (w 0x145c28049dd82fa 0x1bb414188a50bc2 0x1dac517830109aa 0x1d3c2b884050416))) (q (q (w 0x277410e81430d9a 0x5f451684e10eda 0x110c31e8c11075e 0x35406f80c109ee) (w 0x82c498430181ca 0x50c10e817d1242 0x123c1d787530d66 0x239c1808493094a)) (q (w 0x39406a80df0182 0xc0649584df027a 0x112c20c899d07e5 0x8740a1863d8922) (w 0xebc0be848f0e5e 0x30448987710d9b 0x4f407280d501be 0x1dba490c92b09be)))) (q (q (q (w 0x37c06086c30d9a 0x137c09e80e501aa 0xc0649083011256 0x5231ec63d091d) (w 0xebc3a986c50d96 0x50c0a4863d075a 0x39406a80df0182 0xc0449584df027a)) (q (w 0x1b3623787528d97 0x124c0be872f13b9 0x1c4c36683af091e 0xc04365821d0ae2) (w 0x354072892b1242 0x137c09e80c101be 0x2d24520430189ee 0x1244225841907e6))) (q (q (w 0x1f6c27b846f0fc6 0x130c3eb83af145a 0x35407287970eaa 0x137c473830101be) (w 0x150a180c4df027a 0x6f42ac84690cfe 0x262c4fd87cb0b02 0x163412286ff05b6)) (q (w 0x17642d285c30be6 0xe043f087d90f9e 0x1f5c3e887db1282 0x1024399820b178e) (w 0x13541f983f50726 0x1f844a0840d0896 0x1f7c516848f0922 0x1d542b8804b075e)))))) (q (q (q (q (q (w 0x37c06a80e50f2e 0x1f6c26187d7027a 0x137c47383d90fa2 0x302c4e4467f8602) (w 0x25443fe46cb8366 0x1b2c327821f0452 0x1d2a365c537111e 0x1b2e365820b08de)) (q (w 0x28f2366c4d51335 0x1fec3a481bd0416 0xa0c12282db0d9a 0x17642f085c30be6) (w 0x1642365c17d0d96 0x194411486cd837e 0x91416d826d0ff2 0x16942e185f30506))) (q (q (w 0x11bc44585d90bc2 0x102c1c986cb1112 0x5f4397821d0292 0x1dbc10589808817) (w 0xe4c204899b0e56 0x1dac3b6894109aa 0x245c0be840b0ece 0x35406f80c107ea)) (q (w 0x103422583f30ae2 0xebc516848f0922 0x19fc18084df11ce 0x3074523440b801e) (w 0x1b2e29984f70986 0x2762490cb730859 0x1b54111822b127a 0x194c28289ad0a3a)))) (q (q (q (w 0x113430c83650b4a 0x13540be84f716f6 0x30427b88691242 0x17ea329c82110c2) (w 0x17741ac83390976 0x2dcc0a185b70c32 0x130c32946d59252 0x7d2329c92901be)) (q (w 0x10143294921927a 0x1d02329c3010cfe 0x1b5432949298986 0xc0406a84f70d96) (w 0x8740a489290416 0x19fc060817d0e5e 0xc0620589490816 0x102c18084c30ec5))) (q (q (w 0x6f4327430181aa 0x82c362868b0452 0x542b88c010f36 0x5645fa814905c2) (w 0x5f43978a1b043a 0xc040ae89570ea6 0x30406f80d501ca 0xc0633f84df11ce)) (q (w 0x4f2205c22904d1 0x21ba180c4df0602 0x11bc29146538ae6 0x181c4c586d713de) (w 0x5ec0bb865501ee 0x82c51e826b0dc2 0x1784442467f8452 0x1e2a365c283052a))))) (q (q (q (q (w 0x187c33f821d0286 0x220c3db882b037a 0x87c497461f8416 0x50c098821d05b6) (w 0x91412c85f88cff 0xc3c0e182db0ad6 0x19fc31e814f1816 0x82c365861f0fee)) (q (w 0xe041c984090e8a 0x112c1f983cf16ca 0x123c2b884911102 0x1da402583af145a) (w 0x15cc343882d0fba 0x28e406080d501ca 0x194c26f88e7027a 0x82455544df8602))) (q (q (w 0x137c2b98a168c3f 0x130c3eb43018602 0x18f632081f489bf 0x26a2320c4c310d1) (w 0x2112365c34709ce 0xe4422a46d5898e 0x1b8637a8b2e8daf 0x1b844fb80351761)) (q (w 0x46c08c8c0313aa 0x1b8618089d5027a 0x15542b289e313a1 0x17f457e8552905b) (w 0xdd41b18a41105a 0x121436a89f708aa 0x13844e582290832 0x1e0460185750842)))) (q (q (q (w 0x114424480f50212 0x131c3f686e1139a 0x275409e811b0232 0x26bc10e482d8602) (w 0x273c4d881ff08de 0x206442184f7105a 0x300c08487810f4a 0x46c26387ed01ea)) (q (w 0x1b844e689d5027a 0x2c2450e41ff8602 0xc0409e8c0303fe 0x7fe18089d51472) (w 0x10fc1b183731129 0x26c4135821f0b42 0x273406086d513ee 0x275451b848d01ce))) (q (q (w 0x1b860ff81350602 0x10fc2d088f10bbd 0x2254284837306c6 0x150c37286570dc2) (w 0x27dc60084d30e26 0x28dc24680e70daa 0x293c0de82c70732 0x281c09a84910762)) (q (w 0x27540ff80df01ca 0x131c3af46e18602 0x24ae14185dc905b 0x19544fd85570a81) (w 0x274421f892b04d6 0x27541b983ed06c6 0x8a40de81350182 0x7fc07389cd1396))))))))) (q (q (q (q (q (q (q (q (w 0xc044fb86d5089a 0x28740be89e69257 0x30422683651256 0x39c4e689cb0452) (w 0x1b84602830103fe 0x28dc24680d5105a 0x12441d88a4f0732 0x37c0728a07026a)) (q (w 0x1b8618089d503fe 0x209c44a850f0e25 0x27e410e830f0982 0x95c1718131048a) (w 0x270417082dd043e 0x28dc1d880650dc2 0x3044ea8491091a 0x281c07389cd026a))) (q (q (w 0x35441680df01ca 0x1b32370c30103fe 0x9ac4e886510b4e 0x15ac4e789b10bf2) (w 0x273406085150a4a 0x7fc225840d01ce 0xd8c21084e31396 0x275437084190daa)) (q (w 0x1c7a495c30113ee 0x1774298471f82fa 0x287428a892b06b2 0x71c52784e30e3e) (w 0x95412c818905ba 0x9140b4816d04ae 0x4d406089f7043e 0x39450380e7139a)))) (q (q (q (w 0x7fc225840d01be 0x275437084211396 0x19a44e8492b8602 0x19c4199821d061e) (w 0xb8c328892d128a 0xc4c294800c9293 0x1c342ea45299282 0x14a44e885a70cd2)) (q (w 0x9b40ba85150a2e 0x27544e789b11292 0x124c17186d513ee 0x96c19c82c08a53) (w 0x2d52386c5dd035a 0x275c50e49578be6 0x273c4d885291292 0x123c4ab870d0926))) (q (q (w 0x71c03281c309c6 0x27dc49582e105b6 0x273409a80d50182 0x37c0728a0701ce) (w 0x272c20c81ff0896 0xc044ea86e10842 0x12bc18e80728a53 0x19a40d989d100ce)) (q (w 0x19443338945059e 0x1c344e789b104d6 0x2754249848312ae 0x27e410e81490286) (w 0x27344e5822905c6 0x1694386492b905a 0x1bf413585911362 0x6f416786631216))))) (q (q (q (q (w 0x24ac24783b1149e 0x8a420689d505c6 0x2cea495c9cd1396 0x2b7c4e849498a4a) (w 0xb3c2c885550bce 0x27ec33381bf0a82 0x26c413586550ca2 0x6f438f8a1d1292)) (q (w 0xec41b18a4f09c6 0x27dc24783990756 0x281c09a80c10daa 0x112c20680df01ca) (w 0x14a44e082290832 0x275437084211396 0xc040ff80e7139a 0x7940f780668e3f))) (q (q (w 0x2744257856a9293 0x19440df85910b4e 0x103406089b104d6 0x273429489c10452) (w 0x10844e589cf01ce 0x1b8438f84831292 0xc040728a0713aa 0x26060ff813501be)) (q (w 0x5f403984c71345 0x15bc2a38a1d00ce 0x20b42fc89491302 0x39450384191256) (w 0x120c06a813501be 0x274425984af0b4a 0x19440df85910b4e 0x103406089b104d6)))) (q (q (q (w 0x273429489c10452 0x272c4e781ff01ce 0xc044ea86e10842 0xbac4fc44af8e3e) (w 0x9ac59685909303 0x1e024cdc90b0dfa 0xb3c17a89a3898e 0x13041ea80670366)) (q (w 0x27444c0821d0286 0x17842928a1c9303 0x9ac137828302fa 0xadc30f821c9353) (w 0x6b42fc8949001a 0x6fc2c885a50bba 0x26044a089a90ca2 0x12bc4cd86750cc6))) (q (q (w 0x8a4495871f0906 0x10644e585291382 0x2754370840d0842 0x4d406086d513ee) (w 0x39450380e7139a 0x7fc06a882d01be 0x50c4d141ff8602 0xc0617582f5043a)) (q (w 0x27ec257c5570a7d 0xc040de82cf0cca 0x27f401689228a53 0x7fc09c8529043e) (w 0x270a294ca1d09aa 0x14a44e689db0452 0x7fc03a81bd0602 0x265c2c94529943a)))))) (q (q (q (q (q (w 0x190c50281bf0a86 0x2fba331c4d513b6 0xb7412b82450846 0x273433181b305c2) (w 0x272c0ff813700ea 0x124c511467593aa 0x4dc503805f091e 0xb8c4ea89d103fe)) (q (w 0xce4199821c8dc3 0x1b84016827f0506 0xb8416e823b05c6 0x14a44e08675026e) (w 0x1c5c38088b113a2 0x114420685930df2 0x287426a81ff0272 0x6cc25746759396))) (q (q (w 0x164c37f89fb0cea 0x7fc09c8451081a 0x27444e58a1d09aa 0xb6c02e87b2895f) (w 0x2704257821f05c2 0x7fc09b89cb0a52 0x1152257c53313a2 0x174294ca07005e)) (q (w 0x4dc10f82e10ceb 0x7fc09c84510846 0x108c33a46e193aa 0x27540ff813908a2) (w 0x124c58185288ceb 0x164437c87170cd2 0x272c211840d0b4e 0xb7417186e113a2)))) (q (q (q (w 0x10842578a4f0cea 0x4dc4ea813908a2 0xf4c2a9452983fe 0x267a1d4c3a9091e) (w 0xea61d483630dae 0x4dc33a8529139e 0x138420c86d512ca 0x114421084af149e)) (q (w 0x14a64ea81ff0272 0x138425783a9149d 0x106436a81370842 0x4e44b289d508a2) (w 0x26c44f443a983fe 0x2cba257c17d0452 0x12ba270cc15005a 0x7ea257c9cf0b4e))) (q (q (w 0x12bc1d481b31386 0x13844e6817d0452 0x274429489c10602 0x108c2068a1d00ea) (w 0x4e422884211396 0x140a180c9d503fe 0x23041d4c5190d62 0x273c4d882690caa)) (q (w 0x27341148a1d02fa 0x10844e5842309c2 0x27540ff813908a2 0x1b5c3f544af9382) (w 0x29440df83630b22 0x26941348a4f0ca2 0x1b544b2813700ea 0x28740be8419081a))))) (q (q (q (q (w 0x108c27089cd0452 0x4e422884211396 0x12bc4e089d503fe 0x1b5c2f045298602) (w 0x198a328c96506c6 0x29445278663837a 0x12bc29482830ca2 0x270427089cd0452)) (q (w 0x287436a813700ea 0x10844e584230832 0xc040ff813908a2 0x255c16e44af93aa) (w 0x281c02f805d091e 0x1b5c22a85d9005e 0x1b544b2813706c6 0x114421084230832))) (q (q (w 0x12bc4ea81ff0272 0x14a6528857489c3 0xc040ff813709c2 0x4dc29444e193aa) (w 0x14a64ea830103fe 0xb6c2a387150bf1 0x16ac45f465185ba 0x13ac0ea83c30b52)) (q (w 0x15fc2c1859102f2 0x262c10f81f9113e 0xb8445988a50df2 0x54c0d986710cee) (w 0x87410489b7066a 0x15d432882e3061e 0x287409b80750a32 0xc0421089cb081a)))) (q (q (q (w 0xe0427089cf095e 0x106436a852906c6 0x4e44b289d508a2 0x169c2ea430183fe) (w 0x1386263873c895f 0x1152294c2dd1381 0x123c36a894106e6 0x275409b805f0602)) (q (w 0xdce0ff813912ca 0x288c0de82e30a51 0x1bbc49e894503ee 0xdcc4e88a2f0dee) (w 0x123c249856f149e 0xc044ea813700ea 0x1014105805d00be 0xdce0ff808109c2))) (q (q (w 0x11442118b09140d 0x4e44ea830106e6 0xb8c4db430183fe 0x1bec0fc43738366) (w 0x137c509817d0452 0x190449187b509aa 0x285c21280b90416 0x1d448c89291432)) (q (w 0x10342b9808d0112 0x4e418083f108ae 0x8a433144df83fe 0x1384170879a89c3) (w 0x5643cb86c50d0e 0x2f0c345896102b6 0x15cc1f784df145a 0x259409b80750ae2))))))) (q (q (q (q (q (q (w 0xc04046808b0272 0x81c59c413983fe 0xc062b8885883ff 0x137e09c89eb179e) (w 0xbd425288c50601 0x137c10e81430f06 0x82c262813913d6 0x10ac24844df880a)) (q (w 0xebc2fe843f0b6e 0x784479800b0232 0x22fa294c1cb039e 0xb5416984690496) (w 0x4f22d4c49101ea 0x12142cf85db0dd6 0x19062158a990b6e 0x194608a80b30279))) (q (q (w 0x19063288b730c81 0x216c331c5b70b39 0x16a41cc86df09aa 0x14642aa885d0c82) (w 0x1ac01d803d0a2e 0x2544f78581078e 0x199c31486ed0126 0x7dc32186491166)) (q (w 0x1c4c42c8857037a 0x1e0c3b085710ae6 0x1ea442a8143028e 0x82c2628853103a) (w 0x98405e403b880a 0x17fc099843d015a 0x12cc2aa80691372 0x15040498109027e)))) (q (q (q (w 0xba450286290f06 0x26dc321864905c6 0xeb442c81bd03ee 0x12cc247403d8732) (w 0x6f418040698212 0x98617489b700d7 0x87401e80690f06 0x256c26f885f0076)) (q (w 0x131409c88db13d6 0x26ca01dc4050416 0x3c43ea89930c72 0x4e4196814f01a6) (w 0x229c3ea403d8122 0xb6c0d9821f047a 0xf410e830f160e 0x12ac215857310ae))) (q (q (w 0x1a4248848f0ca2 0x46c09e80c113d6 0x1f5201ec13911b6 0x2fd442b88a701c6) (w 0xb6c2b981b3043e 0x30440f830f160e 0x26cc4b3864a878f 0x82c09c817d1326)) (q (w 0x37447f44df843a 0x15cc42b45a981c6 0x16a43ea84df0c83 0x27ac01e83af078e) (w 0x4e446d811b027a 0xf1e0be8640807b 0x1bdc49e84df83f2 0x19d61d68859145e))))) (q (q (q (q (w 0x1d841f9867f1339 0x10ec47f80d10066 0x19d4248848f0ca2 0x46c09e80c113d6) (w 0x19d609c885f11b6 0x26dc33fc1b300cd 0x130410e82ff07aa 0x4fc0a3843b0f06)) (q (w 0xebc35f80eb091e 0x1f5433a80030016 0x236c08d813d13d6 0x26f233ac13910be) (w 0xb6c2ab8a2f05c6 0x10ac539823d10b2 0x1afc24784930876 0x19d406e85a9075e))) (q (q (w 0x46c09e803d10be 0x4e446d89eb0076 0xee202820b098a 0x124405c85730f45) (w 0xb6a01ec13707de 0x2e41f44675960a 0xe428b885f0cea 0x1bb404a89ef145e)) (q (w 0x215432488b30c52 0x2164202820b103e 0x82c26284df098a 0x1f5404581370ae2) (w 0xec046891d007a 0x4e426289eb11b6 0x4e42b889ea8073 0x216c270864089bf)))) (q (q (q (w 0x138642c87d5084e 0x137c27083ef0921 0x247401e803912b6 0x27ac01d8137011a) (w 0xe6262813911b6 0x82409c826113d5 0x22cc5dd82e08077 0x187c4978671043e)) (q (w 0xdcc170403d8412 0x10ec215823d05b6 0x16a41d786bf091e 0x30401e87d501ba) (w 0xec3f7811b027a 0x8743b087830412 0x2240a481450282 0x236c4f580390e7e))) (q (q (w 0x1c4a01cc4c50272 0x29342cf803b8ae6 0x10ac11e82db0262 0x1afc0e1848f0876) (w 0x4f406e85a9075e 0xf1c0fa403d8236 0xb8c19a86711166 0xf1e327864084c3)) (q (w 0x1f5413082db043e 0x46c09e80c1007a 0x3041e3403d865a 0x123a130c11b027a) (w 0xf1e35f842b0876 0x1f542d4823d075e 0x87c058826109c3 0x46c09e803d05c2)))))) (q (q (q (q (q (w 0x9864dd8a2e807b 0xb6c171830f10be 0x124c21d842b047a 0x16a41d786bf091e) (w 0x3aa36ac11b01ba 0x73236fc0030016 0x87c14182e11296 0x19040be864f147a)) (q (w 0x101436a87d50dbe 0x8740a381490e7e 0x137c42c89eb007a 0x1d409e80c1098a) (w 0x4e446d811b0072 0x19062028a2e807b 0x524583873f10be 0x262c3388335043a))) (q (q (w 0xb8c2628655125a 0x9bc270465585ba 0xb8410f80b10caa 0x27ac01e81b303e6) (w 0x30426284df10b2 0x46c01c8075027a 0x1cfa01ec13911b6 0x7ce10582091836)) (q (w 0xabc270c46f10b9 0x1cc18e81e9067a 0x1d840a183d50982 0x4e42628149028e) (w 0x7a629484e080e7 0x155c51782f51379 0x72c4a481e910be 0x124c21d807300ce)))) (q (q (q (w 0x16a41d78491091e 0xf44ad88db13d6 0x1d840a1878303e6 0x52439f8405028e) (w 0x1d409e8139098a 0x18e2033c5330072 0x14dc51e885d0506 0xf3c42b84c102fa)) (q (w 0x10ac01983f30ae6 0x123c328843b01d6 0x50c46d89eb0922 0x4f406081470ec2) (w 0x256c0de803900ea 0x19c3ea81f3007a 0x27aa039c139098a 0x15020e5c1390ae6))) (q (q (w 0x183c502815f0ab6 0x89c11086430522 0x5f432781f5147a 0x1cc1cc81cb10ae) (w 0x1ea40de80670faa 0xf44ad8853103a 0x1e40a3876103e6 0x13140a4873f00ee)) (q (w 0x1d409e80c10272 0x13144f583010072 0x5f452140678272 0x11a4344407382ea) (w 0x147428d85590c26 0x22cc37689ef0b02 0xbb4178807303ea 0x1ea416a82d3043e))))) (q (q (q (q (w 0x10142628853103a 0x2a5c3ea4073837a 0x14640ba817d10ba 0x262c48d89ef03ea) (w 0x15cc42b80730cca 0x4d418084c5037a 0x1d8439f806701ea 0x50c0a381490f06)) (q (w 0x7cc01e895b13d6 0xb4a033c139098a 0xcd433888bb00d6 0x3d4084878305d2) (w 0xf44ad88db13d6 0x87409c84c503e6 0x145442b406b80ce 0x5d426984f90a2e))) (q (q (w 0x262c0fa85430b06 0x19c433b88b30dba 0x1e62d4813c80e7 0x4040488123029d) (w 0x34c311862d00fe 0x28c3ea86070002 0xb3c00f817d009e 0x22cc45d81f505a6)) (q (w 0x11cc26383350ce2 0x4e440e87a911b6 0x187c3ea4001843a 0xfac202807900e6) (w 0x1d8439f8399075e 0x217c09f814100d2 0x417482eb0f06 0x6f42b9813d10ae)))) (q (q (q (w 0x87403584df10b2 0x7cc01e895b00ce 0x27ac262803900ea 0x123a000c13911b6) (w 0x38c5fa40398926 0x10aa01ec27f04f6 0x5d40fa40678876 0x59c0cf832880d7)) (q (w 0x38c0c6816900e7 0xb3a051c27d04f6 0x14fa080c22105de 0xdfa09cc1bd09aa) (w 0xb5c14041cb8722 0x7ce26a858e83d3 0x17e210ec5b714d5 0x13c43988567062e))) (q (q (w 0x6b42ec88f104aa 0x16741a680b90bba 0xf8a180c5b70b3e 0xfec39e432986ce) (w 0xf562c1837f880a 0x7ea1f5c3ff0b05 0x5f449d44df8c8e 0x2c7c15d87308a53)) (q (w 0x187c407453784aa 0x188e44c83d48c0f 0x56a316c0630765 0x7b416e811701ca) (w 0x354160464391e2 0x190c0f8830b0c9f 0x7142b786190dae 0x177412a873111e2)))))))) (q (q (q (q (q (q (q (w 0x16741a680b9035a 0x190e2ec84f10b3e 0x79c2a9862d05b9 0xeca0f3c1c503d6) (w 0x190c0f7855300b6 0xd642b8842103ce 0x23c40e2856f0c32 0x6b42ee82550e62)) (q (w 0x167c2ce834d0172 0xf8202dc5d909e2 0x29f437b41e787f6 0xf544278781100a) (w 0x188a0f7c89903ce 0x40f786930dda 0x34401b8075010a 0xb740ad82c1062a))) (q (q (w 0xe6424483b10a6e 0x1cc40e285170506 0x23c41a684f104aa 0x20120c5c18b0172) (w 0x15f42bf83fb0412 0x154c0f68b6a83df 0xe5402d877f0316 0x15bc30c835b0722)) (q (w 0x13c439881c50ae2 0x6b42ec88f104aa 0x2e41a683010bba 0x180202dc59f0b3a) (w 0xf56175818b941a 0x21dc00680070d15 0x15542498abc8a6f 0x34003879a8c47)))) (q (q (q (w 0xb72316c0110fea 0x10ec2164643822e 0x10fc2e34651890a 0x1a2e2fe86558bf2) (w 0x1c00680111229 0x20a447546d5901a 0x44c09e46e18b3e 0x45c48a46ef819a)) (q (w 0x96c16c46f98226 0x159c32a8b408df7 0xc5c5a24655862e 0x1c0621d84288dff) (w 0x17ec2fc83d30ad5 0x1e8e0f2856a8e3f 0x1e4a37dc2550df5 0x1d3a3d9c4990936))) (q (q (w 0x1d8a3dac79108de 0x1de23f5c86b08de 0x1a4c1f0482d8936 0x184c36484d8914b) (w 0xf7e1ce83de914f 0xed2462c1490e69 0x1ab21dac491146e 0x236e23d8365158a)) (q (w 0xb82475c0e712c1 0x2144b049198172 0xb6a48ec0e70102 0x2fd45534929848a) (w 0xd7421684509257 0x24a64d08928925b 0x21b2497c54f0e25 0x24ee3d98785094a))))) (q (q (q (q (w 0x17e24a4c24505c1 0x13543ee495b8b6e 0x264e18982d89303 0x2a724cbc5a51569) (w 0x266e2ee85c906b6 0x65c12783c1070d 0x17b42f5857d03ae 0x14642bf43878afe)) (q (w 0xcf24d1c209133b 0xe7434c49a5861e 0xc4c2fc46998996 0x1bf42c949a98b86) (w 0x26be15d89a4935b 0x176a4d8c001126d 0xe7423f49b78576 0x26ee2ab8a649373))) (q (q (w 0x7e24dec1bd0a7d 0x1b8413e49c19212 0x272e24985fc9387 0xc96192816d064d) (w 0x2a0a193c5730a5d 0x230c39249cd851a 0x3ec5c448c389aa 0x1d4c23286c2939f)) (q (w 0x275615785e093a3 0x275e22f84610edd 0x91a4ecc46f0ec1 0x276e12c85990172) (w 0x275c4eec9d910b9 0x279e1ce888c93c7 0x27a63af8461107d 0x23fa4f5c25904f5)))) (q (q (q (w 0xe4454249f792c2 0x11843b549f9889a 0x2806230876c93fb 0x9fc13d80b1048d) (w 0x283608989f6940f 0x284e07388e7022e 0x176250ac5e113c5 0x24ea50bc4f509e2)) (q (w 0x160250cc493091a 0x287637684931416 0x1e5a51ec3fb0fa5 0x138a066c0cd01a2) (w 0x10fc4ab44e3869e 0x194605b865092af 0x16a2521c4f11535 0x117c4ec45a981ce))) (q (q (w 0x33606980cc93b3 0x1e2398c0110e61 0x554365407991ce 0x19560b686548d97) (w 0x2a7a523c92714c1 0xd1420b4a4f9306 0x29861b08b72882f 0x2e1a532c0051661)) (q (w 0x286c5b24a7d89da 0x2a5e2758ad09527 0x2f2a482c4c31209 0x13ac2d64a9b89d2) (w 0x18560a886148b5b 0x79a398c1730e61 0x131c54341e7898e 0x1dd62658774898f)))))) (q (q (q (q (q (w 0xd9c1fe807b07c5 0x263c5b84a87898a 0x18c24383b6953b 0x18b63fa862c890f) (w 0x2a7e41485cb0b3d 0x22fa555c07513bd 0x13542804ab583b6 0x2ade0018ab6958b)) (q (w 0x1cca567c98f0679 0xcf2568c149080a 0x37452c4adf854a 0x2bf605c845094b3) (w 0x632581c0b5048d 0x1152582c247000a 0xac13f4b2d86fa 0x9f412c8b029663))) (q (q (w 0x3740ac4b03827a 0x296652c80109673 0x2cee44385191125 0x167a57dcafb0a45) (w 0x38c4ff4b498a22 0x222a4ffc18d000a 0x1b0a5aac8810a32 0x21ec003800d0022)) (q (w 0x2c4606e8b1096cb 0x25925b9c0dd0279 0x259600488ff0b52 0x11425bfc39d0901) (w 0xe540234b87887a 0x2e2608582da872b 0x26143d0c7a105b5 0x1b824c2c30902da)))) (q (q (q (w 0x10442c646e1847a 0x2e5e28b85148b1b 0x21ec43b85a710fd 0x244c2d385369777) (w 0x1c00680110d86 0x1bc0f845379776 0x232c04a406f8ad2 0x34008815c8ad3)) (q (w 0x1cc2277c4ef000e 0x440ab48cb8462 0x2fbe21e85c89797 0x1752601c6330cd5) (w 0x2dc2d14c058a32 0x305e210859c980f 0x1afa60dc4211501 0xc5416e4c1d8762))) (q (q (w 0x154a60fc2e11196 0x2bc1704b47968e 0x2ca4018827c9843 0x232c13e4c23847a) (w 0x1a22018c0310306 0x234c32a4c259706 0x28ba32ac30b038a 0x2e6c2e34c2787fe)) (q (w 0x17725cdc71f0d16 0xb45984c298b82 0x30ae1c985e09663 0x17221b8c37107e5) (w 0x9822e4c23d0462 0xe64248426187fe 0x30be070827c985b 0x9f413f81851195))))) (q (q (q (q (w 0x19a638c86689863 0x265e23e89970bdd 0x1c9c45b86af0e2e 0xaec29385e09867) (w 0x30de114826a986b 0x176c4db82b709dd 0xaa415984ee936f 0x30ee18982da9873)) (q (w 0x28b254aca9514d5 0x177261ec06100ca 0x3946084c3f8582 0x38c3a94c118886) (w 0x443a94c4181ba 0x1d9c0038767001a 0x310e58c85a08ecf 0x4400680070d89))) (q (q (w 0x1c0ac4c4590e6 0x13bc54f4c478022 0x1e9a624c2af0556 0x2114008800d000e) (w 0x211c0be87d29897 0x313e2db85da989b 0x212a628c30f0bf1 0x6f43ef4c5380f6)) (q (w 0x11bc3ab4c558f96 0x1acc24d87ae98af 0x44003868698b3 0xf8262dc86f001a) (w 0x1802484c1f71212 0x5f444249219242 0xe4444a4c5d8fc6 0x56c1d789f898bf)))) (q (q (q (w 0x22542d085090162 0xd8c21f88271836 0x286c37a8a2d18be 0x317e210848d146e) (w 0x7e40fa805117fd 0x3186104833497ff 0x9ea631c22704dd 0x155c4de4c65855e)) (q (w 0x2a0e1478a8298cf 0xd3c1a68357149d 0xc2c0e188d298d3 0xae415f8c4a98d7) (w 0x31b611e85a09897 0x11fa637c54f0399 0x445b4ba19742 0x31ce24f868498e3))) (q (q (w 0x2b0a529c2f914a5 0x10045904ac38002 0x31d60a4873e9643 0x2e0c3834c778416) (w 0x2d2e5a588b898f3 0x31ee250849f0d11 0x9461288c790b61 0x9fa639c4a118e5)) (q (w 0x31f60c38c7981ae 0x229a63fc585140d 0x6022d7c5a70b5e 0x6060fa81f7003e) (w 0x15fc20081d5112d 0xb945eb4c818b06 0x82419a88d505ce 0xa4c144861297af))))))) (q (q (q (q (q (q (w 0x602641c5610527 0x1a220c0c60b0c76 0x2a5a31dcbd708ce 0x232c13d4bd7853a) (w 0x158e1e28562990b 0x1342643c9fb0a7d 0xeb45ed4c898932 0x32360a187829917)) (q (w 0x323e2ab8c870e49 0x17b4648cc710e2d 0x168c41484289927 0x12941fe88b8992b) (w 0x1aac4cb4c978f06 0x31cc0af4997928a 0x32262028c889933 0x420284a51171))) (q (q (w 0x327639f8c8d1937 0x327e39f8c9b0f05 0x272a64ec1491939 0x24042c084d10aaa) (w 0x272e33b86791316 0x2eba165c2cb14fd 0x10cc2da4ca18936 0x2c8e2d28b228867)) (q (w 0x1d84651c28d1585 0x329e0008600994b 0x27324d8c9b1066d 0x504000873f0426) (w 0x201c3ea813f0ec2 0x32ae20285809953 0x32a43c18213177d 0x1cfc00088070fde)))) (q (q (q (w 0xba43ea8ca5028a 0x201c3f78ca90f06 0x32a62db85fa994b 0x2772656c2f10c15) (w 0x22e2657cca5028e 0x126c45c4cb1880a 0x32d618e860c9967 0x40a48cb10e7d)) (q (w 0x82456d4cb78926 0xa340a287609973 0x7fc199873f1977 0x430088b105d6) (w 0x201c42f87d50fde 0x32f62ab857e83ff 0x7fe0ff8c9d10bd 0x87c0c5c1bd0315))) (q (q (w 0x134c180896910b2 0x16dc2ed85170a02 0x1f5439186cf02fa 0x330610481f8997f) (w 0x2162661c20903e9 0x164a662c18b0ade 0x135c219c58f0866 0x184c31b8cc78e0e)) (q (w 0x13741804cc98c16 0x15042598a0a9997 0x333607f805710a2 0x333e26d85190a01) (w 0x277e03a80f513bd 0x163a65ac31b1969 0x1b1c0af84d70b56 0x1de03b8c748b57))))) (q (q (q (q (w 0x9b403b801d1269 0x24d63d48853103a 0x256c4b485670e25 0x9a465a860d043e) (w 0x32fc14182b70576 0x180432b817d09ee 0x31dc0fc4cbf8faa 0x8a4501826f13be)) (q (w 0x24f432b8cbf10b6 0x5f439086010cce 0x149c4db46678faa 0xd8a4dbc31d196a) (w 0x256c1e9843b172a 0x25a42d089b70bf6 0x16dc42b881f10aa 0x26f42aa895a9407))) (q (q (w 0x26de2db84d3136e 0xd6c1ae882715a9 0x14944a085fa972b 0x23c41218c4f0636) (w 0x16745ca80b90efe 0xb3c33289fb136e 0x16dc40f8855043e 0x7fc6658859037a)) (q (w 0x199c42b8a030fde 0x1fbc0ff8001194a 0x8a46624665995e 0x199c42b866510b6) (w 0x32bc00087d50fde 0x7d2332cca503fe 0x16ca333c1d7036a 0x183c2ea870508ce)))) (q (q (q (w 0x7449a80770332 0x7d40fe8ac904da 0x88411382c903f6 0xb8c2f287a9103a) (w 0x199c387885d0b0a 0x14cc667407782fa 0x277c0fd42218b0a 0x21640de822794f6)) (q (w 0x9bc14986c90442 0x1b3c333807704d2 0x1804391893d0cae 0x43d4885310ba) (w 0xaec306407782fa 0x140428b8c4f056e 0x886180856709a6 0x5b4382c0b90485))) (q (q (w 0x15ae2b589690b3a 0x1c8c36782210e26 0x16dc4ad8ca907a6 0x40ff87ef00ee) (w 0x13dc33282e3194a 0x89a03bc7d502fa 0x102a110c601127a 0x89e30086571366)) (q (w 0x100c373867d06d5 0x140c2c18c8107f6 0x196c06182a28dcf 0x1b9c28e863317fe) (w 0x93c0be81f9003a 0xa0c11081bd1756 0x1bb4333840b04de 0x22dc49e86570d9e)))))) (q (q (q (q (q (w 0x89c2e686010e46 0x5f403b885b0452 0x1fbc3d48853103a 0x40ff85e50faa) (w 0x19941718ca5065a 0x3e4666878280ef 0x19ac07b8306844f 0x25a44db88588547)) (q (w 0x87c114885b1996 0x26dc2b543078faa 0x256c654885907a6 0xb8c3f78ccb0b6e) (w 0x32bc65281ff0cca 0x331a2b5c07710ae 0x7403f465b8d92 0x7e42c183fb080a))) (q (q (w 0x189c30981970336 0x8840de81bb0cb6 0x199c134826f049e 0x1c840df87a910a6) (w 0x1bb43008657127a 0x31dc0fb4197916e 0xbc4646422193be 0xbc63d488530c26)) (q (w 0x15fc313c3890a45 0x199e0eb81db0b02 0x199c31982a30d95 0x1c1c32d8433044e) (w 0xb2c12782f10db6 0x1ea44298a7b0442 0xb8c19685e50faa 0x180449e81bf0b9a)))) (q (q (q (w 0x281418388b70dda 0x30da110c8570e42 0x1b24308824f0142 0x94c2c7859109ae) (w 0x6f40dd81b51992 0x65c0bd81770442 0x195c183856b10b6 0x1c843008a05037e)) (q (w 0x1fbc3d48853103a 0x199400085e50faa 0x32bc03b85cd10ae 0x145203bcca503fe) (w 0x11c20cbc56f09c6 0xb3a0ffc6350d4e 0x456d4221837a 0xa8e0008cb8844f))) (q (q (w 0x323a165c7ef10be 0xb2c40342cf89aa 0x177412c899a8597 0x97412d85f885e3) (w 0x11c626a8592860f 0x1c7a2b5c0cf11fd 0x196e0b685c304ae 0x2b1a332c93711a9)) (q (w 0x8d457946678002 0x175421b85b28cd7 0x1004201863a8b67 0x82449c463b91c6) (w 0x22dc338863a8d4f 0x824333463b8412 0x1b9e1048ac68d97 0x184c11687070865))))) (q (q (w 0x7d40ca80530c2a 0x246c19b854311ba 0x1c943388a05037e 0x216c26a88b70e42) (w 0x6f43d48853103a 0x32a4259877e80a7 0x1e0c02985b7172a 0x24e417382e905ca)) (w 0x207c42a88570e26 0x216410485cd0bca 0xa7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(24,68915671629080378624761991),(28,120410080493661),(29,15705333967),(30,873799495061913738),(41,42041886266114733262757462937724002363),(45,9187577560622870315190),(51,1089992620221554834),(52,139102919409821),(53,166037463367722),(55,41875428456208466523339295935941443722),(57,623980117333645621125616820380),(59,117660227911766),(60,824243403734728790),(81,623991300155740482876634185884),(83,916177787583101432530488442964),(102,84122774093878),(128,11585118260682304167978),(134,1094495670428213395),(156,13355960682703672369211),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(192,50180425894264476946820392258879422498),(196,100066833784966),(197,481936841202163762),(198,126455112851590),(199,126456052375686),(203,1089998668676251814),(214,16712106153),(219,264949393987766173110248816646),(223,3416435),(224,10994736881380184383498),(228,102266125508746),(229,1049465171377447046),(230,128654404575370),(231,128655344099466),(236,2515288693821595292415957181939761),(238,18112759891526742782501742838389424141),(243,183623744045070),(244,6899906536318566621334),(247,1657437925455790184),(249,13651113095330943262770),(255,297135835747199956538173702168),(269,12886352016),(270,9335174031210079281335),(272,1414189110893436978),(275,68723839295536),(279,2312442300355490579888528234397714),(289,837769598330101906),(290,1089971177462849682),(291,1089973376486105234),(296,2434178864865468816027776591470626),(304,37782879880563536007921681),(316,824250001340702771),(329,123617129618052973334986786),(337,8389140539),(357,1135024766727962710),(359,4612203991215320580138),(376,623997044361362754161677328551),(384,9335174031210683580598),(387,139104060121269),(400,1139544860908757149),(402,1135012671898730652),(403,128106997809320),(404,100949106390486919353589774),(415,80273610948675),(424,14794739153262386675778),(437,12027664488512367419398),(438,6775131975356348764950071230414920),(440,7674777890850203615367),(441,851274342179667982),(446,1035941177416278150),(447,13825605713),(451,517290344743221005784890492406709543706658),(458,1049431082355728518),(461,13355929156954645700650),(464,12175256455500821782538),(465,3724368744495445259213762556098501381221564482),(468,13208837113167416713254),(473,981897982156300426),(474,8634062630277010899082),(475,1053962173263995018),(483,599229175598864247485581377675),(490,4612109392530448465962),(495,100949253964441708053258310),(500,344404639948950028715756341033483958829192),(501,1657381842778980369),(502,76472970792326687394119834),(508,1657393389329047629),(515,8412670175645416308881),(517,11437499272096421175334),(522,12470404365078758055954),(523,282280555275775397087943393298),(527,990912328840200339),(532,981902380739747986),(533,1089988771796639890),(534,1089990970819895442),(535,1089990970954113170),(537,921139219441970303187357696050),(557,14942407690241069121602),(561,11585118278274758623261),(568,13651108587333000773682),(579,1053963822531436699),(596,2515266406971510306941989988876316),(598,68916852301775236653883546),(599,13872514559911175979064),(600,15503908999),(606,138553297944732),(607,3023201),(611,23623073871),(612,767614105156092543089925996566),(619,194620672491619),(620,194621209362531),(621,194621209395299),(623,51679865389070),(624,136353803845657),(625,16242262243),(631,124806650757288),(657,13282196222757367775272),(660,463922442357047310),(662,136355080093896),(663,128108541313192),(664,136355079848104),(667,76171477310752275358351477),(670,1630361895557636173),(689,2515288693821595332952751874785324),(692,13614057440757258764296),(693,64684283546847403920375894),(694,138554371571884),(710,13651113095330339184727),(724,100615448510550),(725,549957784193497929607120731413282958934050),(726,309521584144417456451582492706),(727,2535600817310809674953263623241762),(728,13724918087124272185396),(729,931043344219167655751412285492),(730,13724936103172250435636),(738,136903493353653),(739,1117027414004367540),(740,9298262511619103187123),(741,1135043461982617780),(768,3539038),(769,14351864145614343323654),(770,9335151499467107565724),(771,11806952140648370069529),(772,14647012050793696149510),(773,14315123789751604543522),(774,963869287847886934),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,255045873673483131460744527882),(779,7084382990303103352984),(780,1121530463070748872),(781,2842939),(782,3547451),(783,175926222970905),(784,3350793),(785,1139516821147066461),(787,13282196222757367849000),(788,3514641),(789,3547409),(790,837768498281513018),(791,14647165183078376472610),(792,614054529363309102598229131288),(793,14794739135668052885538),(794,14499591248083033849922),(795,3187043),(796,139104933011640),(797,36573695815531927664287778),(798,176474837827622),(800,1657393389530120209),(801,103366643761291),(803,2482270),(805,468418344933179406),(806,14315123807345938333762),(807,64986847187276621310918807),(808,133055739748507),(809,15369625702),(810,76473708734137883092770989),(811,3547447),(812,1121496924475826326),(813,1139547610627350707),(814,3350841),(815,8634112159971199967296),(816,423371354281492506),(817,1139547611231699154),(818,6308765752),(819,12684107824),(820,4612231017210527318076),(821,1139544311555612853),(822,3350845),(823,80273610948709),(826,9335106446426121650314),(829,468418346074177584),(830,3187015),(831,7453178238195995861035),(832,500916249595990120877827675837286534676546),(833,3285347),(834,14942313105852063088706),(835,1035908187906162790),(836,15052993570294320398402),(837,9335169527061367193780),(839,1121502422705299632),(840,12212194965348715659298),(841,3383631),(844,481935193277063182),(845,3514703),(847,3187027),(849,3449175),(850,3514711),(851,6308765756),(852,309517352055422027111600873532),(853,3416411),(855,3514715),(856,14429634631),(857,702641815480746012),(862,1657391190574112809),(863,986403780672577675),(865,1116972981198831736),(866,1053922586415644778),(869,1548353),(870,1878064824006098994),(871,3449191),(872,1914089222441615402),(874,864790096045736000),(875,128107534688406),(878,3383659),(879,963870386017198219),(880,76171477315281164759933111),(883,12684345409),(885,837771247530205330),(887,102814606057614),(888,3023169),(889,14831829072),(890,133605361377430),(892,864793943195304000),(893,102816753819818),(894,3449203),(895,76473487157030168680571050),(896,995415378779332754),(898,950361788171845811),(900,125903880405126),(902,1121530460318908568),(903,3449209),(904,8486326530505945825414),(905,15705358563),(906,136355885244595),(908,3121246),(909,423371354281426970),(910,3022942),(911,1139544861848338604),(912,3407966),(913,3440734),(914,3473502),(915,3506270),(916,37783396497499936804028481),(919,292764214899187734),(920,1026919683100868776),(937,684627416971264024),(942,1630371791766306890),(947,810742502202212376),(954,481935743771099215),(959,9003105606939157643476),(971,819735405792378934),(973,837749804301860922),(975,968379483135492160),(976,8633923006042299793579),(977,130307833036971),(979,927821796849270862),(981,16980418748),(983,981864992377716826),(985,138548934844507),(986,136349912072220),(988,563008783602286640),(990,486432744583692336),(992,101167351906343),(994,990912328303599755),(996,1135006073687965820),(1013,136354072821850),(1043,133605831188693),(1044,133605831123122),(1046,837755298839748666),(1048,1139544861848600780),(1050,103366643826845),(1098,133605361377478),(1099,13429788191944845393964),(1100,12886081585),(1101,1504246261309063238),(1102,183623744045126),(1103,196819561537603),(1104,196819561537571),(1105,14430126151),(1106,15237433987234829778958),(1107,282281160255261575416230772770),(1108,136354878128230),(1109,126454038732905),(1110,1094495670428688586),(1111,846779546229465235),(1112,3547457),(1113,3383599),(1114,2842718),(1115,3383390),(1116,6308986960),(1117,3383611),(1118,126453501706321),(1119,2028448957264014187371642338213922),(1120,3481959),(1121,4243233078744483151910),(1122,106115354804240),(1123,127008022782102),(1124,544992186069549104),(1125,8412557571359201657000),(1126,2515288693821595256373964144181282),(1127,1360143716006101034),(1128,3023151),(1129,1094478076094898346),(1130,21475369016),(1131,133603280773267),(1132,127008022667399),(1133,492728548786953075409384194062),(1134,1360145915297792014),(1135,136353804664890),(1136,1657391188694999088),(1137,1855549572299366448),(1138,8965991420966902775942),(1139,118209782169742),(1140,11806479192865622130736),(1141,968374534997622918),(1142,14020088512500382261301),(1143,202318260568105),(1144,837771247731761298),(1145,139104596893867),(1146,2398346977998698528794),(1147,176474837794830),(1148,1139547611231568050),(1149,851266649557827642),(1150,4612172458869559615517),(1151,963850593868234838),(1152,3514721),(1153,2892097),(1154,4612095889978306289712),(1155,3481935),(1156,28412708595820634847920142),(1157,3449143),(1158,3121473),(1159,3383643),(1160,2892123),(1161,1134987379708313724),(1162,864771402066083904),(1163,1139531116141191322),(1164,950362337122140307),(1165,3481903),(1166,968374534997680271),(1167,126456253702278),(1168,51680268075046),(1169,1035928531555762310),(1170,16711614569),(1171,14765744323),(1172,73146948904731627220058258),(1173,62266837853083007162859654),(1174,8929206034605448282258),(1175,15436898475),(1176,2398324453952576495638),(1177,16980418780),(1180,51681409073200),(1181,138553096110173),(1182,3547439),(1183,9150548936445525671993),(1184,9335079443522806939842),(1185,136353804632118),(1186,3416445),(1187,1121529910227468455),(1188,73146911988722732079726738),(1189,869297544769192109),(1190,133606032556210),(1191,16309330098),(1192,1139516821147631770),(1193,103366643826827),(1194,842270997189091467),(1195,134706416558269),(1196,120409073827982),(1197,1139547611231781052),(1198,14698602643),(1199,864771402401169472),(1200,7932924192900087103622),(1201,102814740168794),(1202,878302542450212950),(1203,16710967353),(1204,1139547611231699122),(1205,103366642786331),(1206,292766964349452302),(1207,139104933011688),(1208,990912328639307915),(1209,8929260079443331440723),(1210,1134992872366907451),(1211,563001634830286877),(1212,8486340029205837258813),(1213,8929206021953145167936),(1214,9298212941231439749181),(1215,1612355193964904486),(1216,8486321992267675230262),(1217,16309330130),(1218,8633945524040772264114),(1219,16711983288),(1220,842274297670213779),(1221,3481969),(1222,102264245534769),(1223,1116994424628682904),(1224,175926222979089),(1225,1139513522210095274),(1226,120410080493651),(1227,8458366497383650343857979038072858),(1228,1035947773277192231),(1229,623997044361362754161677336743),(1230,1657391190574424112),(1231,1135044011537268948),(1232,102816753819802),(1233,1657391190574424129),(1234,1139516821147680944),(1235,1053945129088532618),(1236,1139547610761617589),(1237,1360145915297710094),(1238,1896078671618916402),(1239,9335174003719671251113),(1240,4362534960),(1242,9150639008432972570679),(1244,104576031423286146071388186),(1245,563008784273490000),(1246,1630362445917470779),(1247,13651153631026661179442),(1248,184171419189262),(1249,76171477315281164491440278),(1250,1135028616293875868),(1251,1116976274834137143),(1252,1116994970223206443),(1253,11843949209387658772528),(1254,423374102792110105),(1255,3468402267055859392541),(1256,9150269687976908865623),(1257,120960977617083),(1258,136904768495799),(1259,16644243543),(1260,14362542201),(1261,134704335896755),(1262,136353804386390),(1264,1612345298024710199),(1265,16644751512),(1266,1711436585663037469),(1267,9298212923638247186507),(1268,117661569843278),(1269,1103483076057931942),(1270,1441218405574565936),(1271,24696913937),(1272,202864257859632),(1273,139102985822269),(1274,69823878766432928203858114),(1275,6752183951195412414550),(1276,8597218684474540802242),(1277,3481963),(1278,128653061865559),(1279,599232499111769452597506015399),(1280,133051108442199),(1282,3416427),(1283,8929061902373466046630),(1284,1103514963975757970),(1285,139102986403949),(1286,56524034273455306490036310),(1287,4612167947571941474318),(1288,120409074057386),(1289,7932942225440269975638),(1290,127557711626392),(1291,2040037),(1292,1135022565288525917),(1293,14698438810),(1294,15201256630802730057776),(1295,14429659219),(1296,1139544860908855483),(1297,1711436585058926652),(1298,1094477526070509718),(1299,9150449786876590481433),(1300,118208708395143),(1301,1094477526070542490),(1302,1094495120404332698),(1303,1657393389530382384),(1304,7084252354570109820987),(1305,936862535503896711),(1306,968389382498336903),(1307,120410617782426),(1308,120410952851598),(1309,1035911480870232088),(1310,113261912137782),(1311,869297544030929050),(1312,76171514204267914326606024),(1313,128108541313191),(1314,139104060407869),(1315,8634067138824709456076),(1316,1089997561311715367),(1317,136905573867689),(1318,9039899997201130422428),(1319,9298276039463033012434),(1320,1139539913039519898),(1321,123617277192009961460531234),(1322,1094498968963555482),(1323,1094498968359362743),(1324,8412544060559849750675),(1325,423388948615282714),(1326,124806851911818),(1327,68725584314442),(1328,139104932905173),(1329,1441220604597829661),(1330,1089998115900416135),(1331,120409141239986),(1332,1040449725517127830),(1333,1099011914909311159),(1334,202317388111945),(1335,102815746965565),(1336,202317388120143),(1337,8966176068551893532811),(1338,563013732344250460),(1339,113809789468811),(1340,73450914385104509913620614),(1341,423370803921633306),(1342,297140974714950986839901093940),(1343,423369154989801494),(1344,14430126215),(1345,544987236320862256),(1346,8486470663288825381058),(1347,1504258906229694481),(1348,109413756493959),(1349,202317387915312),(1350,1035929081647349928),(1351,193520355475473),(1352,1612355193965133894),(1353,8412701700842472407194),(1354,73450582312183786861117594),(1355,309517956149306867213540851746),(1356,1139547611231781084),(1357,309521583849251543470790049826),(1358,74960522101592658407694488),(1359,9298276039463032750258),(1360,1504258906229694538),(1361,127008023134415),(1362,14430027911),(1363,7600752195183987212422),(1364,100953238731410043491188815),(1365,10334953487),(1366,101167352135815),(1367,136905573802167),(1368,9664208945),(1369,128654404575375),(1370,18112759891526742782501747786997104674),(1371,981886983818403975),(1372,145657470096019569166547312004427082432546),(1373,133603012305043),(1374,1139540462862344379),(1375,1139531665762771132),(1376,120960976576539),(1377,4362567736),(1378,13208386729564038815782),(1381,1666466560019808338),(1382,120960977551547),(1383,74960522106096258035064984),(1384,106115086557238),(1385,1657393389530579023),(1386,626472924144776597936163848386),(1387,626472924218563573681246240962),(1388,16711614581),(1389,563001634830377008),(1390,126457998663827),(1391,869298094457921712),(1392,9335079443521531822237),(1393,13873608934620693921833),(1394,1711436585663029340),(1395,14429085767),(1396,124829523398551106010865738),(1397,1089990971021230278),(1398,6308986959),(1399,14430027929),(1400,118210789040281),(1401,1139544311555596466),(1402,12322848430735546228806),(1403,67963555842068352477073370509482319890),(1404,1067481768373346442),(1405,2434149150677748454006948261855266),(1406,118209513701523),(1407,14020088512500852416604),(1408,1058466873409224843),(1409,74055635513298410416554126),(1410,73148498426727470214742183),(1411,1139516821147566234),(1412,127008022642823),(1413,73146911988722182323912850),(1414,8929066404872709161106),(1415,1058449279075721355),(1416,101167351947411),(1417,563013731404709948),(1418,4612208487667383885853),(1419,11806479223652350386217),(1420,128657021952147),(1421,8929278091650200658107),(1422,517282369375258673271751436169384236122146),(1423,1058452027854921882),(1424,202318528970829),(1425,1666466566462398514),(1426,1666447872617250931),(1427,70730278001249820706291850),(1428,1094477526137757862),(1429,13761721467540317995042),(1430,8486470661089399062662),(1431,8929061901822569136274),(1432,101167351849095),(1433,127008022913159),(1434,9298280542511964815540),(1435,1441220604597854264),(1436,7158160953349493571718),(1437,1135043460975263849),(1438,1139547610493149365),(1439,9187523510829668032713),(1440,1139539913106481325),(1441,1139547609687875765),(1442,8929070911221921120426),(1443,1090000867967975594),(1444,1099011915244781735),(1445,14020088497655901552689),(1446,522480785271013458),(1447,842273746773524627),(1448,1612416766616059942),(1449,136905506611381),(1450,1117021365884239977),(1451,136904768413865),(1452,136904701305001),(1453,11621872155385632800794),(1454,1630433364417462314),(1455,8966176069101918019757),(1456,1094498968963268755),(1457,130306826453197),(1458,1116991675178483832),(1459,1094478076094898330),(1460,1121529911972421813),(1461,120409141239978),(1462,1441220608355999797),(1463,626472924476854018960980017339),(1464,869297544769175725),(1465,100615649910926),(1466,921139219441970303187357958226),(1467,1139544861915447469),(1468,136905574121529),(1469,1089990971021189321),(1470,14429659207),(1471,104576031423285595711594522),(1472,995415378108162204),(1473,15089887047994768236578),(1474,1139516821147631786),(1475,134704604553366),(1476,846779546229514387),(1477,2434178864865468816020628893401122),(1478,63140865398124028221031242143631999042),(1479,133605092679827),(1480,1121529913046393045),(1481,133605092409491),(1483,1040455772025438313),(1484,1121530463137489065),(1485,76473708765685620539818156),(1486,194070782279728),(1487,1657391190238691376),(1488,232760536037143348928926007322),(1489,1094495120404373705),(1490,139104932528309),(1491,1139544311153000629),(1492,1139544858761240749),(1494,1121523863249158325),(1495,104575551798932480008347677),(1496,968382784556294282),(1497,118207835914375),(1498,118211392749703),(1499,2150183023526277184971203076702218),(1500,100066094661648),(1501,1135043461781430389),(1502,544987237327577136),(1503,423374103060545565),(1504,106115086336016),(1505,66196621656182437750923407),(1506,9150404751430072582169),(1507,136351656894518),(1508,14020088505352482938909),(1509,564559297457987292910505246854),(1510,1058448728715903115),(1511,4612167947572344217617),(1512,120410617757883),(1513,102816485294234),(1514,819754099772031030),(1515,20771641875597671029296510002499321890),(1516,1139513521471725722),(1517,120960977551507),(1518,1094478076094881962),(1519,842273196279382070),(1520,1094478076094660755),(1521,1121529913046163637),(1522,14020088512500382638172),(1523,103366643761299),(1524,1360145915297538062),(1525,136904768422005),(1526,1103514961828012178),(1527,1135041812513841332),(1528,238047488983054),(1529,9298023808193931870364),(1530,873796744135131270),(1531,8966135548799832473746),(1532,14020088509751536091181),(1533,1094498968963571890),(1534,1094498968963571893),(1535,411077715929231053555777610326019267510278),(1536,73450582456316567458594962),(1537,11695686131284848214050),(1538,1693419988130259000),(1539,1094498966211616915),(1540,981902926401323098),(1541,73147133372170714242826386),(1542,138554371711148),(1543,117657408553041),(1544,968357492902936600),(1545,8486159875327285190695),(1546,73148498426729117535846534),(1547,1099011914909573335),(1548,14430027931),(1549,133605361377415),(1550,1058466323049701515),(1551,68915671624569631903293594),(1552,842270998262898835),(1553,1094477526137757831),(1554,2028448957264014187378789700739106),(1555,13577366647032825380881),(1556,139104932765880),(1557,136903225057464),(1558,120410617364555),(1559,968375087236792467),(1560,69823878640316744065187990),(1561,601692660903777071975251804186),(1562,136904701386921),(1563,11437499272096421175318),(1564,1121521114201645228),(1565,1139513522210095258),(1566,1094495120404078731),(1567,75264635146909832480882840),(1568,824242304827080728),(1569,9003105611335123484819),(1570,1053941280395296874),(1571,68915929865476964667949194),(1572,623995229164649726271867469996),(1573,9187406391946964574286),(1574,1035941176207327271),(1575,1139547611231748280),(1576,1139544861982597307),(1577,1089984367171870735),(1578,1053944579600334891),(1579,102264782921786),(1580,8043483057952845250653),(1581,1035926881885814886),(1582,1117019163639873575),(1583,8966167083895043580058),(1584,21475369020),(1585,11437247068317056942099),(1586,1121502422369714342),(1587,1630371791766306875),(1588,138555110088899),(1589,8965986917367544127627),(1590,1099011913835569335),(1591,124806113878154),(1592,413),(1593,14942425704639981224002),(1594,117660696887312),(1595,117660696887345),(1596,828762947891437703),(1597,15053106169082238533698),(1598,1040432681274515591),(1599,6863017558368784269427),(1601,1012672735531907035205695103010),(1602,68915671629080378624770214),(1603,1914089222441812010),(1604,1585335794620129297),(1605,1058466873409659027),(1606,117660696887324),(1607,563008783870836778),(1608,381),(1609,68727262249020),(1610,8966135553199758000274),(1611,64683287296535294466711569),(1612,2535548816574497813501294384840738),(1613,8388845585),(1614,117660697206870),(1615,963856091828953174),(1616,12765570287405265018909),(1617,35738154885145),(1619,432),(1620,1139547611231649980),(1621,202317387661329),(1622,960671695881713977011655163933),(1624,6308986897),(1625,51683154067485),(1627,121510397747286),(1628,68725785501755),(1629,7895859532777019351095),(1630,1657393389530578992),(1632,166030618181646),(1633,166030618214438),(1636,4125806661722910743014263376384913609589063714),(1637,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a49ac5c30e3d 0x24de26a8721140a 0xb8c45b8a1d1171 0x20fc10483fb1272) (w 0x207431d49b38ae2 0x217400087a910a6 0x4353463b8fde 0xb8c4efc807136f)) (q (w 0x14e02987ee9407 0x191c035c06b140d 0x191e10485fb0b86 0x1b0459e893d00d5) (w 0x124c57084c70a4a 0xa0c3c186390c8e 0x272c19a88d505d2 0x15cc41f820907f6))) (q (q (w 0x18ec0de8a0300a6 0x207c42a89b310b2 0x201c00080770fde 0x96c13d40538596) (w 0x4fc3b0406b84ae 0x8fc5b042cb8f06 0x81c03d81f68c77 0x26ce14787768c8f)) (q (w 0xb6c17081e10655 0xd041a284489397 0x28761b283f29407 0x1e02182cc030609) (w 0xd9c4f04ac785fe 0x16642cd805a9593 0x2cf649d88b880b7 0x28fa5b0cad90b21)))) (q (q (q (w 0xb6a5b8cb7103be 0x2eae0988b95825a 0x26422e4c43f0b91 0x1d624c8c8b70ce2) (w 0x2f143aa4c0388c2 0x289c3ac4bc5938e 0x3462349c7938e 0x16dc3bf4a2782e6)) (q (w 0x311e06086588eff 0xa7414c82fb02bd 0xbee10488d5066a 0xb6243bc98310ed) (w 0xdfc45c47a18f42 0x1d2c14787329307 0x32962498a449903 0x152e032854b15f1))) (q (q (w 0x9ea545c2091515 0x1ec39b4af982ae 0x12fc2634caf900a 0x12fc5384cb59516) (w 0x2e742634cbf898e 0x12643a04cc587f6 0x240c46a4cc78e9a 0xdf42294903898e)) (q (w 0x20843ba882e88a7 0xbdc3094ccd868a 0xca217bc3330d12 0x19824e0c17d1382) (w 0x3ec3c04ccf843e 0x6145034cd19082 0x5d4141827e99a7 0x11fa66ac1f9066e))))) (q (q (q (q (w 0x1c8445c86ab0776 0x57464a43bb892e 0x344658c3a99af 0x33665298c7a9877) (w 0x22fa57cc15b15f1 0x27244454cdb892e 0x3376001837c9393 0xc8e2b3832312b5)) (q (w 0x2a0a53ec38914f9 0xfec3dc4cdf8412 0x1c4c0c3815c99c3 0xae42dd85dc99c7) (w 0x339611c82da8b77 0x1832673c5571091 0x26cc3c84ce98622 0x1f4c147884c9367))) (q (q (w 0x2f541478b6499d7 0x1c00886b297ab 0x12cc2fe4011801a 0x223424c886699db) (w 0x3f407f860e99df 0x33c618b873081ff 0x289a679c49b0ef5 0x5f45624cf583be)) (q (w 0x2e6e1878b9a99ef 0x325e39f8c9710bd 0x33e63fb8c050ff9 0x33ee18e831b09dd) (w 0x33f618e831b16c9 0x33fe0b6831b0e3d 0x34060b4816d0431 0x6c239ec20b0e79)))) (q (q (q (w 0x12942634d0382ea 0xd2c1d881609a0b 0x1d7c237884c9a0f 0x342e23787fc9a13) (w 0xff43a5846f0e55 0x2e92686c4d11a12 0x289c5c24d0f8552 0x344e0a087369a23)) (q (w 0x34563b8846f1125 0x1e42685cd0b0ead 0x12944274d17894a 0xedc1b84d198f02) (w 0x343424c8d1486e3 0x1dc4230885e9a37 0x345e68b88929a3b 0x2752682cd050e9d))) (q (q (w 0xfec6844d1f8352 0x11843b44d2189a2 0x210403d87409a47 0x349410581f89a4b) (w 0x339c2f84d278e82 0x1cc44b44d29909e 0x34b628689d49a57 0x276c5574c6598ca)) (q (w 0x1132632c57518ca 0x1faa697c9d50a16 0x1cc46244d1b9a36 0x276c2ed4d31854a) (w 0x9f413f8451034a 0x31261528c489a67 0xabc37085110e25 0x34d611e827d144a)))))) (q (q (q (q (q (w 0x34de42583fd0e91 0x223269cc46f16c9 0xb3a69dc7ff037a 0x223c442888b1392) (w 0xd460a42cf9126 0x115469ecadd165e 0x5a46694d3f88a2 0x4e62ab813899a7)) (q (w 0x1d1c3a4874d0e6a 0x261611889849a83 0x8ec0e18b0913ed 0x2cd26a1c2db05ba) (w 0x8c44ea852f06b6 0x229259ac2af151a 0x1152452c6b507fa 0x1c491437786ee))) (q (q (w 0x1c5e54d458e62 0x1c7a5e5c00d02e6 0xc745bb4ba99752 0xc1bc8bb096ef) (w 0x351e463827e9763 0x170c50381a513fd 0x1fc24ffc9d50bba 0x2e1c2e34d49905a)) (q (w 0x9fc0cf88ca8b8f 0xc3c3d589a504fa 0x2e1e1558d44833f 0x1b865af87130dc1) (w 0x1d2a6a2c1eb0431 0xfaa658cd171962 0x281a38ec20b0e3a 0x27ba68bc9871336)))) (q (q (q (w 0x2c1450349ef8a32 0x155c53a4b05951a 0x26142888a9e9a97 0x35362b7823d1652) (w 0x2c1a008c7890021 0x32ac3a54d4f825a 0x2cc409080789957 0x9fc210818d0006)) (q (w 0x2aec22180e708a2 0xd2c1d78af89aa3 0x345425287b49aa7 0x343645b86b51a1a) (w 0xb8c19e81fd0b05 0x1adc4c589450bde 0x4d450c84d10d76 0x143413d827f13b6))) (q (q (w 0x169468e8a150a2e 0x35546328d2e9aab 0x15bc2b9837f0bba 0x10143964c658286) (w 0x35564fe88589a5f 0x31944f180e71a8d 0x39c6998d5098cb 0x1ad42308d049a67)) (q (w 0x325e68e88b7192e 0x1fbe3ab84610fdd 0x15c46998c9713d1 0x15c46868c650286) (w 0x2c546974c978286 0x11843c14b15899e 0x22e42528d058e9e 0x1fbc2ee85a5162a))))) (q (q (q (q (w 0x1cc0c64b159a3a 0x9fc2ee89db146a 0x8d42ba8b1501ce 0x325c63281430146) (w 0x34ec105892080e7 0x186c2314b158e9a 0x103421087eb1942 0x2c5468587b508a2)) (q (w 0x278c073827f02ea 0x50c051821f00e6 0xcf2039cc9718ca 0x345c0518d0104ae) (w 0x11bc4f7872a8147 0x1c9465888a91316 0x1cc2b780a30c37 0x27bc6a04b158286))) (q (q (w 0x1c94454898b13f6 0x2c5463280a3059e 0xf2039c0730286 0x1ca051caf9030e) (w 0x3432039c1470292 0x58c69842cf8ae2 0x1c2415582af18d2 0x50c2b98d0c8e13)) (q (w 0x186c03982ad055e 0x1cc15782ad0286 0x1ec42640738292 0x314c3a442ad8e96) (w 0x121e1e484868c37 0x30420d7c1af0729 0x34c620439581aa 0x30462788c5e962b)))) (q (q (q (w 0x284a4b2c00f12c9 0x13341944a138886 0xf7e26583de8653 0x22ba266c4c31941) (w 0x8c454a48af8162 0x130e2618c88952b 0x16ba57dc4e915f5 0x90462145af82aa)) (q (w 0x158e27585629883 0x2a3a256ca1b0959 0x261c4cd44c5898a 0xbc64c382f09337) (w 0x26e24b2c01312c9 0x13b42d744cb8996 0x26e61fe83e08b5f 0x2ca2194c3fd0651))) (q (q (w 0x8f416d830b128e 0x35344978a9e928f 0xb6c1708309128e 0x24be11e827d026a) (w 0x2d7c16d81351a69 0x8f44978c490672 0x30d46968c84925f 0x2a3e1e38af8928f)) (q (w 0xdfc59e8a1b1a0e 0x354c5474b3d8ae2 0x16945894a8f9436 0x24ec68e8b138c32) (w 0x37459e8575151e 0x1a3c13f82e301c6 0x2cd468f81a50a56 0x285c4ea8b71128e))))))) (q (q (q (q (q (q (w 0x24bc0a381490286 0x155c4f2468f80e6 0x31143e485370022 0x14de0a389e28023) (w 0x38c59c468f8d1e 0x8ec045815a928f 0x275613e8b310aea 0x10ac21d835d164d)) (q (w 0xbc44f149e5876a 0x24bc0a3827d04fe 0x24be3478073026a 0x24bc13f8d2d13c5) (w 0x1a3e3478135028e 0x1a3e34782af0a6d 0x2752497c00d0145 0x50c51f8011030a))) (q (q (w 0x8c435b894504fe 0x8ec598815700ba 0x2594073827f04fa 0x346a008c8e70886) (w 0x17c0088d210072 0x239c59881570116 0x51c0a4844312ca 0x39c13e823b04fe)) (q (w 0x4dc5148a128023 0x123c496403981ce 0x2c7c5a3856d07a6 0x55c02e805f0022) (w 0x239c22189651662 0x9fc13e823b0072 0x34b44cd401181ce 0x9f413f82310022)))) (q (q (q (w 0x2342ba401181ce 0x17411d8d4312c2 0x110c16e82db1566 0x1d9a2b6c8e701ce) (w 0xa0416b806f1a72 0x45c0898039125a 0x50c073856d0236 0xa9415581470292)) (q (w 0xb3c19c82af0676 0x5240a38011055e 0x4634780730286 0xb6c0c381130e11) (w 0xabc1858c6b0dc2 0x8f4512827d1892 0x1cc34780e70022 0x2e6c2a3868a8023))) (q (q (w 0x2c1c16d81df0462 0x2e6a037c011061e 0xc3c4c2868b03d6 0x1d0424d872c80e7) (w 0x1cc32a819e854b 0x444d2806f026a 0x1ce0d485e080df 0x1eac5838b71144e)) (q (w 0x15d2155c9a5061e 0x56c0518b471466 0x12ec1aa83c9079e 0x7ac0ef85fd1852) (w 0x44c0cf827f04fa 0xaac09a811b022e 0xc3c4d2806f1a02 0x1be0a481430022))))) (q (q (q (q (w 0x278a155c1e5144d 0x1be0a3806f055e 0x27fa167c7311a21 0x24ba19dc2af19a6) (w 0x24820b9c17314b2 0x7f43f78d55037a 0x5d40b9831d067a 0xabc4c38a07160a)) (q (w 0x1bc29b833b028e 0x340456f41738022 0x15bc4ff431d8636 0x1bc0a4831d02e6) (w 0x1be0088537055e 0x18e20b9c5450e25 0x440378537055e 0xcee0ef81cc80df))) (q (q (w 0x17ec2b6865108a1 0xc3c18e80e70b8e 0x61c5d885748adb 0xb6c030811312c2) (w 0x15b411e8a2511a6 0x110c4b280e7061e 0x29a4495456d8292 0x91c00580b50172)) (q (w 0x13344888d208b8f 0xa02328c7eb0936 0x34f453285c7118e 0x2594073845508a2) (w 0x15b40a4831d0886 0x13322e3c01100de 0x103421087eb116a 0x171c3da8d0b08a2)))) (q (q (q (w 0x1bc07380110ada 0x67a2b6c1470286 0xc3c3d58655170e 0x15b42b78d3f0b8f) (w 0x1bc0738149063a 0x27bc43546558022 0x342a347c8650e82 0x114420687b50ca2)) (q (w 0x15bc2e386550dea 0x4418e856d0ae2 0x5240a1806f01ce 0xe45b8456d828e) (w 0x67e073827f033e 0x239c49583f108ad 0x1400580b50172 0x110c4b2819f048e))) (q (q (w 0xc7407382af04fa 0x15b415786390292 0x1672008c06f0022 0x139c453406f869a) (w 0x155c63388ef11da 0xabe1ff8a0e833f 0x219218eca031039 0x56a1f8c78b01f6)) (q (w 0x82c3a2456d8476 0x19461a4844c8b8f 0x1daa32ac0e704f9 0x2a5c1c346e188de) (w 0xabe10582ae870f 0x1c72384c827149d 0x117c5b247678a32 0x126c43548a78c1a)))))) (q (q (q (q (q (w 0x24be0a4837e925b 0x126c26389110995 0x8ec617498581f6 0x19461a6865093ab) (w 0x224c44585571955 0x1db428c84ae93ff 0x11bc4548d150e16 0x46424744af916e)) (q (w 0x2a5454f4a03875e 0x281e11e8a730e26 0x283e11e87111449 0x29661d883af0ae9) (w 0x248a50ec3f51439 0x2f5a532c23b01c2 0x1a9c2578729049e 0x1d6c3b687590b4e))) (q (q (w 0x11ac68a88ab0ea2 0x12be008846f08ce 0x12bc11e80e71245 0x2db45c144af93c6) (w 0x19c4590868915b6 0x1d6439288b71316 0x22ac3b287510eb6 0x119c2358d0b1a2a)) (q (w 0x12be00884af08de 0x2d3a394c13f0d65 0x22fa3b2c989123e 0x33c3b248ab9076) (w 0x11445928922819f 0x204c40385a701b6 0x20bc54b4765902e 0x2c3c3c048bf8f76)))) (q (q (q (w 0x25dc6a588bf0ae2 0x22ae3e388aa917f 0x15fc27581db117e 0x10042e985d1053a) (w 0xb8c12784cf07f6 0x82435388e311aa 0x11ac233845f0eca 0x6fc45b86ed0ce2)) (q (w 0x36c4fb47658e42 0x117c067876511fe 0x283a3b2c4af0022 0x1d96257876501a6) (w 0x16442ea817504f1 0x204c28c897f0b4e 0x2a5a13cc80f102e 0x22ac17587e90f32))) (q (q (w 0x15fc20084eb03b6 0x174c14e829911c6 0x1bb433888d50d4e 0x8242358467116e) (w 0x22dc38582791157 0x1c8c3678721037e 0x11542288365081a 0x4422f805301b6)) (q (w 0x2cba13cc765095e 0xdfa45fc2810172 0x3f43014989828a 0x25fc23e864d02fe) (w 0x262c46086af1642 0x1c9402584990e4e 0x1f9c48a88090a32 0x202c3ce880f102e))))) (q (q (q (q (w 0x11ac23388ab1002 0x11541b2840d171e 0x14c06d84510842 0x12bc3b2827908be) (w 0x1c445a7404b8022 0x17cc24740fd8476 0x1c4c0328a6b192a 0x9e653982db05c2)) (q (w 0x12be16e83171875 0x1d6213cc23d04f1 0x2aa44af45f388de 0x117c3498807019e) (w 0x1cdc20289ef0dda 0x1be4069813d028a 0x70c61d40cf901e 0x33c2f944af895e))) (q (q (w 0x2c13c40cf8022 0x1c462aa85fe84f3 0x53a3b2c0e713c5 0x4f4040805d17b2) (w 0xdbc48b83629157 0x1d9408b88aa86df 0x11bc4f18a650ea6 0x2482455c04b0022)) (q (w 0x1f0616e81b30f82 0xb7416d823b02b1 0x1f041418664922f 0x33c06986e70412) (w 0x36c2b540cf9156 0x117c0678117141a 0x41c35940cf9156 0x18f419a456b8226)))) (q (q (q (w 0x1b9e4bc86a68c7b 0x1cda3b2c0d30ec9 0x2ef4407895f0ece 0x204045837f1132) (w 0x1d9e0058011027a 0xa7414c84eb1569 0x268c200889f1142 0x1bb447186cf11aa)) (q (w 0x22dc39186a70ce2 0x119c23585190412 0x227e1048bbc8f83 0x34823b2c7650ecd) (w 0x5140a0808919e6 0x1ad437689ef0e6e 0x37409e8011116e 0x117c5e180528ecf))) (q (q (w 0x5142f948ab81ba 0x1d9c40488ab011e 0x4448a80dd027a 0x1d940678011101e) (w 0x50445e8bbc8ecb 0x33c3e086e70412 0x14d434046e78eca 0x120423e84cf0afa)) (q (w 0x1d9623584670a32 0x1d9440484211829 0x11441b2840d09fe 0x14c3ac80db08aa) (w 0x1abc367845f08de 0x22dc39387230dda 0x146440588010bca 0x1d9607a800b101e)))))))) (q (q (q (q (q (q (q (w 0x2dc22f845100a5 0x1d9448a8767815e 0xb545ad88648ecb 0x6f410f8715182e) (w 0x1c4c4408923182a 0x1144423840d0ae2 0x14c06d83fb099e 0x1fdc22f88a9113e)) (q (w 0x1b9c3b280f50f82 0x2c008804b019e 0x1f043b386868e2b 0x12c06786e70eca) (w 0x1682025c7150022 0x3845a740cf8836 0x1b9e11d82e08837 0x245a38accf31011))) (q (q (w 0x2dfc40247658632 0x19fa3b3c8111012 0x1d7429f80830732 0x155c67084d5109a) (w 0x2c3c4ff888b00da 0x1bb450282e30f22 0x22dc39086a712ee 0x22144498a07111e)) (q (w 0x156c595406d8412 0x222c26a853f0866 0x8f40d981c7111e 0xb6c16e824f043e) (w 0x28140df82e311aa 0x22dc39086a70ce2 0x12bc0c888790f86 0x221443d806d0bca)))) (q (q (q (w 0x1a9c171891680db 0x224a036c83900da 0x146c66d467f9972 0x160c45c84350a3a) (w 0x1f0645b86ed080a 0x1f04423c1410e95 0x20dc3e1886b0f83 0x1a9c17282e710f2)) (q (w 0x8243fe8bbf0f22 0x248244fc011102a 0x272444e854309fa 0xebc1d8884d1116) (w 0x227c259848f0732 0x2efc34d8a050f22 0x205410487270e42 0x221433f87fd0022))) (q (q (w 0x4440a806d0ffa 0x1f0c3e0467f8096 0xb941738879106e 0x1ff45df87910d4e) (w 0x1a9e00888150412 0xeb444589c9126d 0x223c42e8aa1109a 0x123408683990846)) (q (w 0x1a9c43584b317b6 0x32e434d87911126 0x20541048727177e 0x19fc36187fd0022) (w 0x12c40a888500da 0x924612406d8022 0xeec33084030862 0x3ec65984cd0666))))) (q (q (q (q (w 0x22dc33882e9177e 0x2d2a086c7270d5e 0x1c5c56d82eb0932 0x45c0364431916e) (w 0x43408287908967 0x21e441b87c310d6 0x1b425981190ffa 0x4160258011102a)) (q (w 0x12c08281130d85 0x40c3c844b380da 0x21e441b87c3021a 0x4440a886b0ffa) (w 0x12cc03681050d86 0x41436181150096 0x1b0a025c06d0096 0x2cb2036c113022e))) (q (q (w 0x11c2082c42d06b6 0x126c3c544718822 0x204c46188108967 0x4142284661901e) (w 0x19400583c6820b 0x19fe50d8b6b122e 0x19d2353c05d11cd 0xba416947c182b6)) (q (w 0x205c252877a85a7 0x22ae05a8c06913f 0x19fe33f86a716d5 0x29da353c9750441) (w 0x39c22849178232 0x33e2de80ce926f 0x4744ffc23b0ce9 0x2c08f83c6940f)))) (q (q (q (w 0xeae1d5848a878f 0xb1220fc115083d 0x56c57c828101a6 0x122e0b2816102ae) (w 0x23de46a820911ed 0x25521d5c3ab148d 0x2556509823d022e 0xaba506c3af078d)) (q (w 0x37c5c942af80f6 0x299636f813c9427 0x288a547c1191601 0x19444fa4a9585fe) (w 0xde455249f5912a 0x6b430b859e9543 0x2a5442f46178bba 0x2fda54ac78310b2))) (q (q (w 0x2ad61a7834d0026 0x19ea056c0ad0179 0x23409e40bd8412 0x1f3256dc0e50cf7) (w 0x132c4364adf938e 0x219a580c88d109e 0xac22a4b0f9446 0x11541be8b1f805e)) (q (w 0x13421bec0e711ce 0x43934b218002 0x2e82593c901164b 0xe7400080fb05ea) (w 0x2cb60a184bc9657 0x150426582cd1445 0x22dc4fd86af0e2e 0x42ab87250e4e)))))) (q (q (q (q (q (w 0x20241758b0e859b 0x2cd603d8908961f 0x1cd259cc0e517e9 0x333c6194b3d8282) (w 0x2d6e07d8b4b8002 0x2d961ac835b0971 0xff403d88a509a1 0x10343ba48a58002)) (q (w 0x2dc609f84bc96db 0x11bc5bfc13f0eb1 0x2aa406a8758970f 0x137a5cdc00108de) (w 0x1c2226fc00102fa 0x2c42294ba189a6 0xbac6944453800a 0xe741664bb1900a))) (q (q (w 0x1e325dec811059b 0x435442cd859a 0x1c6638c8b0e8d53 0x2c724c1c0011305) (w 0x13ac3dd888b08d6 0xbac2f885570be2 0x25145d88ccd177a 0x430087211162)) (q (w 0x424987190926 0x2c3e17a8b5a8e33 0x26ea38ccb2d0e31 0x41fd8d4b0b9e) (w 0x2c7623585ac8b9f 0x228458e4b5b8f6e 0x11ec1a18b5b0a32 0x22860008a85081a)))) (q (q (q (w 0x2c5c40283fb1735 0x17c42f780f51142 0x1aac30088b11696 0x1c9c34d8721128a) (w 0x180600087230d9e 0x119c54b85e715c5 0x14641fd846b14e2 0x1e744028801101e)) (q (w 0x1c2c30082eb05de 0xbbe00088b70dda 0xbbc40a80010861 0x1c642498b650ade) (w 0x10c6212824285df 0xbbe25e814305dd 0x2a5c2f7824f0ba9 0x136c28081930b5a))) (q (q (w 0x160c233864d0c6e 0xfe41fd8a7108d6 0x2514376870b0d9e 0x124c39088b70e46) (w 0x218441085330b0a 0x219428c88410f5a 0xbbc43587190ade 0x5044c141938002)) (q (w 0x2c3c4a28bb1059a 0x15bc00084930e42 0xbbe0008b12859b 0xbbc17584c71009) (w 0x2a1421d84b906be 0x2d9439389010926 0x64e0008193059a 0x131a166ca170c31))))) (q (q (q (q (w 0x2cb40c942ef9202 0x1764284859c8327 0x167c15b843087f3 0x10c655785dd0b3a) (w 0xfec2d6c0010de5 0x18061fc844c8bdf 0x210230cc0011171 0x2ba20c9c1930bde)) (q (w 0x17bc42746378002 0x1ec00a41938326 0x1c661ce875c8de7 0x284c22880e717ed) (w 0x48466e84549143 0x222a090c37d01ce 0x1fac1bec7750dc2 0x201408687808dc3))) (q (q (w 0x210c40c87a51082 0x2ba60008aed0002 0x2bb642084cd0f01 0x3482574c49315d1) (w 0x1c9c4808001027e 0x2ba657480010926 0x11445fb80b10b45 0x2c4e1ac8b80961f)) (q (w 0x119c53881d90b05 0x1e2c23583fb0a32 0x2bb43c887870efa 0x1c9c37686af175e) (w 0xcc20ecc001116e 0x142c22a4b178412 0x96c327450b81ce 0x33c284860508aa)))) (q (q (q (w 0x18e428588f112d2 0x284c2db81ad0bb2 0x484478859e8a17 0x16dc509850b0e26) (w 0x64c5748b130c72 0x10943754121858e 0x1b5c38989f90b3e 0xb1c0908ae10a4a)) (q (w 0x16dc2ec8a170c72 0xc1a090c19315d2 0x39c18082c10a8a 0x16dc58982cc8a17) (w 0x142a327c56f0a8b 0x2b841c886d715de 0x285c31c81210c9e 0x2ba42db85d9035a))) (q (q (w 0x143c45041218326 0x5244c1450b889a 0x22860a181208dd7 0x2bb2285c50b1509) (w 0x1b8245ac001116a 0x142c20688b5028e 0x2c4c09082c70926 0x2344693450b9142)) (q (w 0x21940be81490d1e 0x12ec1dc81d90fae 0x15bc542840d0876 0x14cc2f284931626) (w 0x50c0c981210a16 0x409080110242 0xd8c21d844c83b3 0x1c4c1e985250a12))))))) (q (q (q (q (q (q (w 0x13bc67d8b7712b6 0x17640d68431056e 0x7642db8639142e 0x4860c982c70242) (w 0x2ad20c9cbc5066d 0x110c163812112ca 0x76600089388243 0x283a285cac7109d)) (q (w 0x1c22370ca251452 0x2cd2384c44d0a1e 0x204439b839d07fe 0x27da450c0011132) (w 0x22d622180e712aa 0x17aa468c90d18c1 0x5f439948f199ce 0x287c3ba47458e8a))) (q (q (w 0x24363f687f91a16 0x105a49cc8e5134d 0x103446d441788ce 0x236e000845108aa) (w 0x27de0c380e91449 0x2d9c030810b02b1 0xdf46844a1391a6 0xdf6527840d027e)) (q (w 0x1c642f586bd0b5d 0x243c4c589fb0e2e 0x1aa423d82fd0d5a 0x16be0008557073a) (w 0x1bb438b8be515a5 0x1c622f5c5570dba 0x16bc20685eb1742 0x1fe43ff87e70ffa)))) (q (q (q (w 0x16be27b84930fda 0x2eaa2f5c10b02b9 0x12f42d787090b36 0x209c1be45af8242) (w 0xdf625e84930b5e 0x14fa2d7c2ef0dc5 0x1aa6427884919ce 0x1fe43ff85af0e31)) (q (w 0x22c430f45af8fda 0x1aa415f86e50ebe 0xb742cb81b30bbe 0x22bc0ae810f12a6) (w 0x239215fc4ef09a6 0x1af616c82dd021e 0x70c4728b890f4d 0x20143e982bf0d7a))) (q (q (w 0x1134284845116d2 0x228215fca811426 0x177c14181411206 0x6cc0e689530b2e) (w 0x23945c481588b2f 0x2a0435e85970386 0x16bc2268509057e 0x124c09084bd09a6)) (q (w 0x43c2f542bf86fa 0x41fd83e28a13 0x19cc4a28b8c8b2f 0x1f4c3af861f08da) (w 0x2064427880519ce 0x166c5ca45eb9086 0x12f426985af057e 0x9ea15fc4930242))))) (q (q (q (q (w 0x16be11e8c39030a 0xafe25e8131057d 0x1f9c35ec5571969 0x1b8e3f687f90ffe) (w 0x42e087810b0f4d 0x177c38b85a511e1 0x289c62586dd0a4e 0x1e9c0d981c30d52)) (q (w 0x43e4278be105ba 0x294a354c8d11445 0x70c3648a270322 0xb7408787a709b2) (w 0x13dc2c2810b17c2 0x236442787a51086 0x17342c285eb0d52 0x2124402884f17c6))) (q (q (w 0x43e4fb8a128217 0x42e24981310216 0xcdc0fa82831a05 0x2c8436088b1127a) (w 0x2284513852706fe 0x11447281b30386 0xb6c16e821b1132 0x116083813f0282)) (q (w 0x33120c8c5990c2d 0x2f8c02245eb8412 0xee424986e30216 0x64416d404586be) (w 0x2a0458480d9025a 0x43c24986e3008a 0x12e409884930dc6 0xdf45b282bf104e)))) (q (q (q (w 0x219a022c4bd0242 0x210443688090d7a 0x12f40a18493008a 0x3660838bb2808b) (w 0x315a022c0450ae9 0x42e09087fd16e2 0x2a7a087c43b1509 0xb6c17083110a9e)) (q (w 0x36658f80d88323 0x6442cd855314f2 0x19920c8c107150a 0xf240c842bf8002) (w 0x12f408784b907a6 0x1142b78b650216 0x64624984c68217 0x48445b86b50fda))) (q (q (w 0x3640ac43118002 0x10942ca8553038e 0x240a06cca85059a 0x36425e437d851a) (w 0xc441e483d30216 0x2d942b7810f0972 0x6b461f4045808a 0x36621d843f16d2)) (q (w 0x29426883f7082d 0x1ad4357846b0996 0x1ff43ba88b70e4e 0x1fe43f984930886) (w 0x1672085c0010fda 0xc463fc871316da 0x124c31c82831205 0x1142c2810b0fce)))))) (q (q (q (q (q (w 0x42e09087ed0fe2 0x484249890d0fe1 0x17642838430882f 0x1fb43f884930622) (w 0x105c09080450b6e 0x22c417b43118216 0x834108846708d6 0x14642638cc50d82)) (q (w 0x1fb43cc84930772 0x1de43fe87e90fe6 0xbde090856f0fee 0x17e42aa8519197d) (w 0x33c229824304ae 0xbdc25d843b087e 0x124c589856f0fee 0xa3c18887ed008a))) (q (q (w 0x4843fe87cb0fce 0x33e41298304819f 0x844458870f0666 0x331436086b9041a) (w 0x1e642f28519098e 0x1f9c14787f30fda 0x1fdc09187fd0f96 0x33c2b780450926)) (q (w 0x2632067c1210622 0x124c28c8cc50292 0x15bc3fb87fd0fda 0x33e06783110242) (w 0xc1c28b8555197d 0x292c27786390bb2 0x124c2a28ae10646 0x332c18085b70fea)))) (q (q (q (w 0x4843f68311019e 0x439140cf808a 0x90e0008a828247 0x468489891171) (w 0x192a12bc4930bde 0x1cdc44c83ff00f6 0xab60a282ac85ef 0x1baa182c5190bd5)) (q (w 0x2ea454e43078926 0x296a188c30f0e3e 0x69c31c43b98002 0x16dc3868604882f) (w 0x11412b80cf01b2 0x25a4678860481b3 0x16dc0678713021e 0x10c6589804504ae))) (q (q (w 0xc5c229c4ef1a55 0x10c4300843b0c0a 0x285c31c81ad0572 0x95c2db80cf01b2) (w 0x6b427740d9808a 0x43c3028313062e 0xc04067856f1626 0x95c02285b701b2)) (q (w 0xb3421d860081b3 0x3641878b130c0a 0x11412b85b7019e 0x185c07886d681b3) (w 0x176429286390e26 0x4b416f410f8b6e 0x159c2a484ef0472 0x16dc525810f0602))))) (q (q (q (q (w 0x43e18c87ab15c2 0x43c15b82ab1a9d 0x1eac57086391496 0x12dc25a831916de) (w 0x33c12b85b701b2 0x18dc35a40cf808a 0x1fb41ce8493098e 0x36609087f90fe2)) (q (w 0x1865b3806111a5 0x33c06c89f71169 0x3660678b8f0aea 0x124c2b783050fed) (w 0x1f9c3fe87ed01b2 0x39c370410f8242 0xaae18b8b5e84af 0x43c06c856f04ad))) (q (q (w 0x400840d9819e 0x36606780d90023 0x11406c864f0215 0x292c5a9862c821f) (w 0x1fd42db832315c2 0x33c090810b021e 0x13ba085c04501b2 0x18418983170b5e)) (q (w 0x109410e89f702ba 0x18e2087c5b718da 0x43c38982ab1872 0x2abc085410f843a) (w 0x33c06c85b7021e 0x11fa022c651008a 0x423e40cf8002 0x42e000847a81b3)))) (q (q (q (w 0x1202087c0010891 0x41f041218002 0xae600083e284af 0x25da182c00107c9) (w 0x453f43238002 0xf8e000872087c3 0xdb21f2c0010e49 0x457b436d8002)) (q (w 0x11260008a7a8863 0x2aa223dc00115e9 0x447e447d8002 0xe8e00083a288ff) (w 0x273a1eac00107a9 0x44dd44818002 0x12de00088c2896b 0x273225cc0011699))) (q (q (w 0x448444bb8002 0x13460008a74897b 0x323a2a9c0010cd1 0x40c545958002) (w 0x16be00087b88317 0x32ca2f5c001132d 0x449045ef8002 0x14a600085288c03)) (q (w 0xeea30bc0011381 0x438d43bb8002 0x193e0008d208c6f 0x337a332c001177d) (w 0x46a546698002 0x1b76000871c8d53 0x346a370c0011371 0x418e46e38002))))))))) (q (q (q (q (q (q (q (q (w 0x12e000804a863b 0x1982372c0011321 0x43b346618002 0x1c2600088c88dd7) (w 0x2c92000c0010219 0xadc2e2410d8d5e 0x1be1a7806e8b8b 0x88201bc049006d)) (q (w 0x20443bd87e705ea 0xadc5a24049902e 0x1a221a7c9a5061e 0x12f238cc46908da) (w 0x177225ec39d037a 0x160238dc2a913d6 0x1ad43768b21078a 0x3a45da471d8802))) (q (q (w 0x1c8e20280948e43 0x307a36bc6d70a5d 0x6540fa47258222 0x1d9e56e84508e4f) (w 0x6023dcc19b15f5 0x24f466a41818e4e 0x290c13f47279162 0xad422a85e10722)) (q (w 0x228608b8bcc8723 0x318245ac1bd0891 0x75c30948b785fe 0x230e0a287589173) (w 0x42a464c1410ef5 0x8ec61048d18932 0xcac098848e91b3 0x8f43898279192a)))) (q (q (q (w 0x15c4243427996ce 0xe413f448787e6 0x10441dc403981ca 0xa9e153827c91cb) (w 0xeca478c4110241 0x1c342fd43b38792 0x23f637d8b448e1b 0x1f32484c31705b9)) (q (w 0x2b7a486c759018e 0x194440f4921978a 0x2c0328948903f 0x3c00980149293) (w 0x248c05a813c92a7 0x3740058005011e 0x262608b84ae92ef 0x43a4c8c41101b1))) (q (q (w 0x250420f49978822 0x38c597441f86c6 0x1bf409149b9800a 0x27064f8857e9377) (w 0x20124e6c98b07c9 0x84c2c049cf99d6 0x26c44c588e093d7 0x12742f548e187ca)) (q (w 0x27c6352810e8bd7 0x12e24fbc657194d 0x1b341f14a138b4a 0x287e48383e48d9b) (w 0xf921d6c3ad0921 0xc5467446d18da2 0x293e12d8bac9453 0x155c42f831712b5))))) (q (q (q (q (w 0xa0c4e08a5b8aaa 0x17642ee860d0a2e 0x5b410b49c1835a 0x26a43064a7582d2) (w 0x15542ab8a5b10be 0x29e64fd83e494b7 0x8e416c81b30a7e 0x137442c8a5b09a6)) (q (w 0x29ee03b816917c6 0x2f8c53d8507149d 0x129c5c54a4f80ee 0x298c54a85ed050a) (w 0x76445887170422 0x1e0c42f8ca718e2 0x28a452d81d1062e 0x16143d488530c1a))) (q (q (w 0x201c42c82e30b9a 0x324a185c1670616 0x217c2d284a78aae 0xb8c15d830f0bb6) (w 0xc2c306852713be 0x1f54171856f10b2 0x1782185ca4f00ee 0x8244d889df8506)) (q (w 0x16ba514c8070a4e 0x7f410a8859181e 0x313c19e856f10be 0xc2c2938a290576) (w 0x16bc2028c74842b 0x32a2531cc771453 0x2164531885f196e 0x189a185c56f0616)))) (q (q (q (w 0xa2c309857f0db6 0xf944d882f91316 0xbe610485af136e 0xbe442f85b71381) (w 0x8242b7885914b6 0x214c03b830b100e 0x173427b87d50f52 0x293c10a860d03a2)) (q (w 0x201a17cc537042b 0x21743ea82f90cd2 0x82425d4215842a 0x1894481807e85f3) (w 0x214404886090936 0x46c0a780510f06 0x22cc09e81f5020e 0x19c406080c50186))) (q (q (w 0x1d8430f828d1262 0xcb403a881d0f52 0x24fc46a407f8412 0x217c36086391162) (w 0x216424985af1642 0x23fc2b88a0d1406 0x214408d813d01a2 0x101403d883f0bde)) (q (w 0x1bbc3c181450e7e 0xcb4104807f027e 0x1dc03a87d502fa 0x24f432b84c880ff) (w 0x155455e885e8123 0x2c842c08493094a 0x101404886c10dee 0x3040a4873f0416)))))) (q (q (q (q (q (w 0x46c0a1813d0f06 0x2c8424d8c8c8123 0x214463a8b27080a 0x1dc03f88070122) (w 0x1fe03a87d502fa 0x5f44038cbb11ed 0x24603f81490faa 0x192c0ce838f007d)) (q (w 0x192431484050e46 0x1a2201fc20b03f2 0x3b421a803f0c42 0x192c5908019071e) (w 0x214c202871d0e46 0x19244808629103a 0x1cfc10581f91166 0x10d40ee401982fa))) (q (q (w 0x2c84049819d071e 0x1c74391864b0b02 0x19244808629080a 0x82c0fc88b30dda) (w 0x64136826f0492 0x82c0fc86451216 0x5f403f80910e7e 0x1f5440e87a910a6)) (q (w 0x33d461a84e08033 0xc3c3b08d01168a 0x21540a48147134a 0x1dc00c8857042a) (w 0x4a403d8092807f 0x26dc30c883f0c56 0x1cfc2028573194e 0x1d8409f81450f06)))) (q (q (q (w 0xfc403820905f2 0x6600c88570faa 0x82445b84bb0595 0x1fe24c84c6807f) (w 0x22c401f8c9d100d 0x1f5400c885f194e 0xfe05c82448033 0xafa048c4051641)) (q (w 0x31600c80c38506 0x27740628147100d 0x7ac4ad88fc81db 0x16b455e412983be) (w 0x1514654419d80ee 0x7941a78b6b042a 0x4a40a18405033a 0xadc30681490e7e))) (q (q (w 0x201c18780ed0576 0x31600c8077018a 0x1802076c9f704d1 0x53464f412998ee) (w 0x2764062885f0296 0x71451488588297 0x217415d82b7144e 0x85463b88fd0296)) (q (w 0x21543ea817d10ae 0x1dc062885f0032 0x3b2094c129018b 0xa0c3ea82d9043e) (w 0x6cc06280770032 0x1de00c83390252 0xa0c03b82bf100d 0xc3c53340198032))))) (q (q (q (q (w 0x244311858080ef 0x5b449a40c5880a 0x4a6109864081db 0x1b420a5c20703b1) (w 0x2dc214414d873a 0x1baa0cec43b090a 0xe7409041dd92f6 0x1f5c3e987df0822)) (q (w 0x85664885f083eb 0x92622c845d0d11 0x85215dc4a50c31 0x169c268421585d6) (w 0xc2e53c85428597 0xce645081c71615 0x1d2a1a7c2290891 0x16c214ac72b052a))) (q (q (w 0xbac10a85ed0872 0x2a2a1c7cc710e2e 0x6f430044c98de2 0xed2268c7fb1112) (w 0x476005811d1632 0x3ca264c4c918c1 0x41c16e40418082 0xc6441a44e18632)) (q (w 0x15160e386428a6f 0x213a2f8c28d04d9 0x2714248460983ce 0xfec2d7460d891e) (w 0x188e2308b148c43 0x17242ee46258b52 0x189e5f785dc8b93 0x28ba315c4610e55)))) (q (q (q (w 0xd9c4cb46418412 0x26c0f181cc8c87 0x19164e6858283c7 0x21a40f9c1f310cd) (w 0x192e10383228c93 0x1b4625a84cf0d51 0xfd420388990b05 0x14ac1b183a707e6)) (q (w 0x1b4468e898914c2 0x31c4376808b001e 0xc0e585171aaa 0x4456c85e109e2) (w 0x39c31280d304e6 0x2b4c68e46d18ae6 0x145c4e689e91aaa 0x15d45ac89890bc2))) (q (q (w 0x189436880d301ce 0x1b46139898704e6 0x16462c884110c91 0x1512324c9b71009) (w 0x1bf45b046db8d96 0x201c40484110246 0x1b4400886db1026 0x39c139823d043e)) (q (w 0x17244e946d18c4a 0x29645ac89890c4e 0xf1c1398231130e 0x1894368823d01ce) (w 0xf1e21e842c8463 0x17722e4c209102d 0x82465e4625878e 0xa9a313c76b0ee2))))))) (q (q (q (q (q (q (w 0xfec4f44235846a 0x1b461ff82b8854f 0x289a36dc3890f71 0x9fa375c1a11342) (w 0x19413c46f19466 0x15cc31c8b0484f3 0x1d2e2e18cfe8e47 0x28923b0c23104fd)) (q (w 0x22ba3d4c0350066 0x25323eac8d903c2 0x28ac0f086eb09de 0x20d612d81a1047a) (w 0x5640ae834d14ad 0x23de46988af10ab 0x2cc3ea8c6f14ad 0x2d9a3eac00b11b2))) (q (q (w 0x8f413e8281106a 0x22ac2888a0e906b 0x143ea8281106a 0x46c42047d5847a) (w 0x19cc42787810bd6 0x13bc19882ab062a 0x234c37d820905c6 0x1c4c2b8854f100a)) (q (w 0x68414180110a22 0x3d411e828104fa 0x46c64a45eb906a 0x1ea441a87d508aa) (w 0x45c0ab46fb847a 0xa0441a87d50df6 0x8f42f58a57069a 0x38c0738cd682af)))) (q (q (q (w 0xc544e581170236 0x8f4008816d062e 0x2d240c643158faa 0x97e0b4825f00d6) (w 0x28ac11e88a104f1 0x442b9864884f3 0x9e442a45eb85c6 0x46c66b42799456)) (q (w 0x97c2f58279022e 0x8f400880e301ce 0x97e0ab83150faa 0x97c03080e311ed) (w 0x5d4661415782ae 0x11c4404425f8502 0x204440788071026 0x10615a804084f3))) (q (q (w 0x9ea18ac16d0dfd 0x2c503427b8ec2 0xd6c20c83ec88e3 0x60c159827a87db) (w 0x1926457813c8bd7 0x15aa37dc06111ed 0x1407e456b822e 0xeae4b883aa81fb)) (q (w 0x2caa37fc00312a9 0x2c4ff449d893a 0xfb61b083ec8ec3 0x27e23eac6511509) (w 0xd241b746518ca2 0x22ae031894886df 0xce233fc1170cfd 0x285c52043398016))))) (q (q (q (q (w 0x23de2e6804a91b3 0x1023b3c0e10ecd 0x36c1c8404181ae 0x23f60a287348723) (w 0xb6c510819d0b41 0xc4c2774935861e 0x4ac05f44ef862e 0x4ae4c7894a817f)) (q (w 0x2acc02e8b1f02c5 0x25261798bf8927f 0xb3a18dc31b174d 0x9ea167c30f0f56) (w 0x14342f0494b82ea 0x11fe2ab847e8a1b 0x276c2ee494d87f6 0x347415d8d0492ab))) (q (q (w 0x25ee50f832892e3 0x1b340df859112e5 0x347424c87628b23 0x25ce2218b2108c2) (w 0x1d021fcc5b907f1 0x1cd439b874d120a 0x109412085a2931f 0x265e151884e884b)) (q (w 0x213c30489e710d9 0x26861fe86188c13 0x20524e0c4990d51 0x7b454c45f38be6) (w 0xa3c59b49c59952 0x263e1bf898e93b3 0x27763e984bb0ebd 0x25d43bc82ff0ffd)))) (q (q (q (w 0xc862df832092eb 0x57c5c1829b066d 0x279e0ff86850d12 0x19e24780670921) (w 0x15ec1f983650a05 0x137c467817d00ea 0x4400c49f987ea 0x31c3b4405380a6)) (q (w 0x281e1fd880493ff 0x2fd4057815d0b45 0x2a041d88451091a 0x102514c8ad0842) (w 0xd0c1d140bf817e 0x762520c89b077a 0xa0c32a4a4f9562 0x283e6118a0e94b3))) (q (q (w 0x296e22f8c1b00a5 0x298e03d820b0c2d 0x20443ef89ed1115 0x203c5cf881493db) (w 0x6b62db81ac94f3 0x29ee3c082e91009 0x77253fc1bd1091 0x81c332410d821a)) (q (w 0x81e0de863683bb 0x2a0e3b1828d1011 0x27aa542c1ad08a5 0x8242c04a8b87fe) (w 0x23944b586cc952b 0xad463e496b8822 0x1cdc44c8c26953b 0x2abe51680449553)))))) (q (q (q (q (q (w 0x137a423c8470f21 0x318a03ec1bb00fa 0x65428041bb8192 0x15a42c14ac78336) (w 0x24a1c6c38b071a 0x18a44808091024a 0x96c2294125880a 0x32a431c81ad142e)) (q (w 0x20544e3833284b7 0x1fe426a87f68ad3 0x26064c087de938f 0xb82569c1bd119d) (w 0x29dc0824ad995fa 0x161458f8ad9122a 0x2c3256cc13d08e6 0x1ad42634adf8016))) (q (q (w 0x23c0a08c710e2a 0x29a2574c13d100a 0x2b7c48a8ae91232 0x11cc2c28b1f15b2) (w 0x15cc5744919827a 0x17426f880f14d3 0x1f3458f89190366 0x246609e807508e6)) (q (w 0x247a375c1c50dd5 0x5644ea841b14d2 0x246458f880300ba 0x236a48cc13d08e6) (w 0x2044404839d0932 0xb8c44c826091b7 0x236c566867f0926 0x20340b384af102e)))) (q (q (q (w 0x2044073883500ea 0x257c016891500be 0x239c373891d0e6e 0x30c4525804a84c3) (w 0x2fcc13888cb1282 0x19fc170813112ae 0x20d4401880d159a 0x239c02f802d01ce)) (q (w 0x61425788168cff 0x98433f810511b6 0x1b9c48a895f14ee 0x39c41a880d005a) (w 0x1a62130c8e700ea 0x204403a880907fe 0x12be48e873712be 0xc5c46582b1029d))) (q (q (w 0xb1c406881711f6 0xacc15885f28dcf 0x205415a814e91b7 0x17c56684930aa6) (w 0x236c3928b1f122a 0x12bc5b582e30dce 0x2d3c140827f123a 0x204c473880d04c2)) (q (w 0x2452130c0e7106a 0x7b45a38b1f00be 0x203446581c505ba 0x9fc140883511b6) (w 0x12be47380e7169e 0x4145a381ed1861 0x257c48a83d900be 0xb8416e823b04e2))))) (q (q (q (q (w 0x204c40688091232 0x12bc01680e7106a 0x7b45a3410591ce 0x17402f867f0a8a) (w 0x12bc073883511ce 0x1bac1704105820a 0x41448a89d50476 0x239c40684af005a)) (q (w 0x269c11d893e820b 0x239c082826100ba 0x25ec40341059006 0x2144af8737163e) (w 0x15bc407800500ea 0x96e4e2825a84c3 0x3392257c51919ed 0xc245ee467f8612))) (q (q (w 0x1cc420b89ae8dcf 0x105e2db89350dce 0x1762373c2b518f1 0x146440a84451426) (w 0x5d456284b70a2e 0x204c40884d5100e 0x1bae00883e51182 0x442f082b51805)) (q (w 0x1d7438385b48e4b 0xfcc0e883990c26 0xb3452584090daa 0x164c2d2824d086e) (w 0x5e41b284450972 0x1c9428b8ac509fe 0x1e7440585cd0e36 0x203c40884d5010e)))) (q (q (q (w 0x27ec46088130ae6 0x15c41f181bf07ca 0x117c40a41d18022 0x1bac00881d1088b) (w 0x24542b88573101e 0x19ea0e8c011100e 0xa0410f88b501ea 0x96c40a44ff81c6)) (q (w 0x18641db8a5b0926 0x155c2bc83cd102e 0xe640fe85410136 0x5d40138a330c02) (w 0x1f9c40881bd010e 0x13fc2b883e513f6 0x55c2b888110fce 0x23220fec01107b2))) (q (q (w 0x3d4549880901f6 0x101c414821f116a 0x1c4c0fe840907ce 0x20342b885731022) (w 0xf640ab87e71006 0x4448a81d10022 0x7f644c8a2e83a3 0x2264300817509fd)) (q (w 0x20443f38011037a 0x102600889150022 0x102227fc0e30cf5 0x46c27f44098ae2) (w 0x74420489150af3 0x1c5447246eb8022 0x13fc07a81070e37 0xf640ab88131012)))))))) (q (q (q (q (q (q (q (w 0x102448a86eb0022 0x746008880703a2 0xefc0ed86910741 0xcec0f143a189d6) (w 0x78c53789b683c7 0x221c17f878a8677 0xfcc01986f0877f 0x1a4655889b08813)) (q (w 0xa0c001800503a2 0xd641c983708dd7 0x17ac29743718006 0x15c459883710a5a) (w 0x21d42c6885286e3 0xe4e27684e710c2 0x15e4375857306e1 0x1e0c325885e86e3))) (q (q (w 0xc8c3c2452d8e7e 0xf8a191c8f110da 0x2d742fc452f8b22 0x1694209852d036e) (w 0x163c2c984ff020e 0x135456382e3049e 0x214442c86e5136e 0x5c39f8857103a)) (q (w 0x2304001800503a2 0x6fc1c983e513f6 0x55c2bc857307c6 0xac378401787b2) (w 0x2a541fa84098812 0x17e41e98555076e 0x31821e9c0030bf6 0x329c45883d305c6)))) (q (q (q (w 0x224a1e9cc710dda 0x160438485e70bb6 0xefc1cc840907ea 0x41c07a89b70646) (w 0x14bc2d283d309fe 0x2ac43758371002e 0x1abc001800503a2 0x15cc63886ed164a)) (q (w 0x5e1ec81570af2 0x268c17d855908b5 0x41c3c785e1111e 0x220c42d888909fe) (w 0xdc400b87bf1066 0xc00281d10dd6 0x31c43768ca71162 0x15cc1f181bf0726))) (q (q (w 0x5e2bc83d902ae 0x1bac00b821f1559 0x5144f140178ae2 0x121c55f42fb802e) (w 0x101c1f9833b076e 0xbc42ee83170b82 0x140e880090ae2 0x2a2400b80870006)) (q (w 0xc40138c230af2 0xbec2f58a8d04f6 0x1415f81d0802f 0x15cc00b82830006) (w 0x5c50b82fa802f 0x13040978040802f 0x1782013c00906c6 0xc92020cc2b064e))))) (q (q (q (q (w 0x4410d81f1027e 0x51400b8003039e 0x10242b883cd0796 0x1c8c4c38bcb0082) (w 0x35c13e85dd04b2 0xad400b86e70306 0x2fc013848c810f 0x10240438363076e)) (q (w 0x1c8c4cd85b90082 0x261c2ee89db04b2 0x61c0c1857104fa 0x2406b82b50dce) (w 0x9e00b8003000a 0x31c437684610c4d 0x177428b82590e46 0xc00281d10bc2))) (q (q (w 0x9c2b8801700a6 0x7440618573151a 0xf2013c003000a 0x2401381830566) (w 0x255413e40278006 0x9e01380e9146a 0x30c0138721002d 0x9c39081d0804f)) (q (w 0x28d2013c003000a 0x2cc41a403d81d2 0x8f452b8c95016e 0x2cc05783ac8083) (w 0x2fe10488e0810f 0xa6414e85d3070d 0x160412788b881af 0xa4c3bb412f8bda)))) (q (q (q (w 0x1dec2b081f18022 0x31ec06b8ae3025e 0x1c2c38b846b099e 0x1dcc3c38c710dda) (w 0x4be24f85a70efa 0x25d417981f10ef5 0x17943b987870ef2 0x9ac050841483e3)) (q (w 0x441258777137e 0x294c0eb877b0c26 0x29c26b84a70b5e 0x329c09186570dfa) (w 0x1c2c2ea8c050a42 0x1934363869f18e2 0x11ac2678c7b18e6 0x127c250812f08be))) (q (q (w 0x1df43b987870f66 0x2863c885a70bca 0x148454d824b0b55 0x15842d385d5180a) (w 0x7c41638302825f 0x19b409780d7049e 0x15842af86890d0a 0xb2c37687170dfa)) (q (w 0x1e1c63881230aa6 0x169c354877d0ee6 0x119c2358c710e16 0x1b0a050c0a10f22) (w 0x204206bc0e501be 0x226a097c7470426 0x5720ebc6b50d26 0x28dc07280df0232)))))) (q (q (q (q (q (w 0x24520f8c4210dea 0x42a10dc9130546 0xfe4226424b9222 0x2e74590426b86c6) (w 0x161c383838e8527 0x40429f83d51706 0x18741f289fb0aae 0xb2e17584a7194e)) (q (w 0x15fa178c285166d 0xf54165858714fa 0x27ec4c581010a7e 0x10e4653861d07ca) (w 0x8541e082eb094e 0xe2455c42cb8aae 0x15fc14583c10596 0xf944c588e90b5e))) (q (q (w 0x129c21c8ca71162 0x8242ab821505d6 0x222c43c88370f86 0x329c45882f10ffa) (w 0xaec44842158ffa 0x1d246808405134a 0x9540a181490f1e 0x2862165c011048a)) (q (w 0x6cc0488143160e 0x5243a4820b03ee 0x2c946538901127a 0x2c405c813d00ea) (w 0x1d22165c2cb0226 0x240404882f18292 0x1dc44842fb964a 0x1de24d84a510d2)))) (q (q (q (w 0x1dc181c1430f1d 0xc0a03bc2cb05f6 0x21a417884050bde 0x123c60c885a8597) (w 0xe64500849306ca 0x186c37086190572 0x5240a387491a6e 0xb2c1ec8b250d36)) (q (w 0xb2c2b8884a8597 0x15cc52484d085f7 0xbec00887e10416 0xbc403b82cb1096) (w 0x204c17c876c80ef 0x252c66142cb80ee 0x279c17381d30ff6 0xa5c48d86710e3a))) (q (q (w 0x26dc1f28c710506 0x20cc3df8209057e 0x11a403b881310ea 0x2804237888f08da) (w 0xa5e16587e10eda 0x80e101829b1361 0xa5a14dc13f0f1d 0xbfc14d42cb828a)) (q (w 0xa5e14b80771026 0x204c165814b0e91 0xa5e14b814b80ee 0xb8c14b8a0b1121) (w 0x1bb454a84930296 0x1d242028c710c32 0x1de03b88130596 0xaea0a5c3c31199))))) (q (q (q (q (w 0x111c15c429787f6 0x4437c81048537 0x50414b877a820b 0x1112165c0111552) (w 0xb2c40b898916b2 0x1bb40088805101a 0x44408880718e2 0xbc607d877a8597)) (q (w 0x32bc17cc89911b9 0xbec0a28c0285f7 0x329c49e82cb0fce 0xb2e0088811100e) (w 0x230456285770c01 0x4418842fb87ca 0xc4650f83de8607 0xc8e24a84970c99))) (q (q (w 0x1da192c30100ed 0x2b04366432797f6 0x31219dc229069e 0x2882062c6ed0d6a) (w 0xae21b8c19d0b32 0xfa429743878d3a 0x24ac03b813d0ae6 0x4c45781490086)) (q (w 0x2544494821f000a 0x16940e1801902ce 0x1a2c15e85d70f56 0xc3c0ef833d02da) (w 0x79455e843f1636 0x4418a81c511e6 0xe2623087628087 0x1dc021811b12d6)))) (q (q (q (w 0x2af424985a50032 0x79434582bd11e6 0xc540ef833d02da 0x2b3a021c30f0022) (w 0x4447981df0b6e 0x256c4f141df861e 0x10c0a389a503d6 0x144401b41eb861e)) (q (w 0x4d4589815d0a1e 0x5245b58117026e 0x28fc0968be702ce 0x16dc3318b770e26) (w 0xdc40f582c31952 0x51c0ef8a3f05b2 0x440b681670086 0x152420b4037861e))) (q (q (w 0x16dc4ad871f0602 0xdc18787ab0022 0x110405480ba8087 0x2ee15b82628153) (w 0x26bc0d381a90bc5 0x2a405d812d859e 0x2a6187814305b6 0x9544d281491a89)) (q (w 0x3144054812d02d2 0x26bc0d380728153 0xdc05485c3059e 0xdc2a387a080e7) (w 0x1cc5a18b45157a 0x2a618780430022 0x2fb400585470399 0x2af45a18b450152))))))) (q (q (q (q (q (w 0x4402180731442 0x1da201bc037061e 0x10e3b7872b13de 0xde0a3803713c5) (w 0x1da039caab04dd 0xc3c3d040a98b46 0x4b62c2868a8177 0x1034269858b0151)) (q (w 0x77e2df8cfe8353 0x7ae176822505a1 0x2a62131c8f900ed 0x2a7c03b42bd808a) (w 0xb462cf80768587 0x1da180c3ff14c5 0x142c69443719726 0x1fb403d88c4871f))) (q (q (w 0xf3637987a68727 0xf4e3a2807b1899 0x1da1f4cb510bc1 0x161412343f98842) (w 0x8e611c8076848f 0x1da204c59d00ed 0x137403b44138b42 0x105e2c284e2882b)) (q (w 0x912210c59b00ed 0x161421642458b0a 0x10fe2db8076885b 0x1da220c5bd00ed) (w 0x1614215441d883a 0x10be2c2842e8857 0x1da213c42700ed 0x8f403b445b8b32)))) (q (q (q (w 0x12562dc8076847b 0x1da120c24100ed 0x235c03b423f847e 0x127e5168076892f) (w 0x267a250c5851411 0x295403b44d18b0a 0x1376539807689af 0x1da271ca9900ed)) (q (w 0x161457544ff944a 0x14b655d80768a43 0x1da2a9c82700ed 0x2e4403b455f9052) (w 0x15e644a80768ac3 0x2dea2c3cba300ed 0x300403b458b8b0a 0x16462c28c148b1b))) (q (q (w 0x1da2cccbfd00ed 0x161446c421d843a 0x16762c28c0a8b37 0x1da2cfc5851335) (w 0x306c03b45a192d2 0x16ae60b80768b47 0x1da2dbc5851775 0x29ac03b45b99846)) (q (w 0x16fe46980768b7b 0x1da2e1cb2900ed 0x161458145d792b6 0x178e57980768bb7) (w 0x1da2f3cc4f00ed 0x30f403b45ed96d2 0x192e5af80768c37 0x1da336cc1100ed))))) (q (q (q (q (w 0x310403b46898dea 0x1b0e2c28b468d17 0x1da370cca900ed 0x19ac03b46398c72) (w 0x1b9664a80768cd7 0x2d12373c9c300ed 0x161458246eb8b0a 0x1bce2c28d3c8de3)) (q (w 0x1da330c5850cc1 0x161445f463b8c76 0x1bfe37f80768deb 0x1da38fc5851419) (w 0x2c3c03b4045808a 0x1c9645680768e47 0x1da030c06100ed 0x27d403b42ab8556))) (q (q (w 0x1db655a80768e93 0x1da02dc05b00ed 0x16144dc47739272 0x65e2c281968f0f) (w 0x27923c7ca2b00ed 0x1dfc03b47b38b0a 0x198e33180768eff 0x1da037c06f00ed)) (q (w 0x161445547bf92de 0x1fee2c28bee8fc3 0x1da19cc5850671 0x161413c415782ae) (w 0x18962c2862484f3 0x1da406c85500ed 0x1bec03b4813906a 0x209e2c28b0c8df7)))) (q (w 0xf1a414c94f00ed 0x1ea403b43c78b0a 0xc562c283148f53 0x1da033c58500cd) (w 0x16140864833938a 0x21b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30226503095060458000105501),(3,1026919682631073927),(6,1026919682631073931),(8,1581239),(10,657604719695413264),(11,963884132261617799),(12,14362787926),(19,136903090692231),(24,68915671629080378624761991),(27,139102583791803),(28,7932942225992777425031),(29,15705333967),(30,968389382498607239),(31,1089987120515678387),(32,8966135553199758074039),(33,13577920657411856793624),(34,995415378846400626),(36,777502515631795554164232683570),(37,136354878382214),(41,14362820694),(45,9187537010630480781426),(48,846779546564911218),(51,8080637785666051260531),(52,139102919409821),(53,103916131229862),(54,1116995522328051832),(55,16376160370),(57,11437674910282462576655),(59,1982578),(60,824243403734728790),(62,463914196288331787),(63,193522435842127),(67,1058466322848080019),(72,23623073809),(80,1116978477884399644),(81,8523269561548874596490),(83,916177787583101432530488442964),(84,124258908258418),(86,954879131560116373),(93,9335106449725260710060),(94,57179973886008),(95,8120827969),(97,1515585),(98,15201256633557817098257),(102,84122774093878),(103,1558296054712582170),(107,1117010915222438008),(108,1558296054712647706),(118,1139547610627408053),(126,1035930730914562195),(127,122407096840672632358789126),(128,11585118260682304167978),(130,968376736503873600),(133,1558296054712647754),(134,579421832443650278667359617050),(135,1540278906820018198),(142,1053962723153895571),(144,1558295504352788506),(145,420),(146,15827522603969639751694),(148,1657393389530259473),(149,74960522101592658541912216),(150,9335169523759611019379),(151,1053947875585507377),(156,13356005722548236771387),(165,2515288693821595278891962281033762),(166,486447589735653418),(171,102816619053134),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,15906685155),(192,50180425894265383714990096123265630242),(196,100066833784966),(197,58827899101234),(198,126455112851590),(199,126456052375686),(200,23624130639),(201,11807033199947460124720),(203,1044962120431878259),(206,121510397894811),(207,517290349550174368700421399891267817930786),(212,97863179329587),(214,139104933011625),(215,128103306305670),(219,264949393987766173110248816646),(221,11437373171306787553299),(223,3416435),(224,10994736881380184383498),(228,102266125508746),(229,1049465171377447046),(230,128654404575370),(231,128655344099466),(232,7896138809285666750528),(235,1589814654229102662),(236,4362567728),(238,35738087563281),(239,1139544312092565685),(241,70729835063185730297741448),(243,183623744045070),(244,6899906536318566621334),(245,11585073224685896048666),(247,1657437925455790184),(248,1094499518719385805),(249,916146359274931756155043266610),(250,7018293144695921571928420030791706),(254,13577668408551911809104),(255,297135835747199956538173702168),(257,4362412057),(259,58827899101210),(266,74962034730071763123183671),(269,9298023784551680098363),(270,9335174021861613166706),(272,1414189110893436978),(275,68723839295536),(279,2312442300355490579888528234397714),(280,1121499123834839191),(282,1094475326912929942),(284,102816485367922),(286,102816619585650),(287,100617327632498),(288,102816350888050),(289,66524816007216),(290,819754100241612915),(291,837768498751094899),(292,1837523629387644994),(293,1589821252104241226),(296,2434178864865468816027776591470626),(299,1504246261309063182),(301,139104933011676),(303,11142657677118979711018),(304,1058451475146006592),(305,1139547609016713330),(309,5050921699992237396808295236829378),(316,7505070978810781986962331767668786),(317,1121499123901980838),(329,57180779315248),(330,9150269686871960772624),(331,8389255197),(333,12322816898391328612366),(337,8389140539),(338,981870490338172944),(339,117661569843281),(341,9335110950026084720754),(342,1117005967554183183),(343,563008782595481617),(348,1504246261309030414),(349,8389263389),(350,76473745663678469111472334),(351,532536),(353,9298276030114096889970),(357,70730683807101442770165824),(358,136905574105288),(359,9334921798841533825192),(360,134155586650226),(361,11584848044703789326362),(375,28790456399),(376,7084252335878412132379),(379,7084198299830715940902),(380,11142698190821042642958),(381,4243242088143364898854),(384,463918595677020177),(385,76473708774692820130160792),(386,1504245711217672206),(387,14832746689),(389,58830449360938),(392,481935193277063238),(394,9334894774494520754291),(397,1139544311153041589),(398,188030850195478),(400,1139544311152943261),(401,14315123812294747291714),(402,9335174026812032729202),(403,1017933926738837618),(404,12322888959833657188366),(412,8670811987839701573747),(413,66499000275189672045895722),(415,80273610948675),(423,517946396431958042),(424,14794739153262386675778),(437,12027664488512367419398),(438,827042477460455760500823244872),(439,626466576730762747728709083290),(440,118207567519858),(441,851274342179667982),(443,127008023109782),(446,414374600789909529),(447,13825605713),(451,1945599024791339022),(452,119856968712279),(454,360328105585418254),(455,940910600817528784348730998849),(456,1121522765482352793),(457,927847638593126415),(458,118207634554904),(461,13355929156954645700650),(464,2211005499581924213504224828604426),(465,454634856505781752285016908601761049657410),(468,13208837113167416713254),(469,1053963273782313099),(470,1058466323049865370),(473,995415378242396298),(474,8634062630277010899082),(475,1053962173263995018),(476,50583642456090),(477,6107537434),(479,9298194926832661831741),(483,1103501769634365555),(486,7600716163088030679055),(489,8486430115494854189071),(490,562985691509047338),(495,12322906976431257542726),(496,30790016974870),(497,416),(498,424),(500,13208990254245236752422),(501,1657381842778980369),(502,9335038907827223019674),(504,8486484144393913065499),(508,120410953375858),(515,8412670175645416308881),(516,134155586912370),(517,11437499272096421175334),(521,134154512908402),(522,129208120270962),(523,15705333875),(525,968376736504135827),(526,120410819158130),(527,76472970792323388859236499),(528,124808731189362),(530,1094498968694907027),(531,120410684416114),(532,981902380739747986),(533,963886882650996851),(534,981901281160478835),(535,981902380672106611),(536,8296332496021207130562548075782162),(537,921139219441970303187357696050),(543,139104933027954),(544,139104664330354),(546,136352327458880),(548,32438948806682),(553,76473745663674068514472104),(557,134704335839346),(561,11585118278274758623261),(568,9335106464018911912083),(573,1504253408134668358),(574,12323393399830327459919),(575,563008782662590493),(576,414381198463688733),(579,8154397743114857177230),(581,74960559017599351705911430),(586,136905641074802),(587,103366643572850),(590,37782879876059936313393181),(591,986406529451376754),(592,1103499570611110003),(595,68727262240828),(596,2515266406971510306941989988876316),(598,8412701696994047139994),(599,13208413755560050876471),(600,15503908999),(601,1035913683048046683),(602,68726658236496),(603,517972787932479526),(604,63779392733266),(605,35737819283481),(606,32342123342444150420537358),(607,3023201),(609,193522435842065),(610,193520221216785),(611,23623073871),(612,59378930032700),(613,12765628834750780792858),(614,1558295504352665629),(616,1135044010866016371),(619,1017933926604423282),(620,194621209362531),(621,194621209395299),(622,8670811988389457387634),(623,56628540162062),(624,139100771664029),(625,1139547610761887858),(631,1139535512979595432),(639,842273746773524594),(644,1022419930287661190),(645,9298086840439994327101),(646,136904701313191),(656,981902930495455347),(657,13282196222757367775272),(660,56628540211214),(662,101167351881842),(663,599233709661055631262449590322),(664,136355079848104),(667,139100771729565),(670,1630361895557636173),(674,129205234262155),(677,130305953980587),(681,124259646742642),(687,124259109585010),(688,1121520566459342962),(689,307042076882487431396084695084),(692,96723216019005593306497079),(693,102814740168732),(694,7158178974346951868550),(700,120410953269362),(707,986406529787306098),(709,981902930159935603),(710,68312389450507019835555954),(712,69520097640877802478682227),(714,68726658187306),(715,183623744012302),(716,1017933926738862194),(717,9298280535914895179891),(718,58337570698438026057629811),(719,76171514150199426809127027),(720,1139547610090455154),(721,120410952753266),(724,100615448510550),(725,1099002568590942322),(726,1810512),(727,68726658039856),(728,13724918087124272185396),(729,931043344219167655751412285492),(730,13724936103172250435636),(731,1135043460908097651),(732,842274297670066290),(733,136905506594969),(734,1099002566443196530),(735,846779546565165170),(737,842274297670320242),(738,136903493427381),(739,126453501706289),(740,138551351017521),(741,1135043461982617780),(743,563016481056194639),(747,1139547610761625714),(749,74053569468954403721560179),(753,1139534962686836850),(755,1139547610493157490),(757,1121499123834757255),(758,1121511768487010418),(759,6107562013),(760,11437274089914821189654),(761,136352327991360),(768,3221569574),(769,14351864145614343323654),(770,9335151499467107565724),(771,11806952140648370069529),(772,100954604150796859099545614),(773,14315123789751604543522),(774,9298145413631751454874),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,255045873673483131460744527882),(779,31133049948876931300982798),(780,753744),(781,986406527370879090),(782,3547451),(783,175926222970905),(784,68726658031664),(785,100615448510551),(786,9187460449436949430387),(787,111230473617484916355244056),(788,3514641),(789,83572548100112),(790,837768498281513018),(791,14647165183078376472610),(792,614054529363309102598229131288),(793,14794739135668052885538),(794,14499591248083033849922),(795,32989308600346),(796,139104932528242),(797,1017933924591100018),(798,292766964349485094),(800,1657393389530382401),(801,103367400792108542871592982),(802,6979977264),(803,1360130522537607185),(804,846779544618819726),(805,8670816494190054449266),(806,14315123807345938333762),(807,1585403422101930076),(808,1049465171444646094),(809,15369625702),(810,118209849516210),(811,3547447),(812,1121496924475826326),(813,1139547610627350707),(814,3350841),(815,8634112159971199967296),(816,70730646814484068185931814),(817,1139547610090717298),(818,35738087718941),(819,12684107824),(820,8120705079),(821,1139534962821079154),(822,1049459124130234482),(823,80273610948709),(826,9335106446426121650314),(829,113809789468807),(830,3187015),(831,1094480824873951386),(832,500916249595990120877827675837286534676546),(833,3285347),(834,14942313105852063088706),(835,1035908187906162790),(836,120410952876146),(837,1099006964489412722),(839,13577920657416285978714),(840,9664208952),(841,3383631),(844,481935193277063182),(845,3514703),(847,3187027),(849,3449175),(850,3514711),(851,94909974701381909932892210),(852,68727262240860),(853,3416411),(855,3514715),(856,14429634631),(857,702641815480746012),(862,563008783468060737),(863,986403780672577675),(865,1062978718233084019),(866,1053922586415644778),(869,1548353),(870,63779392602162),(871,3449191),(872,1504245710948802574),(874,864790096045736000),(875,1049465171444301974),(877,297137347494756763937762803746),(878,6979969041),(879,963870386017198219),(880,1139547609687883890),(881,106394770402113085169139856),(882,8338910223695174844530),(883,76171477238696330990370930),(885,6936818044912748806259),(887,102814606057614),(888,69520097645399546329890931),(889,69521020050158875686649971),(890,7785363769252576936051),(892,864793943195304000),(893,6936818045460558168178),(894,3449203),(895,968376736503914610),(896,995415378779332754),(898,950361788171845811),(900,66527366348848),(902,9335174031759432401048),(903,3449209),(904,1139544860908814445),(905,15705358563),(906,981890282352779328),(908,1837523628649365529),(909,539799891323669417044549828634),(910,27649482800),(911,8080637788417044865139),(912,118211393020039),(913,8338896710697806643314),(914,990912328974811250),(915,15975704609032015052814),(916,689131016598634524),(919,292764214899187734),(920,1026919683100868776),(926,113259361976369),(930,1035927979517337616),(932,69823878784448976517693554),(933,1139547610627449013),(937,684627416971264024),(942,1630371791766306890),(944,9335106446426457194643),(946,626456299680560257235109888134),(947,126458267099283),(950,107214867447922),(953,70729318626414208002080882),(954,481935743771099215),(959,76473745587107379573063794),(963,837770147146031219),(967,842273747041992818),(971,819735405792378934),(973,837749804301860922),(975,968379483135492160),(976,1053945679448522924),(977,130307833036971),(979,927821796849270862),(980,896319142465953906),(981,16980418748),(983,981864992377716826),(985,579422134970316159343226077299),(986,136349912072220),(988,297137347494716231541116469282),(990,486432744583692336),(991,139104932921458),(992,626468389197028833307495841926),(994,990912328303599755),(996,1135006073687965820),(1002,1035946125889749192),(1008,7490220367124035100787),(1013,136354072821850),(1015,117660227665978),(1021,1135041810433212531),(1030,56524034345510701504708722),(1033,842273745968218226),(1039,1597526),(1043,6899902032168378056819),(1044,15369388146),(1046,837755298839748666),(1048,1139544861848600780),(1049,1139547609687761010),(1059,136347495137296),(1083,15369650290),(1099,13429788191944845393964),(1100,12886081585),(1102,183623744045126),(1103,1135012669683376192),(1104,129205167079563),(1105,14430126151),(1106,50582837084177),(1107,1117010367413059752),(1108,136354878128230),(1111,103366643605651),(1112,3547457),(1113,3383599),(1114,58827831918618),(1115,175930249584669),(1117,3383611),(1118,126453501706321),(1120,3481959),(1121,105562847576088),(1123,127008022782102),(1124,105562847576092),(1125,8412557571359201657000),(1127,1360143716006101034),(1128,1558314196654506058),(1130,21475369016),(1134,1360145915297792014),(1135,136353804664890),(1137,1855549572299366448),(1138,517964540790104090),(1139,118209782169742),(1141,968374534997622918),(1142,14020088512500382261301),(1143,202318260568105),(1145,139104596893867),(1146,2398346977998698528794),(1147,126456119214201),(1150,102264849514512),(1151,963850593868234838),(1152,3514721),(1153,50582837010488),(1154,4612095889978306289712),(1155,3481935),(1156,1139513521673158810),(1157,3449143),(1158,7084369463005371957271),(1159,3383643),(1161,1134987379708313724),(1162,864771402066083904),(1163,120410416005259),(1165,3481903),(1166,968374534997680271),(1168,1116998272919207993),(1169,1035928531555762310),(1170,16711614569),(1171,14765744323),(1173,62266837853083007162859654),(1174,1117012562409136157),(1175,13826007121),(1176,2398324453952576495638),(1177,16980418780),(1179,14430126263),(1181,138553096110173),(1182,3547439),(1184,9335079443522806939842),(1185,136353804632118),(1186,3416445),(1187,873798944500670602),(1188,14020088509751536082989),(1190,563008782595481629),(1192,1139516821147631770),(1193,107212048482320),(1196,120409073827982),(1198,14698602643),(1199,864771402401169472),(1200,7932924192900087103622),(1201,102814740168794),(1202,13087727702),(1203,16710967353),(1206,292766964349452302),(1208,1135024764311765072),(1209,12987642854854590390352),(1210,1135009371148263485),(1211,1035941176275001488),(1212,8486340029205837258813),(1213,463918595676708878),(1214,9298212941231439749181),(1215,1612355193964904486),(1216,8634112154473641828406),(1217,13825605724),(1218,481935193209790493),(1220,9335079424828693086347),(1221,3481969),(1222,102264245534769),(1223,623987673857924007600215949328),(1224,12765664863547799822362),(1225,1139513522210095274),(1226,120410080493651),(1227,1135020361030049851),(1228,1035947773277192231),(1230,1657391190574424112),(1232,6174662673),(1235,1053945129088532618),(1236,1139547610761617589),(1237,1360145915297710094),(1238,1896078671618916402),(1240,4362534960),(1241,9150404801458388541468),(1242,9150639008432972570679),(1243,532540),(1245,371),(1246,1630362445917470779),(1248,68727262240859),(1251,8634112156672665083962),(1252,1117021362931564587),(1253,76169411027718040785748122),(1254,369),(1255,9150512907648506642489),(1256,9150269687976908865623),(1257,120960977617083),(1259,16644243543),(1260,11806479223652350386231),(1262,7600878297068635430960),(1263,16712007737),(1264,1612345298024710199),(1265,16644751512),(1268,117661569843278),(1269,1657384041869484049),(1270,96723216208178772049739824),(1271,202318260527121),(1272,1932092074401251350),(1273,139102985822269),(1275,311),(1276,886456349665575011601231568938),(1277,3481963),(1278,128653061865559),(1279,8486186877130685997079),(1281,120960977592459),(1282,3416427),(1283,113262583226432),(1287,8966153550553824026774),(1288,120409074057386),(1290,127557711626392),(1291,2040037),(1292,1135022565288525917),(1293,14698438810),(1294,932356183070220359),(1295,335),(1296,1139544860908855483),(1297,1711436585058926652),(1299,1026919682631098536),(1300,8966176086696251809986),(1303,1657393389530382384),(1304,7084252354570109820987),(1307,120410617782426),(1308,120410952851598),(1309,1035911480870232088),(1310,113261912137782),(1311,869297544030929050),(1312,55497419007054343473973257905663180870),(1313,128108541313191),(1314,139104060407869),(1315,8634067138824709456076),(1318,9039899997201130422428),(1319,9664208956),(1320,1139539913039519898),(1321,123617277192009961460531234),(1324,118209782366265),(1326,124806851911818),(1327,68725584314442),(1328,139104932905173),(1330,7896026203352466571403),(1331,120409141239986),(1334,202317388111945),(1336,202317388120143),(1338,12886384817),(1339,113809789468811),(1340,111230326025539916791283760),(1341,7600923335263932358715),(1343,1053955567737331755),(1344,14430126215),(1345,8043645190834743615543),(1346,9335174031210213441708),(1347,1504258906229694481),(1348,109413756493959),(1349,1657384041802375185),(1350,1035929081647349928),(1351,129207382007947),(1352,1612355193965133894),(1354,202317387923521),(1355,309517956149306867213540851746),(1358,1121523313090437255),(1360,14430101639),(1361,127008023134415),(1362,14430027911),(1363,7600752195183987212422),(1367,8966113033551817031834),(1369,128654404575375),(1371,981886983818403975),(1374,1139540462862344379),(1377,4362567736),(1378,13208386729564038815782),(1380,13208332681419566997559),(1381,1666466560019808338),(1382,120960977551547),(1384,106115086557238),(1385,11142315362309506523184),(1386,626472924144776597936163848386),(1387,626472924218563573681246240962),(1389,118211392782471),(1390,126457998663827),(1392,9335079443521531822237),(1393,13873608934620693921833),(1394,1711436585663029340),(1395,14429085767),(1398,104580127104908851625443387),(1400,118210789040281),(1404,7158165463545855164550),(1407,14020088512500852416604),(1408,856730678146176996341057290266),(1411,1139516821147566234),(1412,127008022642823),(1416,101167351947411),(1417,121510666248348),(1419,175926223011896),(1420,128657021952147),(1423,14429577351),(1424,23623073872),(1425,1666466566462398514),(1426,428),(1433,127008022913159),(1435,1441220604597854264),(1436,968380584526274698),(1437,1135043460975263849),(1438,102265117949968),(1439,9187523510829668032713),(1440,1139539913106481325),(1441,1139547609687875765),(1450,1117021365884239977),(1451,136904768413865),(1452,136904701305001),(1457,130306826453197),(1461,120409141239978),(1465,100615649910926),(1466,921139219441970303187357958226),(1468,136905574121529),(1470,14429659207),(1471,105563652882456),(1474,1139516821147631786),(1475,105563653349440),(1478,63140865398124028221031242143631999042),(1483,1040455772025438313),(1484,1121530463137489065),(1490,139104932528309),(1498,118211392749703),(1499,2150183023526277184971203076702218),(1500,100066094661648),(1504,106115086336016),(1505,66196621656182437750923407),(1506,1116992773347090489),(1507,136351656894518),(1508,14020088505352482938909),(1509,1026919682631073959),(1511,4612167947572344217617),(1512,120410617757883),(1513,102816485294234),(1514,74960116241692341310070841),(1519,842273196279382070),(1524,1360145915297538062),(1525,136904768422005),(1528,238047488983054),(1530,873796744135131270),(1535,411077715929231053555777610326019267510278),(1537,105563317526592),(1538,1693419988130259000),(1540,981902926401323098),(1542,138554371711148),(1545,8486159875327285190695),(1550,1058466323049701515),(1558,120410617364555),(1562,136904701386921),(1563,11437499272096421175318),(1564,1121521114201645228),(1571,1121496924475826199),(1574,1035941176207327271),(1578,1053944579600334891),(1580,8043483057952845250653),(1581,1035926881885814886),(1582,1117019163639873575),(1584,21475369020),(1592,413),(1593,14942425704639981224002),(1597,15053106169082238533698),(1599,6863017558368784269427),(1600,9150404794861318774800),(1601,1012672735531907035205695103010),(1603,1914089222441812010),(1605,1058466873409659027),(1608,381),(1612,2535548816574497813501294384840738),(1613,8388845585),(1617,35738154885145),(1618,139104059367485),(1619,432),(1622,960671695881713977011655163933),(1623,927847086018789391),(1626,59379802562625),(1632,166030618181646),(1633,166030618214438),(1635,1135026962529230864),(1636,4125806661722910743014263376384913609589063714),(1640,8043708243427744768027),(1644,2535548816574497813508442351271970),(1649,8634098644228005576842),(1654,1139540462795194525),(1655,1135035763588415581),(1659,13208386729564038815799),(1660,113648177664765879021682744),(1662,9335169500120178032760),(1663,1139544861848379573),(1666,117658214400028),(1668,136353267515470),(1669,136351925338170),(1671,139104932520117),(1673,105563652882448),(1674,138555109343356),(1676,1135020366264770638),(1678,138552827641980),(1681,126454038577239),(1682,981897978128842767),(1683,11142815318498698018854),(1687,85771571306524),(1700,981886983817895994),(1706,128657222991978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da229c45300ed 0x28a403b4835950a 0x214e55780769097 0x1da18dc31b00ed) (w 0x6b403b43218642 0x10962128076835b 0x1da42aca0f00ed 0x9ac03b467f8cfe)) (q (w 0x14be2c2852e84d7 0xfa12dc25b00ed 0x7c403b403f8b0a 0x106020807683e3) (w 0x1da0efc1df00ed 0x16ec03b42bd857a 0x1de11a80768b0b 0x1cda11ac89903f1))) (q (q (w 0x75446745bb9902 0x1a1436c815f0a46 0x2a542c183c50716 0x20dc3e1898b1236) (w 0x14321e2c20910f2 0x3cc0d186f104e2 0x8cc11f80b10156 0x343c123823b04e2)) (q (w 0x68e1fc83b481e7 0x2012119c0df06e1 0x2f144d842719342 0xf9426a8c868a47) (w 0x201424e877a8d0b 0x12dc3fb449d9022 0x94c36646d98ff2 0x329c30e82250442)))) (q (q (q (w 0x94e26687908443 0x15fa42cc5191589 0x1f2a36dc5810db6 0x216e3fc87f719ee) (w 0x10ca430ccf70f99 0x218440844338e06 0x8a445a4861901e 0x21d607d88e490d3)) (q (w 0x1862441c2831361 0x66c66c48898932 0x22461fa8618911f 0x221244ac8c107c9) (w 0x1cda442c7fd15a6 0x2254280427184e2 0x94e129886a9137 0x186422f892d0f21))) (q (q (w 0xbc617888088f23 0x22ae33c89011641 0x9b404f824d045d 0x15c4022422f84d2) (w 0x13ec0cb880e849b 0x1a6c28b82350da2 0x329c5928645127a 0x13fc39b83ff1132)) (q (w 0xb4017802b00ea 0x1912456c95f010a 0xed44d38421172e 0xbc00183d90236) (w 0x257c39b83ff005a 0x1f34294880f04c2 0x1086042889900ea 0x204421086991011))))) (q (q (q (q (w 0x1cdc1ff807504c2 0x65a130c95f010a 0x203c13086450a2e 0xbc03a87cd0a52) (w 0x1cdc1ff8899005a 0xb6456895f010a 0xb2c2c085550d85 0x25ec638880f0dda)) (q (w 0xf64082878f100e 0x2042017c3ff0df2 0x95c29c82618ade 0x1bb434d81f70b02) (w 0x329c6388b25127a 0x20439b83ff1132 0x1d44af802d122a 0xb2c294880e8597))) (q (q (w 0x1cdc44c802f0f9a 0x2454040805f00ba 0xb603a895f005a 0x163419380b10d11) (w 0xfec0eb8b20805f 0x15e42c383650fa6 0x28dc1b184930732 0x1f4426b848d093e)) (q (w 0x17e3ed871307f2 0x75e01783f913a5 0x1d243cb8c1d00bd 0x9041fc8a370b46) (w 0x17e3ed802f064e 0x17a165c11b005d 0x17e0eb82cb0aa6 0x18c2d181150f2d)))) (q (q (q (w 0x75e1fc8725091a 0x21c165c1190f2d 0xfe45518713075a 0x21e34485a300be) (w 0x153442980af0595 0x1a24043850f0e26 0x17c0eb85a30af2 0x21e49d898280bf)) (q (w 0x1ffc3bc82970fd9 0x1d5c24d8874815f 0x33220ebc74f0ec6 0x1ec39342cb85ce) (w 0x10862d286cc875b 0x1b7a26bc9f11649 0x1aa468e454d828e 0x22c419845879aaa))) (q (q (w 0x2a0c1364331994e 0x17c43b8458d8fae 0x4643cd45f18fca 0x28c440b4115822a) (w 0x3244511469992ea 0x21d62ab868490a7 0x2b0a198c2830661 0x1c1443b48ad8506)) (q (w 0x1af2414c1711052 0x1c8447b46bd8932 0x177c2b9887b17aa 0x13c427a84c7108a) (w 0x5ac36a82bf0506 0x31c435a816f02e2 0x15fc201888e89e3 0x1ec427285e9152a)))))) (q (q (q (q (q (w 0xafc4db8209104a 0x5bc0b8816b0daa 0x177e2788c710dda 0x124c2ef85ff10fd) (w 0x13d44db82e309e2 0x5c40b586d509e6 0x2b409944f182de 0x2b3409f806500e2)) (q (w 0x5c45b5814113a6 0x4441b0835f02de 0x2b620289ea80e3 0x5ac0b88a17114d) (w 0x21ca088c4f102de 0x20a411485710316 0x1fd408880110fb6 0xd7c0c8884486bf))) (q (q (w 0x24cc63882e30d6a 0x5bc08882cf0f56 0x8ba1afc16b02e2 0x5f42e8899d0402) (w 0x1aa42ab8aff11de 0x21ec329857110e6 0x13942638845142e 0x1f2400887db0f62)) (q (w 0x5c40b7816b06be 0x1bb435a8111058e 0x329c32b8c710e2e 0xd7c3e48499045f) (w 0xb1e0b8816f02d6 0x12943c4830d00e1 0xb1c431822f0926 0x5ac1af87c90222)))) (q (q (q (w 0x194a038c17102de 0xf944fd88290272 0x1c41af87f50f92 0x5c4088801102de) (w 0x252464c413982d6 0x16dc2e788ed0a3e 0x20943d884e510f6 0x29c431081990e2e)) (q (w 0x31c43768139108a 0x4403888290fea 0xd7c3e485570222 0x285c0b8816f02d6) (w 0x4e42b888728273 0x174c54b8a708333 0x1f6c41287b10512 0x5c40b787c908ce))) (q (q (w 0x1bb43858ae302d6 0x20a41af85b718e2 0xfec088801100e2 0x21ec2358199108a) (w 0x15bc437416b942e 0x31c4385816b180a 0x21cc50b887b0b6e 0x4403888290272)) (q (w 0x16a2038c35f0222 0x3343cb875308c2 0x22c015807509be 0x3342b98c5a819b) (w 0x18b42b886c5037a 0x58c0b2816105c2 0xac0458bf502b2 0x10ba015c0b3069a))))) (q (q (q (q (w 0x3361ec81570e3e 0x1682088c24b1641 0x12c389863904e6 0x20c20383f28273) (w 0x5ae14f8ac28107 0x20a0b7c2bf0fcd 0x5b4122408380e2 0x209c4d38171839a)) (q (w 0x1a644ba87e68333 0x92e22f8c5c845f 0x129422f87171719 0x1d0c3a68c710aae) (w 0x1d1c20084050e72 0x2c82139cd2f080a 0x92c1374289998e 0x329c10f86571286))) (q (q (w 0x15c416687130abe 0x92e1ad80190ae6 0x135409182291359 0xa7e36286870f36) (w 0x119440a42c78f2e 0x3342d4430d8eb2 0x33607380b300a6 0x20443f3847f102d)) (q (w 0x16b4501435f8ef6 0xb34025436187ea 0xd84214835b087a 0x39c07180b30ae6) (w 0xd8431180cc86c3 0xd6c21e82cc819b 0x1196059842906c3 0x4e42ec85a50b0d)))) (q (q (q (w 0x19c1f984930396 0x11941d781191406 0x38c06985730096 0x15c405980e70116) (w 0x30c57c40cd819a 0x2cc1a680cd03a2 0x331a066c0e701c6 0x30426b41398282)) (q (w 0x120c38041cb881a 0x1a1c0be872e88cb 0x1e7c2b983950f2e 0x39406680b30182) (w 0x2cc312863888ff 0x120c2f888168907 0x1634141892114be 0x139620680c104da))) (q (q (w 0x13940be86070ed1 0x248424187e489cb 0x1f5c15f8a5f0506 0x242c20684e50f9a) (w 0x33463886710246 0x12fc26144838ae6 0xebc24144bf945e 0x24c223fc39908fe)) (q (w 0x221c40b877102fa 0x12ec40844838fca 0x13962d787df0ed6 0x1bb423086270eb1) (w 0x96c1cb851718e2 0x641a6842b06c6 0xf9c4f1836100e2 0x3ac012803308ca))))))) (q (q (q (q (q (q (w 0x33423f85730166 0xd741d2842886c3 0xe942b88360874b 0x278a1b0c0b308fe) (w 0xd6c21e8573059a 0x145c139864488ff 0x18ac12d83970416 0xd8c1c089e307ce)) (q (w 0x50c0a4847f0856 0xe9401980250ae2 0xd3400c80eb08ca 0x1c41b080cd0166) (w 0x1e5c4d3829e804b 0xebc24485731672 0x2cc206834d07f2 0x33f2019c0e5019a))) (q (q (w 0x244c2fe825b08de 0x30241e483cb14be 0xd341ca8161076e 0x3941cc80b3081a) (w 0x94c3fe40eb8066 0x94c237804284a7 0x219c354886c8087 0x10c12d893b0216)) (q (w 0x1c4c16882e10b4a 0x31c43768b250d5e 0x5f4259810a8087 0x10c10f826f1332) (w 0x48c4858b250d5e 0x1ddc24d80908087 0x10c129c7330fae 0x2c4c2b98b251202)))) (q (q (q (w 0x1941b181490286 0x3040758063074e 0xe64066840d069a 0x94019844b0a42) (w 0x1faa021c07106c2 0x20c4166893b0216 0x50c2b98b250d5e 0xd6c1ae843d0876)) (q (w 0xe6420680330086 0x962b8802506c2 0x24ec26786390f21 0x42c2ee886a8067) (w 0x2c94357845f0066 0x4fc07880190732 0x10f421780cd081a 0x2cc01280d50852))) (q (q (w 0x24540ee80148067 0x28443cd8147028a 0xebc1a68bf502b2 0x9405980d10066) (w 0x34401983af0e52 0xfca012c0b3004a 0x124c012844b1122 0x135c50e86188067)) (q (w 0x103406080330032 0x942478493019a 0x10fc489402b8056 0xaec19382d1114e) (w 0x5840b286c510d2 0x1e5c08a86b302c6 0x3d4059834d17ea 0xfd408d81190212))))) (q (q (q (q (w 0x15cc2b8871307e6 0x334015813b004a 0x278c12d89708067 0xd6c166404387ea) (w 0x278c021842b0942 0x15cc01980e501a2 0x4ec01280b307e6 0xae0158109090a)) (q (w 0xd9422584d70031 0x33420680c10056 0x641b281ca8057 0x244a019c0cd0896) (w 0x35c14186391382 0x48c485846f04da 0xb4436283950b4a 0x1a1c0be85710dca))) (q (q (w 0x1ebc5fa879702ba 0x334059834d0182 0x120a021c5730056 0x4fc0a1889909ca) (w 0x18e30c893b0282 0x3ae0a481470529 0x87c3a2855f080d 0x82c07583e104da)) (q (w 0x48c48585710e26 0xfc410340eb80e2 0xc7c38485d319f2 0x2af444285a505c6) (w 0x15545aa85f70bfa 0x15c407585810c8a 0x1bb4091870f07ea 0x3ae653893d18e2)))) (q (q (q (w 0x29e42aa8a45136d 0x50438a40f18b02 0x3ac07882091132 0x18642498c710dda) (w 0x124c12d8bc707ea 0xfd4031834d0c32 0x15cc045857107e6 0x33401580250066)) (q (w 0x10f412540eb8182 0x3ac02180e50852 0xac06680b30182 0x15cc06080628087) (w 0xf1c2b88831019a 0x10c216843b06ba 0xb1a031c0b30056 0xfcc09d808b0332))) (q (q (w 0x15cc2b8806307ea 0x9401980cd081a 0xac021842f01ca 0x101425f40258166) (w 0x1b140be84b68057 0x2fc2019c7970d0e 0x10e3008ca707a6 0x2502031c07106c5)) (q (w 0x1c400640cd80e2 0x1e0388006801b 0x2b52075c07115ad 0x1c457040f180e2) (w 0x4ee0388730822b 0xc20b1c0711195 0x1c4513403180e2 0x72e03884ac82cb)))))) (q (q (q (q (q (w 0x1d220eec07106dd 0x1c420f424b80e2 0xa56038898884e7 0x2f2a163c071080d) (w 0x1c4229431f80e2 0xd8e038883486c3 0x32b2038c07104d5 0x3dc0c5860305da)) (q (w 0x5ec434822901f2 0x10e412840f782ee 0x129c4298ac303b2 0x946249825a81f3) (w 0x5b4154803104f5 0xd0c0de830a8063 0xdda135c7e9068e 0x2342154caa3004a))) (q (q (w 0x1412176c3450686 0xd1c1a0817d112a 0xdde0e98bb686df 0xe5e1f289071139) (w 0xdbc41585731032 0xe5a1b7c3430682 0x164a1cbc3430682 0x311c41b43a59376)) (q (w 0x117c26b83a78eb6 0x8f41a2834108c2 0xc721dbc36f0f9e 0x1a8c230845f074e) (w 0xd0c1a0889d0d2e 0xc7640e836f0f9e 0xdbc3e7823d02ae 0x15c4135882e874f)))) (q (q (q (w 0xe9c1cb881904d7 0xe9e25580f0872f 0x1f3c1e3c3f9126d 0x4421cbc39706de) (w 0x20ea088c3450686 0xfec088849904b6 0x55c1ec8821008a 0x4461cb836f0f9e)) (q (w 0xad41e4c4610eb5 0x10438985110b86 0x1f3c1cb8111103a 0xcc4400411186de) (w 0xb8c1b787cf0022 0x18e4284832a8663 0x2a342dc816902ce 0x153c2df878f0662))) (q (q (w 0x15bc11e83970082 0x4440081110412 0x1952198c36f0f9e 0xcc41b787cf047a) (w 0xd413a84548797 0xcc4088856f031a 0xdbc3e783cb0566 0xd40738280806b)) (q (w 0xdbc3e7823d0662 0x20ac20a882e806b 0x23044fd8a910eba 0x1b9c07a81210d5a) (w 0xd1c1a183411026 0xdbc3e7823d068a 0x208441d8035106e 0xb8c0b54111872e))))) (q (q (q (q (w 0x36c07486fb0eb6 0x20041db881d0222 0x20dc1b787cf0022 0x39c3e740db806a) (w 0x1f3c11e831d06de 0x55c3e740e986de 0x13fa074c0e906de 0xc5c03041118a22)) (q (w 0x1094335833f063e 0x68406d81870222 0x3a427f823d04fa 0x2272030c36f0f9e) (w 0x20ac54886d30d36 0xd1c1a1834100c2 0x8f418e8035106e 0x1f3c0ab836f0f9e))) (q (q (w 0x2064135803586de 0x207409f83c880c3 0x133407a877d11ce 0x227434a86ab0242) (w 0x1fa41a283430682 0x1841cb8821006a 0x20da06dc36f0f9e 0x4fc3ad846f04b6)) (q (w 0x3ec3be82ed1076 0x1aac08581210926 0x36c03a83050d2a 0x208401a87e900c2) (w 0xd141a18341072e 0xd141a383a4806b 0x196401ac21f006a 0x118441b875b01a6)))) (q (q (q (w 0x1861b787cf08be 0x1f3c00882bf1001 0xd413e828306de 0x1f3c030881d01ce) (w 0x1304523403586de 0x1204652820680c3 0x36e239877b05e2 0x32bc18284fd1355)) (q (w 0x155406d80e98282 0xc2c0a6869b127a 0x203c1ec8b25194e 0x3a2085c39d037a) (w 0x329c185869b127a 0x42c40b849d164a 0x6f4407853307b2 0xe7406d40e9873a))) (q (q (w 0x14cc0de849d102e 0x15540a640db87b2 0x1a06dc1bd01b6 0x21409e410b8bd6) (w 0x46c090c0e50223 0x39406f891282d7 0x25cc202862a840f 0x2a9a135cc710d6a)) (q (w 0x40c00580050282 0x273c15f410381ba 0x1f741fd870884eb 0xf12140c2090fc6) (w 0xa2c1fd84c7086a 0xafc12782810cd2 0x26dc592890107ca 0x42a140c32d04ea)))))))) (q (q (q (q (q (q (q (w 0x169416840318062 0x348c42b410b843e 0x25c41fe862a85db 0xc1622f884c85e3) (w 0x133c19183830621 0x58c4c94317806a 0x178c162431d800e 0xd40db431f8b42)) (q (w 0xc8e01a860e836f 0x1a02196c0350c21 0xd42544331806a 0xd0601a8350867f) (w 0x18d21a1c0350c99 0xd43014345806a 0xd4601a8430868f 0xe8a1b7c0351719))) (q (q (w 0xd454b4397806a 0xe9601a86148747 0x2ffa1dbc03518e5 0xd463d43c5806a) (w 0xf2e01a85628793 0x207fc03501fd 0xd438c4001806a 0x7fe01a81fe87a7)) (q (w 0x3362124c0350491 0xd407b43e1806a 0x3de0088ad0806b 0x122a1f3c0110b39) (w 0x4409543f18022 0x8b611688b48257 0x46448b80250921 0x84c64043af875e)))) (q (q (q (w 0x329c45881d90666 0x1f945e787328667 0x101e3ef87cd0f96 0x222a20ac0910e65) (w 0x1f7c40887f913b2 0xfe4246441f911a 0x10be1a383428853 0x1822218c425005d)) (q (w 0x1bec13e4439943e 0x186221dc23d0b72 0x287c54343bd877a 0x11ec124443d90be) (w 0x326064844706a2 0x180437684f90afd 0x2443a6435198e2 0xdc606e8370888f))) (q (q (w 0x112e3df81ad0dad 0x73a229c0f5069d 0x11843a941cf8ade 0x206a23dc13f08cb) (w 0x11ec62c87750ae6 0xd345e887af0822 0x71436289650696 0x10460ac81cf101a)) (q (w 0x1046208856f0399 0x15bc23dc16d0399 0x624298851488ff 0x5742b781cd02ce) (w 0x10440ac834906a6 0x17f424980ce8313 0x1abc1ce81e101ea 0x2c943d381cd134e))))) (q (q (q (q (w 0x15bc36287a30ae6 0x1ebc0c48663048a 0x5641aa834d02ba 0x2f4423f81cf0822) (w 0x73c0ac834b069a 0x11fe060826e8313 0x1e9c0cc814d12c5 0x66648986c50aae)) (q (w 0xb5c1da814d0f5d 0x1b142ab81990152 0x244c2b9856f0f4e 0x6cc0e784110312) (w 0x5360ac834d02ba 0x242c26f817d00e5 0x87c16b80738246 0x6cc40680a90f2e))) (q (q (w 0x1a1c0ac834d02ba 0x5244014189829a 0x6662b883cd0412 0x66436282fb0d09) (w 0x1a1c0be860109be 0x73e43a86c48333 0x6240a681b30331 0x5144e8419982b2)) (q (w 0x191c39d89650b36 0xd5c1a985710f4e 0x244c0e78011122a 0x73e34383e51236) (w 0x9ec15a8465103d 0x7940f0812d031a 0x1f440e7816d02ce 0x5640a681890332)))) (q (q (q (w 0x7a409e412d8366 0x25943d786430182 0x7dc0ba807517a2 0x15c43d382091986) (w 0x4448a812d039a 0x1a9448d81990fa2 0xd340d98b2507ca 0x1a1c0c481590696)) (q (w 0x198c025412d829a 0x87c48a83d5107a 0x5743b680a90022 0x23520c4c79b069a) (w 0x31fc48a81998506 0x3d403941cd8022 0x7343cb8229069e 0x6340c48c710ce2))) (q (q (w 0x1e6c0e4816d02ce 0x1a1c0ac81b3025a 0x117c47f4073829a 0xd3c33183271072) (w 0x87c40180110f2e 0x130431b844905d2 0x249c07a81090d66 0x6cc5e8879b1436)) (q (w 0xd2c1ab834d02ba 0x1ee2096c15906aa 0xcd419b824f0716 0x13e42c7414d8ce2) (w 0xfdc1de825682cf 0x5320c4cb250d36 0x7262c1858103b6 0x73612e82550825)))))) (q (q (q (q (q (w 0x171a0e7ca1b1671 0x2843c941e982fa 0xea4060826c8143 0x56c161425582fa) (w 0x85444942c382ba 0x2de05b842c842b 0x28420f7c51903dd 0x1ac415c41cf839e)) (q (w 0x2c9434d8805140e 0xbee2f7886685af 0xfec17d81430f19 0xa0c1b283e885f7) (w 0x304012826d089a 0x108c1bc86c486a7 0xd561d7845108aa 0x1ad426181490e8d))) (q (q (w 0x6d41e5435798e2 0x11b430085810ff2 0x24410580c508d2 0x22340a48747080a) (w 0x5f40a3876b06ae 0x1bb435a87df1102 0x316008857318e2 0x219c6aa835306a9)) (q (w 0x195c09186cf018a 0x51c440817d194e 0x31600885730fbe 0x1f821a9c1471aa9) (w 0x223424784290e96 0x1b1426382970926 0x46c63886b50962 0x4408e81430f1a)))) (q (q (q (w 0x15d41a980c51092 0x3bc1374355818a 0xbc0be82290816 0x443ef87131102) (w 0x1fe41a981470ed6 0x3be653865706aa 0x19141d182011991 0xa1c2f0851714e2)) (q (w 0x8a461b82830522 0x46423e84290182 0x124c4ae84b10d8a 0xfec263846908da) (w 0x6fc32b80ef09ee 0x329c35a86ed0d36 0x1eec6388b2507c6 0x1dac00887df10e2))) (q (q (w 0x31442485cd028e 0xbec1aa87f906a6 0x222a062c0c51092 0x51c3b580c508de) (w 0x7c01084b6818b 0x15402b830a803f 0x1561b382ec8043 0x96c3df85250199)) (q (w 0x9bc10f81a880af 0x602077c17d1592 0xb9c19a41a985ce 0x26c44da87de837f) (w 0x25343ef42918616 0xbee3e987cb0eee 0xcb626d832d0d91 0x33e30c83db019d))))) (q (q (q (q (w 0x238a1a9c2a900a5 0xd4a1aac213080a 0x5342c1435388be 0x2b9c1ef414d87f6) (w 0x13a4275857e86af 0xc8e191863e86f3 0x5321d1c2430ff9 0x53633881bf0dda)) (q (w 0x29c20dfc44500a5 0xb421d4c4e909d6 0x15742d2853f09a6 0x330a0dcc1b91292) (w 0xa3c10a43bd82a2 0x119c2358330879b 0x131a1edc6ed0663 0xcc61d483fb0662))) (q (q (w 0x1d321f4c6690fb9 0x76c0a543f7887a 0xa74197899d0b06 0x26dc15f85190532) (w 0x1abc24d80ce8297 0x1c1c2d940cf964a 0x56c19342998c26 0x18ec1d783f9007a)) (q (w 0x2a41d5815a807b 0x131c249884a8153 0x31c41ed8618853b 0x15641e0857c87b7) (w 0x10464e683a88783 0x1fb219bc211066d 0x11412d441387f6 0xcde14583368847)))) (q (q (q (w 0x92a216ca610a41 0x2a2125c35906b6 0xa7424987130b46 0x1762054c3f9098e) (w 0xfe421f843d8ca2 0xafc14186388893 0x119e249872488cb 0x762234c3d5110d)) (q (w 0x72663886ed0392 0x1f54166840d1595 0x102c4b385008903 0x242c0a881550f6e) (w 0x17da241c1230d9e 0x1694206883116c6 0x1f1a242c58f0b26 0x54c0aa87bb0b2a))) (q (q (w 0x65e1b281968913 0xfac36881750a2e 0xfae4c6873503f2 0x1f7c62a85950fc9) (w 0x10041b7448b9302 0x5560aa832c891b 0x114453087fb0599 0xdaa196c35b0b8a)) (q (w 0x1fdc36c8ac5070a 0x88c0db436b8ff2 0x169438842238456 0x11d423b86cd0a82) (w 0xe161f18a050926 0x5f43a284c3110d 0x1cd426187fe88eb 0x11e416a44778fe2))))))) (q (q (q (q (q (q (w 0x329c30e82250442 0xe9407f822c8443 0x156c1cf822102be 0x1f644c086850a86) (w 0x5e41f18a050f2a 0xaa0bcc7dd02fe 0xea4520417f8416 0x11641fd84c706ce)) (q (w 0xdfc2d6422188ba 0x1e9c14b86b2844b 0x12d45ba422d9226 0x10f42ec840d0a2e) (w 0xd5c05342d58b9a 0x1c0c16a85a50972 0xe041a183410d3e 0x131c21a853d0902))) (q (q (w 0x1a6c3f989c70826 0x48c37e8b251202 0xd0e22183e3140a 0x135a1abc67d06d9) (w 0x6ec0aa80cb01de 0x5f41b38ac900fa 0x1b3c65386570a66 0x124c327407d8246)) (q (w 0x1a240f880d5148e 0x18620aac02f07f2 0xf6c3f141f184a2 0x9462f287d903e2) (w 0x75e029846103ad 0x10143a684630e81 0x187469784770452 0x2c9465386191202)))) (q (q (q (w 0xaa4454439f9276 0x11662528bc8874b 0x26f467b857715a5 0x1b3c653893d09aa) (w 0x11761f18a050246 0x15c468580c5074a 0xe960a389e3028e 0xdac2c4802304dd)) (q (w 0x2dd4053817d13c2 0x271c35087030d1a 0xaa41a083450fee 0x10d425187ef08da) (w 0x1cd43bc809108c2 0x17941ec87f30eae 0x329c32b8b251202 0x11cc09186fd0d9e))) (q (q (w 0x103414f40238b9a 0x2b6c0ee895d089a 0x21a407a8a1b07da 0xbb2053c3af0ae6) (w 0x8c053857308ba 0x5240a380c5074a 0x21a2011c5710286 0x342c3f587b501f6)) (q (w 0x35240488734814f 0x1e2c45e85ee81f7 0x16942c784d510ca 0x1bf42c582a9059a) (w 0x3ec11481d70246 0x2c944808023014e 0x5240a38571018a 0x155c22c40238286))))) (q (q (q (q (w 0x1cd464d8778814f 0x29c35940fb8ffe 0xebc4ae8aa11226 0x1d320eecc710e2e) (w 0x34bc14fc405014e 0xe7c07d81dd12e2 0x31463880230e2e 0x50c0a481470ae2)) (q (w 0x13f4143840a8047 0x103436685930b6a 0xd041b28703089e 0x1dbc06b846d072e) (w 0x1fac4548a8f0662 0x17bc251856f0822 0x342c3da89e30452 0x1a6c2f285331a12))) (q (q (w 0x329c32b8b251202 0x48c37e8c710dda 0xdfc30c84350926 0xd94552879a81af) (w 0x11b4251839712ba 0x1de441687ef151e 0x1fcc3f68d490eae 0x77621a84930a66)) (q (w 0x1ec105817d03f1 0xb363c0872d0f16 0x160402181d50795 0x1bb43af873d08da) (w 0x9ba0eac43518e2 0xdae06080e51826 0x103436685a50e19 0x444ae836b08a2)))) (q (q (q (w 0x15bc6538657028e 0x8841764397951e 0x11cc1cb805313d2 0x31c437689010a66) (w 0x774114856f0926 0x1864592869b01ae 0x51c0a1814906fe 0x1ec15c41dd8046)) (q (w 0x298429081d506ca 0x1a6c2f285330022 0x77415281d7164a 0x51c30c80d70ade) (w 0x8c0a4837f0286 0x28414b8d1481af 0x11541ba859a8143 0x25741b5822d065a))) (q (q (w 0x346454780a10ade 0x329c30c86570926 0x2bc1148971073e 0xdfc0a1814701ae) (w 0x62a06bc0230292 0x7561148869024e 0x50c0a38d0b0f6a 0xdfc06b8619018a)) (q (w 0x1e020ebc0230292 0x3140a187ed03aa 0x5241bf80d70c32 0xd0c3f741d58046) (w 0x14ec229848e83bb 0xd14346836d0732 0x1e2c3b484a308da 0x1a6c24284d51a46)))))) (q (q (q (q (q (w 0x124c09186fd164a 0x10b2196c229086a 0x1e1468283df06ca 0x1694206843c8687) (w 0x13540f980530b26 0x26143b1886508c2 0x774114832d0686 0x48c37e8b250d36)) (q (w 0x31c437683a90c32 0x1a6c1c983ea83bb 0x1bb4653893d164a 0x27cc19d41f398e2) (w 0xcb611481bd0316 0xc5c230846d06ad 0x1a6c3c2874f073a 0x349a18bc619164a))) (q (q (w 0xc5c4c287ad006a 0x77427b81f3065a 0x3140a181470752 0x31c43768ca7127a) (w 0xdfc06b86190926 0x7540eb80230292 0x12041ad84d0806b 0x1e2c25a84d50a2e)) (q (w 0x169416a41d58f26 0x13541a0858f0e06 0x128c3b8888708da 0x48c37e81d50576) (w 0x34640508971086a 0xa1c30941d58c32 0x1dc43a6820f07a6 0x145c25a86450782)))) (q (q (q (w 0x9bc14181950bc2 0x46423e80c1186e 0x25740ea84b1045a 0x8a420884890142) (w 0x2bc4b8839f1a32 0x50c0a38619006a 0x1a6c062814906fe 0x1bb46538657164a)) (q (w 0x8e06b802318e2 0x278c3f5876d0539 0x17bc59289011a12 0x50c0a380110f6a) (w 0x8c2b8814906fe 0x52411284e2806b 0x15bc01a832502e6 0xd601180110ae2))) (q (q (w 0x1864249884b1275 0x50c2b8837f12e2 0x1db401a81470292 0x133201ac0230022) (w 0xbc39187eb081a 0x1ed459286af13c6 0xd438980111a16 0x2860118143028e)) (q (w 0x1ed44c281550fd5 0x24046848d0b13c6 0x51c0a18573164a 0xd406280230022) (w 0x1c1433140a18142 0x141c3df40af8b42 0x77c057871301af 0x8c05080350022))))) (q (q (q (q (w 0x130c01787848143 0x4663c9872d1a0a 0x29c4b8802f10d9 0x31c438b829f0bde) (w 0xbe59289010232 0x51c0a4814301f6 0x1e1208cc0110e26 0x2444b8839908ce)) (q (w 0x1cb4697875d0986 0x281459289010f26 0x143c2bc417387c6 0xa7c4b886191276) (w 0x4401784d302e6 0x50c638871701f6 0x28408c81470292 0x8e01a80c50046))) (q (q (w 0xc2a017c2f113d1 0x1bf42c9840d185a 0x59c2ea40358246 0x28611485a70816) (w 0x48c32b86cf04a9 0x77c05740fb994e 0x87c0c541198022 0x184a0b3c2f30372)) (q (w 0x4940da861d03d6 0x10c653825107a6 0x14741058189164a 0x1ec2b787dd0dba) (w 0x1f2c2b887d307fa 0x50c3bb87d90f2a 0x51c3aa81490e66 0x49601180110fbe)))) (q (q (q (w 0x12942b889a10fa5 0x50c3bb81250fca 0x443ef81490e66 0x2a8401941258046) (w 0x6408c84fb12ba 0x11843f185830c02 0x315407b89ef0416 0x1ccc1d78c710dda)) (q (w 0x1f740a387550292 0x14cc38980110046 0x10142f740f7824a 0x50c3bb80f70fae) (w 0x4401181490e66 0x214c09240f78ae6 0x3dc3f284a505ea 0x8c3e581430eee))) (q (q (w 0x1ec5f440f78022 0x4943e58ca7127a 0x52439980f70fa6 0xf6a011c0110046) (w 0x8c405880f140e 0x466132828081ef 0x15c42f2853301ee 0x3dc08c881481ef)) (q (w 0x342a07bc0230ae2 0x1ff4638835511fa 0x49601187e70233 0x84410682e50531) (w 0x31c41218ac30e16 0x5141994173851e 0xa7411080188313 0x6d64618736832b))))))))) (q (q (q (q (q (q (q (q (w 0x15f414e8c830141 0x1c2c32b86fd0792 0x18644c588070d6a 0x31c4653812308d6) (w 0x22241f2880908be 0x281c40b88050a32 0x1e744058803101e 0x15c407b80230fce)) (q (w 0x213c19888868143 0x31c417586b50dda 0x28414781251586 0x28607b85330ae2) (w 0x224c17582650311 0x31c417586710ad2 0x2843fe88151126 0x9a2050c0f70046))) (q (q (w 0x1c2c602840b0216 0x134c653865718e2 0x1b3c28c817d0a02 0x2c8c32840f78246) (w 0x112085c5e10bba 0xf120c4c25b0892 0x9bc0dd81530196 0x18a065c17d119e)) (q (w 0xdda0dcc58b14c2 0x1fdc29488cf00a2 0x1edc66441bb8f32 0x6ec11482e70196) (w 0x26dc19b82bf049e 0x24f463886710412 0x48c37e8ca70cae 0xa0c08580188197)))) (q (q (q (w 0x131c134826f0192 0x2014503822902fa 0x1f9c3ce880b101e 0x31c435a82650046) (w 0x2c9434d8ca70cae 0x163a064c1230dfa 0x18ba085c4ed09ce 0x225c0dd86e90906)) (q (w 0x15fc27581db0786 0x17944ef85170c8a 0x329c49e8c710dda 0xcdc15f824f0412) (w 0x3246388671136e 0x203c03e88048193 0x119403ec0230fce 0x15c406481890032))) (q (q (w 0x326050853304ca 0x74c0e0809f0645 0x9b4028801d02a6 0x14a4467840b04d2) (w 0x5dc664401d82fa 0x8a4173840b05ca 0x2c5c00e87f70f6e 0x5f444d401d8412)) (q (w 0xcdc14281ba80a3 0x1f9c0b78209136e 0x31c433880230fe6 0x2faa04fcca7127a) (w 0x103428186cd0a2e 0x30422a845106ca 0x1b3c653865704de 0x5f40bbc0190246))))) (q (q (q (q (w 0xa8c14188870196 0x42c2e68265057e 0x6ee11481230dfa 0x8840bbc28302ed) (w 0x281c0be88890816 0x9944078817100a 0x31c437686b50452 0x2c9434d8ca70cae)) (q (w 0x8c04f85710376 0x28606480a10a66 0x213a0e0c29d0031 0x1ad42998887032a) (w 0x2c9434d8c710dda 0x704402419588e6 0x284132876d00fa 0x15c463886b50046))) (q (q (w 0x3242b881950546 0x27c05082650eda 0x2224404407d8a66 0x4e2050c817140e) (w 0x14a4263879300f6 0x1724427886d0002 0x1ad43e3887d110e 0x28415180a118e2)) (q (w 0x8c04f807d0ae2 0x1dc2000c0c90a66 0x203ec2270976 0x35416b40018ade) (w 0xd4c2378caf0eb2 0x281a04fc0230282 0x1dec40485ef06a6 0x4240e540c98046)))) (q (q (q (w 0x4e6104857e8213 0xd3c2c980f51329 0x65609186fd0452 0x1f9c20982090391) (w 0xa1416541c18f32 0x72e15f89b7066e 0x7020cbc175032d 0xd6c1d341c18046)) (q (w 0x75e146876883ab 0x6dc319822b0865 0x330466181d3003e 0x146428e8c61050a) (w 0x1fe43f3816f02fa 0x1fcc3fb89c710b6 0x19c413280230f32 0x1b3c653893d18e2))) (q (q (w 0x7e00081230dfa 0x218456985771379 0x99440788110cbe 0x32c0be8176836f) (w 0x19c41328881003a 0x8a4085865718e2 0x281400f81b70dfa 0x24f409186cf07c6)) (q (w 0x17340118001194e 0x7c0db86691116 0x48c36783e3140a 0x8c0008ca7127a) (w 0x2b4c197840a803b 0x32e114818b02fa 0x155407f8ced1331 0x330c36d815f02f6)))))) (q (q (q (q (q (w 0x25e410482bf066e 0xb9417380cb07d2 0x21a40c583bd05c6 0x42c0db801d037a) (w 0x994011801f0452 0x24f463886ed0ce2 0x1bf43678ca70cae 0x41f18a050246)) (q (w 0x6dc3f3401d8bca 0x1b3c653893d0046 0x41f18a050246 0x1d41f987ec803f) (w 0xd941cc83dd07ea 0x27843ae86411982 0x271c3fc87ff02fa 0x24f463886ed0fee))) (q (q (w 0x281409186cf194e 0x7400f800107c6 0x8c0dd841e82ef 0x4638867104ca) (w 0x6de0bb801d003e 0x8a40de80cb08d1 0x7c00e8177036e 0x76653893d0cae)) (q (w 0x14e429a81951011 0x29c444e83110732 0x31c4376838b0706 0xef200fcb250d36) (w 0x15cc0e040cb82a6 0xbf436d417789ee 0x19a40bb41958aae 0x5de00e80230fce)))) (q (q (q (w 0x49c19f85590735 0x131c00f8435070a 0x742b98805140e 0xf8c5028c710d6a) (w 0x179409186fd0216 0x62c1718869037a 0x8a401180011022 0x8244f6401f82ee)) (q (w 0x64c09f89b2824f 0x31c4338820911aa 0x64e13289b705d2 0x42c63886710395) (w 0x32c09186fd0452 0x17e20dbcca7127a 0x15541a380a50842 0x182c36d817b009e))) (q (q (w 0xcdc46a8cc311ba 0x31c437686710412 0x32c09186fd0216 0x21a40de8ca7127a) (w 0x62c17382e505c6 0x64c2e681b70452 0x7400f85e509ee 0x10140fe401d82ee)) (q (w 0x1bb40a0801f8e6e 0x329c30e804918e2 0x204400e88170452 0x12600081770046) (w 0x1f2027c2a31119 0x172430e86a7027e 0x8c11481bd07aa 0x5dc00e8049009e))))) (q (q (q (q (w 0x2ba00ec001194e 0x994024c5a10cb6 0x16c203ec01d0002 0xe8a052c6a9086e) (w 0x2be01187e70412 0x42e01184650fcd 0x1554480819109c5 0x5de63084c90cf2)) (q (w 0x175c24985551969 0x5de0bb82e30dc2 0x2be00e810b015d 0xa2c38b83e106dd) (w 0x26dc63884030802 0x19a410485af057e 0x2bc3ff810b8aae 0x1fe43f98799003a))) (q (q (w 0x2be01187e70002 0x1ec1ff853904ad 0x222a0c5c6471516 0x21c43dd8b5502e6) (w 0x24845be80188323 0x5f407b845f12fe 0x1b3c132880f102a 0x82444240f78246)) (q (w 0x7407b86690322 0x329c49e85e5015e 0x1e7a07bc0230002 0x3240aa8689075e) (w 0x3dc00e8265013e 0x20540008b251202 0x111400c409f8046 0x27e0118265013e)))) (q (q (q (w 0xa4401080ff0741 0x5ec13384d9116a 0x330c36d815f0d92 0xa141738613029a) (w 0x49c19b88791392 0x82433482bf136e 0x1bb449e809f0196 0x9946388ca70ce2)) (q (w 0x8c057801d0002 0x7c2010c0f709ee 0xec03e409f940e 0x8404f80010042) (w 0x742328023003a 0x2cec0b940218042 0xf3410a8b3710fa 0x31c43388489003a))) (q (q (w 0x27e201dc0af0002 0x12d40f785410732 0x205c40a85190aae 0x24f4376803b101e) (w 0x281409186cf194e 0x19c420f81bd07c6 0x4010802318e2 0x67a01dc0af04ca)) (q (w 0x1f640b881502ce 0x13dc03e83cd057d 0x281420f84890076 0xf8c33886ed0e2e) (w 0x2bc00e826518e2 0xee01180010042 0x18cc1db87030149 0x404102820102be))))))) (q (q (q (q (q (q (w 0x1bb430e835114da 0x203c6388ca70b2a 0x1e7401d85cd003a 0x8440b85571016) (w 0x440880af037a 0xe04084407d8046 0x29424c83b71012 0x1a0c3bd83990e06)) (q (w 0x29c08085410d8e 0x1c5c30e8a0509b2 0x31c465383e30b2a 0x2960de85571016) (w 0x3261578d1306bd 0x7403e84f70149 0x204401d85cd015e 0x8c01088170002))) (q (q (w 0x22345698886803b 0x329c49e82090546 0x400e8021015e 0xaa4124801880fb) (w 0xa2c43e884f0c26 0x1c740a682e505ce 0x12244db82bf0546 0x84057826518e2)) (q (w 0x13dc000803b0b9a 0x600e820900fa 0x76446818b0e99 0x112a010c1450e6d) (w 0x29b4246403b804a 0x155c03ec4991112 0x1fe43fb87ff0fe2 0x31c438b86ed0fe6)))) (q (q (q (w 0x1cdc0158808814b 0x4a43a0402b9022 0xd740ea40af90ce 0x1ccc202840681ef) (w 0x2ada07fc0010046 0x1cdc07181110282 0x203c40a89ef0096 0xa8c0a541018046)) (q (w 0x248c05a85908213 0x2ee205ac0e711ce 0x31c4174877706aa 0x1f343e587e3136e) (w 0x22020a5c0230002 0x1bb443887f90212 0x329c49e80cb18e2 0x556025814a8213))) (q (q (w 0x205442c81750f0d 0x15c40118811101e 0x57e0a581230d9e 0x59e45a821f04bd) (w 0x1c8446f8173837a 0x329c49e85710212 0x52c071867b01ea 0x222a0bdc15502be)) (q (w 0x5ec3fe89c902ce 0x38c33d80f502be 0x15c4653893d02aa 0x87c45a415f8296) (w 0x239c0b3c92301ea 0x59c09e417b81ce 0x59c069830c82cf 0x20443f3817b00a6))))) (q (q (q (q (w 0x6460a580230ae2 0x64e03a808905f1 0x140e8803d0201 0x24f40c981910006) (w 0x20446388ca70dda 0x1c4c01187e71006 0xf60af814b0ae2 0x462084c1091115)) (q (w 0x424653893d02e6 0x38c33d80f501c6 0x52c2b8803d02aa 0x24f417281a8807b) (w 0x82465389b7057e 0xf62b9803c8213 0x29208cc2a30fc9 0x29601e85cd08ca))) (q (q (w 0x96a0aac24f0329 0x109c131415f8e02 0x56c1684173847e 0xebc0b9815d82ba) (w 0x5ce21f806f004e 0x1dfa037c06f02b9 0x18e20aec17314c2 0x50423b4173856a)) (q (w 0x1bc40d28b568323 0x65601e8d0f18fe 0x1ffc11781291679 0x1bb42b887f9032a) (w 0x8241418c7103b2 0x8c3e587e702de 0x1a43eb41298002 0xc2c3bb81790732)))) (q (q (q (w 0x1f7c10486650c02 0x1f344c0848b18aa 0x300a034c0010046 0x5ec0b3805301a6) (w 0x9c01188110326 0x5be01e8ca7127a 0x1d436280dd0bb5 0x17746618cc1037a)) (q (w 0xafc1418c7f02ea 0x1a46878027075e 0x5e601e8ca7127a 0x1d429780b500a5) (w 0x330c66085a50592 0xa0c63f81750bba 0x343c01382bf136e 0xf4653893d00d2))) (q (q (w 0x15c4034816f02f2 0xa8c68e40b58252 0x64c0bd816701a6 0x329c0b7893d009e) (w 0x15c403480270046 0x1a605a803d0252 0x2d600081190f95 0x1f2c15180490fc9)) (q (w 0xf400080230f9a 0x1262b8871300d2 0xf40ae80e70895 0x29c464801e8233) (w 0x8c3f38811102e 0x2941d7879a814f 0x1bb438b80a7004e 0x1c4c08c803d18e2)))))) (q (q (q (q (q (w 0x2962b8804900d2 0x22c0bd813f1a39 0x29410d804f0546 0x29c4db822f004e) (w 0xf463886ed0e2e 0x15c438980490232 0xa0c296802300d2 0x1bb438b80a7057e)) (q (w 0x1c4c024811918e2 0x28a01ec0690ae2 0x130c0da40498186 0x2dca027c80908c2) (w 0x1c9c14180751622 0x15cc01e4069857e 0x3740348ca6807b 0x65c15c40698412))) (q (q (w 0x15bc0c4408b83f2 0x149459f40a5807a 0x1f9444487d6814f 0x3fc0a082fa8187) (w 0x3fe01e80010fca 0x82415f89670c89 0x28f405f87e30233 0x401187cd007a)) (q (w 0x1bd446386f28253 0x4a4073845508a2 0xf453f87ec82bb 0x59c53d88f482cf) (w 0xf401187ed19a2 0x5e6393838682df 0x131c2068aed0fd9 0x19e4487890108a2)))) (q (q (q (w 0x24ec1178c610ce2 0x227a0bdc03d0046 0x196413f80f3027e 0x11843ac82b501a6) (w 0x8c50384450c32 0x5740298129007a 0x14c01e830481e7 0xb9c318419382ba)) (q (w 0x66c12788df08c2 0xafc4db80bf0c8a 0x14c000819307f6 0x64e079820902ba) (w 0x82405f87c30391 0x34c50a419587f6 0x1bc463f827d034a 0x29ec6878103048e))) (q (q (w 0xf401187ed132e 0x65e4db82bf0506 0x92428e865d0541 0xfec32284610392) (w 0xafc4db824f0e3a 0x82463886ed06f2 0x15bc0b381808337 0x1fb40cb82e709ee)) (q (w 0x93c1bc80cb0336 0xafc4db86ed127a 0x64c2e68c71194e 0x57402980f30412) (w 0x3ce094803d0002 0x2a40f881911275 0x25943f68413098e 0x1ad407983710886))))) (q (q (q (q (w 0x1f92054c03d18e2 0x1f5c140890502ee 0x1f4c51e805f0412 0x401187cd0f96) (w 0x1bb4080415d807a 0x4060738c710d12 0xafc1418a8908a9 0x574025810101ce)) (q (w 0x294050410181e6 0xf1c40480e91022 0xf401187e7100a 0x29608080f302ba) (w 0x2a465383ad132d 0x39c0bd8141131e 0xf1c011803d0312 0x824079815d0202))) (q (q (w 0x5dc4a140a5814a 0x8c3e687d3016a 0x294079803d0002 0x2d601184448153) (w 0x5e422f82ad13c5 0xfec10480e306ce 0x12c05a8305032a 0x2a40528053007a)) (q (w 0x11845bf889e8153 0x8c50381f10c32 0x294029803d01e6 0x11944cb40b58152) (w 0x3a6079803d0fda 0x329c49e80cb0335 0x2d407480cb8002 0x29402980a90b9a)))) (q (q (q (w 0x202409f80da814b 0x204423786890eb2 0x1f3440a80e70ade 0x401187e7100a) (w 0x2fc3f140a9807a 0x2d601e8001147a 0xdfc0a0868902dd 0x82401e884d017e)) (q (w 0x2a405a80e70ade 0x2a40ca80a501e6 0x2a605284f701e6 0x50444c8caf0979) (w 0xf1c40480b581b6 0x1f34503856f1022 0x401187e7100a 0x5dc07f40db807a))) (q (q (w 0xf400087d30ade 0x3cc05280db0152 0xc845cc836081d3 0xa8c427843f1066) (w 0x82401e87ed02de 0x11dc48280ae81ff 0x1a7436086f70c12 0x5044c7807b0e4e)) (q (w 0x3fc1fd817702f6 0x39c1e3856f008a 0x2a406d820901d2 0x3cc052803d0046) (w 0x2be01181bf0153 0x205a06dc80300ad 0x15bc40880db0192 0x20143f380a501e6)))))))) (q (q (q (q (q (q (w 0x2bc011803d140e 0x201405a87e6815f 0x2941308023007a 0x2d6011803d140e) (w 0x8c05a80af1011 0x40b381088047 0xf442187a50fda 0xb4a000c4f70ade)) (q (w 0x1d409e884701ea 0x22cc45d88dd0c8e 0x1f0c4e4888b029a 0x4942b7820908be) (w 0x8c000805309ee 0x275a000c0a50152 0x14c0a5800101a6 0x5cc4f440018152))) (q (q (w 0xf43f682a3109e 0x401180a901e6 0x42e680cb0252 0x605480530046) (w 0x1d7c3b186430ed1 0x124456e80668047 0x14e1fb8886807b 0x2b2052c15f0cc5)) (q (w 0x1d1c0ec80910bd2 0x31c437686b5025e 0x8dc00040a99022 0x2be11c8000815b) (w 0x205ac3090001 0x71400040c98626 0x36e0e380008197 0x2074c11f0001)))) (q (q (q (w 0x45c00040f38236 0x406083800081ff 0x2083c1130001 0xb74000410985b2) (w 0x45e16f80008227 0x208dc2db0001 0xb84000411f8632 0x4a611e8000824b)) (q (w 0x2097c30f0001 0x8ec000414b8482 0x5760e18000829b 0x20afc9630001) (w 0x13fc000416789ba 0x5ce58c800082df 0x20bbcb410001 0x2f7c00041799686))) (q (q (w 0x60610e800082f7 0x20c8c6bf0001 0x2c1c000419387ce 0x66e33a8000832f) (w 0x20cfcb6b0001 0x1bbc00041a58df2 0x6d651f80008353 0x20dbc9a90001)) (q (w 0x3074000416382c6 0x6f645780008377 0x20dfc5bd0001 0x17b400041c18b86) (w 0x71632580008387 0x20e3cb850001 0x3f400041cb8d16 0x7463e0800081fb))))) (q (q (q (q (w 0x20e9c7c50001 0x1d94000406d80da 0x7662b5800083ab 0x20edc3030001) (w 0x269c00041dd9396 0x7ae3b9800083bf 0x20f7c41b0001 0x228400041f18dd6)) (q (w 0x7f6510800083e7 0x2100c9d30001 0xe40004205959a 0x8363b080008073) (w 0x2107c2950001 0x1e84000421189c2 0x47608e8000842b 0x210dc3390001))) (q (q (w 0x2f44000421d8a8a 0x55e0ab8000844b 0x2113c4ef0001 0x9ec000412b8256) (w 0x8ae11880008453 0x2116c6490001 0x1bec000422f9026 0x8de41380008463)) (q (w 0x211cc5370001 0xb3c000423b94ce 0x8fe2388000847b 0x2120c7a90001) (w 0x10940004243862a 0x92642a8000848f 0x2127c67f0001 0x104000425192a2)))) (q (q (q (w 0x5e00b80008083 0x201bc0370001 0x41400042558dfe 0x95e5e98000820b) (w 0x2130c2ab0001 0x2ec00042639422 0xb601680008177 0x2132c56d0001)) (q (w 0x5ac00040318062 0x9a64ac800082d7 0x2136c9090001 0x10ec000427b863a) (w 0xa1624b800084ff 0x2122000c1cf0001 0x73e446878d052e 0x10c42cc8a810585))) (q (q (w 0x154c1d5428787f2 0x16ac1fc82870b96 0x14c42742878b32 0x1f7443a87e480a7) (w 0x30e51e80c28517 0x2de2288a61016d 0x1f7c200855706dd 0x126c265428f8fb2)) (q (w 0x135c02a89e88523 0x118401140558032 0xa5615389728047 0x3d40af8c591321) (w 0xa6608380ff0202 0x8e06080d10045 0x5e4109866703e1 0xdfc30c8493054a)))))) (q (q (q (q (w 0x84e14587de82f3 0xa2e17181b30225 0x203c40283290e6d 0x142c651875e853b) (w 0x90c12b813a853f 0xadc19e413b824a 0x1f34486826e8487 0x1ed424d87ea84af)) (q (w 0x11d44cc42a18c32 0x1f3425788108547 0x88a152c80f102a 0x12dc28e826f06d2) (w 0x2044430817d10ea 0x88e407880b102e 0x5b405d825919fd 0x9660be860082db))) (q (q (w 0xa9e1f2891b03ed 0x43a05ac0b50485 0x1d4153410f81de 0x54c1de879c8487) (w 0x22cc349808a8553 0x235405e86710a2e 0x36c361408b8412 0x7b460640bd8762)) (q (w 0x3a406d80bd0226 0xecc36141ed951e 0xc406581770ace 0x2f42fa81128557) (w 0x2f606d8a8f01d2 0x290a065c0cb04d9 0xacc5ab82290a56 0xa0c286822881d3)))) (q (q (q (w 0x115a045c3fb0116 0x3840b981ef0a26 0x26dc376815481c3 0x7be4248c71057e) (w 0x492064c0c901d9 0x3b61da849100ca 0x9b627484eb0271 0x8a40c681690b3d)) (q (w 0x77a0c6c2bf0506 0x97a156c3af04ca 0x4240d98159037a 0x42613289b705c6) (w 0x257412fc159046d 0xabe079801902d6 0x8dc0e880650409 0x3cc08e816b019a))) (w 0x1e9c1fd85ee8567 0x114215ac15f03b2 0xade0cd8bf5007e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8080642271673492627594),(3,98967590600839),(6,98967590600843),(8,1581239),(10,657604719695413264),(11,117661637206151),(12,14362787926),(14,7464753769373254943875359356608577),(15,13577668408551911809088),(16,105563384446992),(17,846820508149536189891337936983),(18,14161666199),(19,136903090692231),(21,70730204092642245766283312),(22,105562915332160),(23,76170222770012481041596503),(24,136901479989383),(25,579425458335458254081504469062),(26,66194370739048437453832234),(27,16980295873),(28,968375087236604039),(29,76473745605120128613736562),(30,69521315265626845543088243),(31,950359589014364275),(32,1017933376915955826),(33,8486430115494854262826),(34,995415378846400626),(36,8523269560996635689025),(37,136354878382214),(39,12987489718171796693056),(40,57181517660215),(41,9298194958725479006332),(42,69521130762146314231365654),(43,9335174024612539809906),(45,9187537010630480781426),(47,986406528108871734),(48,623992510040907897224212086940),(49,116561924391106),(51,8080637785666051260531),(52,12282126401),(53,103916131229862),(54,136349844815992),(55,1098958582689349746),(56,616563962963247941515067539570),(57,94018043199622),(59,824258247879999602),(60,824243403734728790),(62,7708226811039908395986871307239515),(63,193522435842127),(65,64080706301457851414093963),(67,1135026966690496656),(69,75264155490994678967836686),(72,23623073809),(79,9335174010866831867968),(80,1135026966690791488),(81,8523269561548874596490),(82,76473745587107379572523122),(83,1121523315976626377),(84,1053947875585663082),(86,12148170899),(87,12148170866),(90,136902151151792),(91,626472923997157606598145917043),(93,1139539361538654380),(94,1139539913038979187),(95,8120827969),(97,1135026966690709558),(98,15705055338),(100,139104932937909),(101,139103992914074),(102,1139532216458084546),(103,409870998746382351),(107,1139547610426400882),(108,1558296054712647706),(109,15771984011),(112,1053969320827609235),(116,136904634196137),(117,76473745632143924931395778),(118,8634062630277011095706),(119,886458763679773548575596142614),(120,76473745623137275432468674),(121,1794203),(123,9335174026261807407298),(124,309521281802273096545872609314),(125,968340447250808887),(126,126456119345299),(127,1269899),(128,1286299),(129,113261979869331),(130,118209782005824),(131,1269907),(132,11142707219462855114817),(133,37783138202546107559895074),(134,579421832443650278667359617050),(135,7261949482789720653150695157325846),(136,84672462856327),(137,12617859226),(138,1139532215182966941),(139,103366039781530),(140,16710762561),(141,12617924762),(142,128657558978707),(143,16980091037),(144,118207835938951),(145,420),(146,11946770586),(147,96723216208178772049739841),(148,12282388594),(149,1116998822406758552),(150,986382336437338246),(151,16980123837),(156,202317388120129),(157,9334872249898978459763),(165,12013690994),(166,12282388627),(170,61147023404444538569972634036977664034),(171,12281856078),(172,873792345753075846),(173,873796743799586950),(174,11611234443),(175,10402971738),(176,873791246241448070),(177,100617327837352),(178,98967590625448),(179,1058446528081911922),(181,120410952835207),(182,139103925969077),(183,100616455241842),(184,70728875868536988339617907),(185,15705202835),(187,139103993299117),(188,42041886226493397270034954943953002561),(189,100065961099318),(191,68726658129937),(192,1139547610090496114),(196,9335174024062515658866),(197,111233499189733038693556241),(198,76171514150198873965879361),(199,126456052375686),(200,120410617757835),(201,869288196906827891),(202,136346287595585),(203,139101174317210),(204,21476352065),(205,1139539360531824778),(206,121510397894811),(207,14698381482),(209,70730241089747271422132338),(210,105563519238208),(212,10268860558),(214,139104932405362),(215,128103306305670),(218,106114483306650),(219,139104932954293),(220,5132066193384715113280602279264371),(221,129207314825355),(222,12617703571),(223,134155586691186),(224,101167352037490),(225,136903292002418),(226,1058449278807416946),(227,139101174382762),(228,4427677988837111758882),(229,134156123267186),(230,115461137539186),(231,1135035762783518826),(232,76473192040634791274561670),(233,120960977576075),(234,76471716251570948413669510),(235,8486186877129209618487),(236,10402971676),(237,9335169528160744644760),(238,9298023803246062305434),(239,128654807089290),(241,70729835063185730297741448),(243,183623744045070),(244,1035907082823802919),(245,8633950009495437492338),(246,1135036313411608691),(247,4746593916334035996821814549807138),(248,846776797584769139),(249,15772041355),(250,7018293144695921571928420030791706),(254,139104597278913),(255,36271464324609369694601240),(256,14765744338),(257,4362412057),(258,14765744330),(259,1135025313731919996),(262,1139539360867369107),(263,139100503212171),(264,16979935389),(265,76170960747876111647948842),(266,128655478374572),(269,1058445978326098035),(270,15772123275),(272,911230266709068449122500665423),(273,3992255382547392026612145868415631432243142678),(274,14698561738),(275,139103456174248),(276,136901547188390),(277,136901480046743),(278,103364428980366),(279,100615649935474),(280,846777345394131058),(281,14429610098),(282,1360192650246144014),(283,819748601005752435),(284,16980000925),(285,14698381490),(286,1139516820677820584),(287,1139539363283525779),(288,109413688991858),(289,9596960810),(290,819754100241612915),(291,124259243548786),(292,1035929081647120498),(293,1040451924875878514),(294,1058467423098429554),(295,106115020046450),(296,139101174382746),(297,12987489712676319395894),(298,118209782046834),(299,767580859511576710444531204134),(300,56628540211242),(301,139104932823154),(303,58639617559786961476042867),(304,1139539910623338610),(305,14698299562),(306,873798945037435014),(308,14698070158),(309,1135026963066519639),(310,24696889409),(312,927847086019018816),(313,9335038901779036651667),(314,9150512907648506642497),(316,7505070978810781986962331767668786),(317,9334876754598251790471),(319,103366442541170),(320,1117019165250994241),(322,12617670770),(323,5111781309110205857634709642068082),(324,12987642854854053462032),(325,10335264811),(327,63143076334278716113283454875891990582),(328,12765628834200219263002),(329,57180779315248),(330,106394770267002897324769367),(331,8389255197),(332,12766128768946921168983),(333,12322816898391328612366),(334,827013467078185193477627183118),(335,76169927396925116330287159),(336,1117012564825538640),(337,871585958470027593857372708903),(338,886440030163260543812301119552),(339,3221569550),(340,20268449827),(341,5132066194895872347253293532110963),(342,70730241053711879279689862),(343,66195846780336402657599574),(345,42041581992827943542222333620775952499),(346,927826745188499590),(347,42041581982918075481852505094624428147),(350,76473745632143375913828466),(351,532536),(355,954878033860771985),(358,91282385811005703893475356),(363,7933027798781528637454),(374,126458199736422),(375,28790456399),(379,7084198299830715940902),(384,463918595677020177),(387,14832746689),(390,1116998270905409600),(397,1139531664957284466),(399,626465971271593633750669525106),(402,9335174026812032729202),(403,1017933926738837618),(432,9335173996571838972018),(433,1139547607003398258),(441,851274342179667982),(444,24696889392),(446,414374600789909529),(447,13825605713),(452,119856968712279),(454,360328105585418254),(455,940910600817528784348730998849),(456,1121522765482352793),(458,118207634554904),(471,14698537099),(476,50583642456090),(477,6107537434),(479,9298194926832661831741),(484,1837537374155546696),(498,424),(504,9150458859502760444038),(508,120410953375858),(516,134155586912370),(522,1585367134056972342),(523,15705333875),(526,120410819158130),(529,9335174017465445892210),(532,990912328974418034),(533,963886882650996851),(535,247613398103517339262421909510),(540,9298212975323011579918),(543,139104933027954),(544,139104664330354),(546,136352327458880),(547,1585405616964206684),(557,134704335839346),(562,139104931954753),(573,128655008555146),(575,1396198901304148006),(579,8154397743114857177230),(586,136905641074802),(591,986406529451376754),(600,15503908999),(605,35737819283481),(609,193522435842065),(610,193520221216785),(611,23623073871),(616,1135044010866016371),(645,9298086840439994327101),(657,1116992773347090480),(663,70730646931578211273465906),(677,130305953980587),(678,963876435344416907),(688,1121520566459342962),(706,136901345615986),(715,183623744012302),(720,1139547610090455154),(724,100615448510550),(725,1099002568590942322),(727,68726658039856),(733,9150449851753615007760),(739,126453501706289),(747,1139547610761625714),(755,1139547610493157490),(759,6107562013),(761,136352327991360),(768,3221569574),(770,9335151499467107565724),(774,9298145413631751454874),(779,31133049948876931300982798),(780,753744),(781,986406527370879090),(783,175926222970905),(788,3514641),(796,139104932528242),(798,292766964349485094),(800,1657393389530382401),(807,1585403422101930076),(811,3547447),(812,1121496924475826326),(815,8634112159971199967296),(816,70730646814484068185931814),(817,1139547610090717298),(820,8120705079),(822,1049459124130234482),(823,80273610948709),(829,113809789468807),(836,120410952876146),(839,13577920657416285978714),(840,9664208952),(841,3383631),(845,3514703),(849,3449175),(850,3514711),(852,68727262240860),(855,3514715),(857,702641815480746012),(862,563008783400951873),(869,1548353),(871,3449191),(879,963870386017198219),(880,1139547609687883890),(881,106394770402113085169139856),(882,8338910223695174844530),(894,3449203),(896,995415378779332754),(900,66527366348848),(905,15705358563),(906,981890282352779328),(909,539799891323669417044549828634),(910,27649482800),(912,118211393020039),(915,15975704609032015052814),(930,1035927979517337616),(937,684627416971264024),(947,126458267099283),(968,1117012564825006160),(971,819735405792378934),(979,927821796849270862),(983,981864992377716826),(985,579422134970316159343226077299),(990,486432744583692336),(1048,1139544861848600780),(1049,1139547609687761010),(1089,12415672368),(1092,8389353552),(1096,1712220),(1100,12886081585),(1105,14430126151),(1106,50582837084177),(1108,136354878128230),(1109,21542699088),(1110,12415672380),(1112,3547457),(1113,3383599),(1115,175930249584669),(1130,21475369016),(1138,517964540790104090),(1139,118209782169742),(1141,968374534997622918),(1145,139104596893867),(1151,963850593868234838),(1152,3514721),(1153,50582837010488),(1155,3481935),(1157,3449143),(1158,7084369463005371957271),(1159,3383643),(1161,1134987379708313724),(1162,864771402066083904),(1165,3481903),(1166,968374534997680271),(1168,1116998272919207993),(1170,16711614569),(1173,62266837853083007162859654),(1174,1117012562409136157),(1175,13826007121),(1181,138553096110173),(1182,3547439),(1186,3416445),(1187,873798944500670602),(1193,107212048482320),(1199,864771402401169472),(1200,7932924192900087103622),(1206,292766964349452302),(1208,1135024764311765072),(1209,12987642854854590390352),(1211,1035941176275001488),(1214,9298212941231439749181),(1221,3481969),(1228,1035947773277192231),(1240,4362534960),(1241,9150404801458388541468),(1243,532540),(1259,16644243543),(1262,7600878297068635430960),(1263,16712007737),(1264,1612345298024710199),(1265,16644751512),(1268,117661569843278),(1275,311),(1276,886456349665575011601231568938),(1278,128653061865559),(1279,8486186877130685997079),(1283,113262583226432),(1292,1135022565288525917),(1303,1657393389530382384),(1307,120410617782426),(1308,120410952851598),(1309,1035911480870232088),(1318,9039899997201130422428),(1319,9664208956),(1320,1139539913039519898),(1321,123617277192009961460531234),(1324,118209782366265),(1326,124806851911818),(1330,7896026203352466571403),(1338,12886384817),(1339,113809789468811),(1345,8043645190834743615543),(1358,1121523313090437255),(1360,14430101639),(1369,128654404575375),(1377,4362567736),(1389,118211392782471),(1394,1711436585663029340),(1395,14429085767),(1400,118210789040281),(1408,856730678146176996341057290266),(1412,127008022642823),(1416,101167351947411),(1423,14429577351),(1424,23623073872),(1426,428),(1433,127008022913159),(1452,136904701305001),(1468,136905574121529),(1475,105563653349440),(1490,139104932528309),(1498,118211392749703),(1504,106115086336016),(1505,66196621656182437750923407),(1530,873796744135131270),(1537,105563317526592),(1562,136904701386921),(1564,1121521114201645228),(1574,1035941176207327271),(1580,8043483057952845250653),(1584,21475369020),(1592,413),(1605,1058466873409659027),(1619,432),(1623,927847086018789391),(1633,166030618214438),(1649,8634098644228005576842),(1655,1135035763588415581),(1659,13208386729564038815799),(1676,1135020366264770638),(1682,981897978128842767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xae64028715098d 0x91408d82e3136e 0x2c9448082b70016 0x48415bc56f0192) (w 0x15bc20b80a70566 0x11541bd82b48567 0xacc07f8135020e 0x5ac0e842b38032)) (q (w 0x5ae079823f0f66 0x8fe0708b0911d5 0xa0c03c8b110145 0x126c045890300ea) (w 0x20fc40388510f06 0x83c2d4816b047e 0x1e6159856f16b2 0xb5a11fc0bd055d))) (q (q (w 0x1d408d82e3136e 0x37c228813d0172 0x2e4090825e8173 0x187c3a942af8436) (w 0x41c07f817b034a 0xad607280b68567 0x51465388b10566 0x642ba823f055e)) (q (w 0x2da11fc14100f2 0x39c48e88e704d2 0xfec08c40b78ece 0x8fc05b883f100e) (w 0x18a03cc14100f2 0x3dc06681d103a6 0x105c05382b7023a 0x66a05bc0190ade)))) (q (q (q (w 0x3360018005048a 0x2de2b780c9016e 0x3de0af85ef03b1 0xf5c2fe41d38962) (w 0x914055813301e2 0x2dc11c811f022a 0xdfc00c80a703a6 0x15bc064841700f2)) (q (w 0x74454e814e814f 0x2d64107856f041a 0x1cfc03d808a8157 0x23aa045c83f100e) (w 0x83c04580e11666 0x1e42b780a716b2 0x29e05c82368117 0x29c07982b501ed))) (q (q (w 0x226400c80430366 0x2c7c0ac40a786fe 0x239c0a7821101b6 0x2de2ba89770722) (w 0x53a06dc119100d 0x36c1c880b70202 0x1e41bf808b014e 0x5140408a6480f3)) (q (w 0x7c2053c1d10117 0x26dc15382e30366 0x4f403a82b90412 0x2c08e819b17ea) (w 0x5045928901014e 0xa443a740b7819a 0x187c54189e913fa 0x4340fa8145057e))))) (q (q (q (q (w 0x50405b80f501e6 0x22c459286af0886 0x293c65740b7994e 0x46c0d982e3054e) (w 0x33644c8245046e 0x2c0cd80051255 0x72408640db819a 0xdfc06d80f501e6)) (q (w 0x24f415480b71132 0x8ac08840e1994e 0x3c6106819b03a2 0x41c08681990145) (w 0x15bc0b580f101ea 0x4f2078cb59041e 0x84411581b30486 0x83c2b780ab0336))) (q (q (w 0x220c05140ab96b2 0x3d40798107021a 0x83c07888990156 0x329c45880e116b2) (w 0x173427b856f0192 0xbbc62640a380f2 0x18f424980ab8cf2 0xb8c10081b3066a)) (q (w 0x2fd40de80b304c6 0xdcc08d40b38412 0x240c62640e184c6 0x14ac0d8896d0506) (w 0x8240f8813b05c6 0x80411284930aa2 0x2b410480e1007e 0x1d404b809901c2)))) (q (q (q (w 0x300c10480b3027a 0x63c12f814504e6 0x294410d80a300f2 0x3184055863c807f) (w 0xb8c10084930412 0x9141ad811b0856 0x6cc2a581b701d6 0x51411b80671806)) (q (w 0x110c528803f000a 0x44201fc0a300f2 0x2c94352825f0046 0x8b40d982428047) (w 0x26617180978226 0x8c15c820918c2 0x2c9465389011162 0x28c03c821b007e))) (q (q (w 0x32405b403f8282 0x33c3a740ab80f2 0xa9c626899908c2 0x824653893d1986) (w 0x6cc5d281f0815b 0xafc1718283015a 0x22c40a28c0318c2 0xfc07a80f3194e)) (q (w 0x28c03c81410156 0x8e40d4814e807f 0x2ae495808f04be 0x2b611b81b30085) (w 0x2ae10d80ab000a 0x28c05580c901b5 0x1c52055c03f1132 0x10c30c81b302f2)))))) (q (q (q (q (q (w 0xdfc05580f30202 0xfe051803f1132 0xf413285510249 0x8ac09e403d817a) (w 0xae2055c1f30102 0x329c480893d0212 0x2ce2ba803d164a 0x2ac05980e30221)) (q (w 0xfc2ba80790886 0xa62055c1410146 0x3cc59286af0556 0x75405940b781fe) (w 0x47c52782b88167 0x2404059821d05c6 0xf62ba803d164a 0x2ac01e80cb0061))) (q (q (w 0x28c01f8575016e 0x165a01ec0790886 0x115c03a850b06ca 0x5cc09e82b918c2) (w 0x1a6c12f80df023a 0x329c4588b251202 0x244c45b86b2807f 0x6bc10b809a80f3)) (q (w 0x10641e784d10a4e 0x28e0c8848f0c1a 0x30c30c83fb053d 0x16405180a11276) (w 0x2c11b806502ba 0xf401f8081028a 0x642b781210282 0x201414b8816807f)))) (q (q (q (w 0x10e40aa897c8147 0x1d41048c61057e 0x4740a0813d0142 0x22c40ef825f0162) (w 0x24f41548c710dda 0x13dc01e85cd194e 0xfc221808b0ade 0x77c0b882368157)) (q (w 0x2ac059c0050163 0xfc221856f0116 0x97c06f813c807f 0x77a055c21b011e) (w 0x5440e440b79256 0x22641538601195e 0x173411b81b306fe 0xfc05b800b09ee))) (q (q (w 0x11ec06640bd8ade 0x2f40018005046e 0x26da01fc03f0ade 0x300c04cc2090132) (w 0x2e60a280b90032 0x26dc2858221077d 0x1bb459289010d36 0x300c011847318e2)) (q (w 0x51409080190282 0x14cc10d80b904be 0xfc2ba803f007a 0x244c03f87a68047) (w 0x240414a407f8f5e 0x2c49540b98032 0x10c0d98237024a 0x10e0118899007e))))) (q (q (q (q (w 0x10c00288990159 0x1e9a011c03f0046 0x3fc0ec8913052e 0x131c285403f820e) (w 0x2845928901136e 0x3cc021c1011276 0x8e01e8023015b 0x1d407382090e4d)) (q (w 0x39c473807505ae 0x12448a40bd994e 0x5d466180a08093 0x6cc032806b00ce) (w 0x8ac092811b03ba 0x1ae0a08081027a 0x205c00f81ed0151 0x32e63886ed0142))) (q (q (w 0x44c08d815d02c5 0x2264065833505c6 0x329c49e88b100d6 0xf45ac8049017a) (w 0x28c3bd40498046 0x40c13e828311aa 0xb2051c14d01ba 0x4f444c80750e4e)) (q (w 0x28c02480e30222 0x8c01e8ca71162 0x33608489148093 0x334035818d0195) (w 0x22c4051893d017a 0xf40118049194e 0x1c9c14e880680d7 0x4f408880751132)))) (q (q (q (w 0x2f434d806b01c6 0x8c0248b25194e 0x15cc011c03d015a 0x124c6458808807b) (w 0x7c04884c30152 0x1bb459289010e6e 0x197c4f0404998e2 0x26dc1b2880f0f9a)) (q (w 0x3541ae814f0106 0x8c1d78a770372 0x1ae01e81230d9e 0x293c39b87150121) (w 0x46c171806b014e 0x2c9412289010472 0x8dc06483af00ca 0x1ae011857103a2))) (q (q (w 0x86c33080251145 0x1f3448a817d14ee 0x22dc3a74083901e 0x28e46a828d0ee2) (w 0x50444c82a30c01 0x6cc06a82130146 0x8dc53b821b075e 0x22c4592890104be)) (q (w 0x56c08b40a7994e 0x29c04140a980e6 0x20e035803d0046 0xebc04588990055) (w 0xae40b89150436 0x1e60a0808b00f1 0x135420a892500a1 0x4fc1df897d1276))))))) (q (q (q (q (q (q (w 0x29dc10d83af0dbe 0x1a4417182830152 0x24044588079149e 0x20c0158b25194e) (w 0xae01e802300d6 0x10d400d804d085d 0x24404a8093071a 0xde43a2871d080a)) (q (w 0x24f43768153046a 0x31c415386291202 0x22444c8b25194e 0x27406f813d00ea) (w 0x25c36582788037 0x2241f788990922 0x2fd4091813d0dfa 0x15c40cd8173043e))) (q (q (w 0x2434111404d8016 0x1f3402481450ae2 0x1b3c6538657102e 0x6402680990246) (w 0xac01e80230036 0x77c06482448037 0x15c4109402b8ae2 0x1a4412c81d68093)) (q (w 0x12405181411132 0x22c411b81b31806 0x34400c802b194e 0xc002867b15b6) (w 0x6e011803d0036 0x239420784bb03fd 0xee41dd82090806 0x69407b866f18b2)))) (q (q (q (w 0x3fc07a817b02be 0xae07981070202 0x121a01ec71b1011 0xb1c2fe81e30052) (w 0x8540f885c103ca 0xafc17182830bba 0x91404680ff136e 0xa608385710192)) (q (w 0x124c29782670829 0x6cc2fe85a50c02 0x8540f881e511e6 0x2264527869105c6) (w 0x2c94480803d0052 0x15c40648573048a 0x64083810101ea 0x3cc2e6802b1542))) (q (q (w 0x1e12014c0230036 0x23944db886d05fe 0x64014893b007a 0x40407a80231542) (w 0x173400d802b01e6 0x23ac2b987668037 0xa601380e714ee 0x8340e880e9041d)) (q (w 0x6c01385710ae6 0x15c4156402b8046 0x201c02788168093 0x330c0d98116809b) (w 0x8a453b817504ee 0x1a417182830152 0x24f401389b7057e 0x2c94480804d194e))))) (q (q (q (q (w 0xac01380490052 0x23fa014c01b0046 0x57c62c88eb11ca 0x3fc0798101020e) (w 0x6c013802901ea 0x2404327401b8046 0x4f4592849301aa 0x19402e8067040a)) (q (w 0x8e00d825f046e 0x9e15c8b871029 0xa0427b819504e9 0x2c9448080270053) (w 0x6a2011c01b0046 0xae0058145011e 0x126015801b13ad 0x4f403a802905ad))) (q (q (w 0x8c024801901be 0x3444f140238036 0x14016813d01ca 0x8e00d80230052) (w 0xa92024cbc31471 0x48c36785710ae6 0xafa026c0230036 0x29dc06a804f9242)) (q (w 0x2a4104809680a3 0x26dc171805100bb 0x14602680230036 0x19e1d7809904bd) (w 0x16ec334892d0989 0x4fc4d882531366 0x29dc04586df1132 0x17459289010032)))) (q (q (q (w 0x14403389b705c6 0x136011801b009a 0x2b6c06889d70031 0x6c011804d0cf6) (w 0x240401482b88047 0x19a40d24029964a 0x62026c06d02f6 0x24b201ec03d1542)) (q (w 0xafc4d98b21017e 0x16ea028cb251202 0x148c0a2805d880a 0xf40288209057e) (w 0x3cc0808029009a 0x8e00d802301ea 0x41440a845f100d 0x20fa014c0230036))) (q (q (w 0x13dc0ca884d08be 0x8c00d80bd0096 0x15cc02540298052 0xa601180290036) (w 0x7dc17181b3033d 0xf6458893d18c2 0x1d4527828b054d 0x4f401681111132)) (q (w 0x8c014800501c6 0x281c38a8618800b 0xb644180388053 0xdfc05f879110b9) (w 0x82401689e3028a 0x8c07f810707e2 0x1407981010052 0x1c8400b40298036)))))) (q (q (q (q (q (w 0x3fc08383f10052 0x1600d8023000a 0x1d5200bc21b04bd 0x27a4176846101de) (w 0x329c32b801900aa 0x77a00dc1230d9e 0x43a011c3af17ea 0x524055402986ce)) (q (w 0x524017402d8022 0x4400c80370286 0xac0168005005f 0x5e0028011002e) (w 0x440b6824504a1 0x86405a8164805b 0xc1c1024039986a 0x440c9825f00ca))) (q (q (w 0x57401c404d800a 0x86405a800c8073 0xe661a8039036a 0xe459289010dc5) (w 0xb40268149016e 0xe60028147002e 0xe601c80170ae9 0x37c09e8149011d)) (q (w 0x2e00280390016 0xe4015811d0171 0x5c0058037164a 0x4f2005c0050022) (w 0x2e00580e5163e 0x50c01b837f12e1 0x140a481470016 0x5640e3803e8017)))) (q (q (q (w 0x41c07f800502b6 0x3cc15a40178016 0xae00580170962 0x31c437685ef0d1d) (w 0xdfc12982cd0056 0x24f459289010202 0x2c25880f3194e 0x1400b81490022)) (q (w 0x2c0798101010e 0xe2200bc0050292 0xae49d814711ca 0x40400b80370032) (w 0x4400580f501e6 0x5e2b8800b800a 0xd404b84d50b8d 0x65c0d983af025a))) (q (q (w 0x4bc0a48251043e 0x7ec0f48252806b 0xb4116809700ea 0x65c0d98149006a) (w 0x24040058143025e 0x314653893d164a 0x56a016c0050022 0xebc01181df0092)) (q (w 0x27e42e3403595b6 0x6cc15186010c32 0x8dc49d825300ca 0x2c94480814304be) (w 0x48c3678ca7127a 0x1400581490022 0x5c2b9802d006a 0x33da01cc00b15b6))))) (q (q (q (q (w 0x7e42e386190af6 0x2c9448082530546 0x48c3678ca7127a 0x37c09e80751276) (w 0xd40a480390286 0x5c0628573005a 0x2c002801115b6 0xcc57383b8805b)) (q (w 0x3fc07a815f18b2 0x15cc07981070202 0x4401680171542 0x29da016c00b000a) (w 0x2c2019c0110a9a 0xb40198011002e 0x89201cc0050016 0x8c0b9813d07de))) (q (q (w 0xe601c800b002e 0x640a4803704d5 0x140a3802d0022 0x5c01980b30072) (w 0xb400580050022 0x3cc080802a8017 0xdc00c800b01ea 0x160028011005a)) (q (w 0x1cda005c01d109d 0x1f34402880f0602 0x62c2dd40178032 0x226409382751362) (w 0x24f44588b250d36 0x7663886ed194e 0x70c2a4819d022d 0x89c16085f9015e)))) (q (q (q (w 0x10fc31c81ad04b6 0xa43b4402b864a 0x1b3c351890b051a 0xb600280568053) (w 0x10a201cc005013d 0x28407986190926 0xe60028039140e 0x1a2401fc21f08fd)) (q (w 0xe42f94049864e 0x1346018018809b 0x11441980a0809b 0x414117803101e6) (w 0xc6002804d01ce 0x15bc61c8a5d0491 0x4a40f982610302 0x251c117404d800a))) (q (q (w 0x1409480f304c6 0x15e249820480ab 0x1d640188461100d 0x4b400040318be6) (w 0x8cc34481bb01ca 0xdf2000c0f307f2 0xe5410387970932 0x19e06f80e50f5e)) (q (w 0x19e03386cb0439 0x46c092807506e5 0x824228805b027a 0x19c02180050062) (w 0x42b781890062 0xc410489dd000a 0x19e060801a80b7 0x641fd829b0035)))))))) (q (q (q (q (q (q (q (w 0x1d4104803d0d3a 0x27a4018806704d2 0x235200dc05b0ade 0x329c35c88b10052) (w 0xc41fd80c312e6 0x30c30b89fe8053 0x30409e807507f6 0x10c01882090052)) (q (w 0xac00d856f13d2 0x6e002805b0032 0x6c018856f0501 0x20404281ea8037) (w 0x6ac0d3809b026e 0x1ef4293837f0bce 0xb8c1b083d707a2 0x15542fd88331062))) (q (q (w 0x32401682bd008a 0xa60028209087e 0x124c24a8b791205 0x10a43368a3700c6) (w 0x1407983f90496 0x5040c582888057 0x22cc349898b1202 0x19dc33c8cef1276)) (q (w 0xfec46a89030ce2 0x16e14680c28087 0x1dc43b586bd0ec5 0xa4015804300b6) (w 0xe3a015c0310036 0x28bc1bf81411a32 0x19cc33b89451316 0x1f4c42788490c3e)))) (q (q (q (w 0x6c014802b0ebe 0x67a014c0310412 0x28dc03280610262 0xfe424f84290346) (w 0xa42ba402b81e6 0x119401840298036 0x1d440e44043800a 0x16e10483fb08c2)) (q (w 0x16c3d281ef109d 0x13dc2ba405b8412 0xa400c804300b6 0x6e00d80310b9a) (w 0x6c49082bf0061 0x67c30d81a28037 0x22b40e0402981e6 0x1410781850087))) (q (q (w 0x29d4023809a80b7 0xcac1ac83cf02d2 0x6fc389805b0982 0x1074098814f149a) (w 0x16417180ed040a 0x59c0f080651566 0x154131823b0006 0x6c094803101e6)) (q (w 0x6cc6614003800a 0x60c338827b1166 0x25840b788d502ea 0x7cc0738a590ece) (w 0x15bc00282610252 0x152438085fe808f 0x9ec113825d039a 0x9f407e8183058a))))) (q (q (q (q (w 0x10452e804b02de 0x984026856f008e 0x6c094803103e6 0xc7a023c003000a) (w 0x9f40838ce30342 0x95407381df02de 0x12e002801b0252 0x70413f8185044d)) (q (w 0x10438982bf0506 0x6c01880470096 0x240a023c003000a 0x9f408082831276) (w 0x4a4073804b845e 0x12a026c00502ae 0x11c00281570252 0x12e018801b0006))) (q (q (w 0x7cc38985110085 0x38c1188a5d05c6 0x11c02680410096 0x1400d81290062) (w 0x6e2b880038006 0x292018c5730005 0x4f413481a5176a 0x198c0e5802512be)) (q (w 0x1c4c00283d9087e 0x6410f82568087 0x3cc1d7804903be 0xc1ec81570f9a) (w 0x1403e4047800a 0x31c438b86ed1016 0x205c40885571012 0x10e40780430b9a)))) (q (q (q (w 0x10c0be89f7008d 0xf640ab87cd101e 0xc018801b0e26 0x19ec0e84043800a) (w 0x1192023c0f3075e 0x28ec1374049800a 0x1aa43ef404b851a 0xafc32b804b0fca)) (q (w 0x8042d28493194e 0x87c06080250812 0xebc0f581df0cf6 0x1c4c1ec815701e6) (w 0x6c0218049000a 0x1802025c0030062 0xa8c44c8a4f0516 0x55c05181010282))) (q (q (w 0x1ad4338800507b2 0x10c024804b18e2 0xa3a025c0310006 0x4e4529851b0792) (w 0x80c2ab80f90c82 0x1d543ee87e50fbe 0x24f413682a90096 0x31c465386ed0e2e)) (q (w 0x142e683d902ae 0xc01880430092 0x3ec00c401b8036 0x55c3e68921061a) (w 0x2054002800307b2 0xc6018880f0036 0xf640ab801b009d 0xe01880050006)))))) (q (q (q (q (q (w 0x14370802d0089 0xc09580ba8037 0xfe451b80708063 0x115a021c0050496) (w 0x5841ba813508b6 0x8f40318197038e 0x5dc2b285470882 0x17f410e81fd0636)) (q (w 0xc097824d050a 0x21a022c0050002 0x402285710292 0x11600180050286) (w 0x1142b8802f0005 0x15cc097801a8093 0x10e07980428037 0x7ac006815d0369))) (q (q (w 0x141278c350962 0x12e4978b20801b 0x103410580d90e81 0xdec1bf8457145e) (w 0x1694037814901ca 0x262c4a28b0115ca 0x1ad435d86b7121e 0x3d407f81070096)) (q (w 0x24ec2b980c5001a 0x6c00281430086 0x342b9802e801b 0x1812006c0030092) (w 0x1584097843f0b56 0x3cc01a802a8037 0x342ba402b800a 0x10143a6402f8092)))) (q (q (q (w 0x10242d286190d52 0x5240f58a77004a 0x24ec38980c515b6 0x52012c0050286) (w 0x18642028aa10292 0x9407f8005048e 0x560a1893b0e26 0x158400d802b005e)) (q (w 0x1c4c00180050286 0xbb2012c049001a 0x87c060826f02fa 0xebc0f581df0cf6) (w 0x94091890b01e6 0x140178049001a 0xa8c01f867a8057 0xcc0a481eb03be))) (q (q (w 0xce0088037000a 0x1dc43b184c30e55 0x524151826f018e 0xcc08386e5043e) (w 0x1ad4485802f0056 0xdc00c8c710246 0x140068713004a 0x3600180490022)) (q (w 0xfe40978a190c9d 0xa82012c0f30052 0x50c012814906fe 0x140018c710d6a) (w 0x92014c573004b 0x11fa012c049001a 0x87c22d845102fa 0x242c01881db1152))))) (q (q (q (q (w 0x12400680290246 0x52015c0050006 0x1c4c012802b050e 0x3400880050052) (w 0x344f180030092 0xe744528bc0801b 0x15bc2b980c50fa6 0x1ddc02f87d70936)) (q (w 0x5600880050286 0x1f940a4817f0e65 0x50c02f87d70036 0x1f8a00dc011000a) (w 0x314389801b08de 0x443aa8015008a 0x6200ac00d0006 0x343aa801508c2))) (q (q (w 0x175a001c0030022 0x6b41b182270ace 0xc9400180050b0a 0x22ac45b400d800a) (w 0x146417b4011894a 0x29401d8422802b 0x142d086630296 0x2c841cc80568037)) (q (w 0xf434e86c103ce 0x96202807b0412 0x1a22014c0d10cf5 0xae001800501aa) (w 0x8e02380d10045 0x31c417f86b5088d 0x35c052402f936e 0x10fc0e585730846)))) (q (q (q (w 0x7a016c005005a 0x205c63886ed028a 0x2a00fc0031022 0x1bb448d89070b5e) (w 0x82463883e5039e 0x51409f800b86fe 0xa40f540318006 0x7c0188029875e)) (q (w 0xb4001800501e6 0x5fc01040318ade 0xc40888171012 0x4fc0a2800b0043) (w 0xc42b7802d0006 0x8c00e400b8ae6 0x26dc1718145050a 0x3cc0158019088a))) (q (q (w 0x2c2b78003000a 0x1ad42b980268047 0x8e011800b18e2 0x7600181450039) (w 0x72013c1450005 0x2c2b780230ae6 0x15cc00e801e8047 0x2e005856f0046)) (q (w 0xc00280f30051 0x1c4c2ba801b003b 0x52006c00b001a 0x203c40a880502fa) (w 0x4fc00140158f9a 0x9c14080148037 0x7e00680158016 0x101438440238ae2))))))) (q (q (q (q (w 0x226440788150e6e 0x1a4402e80508053 0x9c00f801d0052 0x2c006801b0046) (w 0x15c401c8016801b 0x235200bc00b004e 0x1b0428b88b113be 0x449d8b210526)) (q (w 0x22640028003027e 0x600b800d004e 0x4fc3c080250e59 0x2102008c0110006) (w 0x30c4328d250c2e 0x6402988890022 0xdfc00b88990002 0x15c4005800d004e))) (q (q (w 0x15d2000c571002a 0x1e4a005c0010016 0x25f4129802f0216 0x1ad452780051276) (w 0xf944c5826d18e2 0xf9448d82a90036 0x9c000800d0042 0x3400e800a801b)) (q (w 0x2b0c13840018002 0x9840e2893b05c6 0x61c57880410e26 0xfc40038241028a) (w 0x40408382830562 0x1dc1ec80ff01e6 0x5bc117827d0cb2 0x409480d302ae)))) (q (q (q (w 0xa000c003000a 0x24000c001028e 0x161a680008007 0x2003c3490001) (w 0x4c0004009801e 0x361a580008017 0x24001800b00e5 0x1fc1088c58801f)) (q (w 0x240440d83fb0c32 0x240078225164a 0x34002800b0006 0x84441e40118002) (w 0x3164448401398b2 0x894044814107e6 0x4400580030012 0x1e002800d000e))) (q (w 0x208c44480130c31 0xc004800f044a 0x3400280010016 0x40038953080a) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h44 h48 h55 h56 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u56 (R u23 Z1186 23) 56),(R u56 (R u48 Z2025 48) 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z328 79),Z4153,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3633⟩,⟨(R Z640 u15 15),Z1519,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z941,Z1799,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,Z2102,Z3359⟩,⟨(R u1 Z421 1),Z1418,(R u48 Z2343 48),Z3703⟩,⟨Z669,Z1545,(R u56 Z2665 56),Z3882⟩,⟨(R u82 Z998 82),Z1874,(R (R Z2961 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,Z1280,(R u98 Z2161 98),Z3536⟩,⟨Z512,Z1441,(R Z2381 u112 112),Z3764⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨Z1048,(R u34 Z1916 34),Z3003,Z4012⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1334 82),(R u48 (R u44 Z2230 44) 48),Z3591⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2538,Z3806⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R u56 Z2768 56),Z3929⟩,⟨(R u82 Z1107 82),(R Z1982 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u56 (R u23 Z1191 23) 56),Z2044,Z3321⟩,⟨⟨(R u79 Z335 79),Z4159,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1398,Z2320,Z3641⟩,⟨(R u79 Z648 79),Z1527,Z2623,Z3854⟩,⟨(R Z964 u87 87),(R u34 Z1811 34),Z2922,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1248,Z2112,Z3397⟩,⟨(R u65 Z437 65),Z1424,Z2354,Z3733⟩,⟨Z691,Z1551,Z2683,Z3886⟩,⟨(R u82 Z1009 82),Z1886,Z2968,Z3995⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4109,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3542⟩,⟨Z528,Z1452,(R u63 Z2394 63),Z3774⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 (R u65 Z1689 65) 98),Z2733,Z3915⟩,⟨(R Z1070 u87 87),(R u98 Z1936 98),Z3016,Z4016⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,(R (R Z1363 u31 31) u59 59),(R u48 (R u44 Z2236 44) 48),Z3596⟩,⟨Z558,Z1503,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u82 Z907 82),Z1766,(R Z2800 u120 120),Z3934⟩,⟨(R u82 Z1114 82),Z1988,Z3197,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1200 56),Z2076,Z3327⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,Z1402,(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z654,Z1532,(R u119 Z2633 119),Z3861⟩,⟨Z970,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1262,(R u44 (R u34 Z2119 34) 44),Z3489⟩,⟨(R u65 Z446 65),Z1428,Z2364,Z3745⟩,⟨(R u80 Z713 80),(R (R Z1628 u31 31) u64 64),(R Z2699 u120 120),Z3899⟩,⟨Z1021,Z1898,Z2989,Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4114,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3574⟩,⟨(R u79 Z543 79),(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),(R u119 Z2742 119),Z3920⟩,⟨Z1076,(R u98 Z1943 98),(R u44 Z3087 44),Z4037⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4143,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1369,(R u44 Z2247 44),Z3614⟩,⟨(R u80 Z597 80),Z1508,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u82 Z914 82),Z1779,(R u127 (R u119 Z2846 119) 127),Z3939⟩,⟨Z1126,(R u119 Z2003 119),(R (R Z3201 u61 61) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4079,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1231 u87 87) u120 120),Z2091,Z3335⟩,⟨(R u80 Z387 80),Z1407,(R u48 Z2332 48),Z3684⟩,⟨(R u79 Z659 79),Z1536,(R u56 Z2652 56),Z3874⟩,⟨(R u18 Z983 18),Z1852,Z2948,Z3985⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,Z1268,(R u34 Z2134 34),Z3496⟩,⟨(R u65 Z452 65),Z1436,(R Z2376 u112 112),Z3760⟩,⟨(R u80 (R u79 Z755 79) 80),(R u80 Z1644 80),Z2710,Z3904⟩,⟨Z1032,Z1905,Z2994,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1323 82),(R u48 (R u44 Z2224 44) 48),Z3582⟩,⟨Z547,(R (R Z1495 u95 95) u125 125),Z2512,Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u56 Z2756 56),Z3925⟩,⟨(R u18 Z1089 18),Z1958,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4149,(R u23 Z306 23),(R u23 Z306 23)⟩,(R Z1388 u95 95),Z2294,Z3618⟩,⟨Z626,Z1513,Z2598,Z3833⟩,⟨(R u23 Z924 23),Z1790,(R u56 Z2875 56),Z3945⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u56 Z2014 56),(R (R Z3225 u125 125) u128 128),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1187 23),(R u56 (R u48 Z2028 48) 56),Z3317⟩,⟨⟨Z330,Z4155,Z330,Z330⟩,Z1394,Z2307,Z3635⟩,⟨(R u79 Z645 79),Z1521,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z951,(R u44 (R u34 Z1801 34) 44),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1239,Z2103,Z3384⟩,⟨(R u1 Z423 1),Z1420,(R u48 Z2344 48),Z3719⟩,⟨Z671,Z1546,Z2671,Z3883⟩,⟨(R u82 Z999 82),Z1877,(R (R Z2964 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4106,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1282,Z2170,Z3538⟩,⟨Z515,Z1444,(R u63 (R u48 Z2385 48) 63),Z3765⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨Z1057,(R u34 Z1917 34),Z3004,Z4013⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1337,(R u44 Z2231 44),Z3593⟩,⟨(R u79 Z555 79),Z1500,Z2539,Z3808⟩,⟨(R u82 Z902 82),(R u98 (R Z1745 u66 66) 98),Z2778,Z3930⟩,⟨(R u82 Z1108 82),(R Z1983 u55 55),(R (R Z3123 u108 108) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 (R u23 Z1192 23) 56),(R (R Z2063 u112 112) u120 120),Z3323⟩,⟨⟨(R u79 Z341 79),Z4160,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1399,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z650,Z1528,(R u119 Z2626 119),Z3858⟩,⟨(R Z965 u87 87),(R u44 (R u34 Z1813 34) 44),Z2932,Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1251,Z2114,Z3399⟩,⟨(R u65 Z440 65),Z1425,Z2361,Z3735⟩,⟨(R u80 Z698 80),Z1552,Z2693,Z3895⟩,⟨(R u82 Z1010 82),Z1887,Z2969,Z3996⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,(R u18 Z1293 18),Z2211,Z3543⟩,⟨Z532,Z1453,(R u63 Z2396 63),Z3784⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1692 65) 98),Z2736,Z3916⟩,⟨(R Z1071 u87 87),(R u98 Z1937 98),Z3017,Z4034⟩⟩,⟨⟨⟨Z261,Z4131,Z261,Z261⟩,(R (R Z1364 u31 31) u59 59),(R u48 (R u44 Z2240 44) 48),Z3602⟩,⟨Z562,Z1504,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z909 82),Z1768,(R Z2802 u120 120),Z3935⟩,⟨(R u82 Z1115 82),(R u119 Z1996 119),(R (R Z3198 u61 61) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 Z1202 56),Z2083,Z3328⟩,⟨⟨(R Z377 u16 16),Z4167,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1403,Z2329,Z3680⟩,⟨(R u79 Z656 79),Z1533,(R u119 Z2639 119),Z3866⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1264,(R u34 Z2125 34),Z3491⟩,⟨(R u65 Z447 65),Z1429,Z2365,Z3756⟩,⟨Z722,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2700,Z3901⟩,⟨Z1023,Z1900,Z2990,Z4003⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),(R (R Z2220 u108 108) u123 123),Z3575⟩,⟨(R u79 Z544 79),(R (R Z1471 u31 31) u61 61),Z2488,Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),(R Z2751 u125 125),Z3921⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),(R u44 Z3091 44),Z4038⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4144,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1370,Z2276,Z3615⟩,⟨(R Z615 u108 108),Z1509,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,(R u127 (R u119 Z2849 119) 127),Z3941⟩,⟨(R u23 Z1141 23),(R Z2006 u111 111),Z3222,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1232 u87 87) u120 120),Z2093,Z3337⟩,⟨Z402,Z1411,(R u48 Z2333 48),Z3686⟩,⟨(R u79 Z660 79),Z1539,(R u56 Z2653 56),Z3875⟩,⟨(R u18 Z985 18),Z1855,Z2958,Z3986⟩⟩,⟨⟨⟨Z158,Z4101,Z158,Z158⟩,Z1273,(R u98 Z2148 98),Z3498⟩,⟨(R Z507 u66 66),Z1438,(R Z2377 u112 112),Z3761⟩,⟨(R u79 Z761 79),(R u80 Z1649 80),Z2719,Z3905⟩,⟨(R u23 Z1037 23),(R u34 Z1906 34),Z2995,Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1325 82),(R u44 Z2226 44),Z3585⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),Z2513,Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R u56 Z2757 56),Z3926⟩,⟨(R u18 Z1094 18),Z1962,(R (R Z3119 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4150,(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R Z1389 u95 95) u123 123),(R Z2297 u61 61),Z3619⟩,⟨Z628,Z1514,Z2604,Z3835⟩,⟨(R u23 Z934 23),Z1792,(R u56 Z2878 56),Z3946⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u56 (R u48 Z2019 48) 56),(R (R Z3226 u125 125) u128 128),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 (R u23 Z1189 23) 56),(R u56 (R u48 Z2031 48) 56),Z3318⟩,⟨⟨(R u79 Z331 79),Z4156,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1395,Z2309,Z3637⟩,⟨(R u79 Z646 79),Z1525,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z952,(R u34 Z1802 34),Z2912,Z3951⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1242,Z2106,Z3385⟩,⟨(R u1 Z424 1),Z1421,(R u48 Z2345 48),Z3722⟩,⟨Z680,Z1549,Z2681,Z3884⟩,⟨(R u82 Z1000 82),Z1880,Z2965,Z3993⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4107,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1285,(R u44 Z2172 44),Z3539⟩,⟨Z520,Z1446,(R u63 (R u48 Z2388 48) 63),Z3771⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 (R u1 Z1668 1) 34),(R u119 Z2727 119),Z3912⟩,⟨Z1058,(R u34 Z1922 34),Z3007,Z4014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1341,(R u44 Z2233 44),Z3594⟩,⟨(R u79 Z556 79),Z1501,Z2541,Z3809⟩,⟨(R u82 Z903 82),Z1746,Z2787,Z3932⟩,⟨(R u82 Z1109 82),(R Z1984 u55 55),Z3177,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1197 56),Z2064,Z3324⟩,⟨⟨(R u79 Z344 79),Z4161,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1400,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z651,Z1529,(R u119 Z2627 119),Z3859⟩,⟨(R Z966 u87 87),(R u44 (R u34 Z1814 34) 44),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1254,Z2115,Z3446⟩,⟨(R u65 Z441 65),Z1426,Z2362,Z3738⟩,⟨(R u80 Z701 80),Z1606,(R Z2694 u120 120),Z3896⟩,⟨(R u82 Z1011 82),Z1892,Z2977,Z3997⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1297 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3559⟩,⟨(R u79 Z539 79),Z1455,(R u63 Z2399 63),Z3786⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1694 65) 98),(R u119 Z2738 119),Z3917⟩,⟨(R Z1072 u87 87),(R u98 Z1938 98),Z3071,Z4035⟩⟩,⟨⟨⟨Z275,Z4132,Z275,Z275⟩,(R (R Z1366 u31 31) u59 59),(R u48 (R u44 Z2241 44) 48),Z3604⟩,⟨(R u44 Z574 44),Z1506,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 Z910 82),Z1770,(R Z2805 u120 120),Z3937⟩,⟨(R u82 Z1120 82),Z1997,(R (R Z3199 u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4077,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1225,Z2086,Z3331⟩,⟨(R Z378 u16 16),Z1404,(R u48 Z2330 48),Z3682⟩,⟨(R u79 Z657 79),Z1534,(R Z2644 u123 123),Z3868⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z2946,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1265,(R u44 (R u34 Z2128 34) 44),Z3493⟩,⟨(R u65 Z449 65),Z1430,Z2374,Z3758⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2706,Z3902⟩,⟨(R u23 Z1025 23),Z1901,Z2991,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4117,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3577⟩,⟨(R u79 Z545 79),(R (R Z1473 u31 31) u61 61),Z2499,Z3792⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2753,Z3923⟩,⟨(R u18 Z1083 18),(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,Z1375,Z2283,Z3616⟩,⟨Z618,Z1510,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z917,Z1781,(R (R u119 (R Z2855 u87 87) 119) u120 120),Z3942⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2011,Z3223,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1233 u87 87) u120 120),Z2096,Z3339⟩,⟨Z406,Z1412,Z2339,Z3688⟩,⟨Z663,Z1541,(R u56 Z2654 56),Z3880⟩,⟨(R u18 Z986 18),Z1866,(R (R Z2959 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨Z159,Z4102,Z159,Z159⟩,Z1274,(R u98 Z2151 98),Z3517⟩,⟨(R Z509 u66 66),Z1439,(R Z2378 u112 112),Z3762⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u23 Z1038 23),(R u34 Z1910 34),Z2997,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1329 82),(R u48 (R u44 Z2228 44) 48),Z3587⟩,⟨(R u79 Z550 79),(R (R Z1497 u95 95) u125 125),Z2525,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2762,Z3927⟩,⟨(R u18 Z1095 18),Z1971,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4151,(R u23 Z316 23),(R u23 Z316 23)⟩,(R (R Z1390 u95 95) u123 123),(R Z2299 u61 61),Z3620⟩,⟨Z637,Z1515,Z2610,Z3837⟩,⟨(R u23 Z935 23),Z1795,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3947⟩,⟨Z1182,(R u48 Z2020 48),(R (R Z3227 u125 125) u128 128),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1190 23),Z2041,Z3319⟩,⟨⟨Z333,Z4157,Z333,Z333⟩,Z1397,Z2311,Z3639⟩,⟨(R u79 Z647 79),Z1526,(R u119 Z2621 119),Z3849⟩,⟨Z963,(R u44 (R u34 Z1810 34) 44),Z2921,Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1247,Z2109,Z3390⟩,⟨(R u1 Z426 1),Z1423,Z2348,Z3726⟩,⟨Z681,Z1550,Z2682,Z3885⟩,⟨(R u82 Z1007 82),Z1882,Z2966,Z3994⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1286,(R u44 Z2179 44),Z3540⟩,⟨Z522,Z1447,(R u63 (R u48 Z2390 48) 63),Z3773⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 (R u1 Z1669 1) 34),(R u119 Z2730 119),Z3913⟩,⟨Z1069,(R u34 Z1924 34),Z3015,Z4015⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,Z1343,(R u48 (R u44 Z2235 44) 48),Z3595⟩,⟨(R u79 Z557 79),Z1502,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u82 Z906 82),Z1763,Z2788,Z3933⟩,⟨(R u82 Z1113 82),(R u119 Z1987 119),Z3195,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4073,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 Z1198 56),Z2070,Z3325⟩,⟨⟨(R Z349 u87 87),Z4165,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1401,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z652,Z1530,(R u119 Z2632 119),Z3860⟩,⟨(R Z969 u87 87),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1260,Z2116,Z3488⟩,⟨(R u65 Z443 65),Z1427,Z2363,Z3739⟩,⟨(R u80 Z710 80),Z1617,(R Z2696 u120 120),Z3898⟩,⟨(R u82 Z1012 82),Z1893,Z2978,Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4113,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1299 18),(R (R Z2218 u108 108) u111 111),Z3572⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),(R u48 (R u44 Z2446 44) 48),Z3787⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 (R u65 Z1695 65) 98),(R u119 Z2739 119),Z3918⟩,⟨(R Z1075 u87 87),(R u98 Z1942 98),(R u44 Z3085 44),Z4036⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4142,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R u48 (R u44 Z2242 44) 48),Z3613⟩,⟨(R u44 Z575 44),Z1507,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u82 Z912 82),Z1777,(R u127 (R u119 Z2843 119) 127),Z3938⟩,⟨(R u82 Z1121 82),(R u119 Z2000 119),(R (R Z3200 u61 61) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R (R Z1230 u87 87) u120 120),Z2088,Z3333⟩,⟨(R u80 Z384 80),Z1406,(R u48 Z2331 48),Z3683⟩,⟨(R u79 Z658 79),Z1535,Z2647,Z3873⟩,⟨(R u18 Z981 18),(R Z1850 u108 108),Z2947,Z3984⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1267,(R u44 (R u34 Z2131 34) 44),Z3495⟩,⟨(R u65 Z450 65),Z1433,Z2375,Z3759⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2707,Z3903⟩,⟨(R u23 Z1027 23),Z1903,Z2992,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z546,Z1490,Z2511,Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),(R u56 Z2755 56),Z3924⟩,⟨(R u18 Z1087 18),(R u98 Z1950 98),Z3112,Z4040⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4148,(R u23 Z303 23),(R u23 Z303 23)⟩,Z1381,Z2285,Z3617⟩,⟨Z624,Z1512,Z2594,Z3832⟩,⟨(R u23 Z922 23),Z1789,(R u56 Z2872 56),Z3944⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2013 48),(R (R Z3224 u125 125) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4082,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,Z2097,Z3341⟩,⟨(R u1 Z420 1),Z1413,(R u48 Z2341 48),Z3697⟩,⟨Z664,Z1542,(R u56 Z2664 56),Z3881⟩,⟨(R u82 Z997 82),Z1872,(R (R Z2960 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4103,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1277,(R u98 Z2160 98),Z3524⟩,⟨(R Z510 u66 66),Z1440,(R Z2379 u112 112),Z3763⟩,⟨(R u80 (R u79 Z804 79) 80),Z1659,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u23 Z1039 23),(R u34 Z1911 34),Z2998,Z4011⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1332 82),(R u48 (R u44 Z2229 44) 48),Z3589⟩,⟨(R u79 Z551 79),(R Z1498 u125 125),Z2537,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),(R u56 Z2767 56),Z3928⟩,⟨(R u82 Z1103 82),(R Z1979 u55 55),(R (R Z3121 u108 108) u123 123),Z4045⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4152,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3632⟩,⟨Z638,Z1516,(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨(R u23 Z936 23),Z1796,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3948⟩,⟨(R u23 Z1184 23),(R u56 Z2021 56),(R Z3228 u125 125),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
