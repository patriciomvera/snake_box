import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (lf 548871) (lf 32439284424723) (lf 14967038159) (lf 3473791)) (node (lf 97316511015049) (lf 1056829) (lf 1126029664987136170) (lf 15033810990)) (node (lf 121506572181645) (lf 7315497035) (lf 16846266557) (lf 136355548954736)) (node (lf 58827831894059) (lf 14564368595) (lf 3293509) (lf 58827831894059))) (node (node (lf 10134610055) (lf 1548469) (lf 827491) (lf 16644178040)) (node (lf 14161240211) (lf 47834058006599) (lf 15906480301) (lf 12482797626)) (node (lf 1368227) (lf 1504246261309063182) (lf 3187075) (lf 1368227)) (node (lf 7315365933) (lf 119311441748119) (lf 3391835) (lf 7315365933))) (node (node (lf 5033517067) (lf 12282306713) (lf 127558852591782) (lf 1335452)) (node (lf 10256777044238822162438) (lf 963883583378350214) (lf 132506722107568) (lf 16107044931)) (node (lf 56628540153895) (lf 132505178595533) (lf 3522847) (lf 56628540153895)) (node (lf 1360113478899417102) (lf 119311441764505) (lf 3228009) (lf 1360113478899417102))) (node (node (lf 918828891648401546) (lf 1126003273486450842) (lf 136905372803241) (lf 13825761358)) (node (lf 221203) (lf 5302231115) (lf 66528306077785) (lf 136353804124246)) (node (lf 7046766631) (lf 8855446076609772716176) (lf 3506487) (lf 7046766631)) (node (lf 7583703087) (lf 190221686292554) (lf 3391859) (lf 7583703087)))) (node (node (node (lf 1138823) (lf 92484965266054652776169490) (lf 123710025179345) (lf 1278096)) (node (lf 936828446616682632) (lf 614467) (lf 1941613) (lf 128654538260526)) (node (lf 990878240020267148) (lf 14027432139) (lf 137455329968348) (lf 990878240020267148)) (node (lf 129204361732267) (lf 14832836821) (lf 3440975) (lf 129204361732267))) (node (node (lf 13355901063) (lf 16443220149) (lf 1876195) (lf 11678187566)) (node (lf 117108257235091) (lf 47834057990151) (lf 62129722695729) (lf 15369453626)) (node (lf 10773348927599370633250) (lf 122609573945547) (lf 3326211) (lf 10773348927599370633250)) (node (lf 15906218155) (lf 999917878962176198) (lf 3539291) (lf 15906218155))) (node (node (lf 13624254603) (lf 16711491737) (lf 62129454243881) (lf 13825704014)) (node (lf 118207768879239) (lf 5973286983) (lf 203417436569650) (lf 13825253454)) (node (lf 100617059377319) (lf 114912858284177) (lf 3326245) (lf 100617059377319)) (node (lf 97318524477583) (lf 136903762043081) (lf 3457387) (lf 97318524477583))) (node (node (lf 3154239495) (lf 4094124085) (lf 9150666052578913616040) (lf 1835171)) (node (lf 3959644179) (lf 58829174300683) (lf 1693423836756508760) (lf 15705309290)) (node (lf 11342766217) (lf 712787) (lf 3440955) (lf 11342766217)) (node (lf 132503030849709) (lf 1810525) (lf 3342709) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 819754100241744018) (lf 123709958095056) (lf 12483428410)) (node (lf 1812127763) (lf 1679561) (lf 16175177963) (lf 12214362166)) (node (lf 221207) (lf 15906513101) (lf 134156258083004) (lf 221207)) (node (lf 129204361715851) (lf 16443416725) (lf 3244369) (lf 129204361715851))) (node (node (lf 110511187370119) (lf 170427993702422) (lf 1892455) (lf 13825671246)) (node (lf 954862087250813074) (lf 118211393167559) (lf 13577380161131920359472) (lf 136351925076026)) (node (lf 1876137) (lf 999913480378728590) (lf 3482023) (lf 1876137)) (node (lf 12684992653) (lf 999917878962077846) (lf 3514795) (lf 12684992653))) (node (node (lf 11476885643) (lf 33539064487979) (lf 66528037642281) (lf 15436316774)) (node (lf 963870385950048390) (lf 14564270279) (lf 8121131093) (lf 131955220676686)) (node (lf 100617059360903) (lf 132506252353741) (lf 3440943) (lf 100617059360903)) (node (lf 96768768688270) (lf 123709622493337) (lf 3244397) (lf 96768768688270))) (node (node (lf 96216999387271) (lf 12685107381) (lf 1630362445917470762) (lf 15704809578)) (node (lf 85772310036618) (lf 113813212455051) (lf 16712016089) (lf 15705350250)) (node (lf 15637815465) (lf 14363033811) (lf 3350935) (lf 15637815465)) (node (lf 132503030833297) (lf 15101305037) (lf 3449251) (lf 132503030833297)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 7181492323) (lf 1835152)) (node (lf 10403111059) (lf 1876173) (lf 15906726061) (lf 15369420854)) (node (lf 319523) (lf 8707854109071898132620) (lf 8658034801) (lf 319523)) (node (lf 8633859947400709554314) (lf 1540279456911474710) (lf 3490135) (lf 8633859947400709554314))) (node (node (lf 900812294115631238) (lf 12282290327) (lf 1612345298024710182) (lf 15436284006)) (node (lf 5838659603) (lf 127008023109831) (lf 132506789224625) (lf 827459)) (node (lf 1026919682631073954) (lf 62127843434573) (lf 3211543) (lf 1026919682631073954)) (node (lf 26941189349415) (lf 66526426882121) (lf 3408231) (lf 26941189349415))) (node (node (lf 86321394720907) (lf 1414162721943142426) (lf 132506789404841) (lf 11678277678)) (node (lf 14563877013) (lf 14027399305) (lf 16712114357) (lf 15369683030)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 3359031) (lf 6715398561535624495238)) (node (lf 3288719405) (lf 136904298930329) (lf 3375473) (lf 3288719405))) (node (node (lf 927820697673220230) (lf 12685058205) (lf 130307900137643) (lf 102266258800686)) (node (lf 103914386186389) (lf 128656552321162) (lf 16846250171) (lf 131956831289446)) (node (lf 1400875) (lf 7852433491) (lf 3547567) (lf 1400875)) (node (lf 1466419) (lf 14832738461) (lf 3359103) (lf 1466419))))) (node (node (node (node (lf 548875) (lf 3959873587) (lf 123160269340878) (lf 3506559)) (node (lf 114910844559503) (lf 1056817) (lf 1062978719843958954) (lf 11677769774)) (node (lf 121508719730837) (lf 6241787981) (lf 16443613405) (lf 121508719730837)) (node (lf 58827831861259) (lf 14832804051) (lf 3342661) (lf 58827831861259))) (node (node (lf 11208351879) (lf 1482901) (lf 860261) (lf 1278104)) (node (lf 14161436819) (lf 56630151028807) (lf 8855504637150434525356) (lf 113262180548666)) (node (lf 1400995) (lf 1504246261309030414) (lf 3195139) (lf 1400995)) (node (lf 11879686315) (lf 122610110881991) (lf 3440987) (lf 11879686315))) (node (node (lf 9597722763) (lf 16711606441) (lf 127008761233574) (lf 11678220334)) (node (lf 100615582834835) (lf 1035941177416278150) (lf 1085497268139327664) (lf 16643981379)) (node (lf 30239724199943) (lf 114912858316945) (lf 3178789) (lf 30239724199943)) (node (lf 1360113478899384334) (lf 123709622509769) (lf 3309929) (lf 1360113478899384334))) (node (node (lf 918828892453707914) (lf 1126003273486385306) (lf 132506789159081) (lf 14362001443)) (node (lf 3959644171) (lf 7181279307) (lf 13872528070710125199448) (lf 1835109)) (node (lf 7046832169) (lf 1728595) (lf 3522871) (lf 7046832169)) (node (lf 7583703085) (lf 190221686292506) (lf 3424627) (lf 7583703085)))) (node (node (node (lf 1204359) (lf 102816619602099) (lf 123709890961617) (lf 1335440)) (node (lf 936845489248256140) (lf 680003) (lf 62129722712141) (lf 131953073193006)) (node (lf 990895282651873428) (lf 14832738507) (lf 137455329968316) (lf 990895282651873428)) (node (lf 102815948431499) (lf 16443449557) (lf 3457359) (lf 102815948431499))) (node (node (lf 13356032135) (lf 1499191) (lf 1908965) (lf 12215058486)) (node (lf 99516339626131) (lf 56630151012359) (lf 13577380161132188991568) (lf 126456320278586)) (node (lf 1417379) (lf 122609439694991) (lf 3350935) (lf 1417379)) (node (lf 12685025453) (lf 8191327264458147414166) (lf 3178845) (lf 12685025453))) (node (node (lf 10403045515) (lf 100067639099544) (lf 66527500755017) (lf 14362574934)) (node (lf 118209782161559) (lf 7047028807) (lf 203417436438578) (lf 15369617486)) (node (lf 127005338443943) (lf 132506252353743) (lf 3260711) (lf 127005338443943)) (node (lf 96218744414351) (lf 119311441666201) (lf 3506539) (lf 96218744414351))) (node (node (lf 5301985295) (lf 4094124077) (lf 1925227) (lf 1876003)) (node (lf 3959644171) (lf 7181262859) (lf 136905641238745) (lf 16107962480)) (node (lf 15637749927) (lf 5839151123) (lf 3473723) (lf 15637749927)) (node (lf 97318524493969) (lf 191321265045580) (lf 3252619) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 837768498751226002) (lf 123709958062288) (lf 1179715)) (node (lf 5570453523) (lf 1745097) (lf 132507057873101) (lf 113261912113206)) (node (lf 188431) (lf 14027432077) (lf 3129472) (lf 188431)) (node (lf 129205167022219) (lf 9003002018649834406036) (lf 3408215) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 170427993604118) (lf 1612345848116297798) (lf 14362542166)) (node (lf 954862087519248530) (lf 127007486189767) (lf 132507057856721) (lf 13825065027)) (node (lf 1482925) (lf 999913480378695822) (lf 3514795) (lf 1482925)) (node (lf 15906349229) (lf 999917328870719638) (lf 3162467) (lf 15906349229))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 108807751488355205353373736) (lf 15704752234)) (node (lf 119307280507029) (lf 15638012103) (lf 8121131061) (lf 136353267253326)) (node (lf 127005875364007) (lf 123709085556881) (lf 3457327) (lf 127005875364007)) (node (lf 96768768655502) (lf 136903762026649) (lf 3309933) (lf 96768768655502))) (node (node (lf 113809185431687) (lf 103916399599773) (lf 1630362445917274154) (lf 16107462768)) (node (lf 102265051635858) (lf 129206375243915) (lf 136905574121688) (lf 16108003440)) (node (lf 1384585) (lf 14228807826) (lf 3375425) (lf 1384585)) (node (lf 132503030800529) (lf 123709890863261) (lf 3187075) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 1482931) (lf 106993846205060452603936802) (lf 1876112)) (node (lf 12013723795) (lf 1876181) (lf 16175177933) (lf 128655075131446)) (node (lf 352291) (lf 1695823) (lf 1056889) (lf 352291)) (node (lf 8633913990596238000266) (lf 1540279456911376406) (lf 3539287) (lf 8633913990596238000266))) (node (node (lf 900812294652502150) (lf 100617260679318) (lf 127558852821190) (lf 15704719466)) (node (lf 3691175943) (lf 118211393151111) (lf 132506990739664) (lf 1876035)) (node (lf 1368103) (lf 62127843434569) (lf 3408159) (lf 1368103)) (node (lf 26941189316623) (lf 1549287205854937160) (lf 3424615) (lf 26941189316623))) (node (node (lf 112709673787531) (lf 102816351084699) (lf 136904835915977) (lf 12215148598)) (node (lf 14563877001) (lf 15638143177) (lf 16443416757) (lf 126458199326806)) (node (lf 8486285992611741450374) (lf 132505178546321) (lf 3408183) (lf 8486285992611741450374)) (node (lf 62125695688749) (lf 9150562459341049888920) (lf 3457393) (lf 62125695688749))) (node (node (lf 927837190347636870) (lf 12684992669) (lf 129207851638955) (lf 11677491246)) (node (lf 121506572230805) (lf 128656686538890) (lf 16846332141) (lf 136354877866086)) (node (lf 32438747504683) (lf 6241853525) (lf 3178821) (lf 32438747504683)) (node (lf 32439284441139) (lf 1008927826794610844) (lf 3383707) (lf 32439284441139))))) (node (node (node (node (lf 548883) (lf 3691405331) (lf 123710025212121) (lf 3539327)) (node (lf 114910844559501) (lf 175930450870320) (lf 1126029664986939562) (lf 15369355310)) (node (lf 121508719730829) (lf 7315529805) (lf 16443613373) (lf 121508719730829)) (node (lf 90067113590792198824411146) (lf 16443416787) (lf 3162439) (lf 90067113590792198824411146))) (node (node (lf 13355835527) (lf 2007221) (lf 893029) (lf 1245219)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 1974385) (lf 117660227125306)) (node (lf 1466531) (lf 1504245711217672206) (lf 3260675) (lf 1466531)) (node (lf 12684992683) (lf 119311441649815) (lf 3473755) (lf 12684992683))) (node (node (lf 10403029131) (lf 16711606425) (lf 1908841) (lf 12215091254)) (node (lf 118207768879251) (lf 1035945575462789254) (lf 6644457523) (lf 117661569302606)) (node (lf 56628540203047) (lf 123709085573321) (lf 3260709) (lf 56628540203047)) (node (lf 1360112928808026126) (lf 136904298930391) (lf 3391851) (lf 1360112928808026126))) (node (node (lf 1171471) (lf 1126002723126591642) (lf 8855486620552901755048) (lf 14362632278)) (node (lf 221195) (lf 7181295691) (lf 1693423836756607080) (lf 1876192)) (node (lf 11879653543) (lf 5839167571) (lf 3359035) (lf 11879653543)) (node (lf 7583703081) (lf 190221686226970) (lf 3506547) (lf 7583703081)))) (node (node (node (lf 1335431) (lf 102816485367955) (lf 1013431976714764496) (lf 11678122030)) (node (lf 936845489248256136) (lf 811075) (lf 62129722712109) (lf 136351119769646)) (node (lf 990895282651873420) (lf 15906480331) (lf 137455329837244) (lf 990895282651873420)) (node (lf 102816082649227) (lf 16443482325) (lf 3490127) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 1941733) (lf 12483493946)) (node (lf 99516339658901) (lf 56630687883271) (lf 13577380161132188991536) (lf 128655343566906)) (node (lf 1482915) (lf 999913480378728646) (lf 3416479) (lf 1482915)) (node (lf 11879686285) (lf 999917878962176150) (lf 3244381) (lf 11879686285))) (node (node (lf 11476787339) (lf 136351522816152) (lf 66527500754985) (lf 1835164)) (node (lf 118209782145171) (lf 7047094345) (lf 203416228479026) (lf 126457662455886)) (node (lf 100616656707719) (lf 123709085573265) (lf 3162411) (lf 100616656707719)) (node (lf 792729753094504590) (lf 136903762043033) (lf 3539307) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 1423171021246464044) (lf 59930564976683) (lf 15435874339)) (node (lf 102814874558611) (lf 99740291179273090748661770) (lf 16712114409) (lf 16644833400)) (node (lf 1450153) (lf 679955) (lf 3522875) (lf 1450153)) (node (lf 132503030849705) (lf 15101305045) (lf 3375481) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 1482805) (lf 123709823844560) (lf 13825605710)) (node (lf 10403094675) (lf 1876169) (lf 132507057873069) (lf 117659958689846)) (node (lf 1812127759) (lf 15906611405) (lf 2056415) (lf 1812127759)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3424599) (lf 6862972516324592599178))) (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 1612345848116297766) (lf 1835160)) (node (lf 1237015) (lf 127008023060679) (lf 132507057856689) (lf 14362001475)) (node (lf 1876141) (lf 999912930287337614) (lf 3547567) (lf 1876141)) (node (lf 15906218125) (lf 1777753) (lf 3309923) (lf 15906218125))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 136905372803303) (lf 16107405424)) (node (lf 10268893321) (lf 14564335817) (lf 13724918087123332661300) (lf 15034138710)) (node (lf 127005338427527) (lf 132505178579089) (lf 3522863) (lf 127005338427527)) (node (lf 96218677297294) (lf 136904298930377) (lf 3342701) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 12685107373) (lf 1630361895557480490) (lf 16643981347)) (node (lf 102265051635850) (lf 129206509461643) (lf 2056427) (lf 16644874360)) (node (lf 1908905) (lf 14363025554) (lf 3473729) (lf 1908905)) (node (lf 797232803100295312) (lf 15101304989) (lf 3219847) (lf 797232803100295312)))) (node (node (node (lf 4765048839) (lf 12685058227) (lf 126459139874978) (lf 15436218470)) (node (lf 14161207443) (lf 125358554317000) (lf 16175177901) (lf 131953610063926)) (node (lf 417827) (lf 43435743043599) (lf 1056881) (lf 417827)) (node (lf 4094009387) (lf 1540278906820018198) (lf 3211609) (lf 4094009387))) (node (node (lf 1812062219) (lf 12282405017) (lf 127558852821158) (lf 16107372656)) (node (lf 5838659591) (lf 127007486173319) (lf 132506990739632) (lf 15435874371)) (node (lf 30239724216359) (lf 1513254010252525640) (lf 3473695) (lf 30239724216359)) (node (lf 25841409253391) (lf 123709622509781) (lf 3457383) (lf 25841409253391))) (node (node (lf 95118293082253) (lf 846779546229620890) (lf 136904835915945) (lf 12483584058)) (node (lf 972861642219094152) (lf 8560262142083443769480) (lf 1117027413064843444) (lf 128657222615126)) (node (lf 8486322021408760414342) (lf 132506252353681) (lf 3424567) (lf 8486322021408760414342)) (node (lf 3288719401) (lf 9150593986187708924056) (lf 3482023) (lf 3288719401))) (node (node (lf 79724190736521) (lf 851282596235411612) (lf 138004481532075) (lf 113261375242286)) (node (lf 103914386186381) (lf 1679437) (lf 16846332125) (lf 131957099724906)) (node (lf 58827831877675) (lf 7852466261) (lf 3195205) (lf 58827831877675)) (node (lf 3691421747) (lf 15101321431) (lf 3408255) (lf 3691421747))))) (node (node (node (node (lf 9518817198302440800262) (lf 3959840787) (lf 123710025212113) (lf 1245328)) (node (lf 792713258540826760) (lf 581699) (lf 1126029114627145898) (lf 126455514972206)) (node (lf 846763051944411276) (lf 7315628109) (lf 15906611389) (lf 846763051944411276)) (node (lf 102816082665643) (lf 14295916693) (lf 3342667) (lf 102816082665643))) (node (node (lf 11208417415) (lf 12685058197) (lf 958565) (lf 1335448)) (node (lf 86321931657363) (lf 56630687948871) (lf 62129722695761) (lf 15033909306)) (node (lf 1859747) (lf 114912858300615) (lf 3293443) (lf 1859747)) (node (lf 11611234445) (lf 118211661586583) (lf 3490139) (lf 11611234445))) (node (node (lf 11476770955) (lf 16711590041) (lf 66528037642343) (lf 12483526714)) (node (lf 100615582834823) (lf 5436416071) (lf 203417436569682) (lf 15034073166)) (node (lf 88858040197222780681601030) (lf 132505178595529) (lf 3309861) (lf 88858040197222780681601030)) (node (lf 97318524510375) (lf 123709622509721) (lf 3441003) (lf 97318524510375))) (node (node (lf 3154239499) (lf 1548349) (lf 9150634525732254580904) (lf 1835043)) (node (lf 483355) (lf 5302214667) (lf 1693423836756607064) (lf 15436873830)) (node (lf 1384615) (lf 696403) (lf 3391803) (lf 1384615)) (node (lf 97318524526737) (lf 190221015138330) (lf 3277173) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 123709958095064) (lf 12214992950)) (node (lf 936845489248239752) (lf 11953940565911115726914) (lf 13429734148748914294828) (lf 102266795671606)) (node (lf 990895282651824268) (lf 14832771277) (lf 137454792966332) (lf 990895282651824268)) (node (lf 129205167055019) (lf 14832803989) (lf 3178833) (lf 129205167055019))) (node (node (lf 84122371432583) (lf 170427993702438) (lf 2007269) (lf 1245251)) (node (lf 117108525703317) (lf 98531217785703672605851654) (lf 13577380161132188794928) (lf 131953878499386)) (node (lf 1417385) (lf 936862535504150670) (lf 3449251) (lf 1417385)) (node (lf 15906250925) (lf 972895731106496662) (lf 3318163) (lf 15906250925))) (node (node (lf 13624270987) (lf 1531963) (lf 66528037642313) (lf 1876124)) (node (lf 118209782145159) (lf 14027399367) (lf 2007157) (lf 128656685744206)) (node (lf 127005875314855) (lf 132505178595473) (lf 3408175) (lf 127005875314855)) (node (lf 96768768688294) (lf 136904298930389) (lf 3178861) (lf 96768768688294))) (node (node (lf 113809185431691) (lf 103916399665309) (lf 1630362445917470794) (lf 15436374118)) (node (lf 102814874558603) (lf 129206509478091) (lf 16712114393) (lf 15436914790)) (node (lf 11879653513) (lf 118211795902611) (lf 3277117) (lf 11879653513)) (node (lf 132503030849681) (lf 123709890928797) (lf 3424633) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 1859683) (lf 14362476630)) (node (lf 12013707411) (lf 1745101) (lf 15906726093) (lf 15033876534)) (node (lf 157231907782670) (lf 15906480269) (lf 2048222) (lf 157231907782670)) (node (lf 8633913991695816810658) (lf 1540279456911474758) (lf 3473751) (lf 8633913991695816810658))) (node (node (lf 110512261177481) (lf 12282388647) (lf 1612345848116068390) (lf 1876120)) (node (lf 3691175955) (lf 118210990497927) (lf 132507057660081) (lf 1835075)) (node (lf 1876149) (lf 1712209) (lf 3383707) (lf 1876149)) (node (lf 1433647) (lf 66526426882133) (lf 3342691) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 1414163272302936090) (lf 132506789404873) (lf 16644276344)) (node (lf 119307280507017) (lf 15638077641) (lf 16712114389) (lf 14362124374)) (node (lf 127005875298439) (lf 132506252353737) (lf 3277107) (lf 127005875298439)) (node (lf 1450033) (lf 123709622395033) (lf 3285391) (lf 1450033))) (node (node (lf 113811198697611) (lf 12685107357) (lf 130307900334251) (lf 16644333688)) (node (lf 102264984453258) (lf 113263389532298) (lf 2056379) (lf 128658296356966)) (node (lf 15637749897) (lf 1744981) (lf 3522881) (lf 15637749897)) (node (lf 1080961229026328744) (lf 14832803997) (lf 3416479) (lf 1080961229026328744)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 128658163130530) (lf 16107307120)) (node (lf 12013756563) (lf 1630279) (lf 132507057627309) (lf 136351656640566)) (node (lf 811043) (lf 1504246261309063238) (lf 3162371) (lf 811043)) (node (lf 7315234859) (lf 119311441748167) (lf 3342681) (lf 7315234859))) (node (node (lf 5033287691) (lf 16711606453) (lf 1044962122311188646) (lf 16644243576)) (node (lf 5838921751) (lf 127008023044231) (lf 132506990543024) (lf 15704342595)) (node (lf 56628003282983) (lf 123709085573325) (lf 3490079) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 136903762043093) (lf 3506535) (lf 1360113478899417126))) (node (node (lf 112710479126669) (lf 1126003273486450858) (lf 136905372803273) (lf 13825064995)) (node (lf 1269787) (lf 1663051) (lf 2039929) (lf 131955757547606)) (node (lf 8486322024707295297670) (lf 8855378520966094717072) (lf 3473719) (lf 8486322024707295297670)) (node (lf 62125695688745) (lf 6241804315) (lf 3359091) (lf 62125695688745))) (node (node (lf 97316511015053) (lf 499761) (lf 1126029664987136202) (lf 117659421818926)) (node (lf 121506572230797) (lf 6241755211) (lf 16846266589) (lf 136355146301546)) (node (lf 32438747488267) (lf 7852499029) (lf 3227973) (lf 32438747488267)) (node (lf 3959857203) (lf 15101321423) (lf 3441023) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca381c1e10c19 0x10d2382c287051a 0xa72383c119023e 0x17c42a8470985aa) (w 0x1b9c22386ec8aa3 0x1c361a183308e17 0x17ba2bbc5350aed 0x39c35345ef8be2)) (q (w 0x1c461e5829c8e1f 0x1aaa271c44709c5 0x17e428946ab81ce 0x17ec2fc45378a6e) (w 0x15962fd85648e27 0x10e42dec5310b79 0x1c5e0b3823a8e2b 0x144c389c7130bd9))) (q (q (w 0x1c6e0b584688e33 0x1c2238ec0210665 0x1c86199871f8612 0x17e62fc85fb0bb1) (w 0xa72391c5130962 0x1502392c3430692 0x63c0ea47278a6a 0x1cae0a281be8e53)) (q (w 0x1812396c6030a25 0x1504397c5130a6a 0x1c8639083348a83 0x12f2398c1810381) (w 0x12b2399c4c10622 0x12ea0efc1df08a2 0xe0438f47358922 0x1ce62f5857e8e6f)))) (q (q (q (w 0x104a39dc1530879 0xda41ce473d8696 0x1d0633280148e7f 0x18042c5c5dd0b15) (w 0x1d1628983230e87 0x16323a3c3570825 0x14bc2ae458d8b62 0x1d262fb85668a5f)) (q (w 0x523a5c2770d4d 0x197400a46698cd2 0xa3c29585828cbb 0xd1414e474d8a92) (w 0x103c20983f107da 0x1d4615c832c8e9f 0x10422ffc5ff0a25 0xf4414e83f1067e))) (q (q (w 0x1d4e1ff874f07ae 0xa72397c72f0ac5 0x1d5e1f8875587da 0x73a388c3c10e21) (w 0x14c42a9475982a6 0x15d62ba81c30eb7 0x3ce07a800f01e5 0x156207ac33f0539)) (q (w 0x10bc28445598bf6 0x17c42ca475d885a 0x196e32d80148b2b 0x144c2a985dd0c01) (w 0x15523afc1c30aa7 0x16542c445558a6a 0x1d8e0a9823a8ec3 0x4e2299c5330a7d))))) (q (q (q (q (w 0xa3a29fc6d90cca 0x10bc28546658af6 0x14ac2a44765885a 0x1784265452b8252) (w 0x13dc28b452d8a5a 0x1d9e1fe85168a93 0x1da6130805104bd 0x156a3b5c18f039d)) (q (w 0x8d412a876d8e92 0x1dc610182548edf 0x16823b9c3ff0a2d 0x1dd62c985a18bee) (w 0x1b823bbc36907c5 0x115436d47798a36 0x146c376477b8dbe 0x15462a8855c8efb))) (q (q (w 0x140428b455d8386 0xe3c08180b28eff 0x17c42c44103844e 0x16260a981d4844f) (w 0x523c0c447086d 0x198400a46598cb2 0x1e0e20c86e88cc3 0x1e161e0836f0759)) (q (w 0x180a0adc12102b5 0x14c42ed46038b62 0x14c242841e8a63 0xd1c22b82dc8bb7) (w 0x6940d984848f0f 0xa4c14b83608f13 0x1e2e2f885e286c3 0xc2417c478d8ad2)))) (q (q (q (w 0x11c02680868f1f 0x177e2fd85de808f 0x156a2fdc16d03e9 0x97a3c8c5e10bee) (w 0xb723c9c17903f2 0x17b4274479582ea 0x86c11082608f2f 0x1e6e2f9851e8f33)) (q (w 0x1e7609480070a86 0x7122f0c5f70bc1 0x147c003479f8302 0xb3c162451f8a42) (w 0x66a290c3350662 0x17dc2a747a18346 0x8c22b3c5670f47 0xd1c14e47a58406))) (q (q (w 0x14d629a856c8f4f 0x107609384290839 0x15b60288053090d 0x1ea6026804f090d) (w 0x13223d5c4910901 0x5e40ea47ad899e 0x133c133850c8f5f 0x1ece3b6822e8f63)) (q (w 0x13323dac4910a11 0xe2c26e47b78406 0x1db63b682528f73 0x15ac3ddc5dd0b91) (w 0x143c11485088ad7 0x6940d581d08f7b 0x1f060b281d08f7f 0x95a3e1c18108e5)))))) (q (q (q (q (q (w 0x17122b5c4730ad6 0x1f162ad85f78bee 0x11bc2f185f10b8d 0x14d412945e3898e) (w 0x1f2622b84ba8f8f 0x12ea2e2c7a30b89 0xe3428747a38912 0x1f3622284328f97)) (q (w 0x187a3e7c34b0819 0xb4416147d183c2 0xdca3e9c3b3075a 0x17c42dd47d58016) (w 0x1f5e15c83348be3 0xec23ecc3890539 0x5c423347378e6e 0xa723edc4bb097e))) (q (q (w 0x9f23eec3bd0786 0x15440df47df8356 0x1f8e1ea829c8fc3 0x9323f2c1f90475) (w 0xe0c1b947e7825e 0x13cc0ba84648fd3 0x3d61a280f48fd7 0x56a3f6c34b0659)) (q (w 0x520adc23b02ce 0x1e6c2bd46278c4e 0x1e722bdc28f000e 0x103a0fdc1fb0402) (w 0xdca100c3ad0706 0xd5c14e479b8142 0x1fc61c083728fdf 0x1fce01283b30762)))) (q (q (q (w 0x1fd6209830f081d 0x103a3a6c74d0251 0x14223fbc41105aa 0x51436d47f98716) (w 0x1ff616882c08ff7 0x139a3ffc17509e5 0x17f2273c5130e26 0x144c1f087138b42)) (q (w 0xb84173857a9003 0xb5c16784409007 0x1fb61ff87ec900b 0x1642403c4550981) (w 0x164619e828f0e72 0x1ce61eb83d10539 0x1fba3f1c3cf0fc5 0x17742d247ef86a2))) (q (q (w 0xb9423a83e10b92 0x87c114825e8b93 0x100415c83b28bbb 0x1f063e081d49013) (w 0x202e029804b0661 0xbb429485710b0d 0x116421e42ed800e 0x180c2cc4587829e)) (q (w 0x17f428946038a26 0x203613b86428bfb 0x16622c1c583051d 0xcdc18f45998b62) (w 0x204629a8604901f 0x158a409c51304b2 0x8c430285638af2 0xcdc25545798a26))))) (q (q (q (q (w 0xea401483ac902b 0xcc4012832c902f 0x206e01083349033 0xea211ac5630469) (w 0xb1240ec8170586 0x103240fc32d1032 0x1c642714821878a 0x17e62fc85128e33)) (q (w 0x10f2411c4470865 0x209e22e882582ce 0xa3a414c14f0879 0xac160457f8afe) (w 0x1114415c43b087a 0x10ec38d8442905b 0x20be22a84f28e37 0x1052418c0e704b1))) (q (q (w 0x32c1ee4833866e 0xa3a1eec3a90766 0xd5425f45818b02 0x10e40b08452906b) (w 0x203433c48378866 0x16c42d3467981ce 0x16c640885128b4f 0x120423f805505ed)) (q (w 0x16c62d88254901b 0xf8a113c2270b75 0xc7a2ddc5130e26 0xffc3e74713854e) (w 0x204615c83a88f9f 0x144a41cc4550975 0x49410947438e86 0x56609081588427)))) (q (q (q (w 0x13720afc12102bd 0x49c20f44dd885e 0x8460928210883f 0x65a0cac1230329) (w 0x48c0cd41978246 0x66609181988337 0x128a0aec12102b9 0x10ac23244a3885a)) (q (w 0x11a6215846888cb 0x1d42233c42b08cd 0x10bc3dc47518802 0x1e8609187a08f73) (w 0x138a410c3fd1041 0x108c22944e38a32 0x135621384d488a7 0x51a104c11d0411))) (q (q (w 0x109424741478232 0x61608d8184891f 0x106a157c287055d 0x3143c2441b823e) (w 0x1e1e15987868f0b 0x1d3a0efc51903bd 0xa24176474f87fe 0x176e09385da85db)) (q (w 0x1a401c2891005 0x14a400345278a4e 0x148e29180068a53 0x4a2003c525000d) (w 0x151409445258a86 0x4a62a381288a87 0x144a147c57d051d 0x180428945458c0a))))))) (q (q (q (q (q (q (w 0x151e2f985b28a27 0x15322bec5f30b09 0x17d4291454d8be6 0xa3e2fa828e8a47) (w 0x15fa2c2c5eb0b81 0x175c2a5457f8bd6 0x1e2eb80068a97 0x149a2a1c5d70a85)) (q (w 0x16bc2c045278b5e 0x14a62b885288b03 0x52090c1210029 0x49c00a412d825a) (w 0x48e0918014824f 0x52092c1250029 0x19bc00a412b8256 0x16be33980148ae3))) (q (q (w 0x522d9c6410029 0x19c400a45c18cee 0x5630580148baf 0x4e2006c00d0271) (w 0x4c09c40118022 0x1084146841a8027 0x106e214841e8273 0x160220fc0510bb5)) (q (w 0xcb22edc3b9076e 0x45419245eb853e 0x162c2f9c3e7073a 0x17fc28985a10b2a) (w 0xb9438945f58bfa 0x4400681248c03 0x112c226874c8c0b 0x14602881988897)))) (q (q (q (w 0x1f6a2edc5db0251 0x13c17c460b8936 0x128a320c333065a 0x12ba337c50d0366) (w 0xa842bd46718e06 0x113c3a646738552 0xfcc1a98410889f 0x4c00686588cef)) (q (w 0xa7c18f46598022 0x1d363b3867e8e27 0xcca3aac6850ea9 0x1d9e0278009058a) (w 0x20f640f883b85f2 0x42a41fc3690b75 0x19e428686430722 0xa841cb484181be))) (q (q (w 0xfac2d6857f0772 0x16842cc83e705c2 0x210441f85fd0e5a 0xda41bb867b0d06) (w 0xa7428b83ff0cfa 0x1d3434687550d0a 0x16b638d86868aff 0x18a23a6c0230241)) (q (w 0xa84401484387a2 0x16042e142a18552 0x1606248880c8553 0xe5c23787bb0b2d) (w 0xda417282a70832 0xa7c15385ac8b87 0x145420745ad8d0a 0x210c3aa857f108b))))) (q (q (q (q (w 0x1d122bfc685053a 0x17e42554745854e 0x1a2c22285f98912 0x135c3da84f30a12) (w 0xf3c3aa8415066e 0x210e342829d0afe 0x1cb42d3884107cd 0xda4421868905ca)) (q (w 0xff41ff867f0cfa 0x15fc1e78755081e 0x1422420c685053a 0x210e26b866f8cde) (w 0x2102423c2030af1 0xa741e78755108a 0x1d5a2bfc57f0d0a 0x133c28447558d0a))) (q (q (w 0x10541a9860c9083 0x143a306c57f0eaa 0x8a426e47558452 0x21263c585a28453) (w 0x12ea425c3730765 0xb94400484d888a 0x16542d683969003 0x125c24d841b0bfe)) (q (w 0x8a428745ad8afe 0xda42d642298a12 0xc4420883fd0cfe 0x1e5a2d6c57f07e2) (w 0xa7c38d8687088e 0x1cb429b858d063e 0xcdc1a882e50d16 0x13d420886890836)))) (q (q (q (w 0x1a142d682290a2a 0x15fc1f8868d052e 0x16b630683b50cfa 0x1962306c30b08fd) (w 0xfe414e46598d0a 0x213e287871b87ee 0x19e634286790c86 0x1fe22eac52b0ba9)) (q (w 0x214611487f98712 0xdca429c0e707cd 0x21561d883a9013a 0x1e8a42bc4570875) (w 0x13e428b47a3888a 0x216e20d843a90b3 0x12ea42ec2b50875 0x12f242fc2d3059e))) (q (q (w 0xec2430c4bf05ae 0xbfc18f48638196 0xbfc23743038606 0x16142e84307860e) (w 0x110c169843c8b0b 0x213642684328ba3 0x98c432c21d0421 0xb6c39a486784ca)) (q (w 0x3bc131486985aa 0x10420c9c19310d7 0xb94429486d8fde 0x10ea438c36910df) (w 0xa9c1cb4873853e 0x19c61ac867090eb 0xff443683bd081d 0xa4c15a885490ef)))))) (q (q (q (q (q (w 0x21e63fb85ac856b 0x21e443dc3f50c85 0x107243cc6810636 0x124439a880d08ae) (w 0xb6c21d487d89ea 0xa7c15384150d0e 0xb9440085f507d2 0xd5c43e86890836)) (q (w 0xda418d85ad0522 0x1a0443c83fd0cfe 0x19c619b867090fb 0x19c243fc3d70c51) (w 0xa4c11484150912 0x144c298887f10f6 0x16b428a887d0d16 0x16b634088790636))) (q (q (w 0x1422015c02b02b1 0xac21d46718936 0x86c109402b887a 0x117c14e48798476) (w 0xf241df829c90fb 0x217622d885c9103 0x220e21d82d11055 0x1c261c4830f0e11)) (q (w 0x9c0b3823902b1 0x143a21fc3b1087e 0x1432442c49904ea 0x842443c4d904e2) (w 0x222612f8263013e 0x616292854d0309 0x15362ff878b098d 0x13d424c827b0a1d)))) (q (q (q (w 0x223627a85169117 0x1184447c16d0979 0x1962449c4911123 0x12fc3da81a309b2) (w 0x203424083090616 0x13d4248889308fe 0xa4c14b857e912b 0x22661238628912f)) (q (w 0x190a44dc2490c51 0x226c32c887b1116 0x190e2d686811132 0x1c4a33cc5150cf1) (w 0xff442a4713866e 0xa7c153867f1133 0x227618884149137 0x19e420683530e05))) (q (q (w 0xda41f388330962 0x15fc321868905ca 0x19e634086850eae 0xff4410871310a9) (w 0x169c44e86790cfe 0x14dc39685d90b1a 0x190c34482e50b5a 0x1a143ab857f112e)) (q (w 0x115422d868b0d02 0xc7a2bfc5ad088a 0x20041f4883310e6 0x15fc396858d06d2) (w 0x106c34482e50d02 0x203c41046798c86 0x217421f8757053e 0x163433c867f07fa))))) (q (q (q (q (w 0xb9420d86850e5a 0x1a042bf86430d12 0x1614247443f8b5a 0xc14253819f106e) (w 0x10cc2378475059a 0x16342f885f7063e 0x226c39685ff0bfa 0x225c21f86870832)) (q (w 0x190c34482e50d02 0x67e2d684df0d06 0x18a2166c36910e9 0x16b4182c68107b2) (w 0x180c166419f833e 0x15fe3c585fe887f 0x21a2c2c1b30a19 0x127428545ad80ba))) (q (q (w 0xe6408883e28c07 0x190e15c843a8c53 0xf8a33cc1a90329 0x1c741d8468381ce) (w 0x135c3f547038576 0x107423f47138526 0x133410c84d48e3b 0x135c14e44d5898e)) (q (w 0x200602e81068fd7 0x1254407c1f1097d 0x20860f2852a892b 0xaba419c8430539) (w 0x20de1cc83970036 0x8a2421c0e7022d 0x13d414e885d892e 0x21d627a87b490e7)))) (q (q (q (w 0x226e14982b110a9 0x29244ec04d0661 0x78c41040a58152 0x11340a084348153) (w 0x113616f83308283 0xcc23ecc30b0fb1 0xbbc386482185ea 0x227e177832c8e1b)) (q (w 0xa723d3c3410f4d 0x228624888690ff2 0x11d2451c16d0981 0x26440448a58306) (w 0x126c11448a78142 0x127432c48a9852e 0x22ae0b281588cb3 0xe62456c2970945))) (q (q (w 0xda41cb48af86d2 0x22ce3ab88729163 0x225c459887f0d01 0x21fe18286810d0a) (w 0xffc45ac7570821 0x67c33e889701ea 0x190245bc6810d0a 0x21fc45b829105a2)) (q (w 0x1a0444b80f507fe 0x21fe342819f0cfa 0x190245bc3d51169 0x21a614882d110d2) (w 0x3d443f887b0819 0x19f41ff8685112e 0x12ea0cfc681033e 0x13b4285487b89e2)))))))) (q (q (q (q (q (q (q (w 0x22e628e819e90ff 0x180245bc8b70825 0x1a2a300c2cd0ec2 0x140c27948bb9172) (w 0x1a0434288b6917b 0x1a3628d868c917f 0x1a3245fc19f117e 0x1a141a8819f0fc6)) (q (w 0x1fbc1f6840e9183 0x22ec45f88c10d0a 0x14d412b48bb8d02 0x1dbe101876e917f) (w 0x12ea460c4550875 0x230e24d850909d6 0x1a32462c2250a19 0x17ca182c19f060a))) (q (q (w 0x16fc2c685990b4e 0x1a2417284190866 0x1074153889506d2 0x19f422284550d0e) (w 0x1a041fe867f07fe 0x17ce45d88b90d16 0x130425d816d0cb1 0x13cc26b84d90fde)) (q (w 0x22e434586810be6 0x67c34683050d0a 0x9c04e8120833f 0xaee15d83b0860b) (w 0x17ce07080e50a4d 0x19661f983ef0539 0x1a060ec81dd0251 0x1a1601181c91155)))) (q (q (q (w 0x74a343c26f04c5 0x7bc0e8468980e2 0x1a3622a885a8d17 0x1f063e0815d03a9) (w 0x143a10ec21d0a19 0x7bc0e9485b89ee 0xf9c3ba8396912b 0x120418682f68eeb)) (q (w 0xd3420848ab890e 0x22ee2cc88ae9173 0x3b408548c78e5a 0x25408740ab8156) (w 0x5ac0ae48c9821a 0x23360a581ce9197 0x233e131809f04bd 0x752468c1ab097d))) (q (q (w 0x106c22148d38276 0x235e133825691ab 0x12ba426c5bd1099 0x1e4411948d98912) (w 0x1e4627984cf098e 0xc161d483050761 0xcca092c09b0249 0x1cdc199478f8f1e)) (q (w 0x48c09081d48e6f 0x110c0b5815891b7 0x80c11741598876 0x159e2b3825682d7) (w 0x11fa3d9c7b304a9 0x11ca33cc4870cf2 0xae422145c58b8a 0x56615c815891bb))))) (q (q (q (q (w 0x132a46bc8d70a1d 0x107424148df8406 0x1f5c39b88088907 0x12ec37947378572) (w 0x8ba3ebc42b085a 0x3d2404c5730ab2 0x143a470c41307de 0x106423848e38942)) (q (w 0x1f9609d87e491cb 0x13ca473c30b05f1 0xb4c16247cd8f9a 0x23ae16882c491d3) (w 0x142a476c45f0975 0x121a477c49904ea 0xe62478c481061a 0x23c30c48f3817e))) (q (q (w 0x1f1e3e3854491eb 0x1aa4008800d0cb9 0x48c09081ce91ef 0x1d3247cc011001a) (w 0x1d360e881cf0096 0x97247bc01311ed 0x63409148fb8422 0x23fe467874c91fb)) (q (w 0x98a47cc01311f1 0x24060c388ff91fe 0x143c285838d09b9 0x241615e802c9207) (w 0x97a483c5d10581 0x59c0e749098442 0xa7c221490b82da 0x243e13a8888921b)))) (q (q (q (w 0x3723e5c7cb09b9 0x126424040318062 0x98a488c4f50312 0xdca3dfc1870f7e) (w 0x244e1d882c30526 0x1dda484c21b1211 0x1fc448947778b42 0x244e3f784c08fe3)) (q (w 0x10f20a8c15110f1 0x124425e49158836 0x2466172831e922f 0xc9248dc2e50641) (w 0x13e4455491d853e 0x24861b983ac923f 0x128a491c4f90331 0x59c0e94315862a))) (q (q (w 0x247e0c7891e924b 0x1432493c18f090d 0x20241424315862a 0xd4c1ac829c9013) (w 0x8401381d29253 0xc3c3ab83fa9257 0x73a496c38d0e36 0x66a497c1a9035e)) (q (w 0x4bc48581d3009a 0x12b2485c16d02ce 0xd406e4931888e 0xe5c3b0831e9267) (w 0x12443aa87b48ec3 0x142c496850e8eab 0x24b622a84bc8f6b 0xb94396858d0641)))))) (q (q (q (q (q (w 0x24de03281d0926b 0x13dc26c82710a15 0x24ee3c584cc9273 0x24f626c82210a21) (w 0xa721f2c2e507c9 0x2c161493f86b6 0x11c24a0c37310aa 0x116c14e49438302)) (q (w 0x251e02980f6928b 0x207c162830b0c81 0x9ec28849498a2a 0x1c54289494b8e36) (w 0xb5c23447158832 0xa4c14b835e929b 0x25461b483e6929f 0xdca4a9c04d039d))) (q (q (w 0xb6401c4385870a 0x254e4a981d292ab 0x143c022831700c1 0x1d1a4abc10b021e) (w 0x4924acc2910e72 0x4961308263031a 0x221a4adc7dd0825 0x1004408488789ee)) (q (w 0x64e27c81929023 0x2aa442c4f51109 0x4c30240ab84de 0xd1e1a388ec8c0b) (w 0x107a3aac4f50ea9 0x1004381441f8852 0x226e200889a8e07 0x1c4a16ac2d510d1)))) (q (q (q (w 0x13d445047138536 0x1cde200873690d3 0x1c62450c1351295 0x108c22547198a32) (w 0xf261e4889a8847 0x23da225c1a90945 0x106421a48f78d52 0x25760d4819a9297)) (q (w 0x257223cc47900aa 0x74a4aec1cf12a6 0xbda4afc0650276 0x10b440649618612) (w 0x259621489638532 0x259e215842d0979 0x1dd24b4c0550a41 0x25ae198829f05be))) (q (q (w 0x25b621e85d108d1 0x120423f80550329 0x25be1fa850c832b 0x170246dc01311b5) (w 0x1bd400680110026 0x241e48384428b83 0xbd600482f50a41 0xf9a4b8c8af0da9)) (q (w 0xb9423a497385ca 0x25de00580f092eb 0x9824bcc31700c5 0x3c04c825d1246) (w 0x248e24e850e84bb 0x180a4bdc369098d 0x97a4bec49d0f96 0x4c093497f8352))))) (q (q (q (q (w 0x2606214800d0022 0x4824c1c20b0c09 0x85410849858026 0x150e2a1856e8423) (w 0x23fa2b7c4191045 0x142a4c3c4f9031e 0x13e4240498989ee 0x1f2e3e589889317)) (q (w 0x26224c6c26704bd 0x24244444315862a 0xc5627b83149213 0x13dc3e588ad09b9) (w 0xc9218ac225062a 0xa12456c72d0b1a 0x4c31345758aea 0x18dc00686370022))) (q (q (w 0x4400685d6931f 0x48a4c8c6f10026 0x19824c9c013001a 0x1b2c0098011001a) (w 0x1b340a286928cc3 0x6042e28730932b 0x265e05f862a8b8b 0x15aa3d5c4f50f55)) (q (w 0xb94363456b8302 0x250c3e2822e9333 0x1f161018419028a 0x114c18083790551) (w 0x133426482cb02c6 0x6fc21a843908ea 0x1d6c20c81810f8a 0x17842af87bb0b7a)))) (q (q (q (w 0x514101822f0ab6 0xaa605f863282c7 0x44009800d0cd1 0xc0607386468597) (w 0x52154c2a90c55 0x1b9416540158022 0x4c00685708597 0x5aa1bcc6ef0022)) (q (w 0x15440b54453828a 0x1b9c0c08145037e 0x154634b86a70dd2 0xc922adc34f0981) (w 0x2fc119455f80d6 0x31406481228ddf 0x250e26c877c8f8b 0x210a4cdc06b0d8d))) (q (q (w 0xda446f484380d6 0x10bc21584f291bf 0xa9c17286f6933b 0x7da37bc3230642) (w 0x146c380499f82da 0xfcc39c49a18a3a 0x268e1e386d90c96 0x22c044816f03ed)) (q (w 0x91c124866082df 0x1f9e09987e683ef 0x25be28a896f0c95 0x14fa497c153125d) (w 0x9824d2c1e703d6 0x3b43a049a7841a 0x26ae07682609353 0x742226c0650899))))))) (q (q (q (q (q (q (w 0x1eec23841918322 0x26be03b81d0935b 0x104a45fc8bf0a89 0x16c24d8c3ff069a) (w 0xfbc49449b381ce 0x1ce420983ef881e 0x185c32589b58cee 0x16c40888578936f)) (q (w 0x1b644db86d49373 0x80c4d949b78c66 0x26ee09d81ce9367 0x1ce24dec0bb0a3d) (w 0x9ec29f49bf867e 0x116448b49c184f2 0x143c430871a9387 0x8c46549c5893a))) (q (q (w 0x271e2db81389197 0x1a924e4c35d0829 0x1a524e5c6950406 0x26e635289cb1372) (w 0x135c4e6c9290829 0xf644e449cf87b2 0x146c28e86e10dbe 0x7ac112853e9393)) (q (w 0x5aa4e8c61703ce 0x26ee2b181791376 0x80c4e885451026 0x27244dc826712de) (w 0x185c32583f501ce 0x1a944db86d50c66 0x133c43a496f8d2a 0x10441e889289373)))) (q (q (q (w 0x80c2d849c9881e 0x5d448b890a93a3 0x1db63b6822e922f 0x1b724e9c13d045d) (w 0x2dc4de49d58302 0x50c09e81fa937b 0x1cf24ebc17b02fe 0x6043e3473d87fe)) (q (w 0x1e7609e879c8f8f 0x1f8a11ac2350a89 0x2766208841307e6 0x276e2a2856308a5) (w 0x149a3f0c7e1045d 0x13224eec0eb01d2 0x16d4094813909a6 0x38e071852693bf))) (q (q (w 0x27862a28563045d 0xd744f1c491097d 0x75c0f086df0c2e 0x20243b689d513cb) (w 0x202628d89da8edb 0x5fc0bd852713bd 0x8c412a82530122 0x15cc2ac85650bbe)) (q (w 0x1ad436e89e5050a 0x50c40486630dae 0x1f1c28d876d027a 0x1b54370851b1396) (w 0x1a9434a896f0cfe 0x4e42bf84c884a7 0x1f8409e85250a8e 0x133c28d86630dae))))) (q (q (q (q (w 0x14964de852484ab 0x5fc39789d30462 0x13d44f2850d04aa 0x198c36b86b50dba) (w 0x8c61fa88090a36 0x38a12ac51b13c1 0x1ad42bc88130122 0x50c09e81290cc6)) (q (w 0x272c118818104aa 0x99c13582690c96 0x198c36b851b04a6 0x25bc33f86950d4a) (w 0x45a048c6e10daa 0x105c3d640e38a82 0x5fc0bd85248463 0x1b5c35a881301c6))) (q (q (w 0x4f4362806b0cc6 0x15142b1816b01ce 0x5ee10186d90ea6 0x9a40bd82a90af1) (w 0x5ee34a82031366 0x1dec21e8231105d 0x4ec0a2878b0db6 0x39c3b887b30ad2)) (q (w 0xa0436f820307b2 0x1a540bd851d0c66 0x1b544b7867f0d4a 0x1d5c20740918122) (w 0x8c62ae816a82f7 0x12fc260849f10f9 0x9561aa893e84a7 0x7c429f425384a6)))) (q (q (q (w 0x17404542a983e6 0x1496110850a893f 0x14922a3c1ed122d 0x10642664559844a) (w 0x159643087b48abb 0x15a61f482670a21 0x20a22bfc01d0a4d 0xd6c3e445df82ea)) (q (w 0x17562ea848e8cc7 0x240a397c4470e45 0x198c427476d8932 0x17f42fb84748cc7) (w 0x1eb617287c28ef7 0x135c3f784ed0975 0x1f0e3f1840e8f67 0x1cc23e3c0db011d))) (q (q (w 0x27022b3c1810ace 0x12ec28784bf02e2 0xd7420a87390936 0x192c30b863307ea) (w 0x1b5436c89b70a2a 0x1f1c11e89a48f93 0x1b6420a873900be 0x1f8636c88728f8f)) (q (w 0x17143a4848911ad 0x60439882e50a9e 0x19fc03587e10dba 0x10543e383d707a2) (w 0x1a9436286d50122 0x153e31986170c96 0x270429f805d021d 0x24a40578241047a)))))) (q (q (q (q (q (w 0x7842a745c58db2 0x10543e383d90cfe 0x192c30b86330b8a 0x26dc28a83ff01ce) (w 0x1b7c36a80910d4a 0xfd432540918f92 0x132a048c6d50122 0x634435454f86d2)) (q (w 0x44090823a8b8b 0x4864c18013001a 0x100a352c4590ab5 0x6a413147c780ea) (w 0x90416547c98366 0xa1c145839c8fc3 0x14ee3bb853a9013 0x24b2136c54304d9))) (q (q (w 0x1da22a1c1b30356 0x91434b47698a2a 0x11840f984c08eef 0x79c0e84829869e) (w 0x74a435c187109f 0x264a439c1eb0292 0x17842a7487d8022 0x44078454f8bfa)) (q (w 0x9c416548d78026 0x5143af491784ea 0x1c0424886fe8ebf 0x90411e8120925b) (w 0x145413a897e8243 0x25be11e82ca927f 0x145412f87690331 0x260443e84808333)))) (q (q (q (w 0x14543e4497f8a2a 0x145413a89228f93 0x264e22c882a9307 0x173a4d9c5151111) (w 0x21f413249bd8a3e 0xb0c1d749c18c0a 0x92424e82ca875f 0x12fc1aa83fa9397)) (q (w 0x21f446b826487f7 0xe341fd48d78a2a 0x1454301849d1306 0x1e3446f438d83e2) (w 0x5fc0fd43fb8ee2 0x1e3613d89228c07 0xb2a491c181117d 0x1df2407c9cb101e))) (q (q (w 0x24fc43e49d3848a 0x127a4eac51504be 0x62c131449f83e2 0x1cc0ab890493b7) (w 0x26a20abc02f018e 0x174086490581de 0x25de00489769353 0x41a46bc60511ad)) (q (w 0x14541398263034e 0x145413989da93bf 0x34009801493b7 0x9c413a89c0802b) (w 0x2c07b49c18a2a 0xd3c24f49e18012 0x1a3e073868e893f 0x26a24f2c05f0211))))) (q (q (q (q (w 0x23244a349a984f6 0xd404749478632 0x8bc3c981c493cf 0x14544e2838c8f27) (w 0x30629c80c0871b 0x71229cc5530389 0x9624f4c11b0232 0x203a3f2c1bf0fca)) (q (w 0x27ae1238249069e 0x91c04681a30019 0x115437584b1066e 0xaf41248441088a) (w 0x48c3738073005e 0x1da409d814501da 0x7e4119826104be 0x14dc2bc85630bb2))) (q (q (w 0x1b9428a80bf0a8a 0xa0413f864d0eee 0x67c13384030c32 0x1f22140c6ed0daa) (w 0x19425f811701be 0x1dde1a7849f03e2 0xa1416581e10dd6 0x14cc2bb82470492)) (q (w 0x67c201872d0a8a 0x186436a80bf0dda 0x27ac20149ed8c9a 0x1a5c4f6851d0dd6) (w 0x91430c82810dda 0x7cc35242818dda 0x19a410789aa8d4b 0x156a0c9c5150326)))) (q (q (q (w 0x9b24d5c1f308c6 0x6620d0c4ad0342 0xd3c3bb832f08f6 0x110422281a10dd6) (w 0x19a403282bd0886 0x97c06f80ed022e 0x9fc10b876904c2 0x199c371851504ce)) (q (w 0x193430c851b049e 0x85434041a183f2 0x1ddc35285f30596 0x7840dd86eb022e) (w 0x4f437381a1050a 0x1bbc09d8143028a 0x14cc2bb85630bb2 0x1cb42a285370af2))) (q (q (w 0x199c371819f0806 0x193430c851b0d6e 0xa0436a8697017e 0x122426789888287) (w 0x1b9c385893109ca 0x19a20d0c26709be 0xe720ddc0ef01da 0xda409d8113121a)) (q (w 0x5e420d81bf0382 0x55c0c981bb04c6 0xd423341578a2a 0x1740f888f50ab6) (w 0xd3c11e87e10482 0x9fc0ab81a10dd6 0x1cb42cc84df04ce 0x17b42ec85450aaa))))))))) (q (q (q (q (q (q (q (q (w 0x50c32686190a6e 0x1b54140851b033e 0x64e0f0828482af 0x146c0cf85450aee) (w 0x1cc0dd87c88343 0xb2c0eb849f097e 0xd3c120823d050a 0x15dc0ab81a10dd6)) (q (w 0x1864140851b0a8a 0x50e20181430c9a 0x211a0abc4910dd1 0x2fc4f586eb0a3a) (w 0x22fc13581fa8343 0x1a403389d7027a 0x14cc2b181170dde 0x1df439685450af2))) (q (q (w 0x1a5c05f86190342 0x1adc33386e3033e 0x50c35380e70daa 0xd2446c87b480cf) (w 0x222034c515066e 0x35433481a180b2 0x1f9403280c70186 0x14d42aa81810e62)) (q (w 0x1db416541bf8a8a 0x6fc3748241047a 0x1b9428a81e100d2 0x14dc2ec861901ce) (w 0x6fc13f88be80d3 0x8944bf41bf8302 0x278c24881f30a16 0xd3c0df86e9092a)))) (q (q (q (w 0x9143be80690dd6 0x67c28a80670c32 0x50c35380e70dca 0x9e43f040698c9a) (w 0x1a4033814384f6 0x1e4a033c4030c9a 0xd5438840698a2a 0x3e401980dd11ea)) (q (w 0x9bc13282cb01fa 0x7e405a817904e6 0x8bc11981c500d2 0x1b1c03586e50a2a) (w 0x2432034c64d0802 0x266423a8325082e 0x20143da40f98d8e 0x674108826c81fb))) (q (q (w 0x4f4467825f050a 0x15540e081c302f2 0x1b8c28a85450aee 0x1004363806b0cce) (w 0x19343a586970d4e 0x203c1ad871a827b 0x1bac4e582490a1e 0x4f43be851d048e)) (q (w 0x145430c864d0e96 0xe34165413d8dca 0x1b941248247122e 0x198c07c8156833b) (w 0x5140dc874b0dce 0x1eec034864d0276 0x144c2c685550ac6 0x6743be872d0a8a))))) (q (q (q (q (w 0x75c0f086eb0c32 0x1b9428a8697027a 0x19c20086c700d6 0x24d2034c6a7033e) (w 0x6d437488f5066e 0x1f2c1658499035e 0x6ec1228241005e 0x5e412f82630416)) (q (w 0x154c03585150382 0x1b1c30c864d0e96 0x274c353819f0802 0xe3207cc06700d2) (w 0x18641208121122e 0x3e40eb81e10dd6 0x1b940cf80690196 0x2092034c6a700ce))) (q (q (w 0x251c08640f982ea 0x55e4e88696827b 0x22fc2d880bb0c05 0x9a40bf879c833b) (w 0x70c05b80bb04d6 0x155408b82850382 0x1cb42a285330aee 0x1a5c35b86670dc6)) (q (w 0x39c20086c700d6 0x1b9c07e8838816f 0x272c118813b028a 0x1df428e82470dd6) (w 0x1ac3728515016e 0x2de34b84010d8e 0xb2c05dc27b0c99 0x147412386eb1126)))) (q (q (q (w 0x159c37481570efa 0x1b1c03580b704ce 0x4a05bc0e70802 0x8f4053809f1002) (w 0x4ec11d88790482 0x155430c81c30c9a 0x1b1c03586e50a8a 0x3f6065824f0802)) (q (w 0x3f40a1c1430c99 0x1a40cf80b713a6 0x9fc0ce40b780ce 0x1ac3968533022e) (w 0x3f60ee81d901ce 0x9244e58565101d 0x55e3728515048e 0x1adc33386e301f9))) (q (q (w 0x19344e2896e81fb 0x1df407e86970482 0x1004363851502ae 0x18640eb81e10dd6) (w 0x50c34b41578dca 0x67c20086c701fa 0x1a405b81570506 0x22aa033c19f00ce)) (q (w 0x124c41a40698a2a 0x3f61538438816f 0x4400680130b65 0x9ec13c88f68287) (w 0x3400985ae82af 0xda4266417f8022 0x22a0dcc203033b 0x20c20dfc1d700ca)))))) (q (q (q (q (q (w 0x126c41c41c58302 0x7761b4862883b3 0x7ee07282eb07cd 0x5c4105c1a310f9) (w 0x85620c89748423 0x702118c02701b9 0x110420e426980d6 0x1a44b1887c84db)) (q (w 0x1e92140c9810a2a 0x1bcc0bf4283817e 0x5630d801482ff 0x65215ec0970161) (w 0xae41d841958922 0x4400689848693 0xe3629b879686b7 0xae4390447b888e))) (q (q (w 0x50e3278142892b 0x21c04582d90075 0x154e0da89788077 0x276a2adc22b132d) (w 0x9dc0ab456581de 0x97604d825c82af 0x12520cac4f50329 0x4cc4be44958802)) (q (w 0x61608d81848acf 0x17522d7c42d13a9 0x4d412945b3884a 0x175614a895884a7) (w 0x21f2129c1f104a5 0xf4443645f38352 0x202435a4603881e 0x198e0a9896c8c53)))) (q (q (q (w 0xd4c49487dd0401 0x1a060fc81c48403 0x6423a5c18710f9 0x69c01d419180da) (w 0x3340ad403b83a2 0x1bc17a40cd841e 0xbd60378820841f 0x26a408582790025)) (q (w 0x29c01980350e36 0x1db601a80888ed3 0x47608e811f0999 0x15723bbc0551139) (w 0x1fc43e9455d86d2 0x182e305829c8f27 0x6543d581a50acd 0xc343ed419589ea))) (q (q (w 0x190419682910532 0xa5c1a0860a834b 0x7b40a481ce8acf 0x87610f821c8f2f) (w 0x1d2a10fc7a70659 0xcb60e981d502da 0x226a3a5c00b0fe5 0x10b425d479d8786)) (q (w 0xbbc3ee47ab8856 0x1f6c24987dc8f93 0x1f3c1e187c90ea2 0x1f260eb81ce8ea3) (w 0xeaa158c2b10ead 0x6b403147cb856e 0x1f9622a88828fc3 0xa723f8c86504c9))))) (q (q (q (q (w 0x99c2ba47f38de6 0x37411180b29003 0x9401083b0901f 0x14e60a285389043) (w 0xebe005809b075d 0x1b4a412c3590825 0x31406e48318a36 0x14643684835814e)) (q (w 0xf0c3ab48478da6 0x224e035853890f3 0x1d32344c1550d11 0x1d3607780ed0246) (w 0x207244dc3c70825 0x1a7244ec3830712 0x12ea449c6f91126 0xd7430448ab88c2))) (q (q (w 0x250246cc413119f 0x1f8a40ec81d113a 0xcb40cf489d9186 0x245e0e8819e921b) (w 0x239a498c4290fdd 0x239e4a4881f0012 0x24d6279845f0ead 0x7424a3c02302b9)) (q (w 0x1b72465c1cf1196 0xc8437bc2e50dee 0x1cfe153873e9293 0x243a3a5c0210e95) (w 0x164084490f89ee 0x92c0b6891292b3 0x762125c22509ae 0xa416041d986a2)))) (q (q (q (w 0x100406782ba9227 0xaee0358322819f 0xebe1d784010759 0x20ba468c49d11a1) (w 0x6bc403482f89ae 0x10041a449639072 0x1c6c12a876c8693 0x1c24047497987ee)) (q (w 0x214087497d81ba 0x4a4049857e930b 0x8641cc839b0466 0x139c2cc856308a2) (w 0x15e43968545071a 0x1bc0d040938a32 0x686344874c8253 0x21a2119c7390829))) (q (q (w 0xe6e24888390682 0xf9a228c78f0669 0x15fe26684e79092 0x1d3646882210595) (w 0x12ec23085150a16 0x1e3e3be851d0dd6 0x135c16582530c31 0x12ec230878f09b2)) (q (w 0x1e3e28e86eb0efa 0x149628a89430a49 0x265e28e88910dd5 0x1b9426b82550c31) (w 0x1df43c7851d0dd6 0x1e3c05d850a8f1f 0x145429289970596 0x1ac48640bb8efa))))))) (q (q (q (q (q (q (w 0x1184451452580ca 0x228e12382ca8f1f 0x1bac24e86350492 0x2ee05d877d0a3a) (w 0x1184121824b09e5 0x1014204889c8497 0xaea125c5150496 0x884286489d853e)) (q (w 0x1562486c51509b2 0x6c404749978a2a 0x9e446241b18356 0xda427384ca9333) (w 0x1bf436886df05ca 0x7e4302888b093a 0xff413185af01be 0x1434267851d07fe))) (q (q (w 0x1454287875d0be6 0x1be2273c0bb07ea 0x10640cf869d125e 0x1e2c23787ad11be) (w 0xf9c2d285a30f76 0x222c37e82e506d2 0xffc0bf86d10d5e 0x133c28784890a3a)) (q (w 0x2441fa85150a1a 0x39c05d83fd09ce 0x139e273851d0d5e 0x135c3f187ef0829) (w 0x139c24d849d0b82 0x1434287875d0a36 0x139e05d83f50a2a 0x1d74125c2490495)))) (q (q (q (w 0x264c37d45a38a2a 0x13742f182930832 0x1b8426783690836 0x168c49686d305ca) (w 0x146c1ff83fd0922 0x143428784890a3a 0x92431e45a58a2a 0x147427385a51342)) (q (w 0x1a72273c0bb07ea 0x39c26783fb0486 0xf6431e43fb8d5e 0x5fc4d083fb0ffe) (w 0x2ec1fe80910a3a 0x1e3c20487fe87f7 0x67c25a88f88b4b 0x1f8c172856b09e6))) (q (q (w 0xffc2d286611322 0x2fc3b745af8912 0x257409d81490d3e 0xb942b5819f03da) (w 0x16bc2e0892d0da6 0x52624483ff01ce 0x52447b824b0d61 0x147443a86710a12)) (q (w 0xff404885150eba 0x52605d851b07f6 0x14541fa875d0f65 0xd74310424b8a0a) (w 0x223c28d8171097e 0x524282824b0b82 0x99c13b827b07f6 0x2ec1fa851b09ce))))) (q (q (q (q (w 0x115c44184148293 0x106c2f184190df6 0x11ac172829d06d2 0x1c0436988a90fde) (w 0x136426d86e1125a 0x9e4244850d099e 0xfd43ae81490f7a 0x2ec1ff83fd0a2a)) (q (w 0x195a0a4c51d0a36 0x221c29f424b8a36 0x235c13e43fb8122 0x14543ae87bd08af) (w 0x26744cb845688d7 0x224222bc46b080a 0x50a235c5a50a0a 0x139e0d98507121a))) (q (q (w 0x139c22b88cf11a1 0x2ec0a4824b08d6 0x101c476875688af 0x11ae28a87650a1e) (w 0x139e20285031269 0x143426c85a30285 0x92c235849d0a2a 0x11ac28a876509ce)) (q (w 0x52405d84570496 0x2ee28e81490caa 0x123a0a4c41b1105 0x2ec28b424b937a) (w 0x4400688da88af 0x13663ce875688d7 0x1df41a587cf0f56 0x267426c87ce89cf)))) (q (q (q (w 0x13cc4a182ca89b3 0xd1c22f8503893a 0x139c26c86188ad7 0x169628e86ea8b47) (w 0x103415880bb10a9 0x26844ce85a501ea 0x1692158c0bb0b46 0x1e222d7c29b0e9e)) (q (w 0xb2c1d488d1064e 0x13d42ac83830a16 0x2ec26c849110ea 0x16bc27384d70ffe) (w 0xac42d185ae864f 0x1ba40b186968563 0x58e37186b70dce 0x4b40ae8953033e))) (q (q (w 0xb2c38186a7047e 0x127425a84b309ee 0xdbc1c185110a1a 0x13cc26c84df094a) (w 0x20bc19384d70ffe 0x1932096c5af09ce 0x21ea193c49d1142 0xefc2d286e50f4e)) (q (w 0xb2a1d4c2b1078a 0x136609b8131026a 0x1694440849b0751 0xea615883c509b2) (w 0x24e44c482750595 0x168e0e488d489cf 0x4cc46887b90a21 0x12ec22c85a303ea)))))) (q (q (q (q (q (w 0x12543a8849b097e 0x182c3ab829d0572 0xd2c1de83c30f56 0xac41d4877d1342) (w 0xea628d86b08563 0xef64d0873d0ef9 0x25a222cc51d0fe5 0x65c0cd800900ee)) (q (w 0x118623084e6832f 0x12563d5834b09b1 0x20f22d1c34b0c31 0x201c260849b08be) (w 0x239a2d7c9e3097e 0x13b4285851109ea 0x16bc22f8455096a 0x195c28184ba8caf))) (q (q (w 0x1e3c05d82b10e9a 0x22f2281c3bd0b46 0x1f3c3ab834708be 0xd1e1de84950a06) (w 0x1ba40c088e50dcd 0x9d413145038d4e 0xb4c44686408b47 0x14743f983bd09e6)) (q (w 0x2ec20683ed07e2 0x1dca1dec3470b4a 0x2ec20683bd09fa 0x1d3a1dec3470b4a) (w 0xd1419f84590536 0xd161a385a5077a 0xd1e4d083d50b49 0x17021dec51b0dfd)))) (q (q (q (w 0x1e3c3a643d58a36 0xb541a346718efa 0x96234ec3450176 0xd2c45a425983f2) (w 0x125434e80bb0efa 0x207c0ec829c8d3f 0x24520ecc34b079e 0xe6c4b185fb0392)) (q (w 0x207c19885af08aa 0xd1434e84950d3e 0x1a5a0e4c0bb0562 0x221c11f86a702d6) (w 0x12742a1851082d7 0x166c2b1816b0596 0x209c21e88b10276 0x1154346829f0836))) (q (q (w 0x1c2415886d5076a 0x1e9c1c5834110d2 0xc9a0b5c345092a 0xc9e1a2838b0d3a) (w 0xb2c0b6877f0979 0x5722a1c0bb0442 0x7441658023047e 0xb2a011c54712ba)) (q (w 0x67c0b18243047e 0x13dc35381970046 0x150c288850d096e 0x137c252832709e2) (w 0xe2c1a088690e12 0x7640e4816b0f4e 0xac41a2869d092a 0x1162011c69f0176))))) (q (q (q (q (w 0x7262d28197867e 0x76622c8299116d 0x26842d283cf0392 0x1a741a280bb0046) (w 0x26841e785a48047 0xd14177886908b2 0x20ea0e4c0230d3a 0x1bd41a581c90ace)) (q (w 0xac405d877d1342 0xc9e28d80230d3a 0x1f5c19380bb116d 0xd2c0cb433f8a3a) (w 0xd141e7833f032f 0x18d219fc3270d3a 0x8c193871f07a6 0xd0619f84d9068a))) (q (q (w 0x1d9c17c830d10f5 0x169426c81c90682 0xac405d8327067e 0xc36011869d068a) (w 0xc9e1b480e70ee9 0x19c428684f70d4e 0xa74320838b053e 0xe6c41c87d90936)) (q (w 0x169426c86d502d6 0xed415880bb0efa 0x8c16f869d068a 0x161c3f8416b861a) (w 0x143424e827107aa 0xcfe4d084f70a12 0xcfc04883270751 0xd2c199829f0836)))) (q (q (q (w 0x3c02a804f00a6 0xf3c0e482f91342 0xa6c14b838b0712 0xd141da82b10176) (w 0x5ac186802305be 0xac628e86548393 0x5ac186c0bb0821 0x5ac34e8196864f)) (q (w 0x1eac22c41978392 0x65c19387d907e2 0x1a74011816b0392 0x147431e4023868a) (w 0xd3c1a685a482d7 0xf3c0ec41978046 0x268405d8197068e 0xb4c32041c98b4a))) (q (q (w 0x13f41f8875709e6 0x16940e4840d133a 0x65c22b84f51342 0x8fc0b141c98176) (w 0x1a9c16584df1072 0x7bc0cf89b10efa 0x12fc25d817103e2 0x13d427b802309fe)) (q (w 0x724252819708ae 0x250c338851082c7 0x20a425f81f10596 0x65c0b1840d0efa) (w 0x7660e480230176 0x195c111812d0725 0x13ec165829d09e6 0x76424e849b0a02)))))))) (q (q (q (q (q (q (q (w 0x10343be88290ad6 0x65c22b802302c6 0x4b60e484950176 0x8fc01587bb0a05) (w 0x7bc25a8597033e 0xa7c36a85af1162 0x126c16586411102 0x65c27b8489093a)) (q (w 0x125427a841b0176 0x20a422b812d076a 0x21ec0e480230efa 0x4b40e481970efa) (w 0x8e05d81970822 0x115447483cd0c45 0x12ec10f88190efa 0xe243ec87570e36))) (q (q (w 0x4b416a802309fe 0x65c22b81c9092a 0xae36380238176 0xb34244884d0b2d) (w 0x4b620c82a70b86 0x6040cf81ef0c31 0x10cc2dc85f712ea 0x58e20c802b0b4a)) (q (w 0x147c4ee836d07cd 0x5f424785cf0ba6 0x17dc4ba811b0306 0xb942df85b90b4e) (w 0xdb4103857e8237 0x60c0be824a832f 0x95c2b483e48393 0x172c29a85a703b3)))) (q (q (q (w 0x65c0e489750b9a 0xdfc263421f85ca 0xd9c2e385c90f16 0x147c0e4866512ea) (w 0x1c1c10f80eb01d2 0xa1c15182ab0236 0x1694252842502c6 0x178a08dc4190056)) (q (w 0x1e2c1ef84d506fe 0x7620b1c46f0b8e 0x65a075c0eb0306 0x58c1f040e981d2) (w 0x17a42c1836707ce 0xa8c07580e90a52 0x1c1c21a8433003a 0x14d42f885a70e0a))) (q (q (w 0x11bc2e685c70b96 0x12ec22284eb0236 0x220417e849b097e 0xed420c812d0daa) (w 0x1df426f84d90b4a 0x1ba401582e50dc6 0xc2c38e401d8dce 0x13d443484911186)) (q (w 0x13642d2877d003a 0x22ac27584e6803b 0x16943be84910e6a 0x12ec275846081d3) (w 0x170a075c5a50efa 0x220436a802b076a 0x1ba407584890936 0x1b9c00e86a701d2))))) (q (q (q (q (w 0x7626c85a50efa 0x1cd424d88810291 0x8c00e84551072 0x7626c85a50efa) (w 0xa7c15388c10dcd 0xcdc1da83690ec2 0xb943be83bf0daa 0xd5443486e904aa)) (q (w 0xac2d284d9003a 0x18641aa88690836 0x7626c801d0b4a 0x4ec19082270869) (w 0xae0e881cf00ca 0x163421a895f0641 0x25d42e385cb0be2 0x1f8c1de40e98832))) (q (q (w 0xb9407440eb803a 0x8c3f1883081d3 0x5e4015411b803a 0xae172841901d2) (w 0x7428d87e30df5 0x13d401580ea81d3 0xd444b3811b066e 0x1fe4436402b803a)) (q (w 0x58e00e840b0176 0x1ce40c1c51b0c7d 0x58c01580e908aa 0xd444b384bd088a) (w 0xa9c074402b803a 0xda417288830ec2 0x3ac27b80910836 0x4dc3aa87bd0fba)))) (q (q (q (w 0xed4011883107aa 0x741a8840b066e 0x2644300837882c7 0x1f8c21788750fca) (w 0x24f41fd89310cc2 0x7b40b183c5079e 0x8c01584b903d2 0xd442058337076a)) (q (w 0x10b43f1402b803a 0x58e00e83510056 0x1f7425980230291 0xd44015842d0922) (w 0x170c3bc4149803a 0x58c3ee814901d2 0x1224248811b01d6 0xd441da802b085a))) (q (q (w 0x146c310402b803a 0x3ae00e835d079e 0x259a08dc7ef0039 0x526098813503ea) (w 0xac0a480eb0235 0x60a015c01d06ba 0x3ae00e83cf07a2 0x46e015830d0039)) (q (w 0xa743ee82db1105 0x5241f8811a8293 0x1eac075801d0046 0x4b43bc411b8056) (w 0x182c14883c301d2 0x1eac1de841b0236 0x3ac01583b509ea 0x46e0118831003a)))))) (q (q (q (q (q (w 0x2144096c3e907c1 0xda42c984890b42 0x1de417282cd0b86 0x741da87dd01d2) (w 0x3a61de80231062 0x4dc098813507a9 0x60e1f888a882c7 0x21a4074841b0291)) (q (w 0x8c08d81630306 0x1f8c011c01d01d6 0x126c43d40e9803a 0xac01187ab01d2) (w 0x26841ec816a8047 0x103c00ec023003a 0xac2011c5a50176 0x8e2d2802307ea))) (q (q (w 0xdc2015c74702f5 0x21241f140e99282 0x3ae0fc80df0996 0x2ec3be81630055) (w 0xe7208dc023003a 0x18d208ac3e7022a 0x4c4015811b0492 0x526011801d0176)) (q (w 0x2ec20783f511b1 0x12f200ec023003a 0x91c165849d03e2 0x18640a4811b0046) (w 0x94a05dc01d0c6a 0x228c24e88a109ae 0x193431a80bb08be 0x46c011801d0c32)))) (q (q (q (w 0xc24406401d8292 0x914318402388fe 0x46e0f489008177 0x5261b488410a99) (w 0x58e41582cf0875 0x1a4c25781530f91 0x5240dc848908ee 0x14c42ff878b082e)) (q (w 0x20c30a416b8a26 0x1ed2041c1d5039e 0x22fc23882670912 0x1b2c402808302f2) (w 0x211c2fe85f70d46 0x1bbc34940838d9e 0x20c0bdc13b02a6 0x105c19b86d102d6))) (q (q (w 0x17fc29786a301ce 0x76c2274083908e 0x12ac268821905fe 0xf9c26681df095e) (w 0xda441f84890a9a 0x14c4041819f0292 0x144c07385a70f16 0x1b24351872d0bfe)) (q (w 0x1b4c368865f0d66 0x20e20b8337108e 0x12240b5c1e1095d 0x1b4428981490a62) (w 0x101c20b8337108e 0x14541ff83fd0d8a 0x75c46688d68307 0x1434442827704e2))))) (q (q (q (q (w 0x14c424484cf095e 0xda428981490a9a 0x60c33e841b031e 0x1b2c28a84170106) (w 0x211c1fe86c50da2 0x20e203833707fe 0x58c16b80f908d1 0x20e1ff83fd0106)) (q (w 0x12ac24484190291 0x145436785130a62 0xcdc42383fd0d8a 0x20c3668447080e) (w 0x5261ff86d30da2 0x14540a485f90045 0x1b342238337108e 0xffc36986d10106))) (q (q (w 0x138a041c083083a 0x145420a83b51082 0x12ac24485ff0bde 0x52622385130a62) (w 0x60e1ff83f50c91 0x5261ff86d30292 0x176a0cbc0c30241 0x15e404984e50432)) (q (w 0x18c40cb8693017e 0x11d4254848b05d6 0x63c09186cf08e2 0x1b240bc818d030e) (w 0x1b4c365865f0d66 0x7942fe85f70bde 0x5ec483841703c6 0xff436285ff0a5e)))) (q (q (q (w 0xffc0f0867d0d12 0x9fc12b409383ae 0x5e404986a301ce 0x78433e817b039e) (w 0x17fc29781d70d8a 0xffc1fe85fd0e92 0x24e1ff81490d9a 0x105414883f500c5)) (q (w 0x943fe80430582 0x5cc220808d011e 0xff4041817502ce 0x12242ac412387fe) (w 0x5262898531095e 0x24c09186610a2a 0xffc42386d10106 0x36c32c84148247))) (q (q (w 0x5ee02e808f006a 0x1b2c09187e70c92 0xffc36683ff0106 0x6ac28a89028247) (w 0x5b40a48661035e 0x20c04985150246 0x1cbc1ff86d1108e 0x211c36986d10126)) (q (w 0x1b12049c08307fe 0x48e1ff83fd06d2 0x39438c837f0b75 0x163c2be851f106e) (w 0x2f41638591067a 0xed41cc83970172 0x18c4119841505fa 0x60c091872d0b32))))))) (q (q (q (q (q (q (w 0x197c35986c90126 0x1b4c36286d10d96 0x20c1ff884707fa 0x20c1ff86148107) (w 0x80c00e85788107 0x1a4c091c0bf0127 0x20c1fe86c50176 0x213a0a4c3ff0d46)) (q (w 0x61c33e41838312 0x1bbc0fc899504be 0x7dc34980bf0af2 0x15142b18515048a) (w 0x65e1ff83fd0d8a 0x18c40cb827503ed 0x524041801d07fe 0x105c09d8790832f))) (q (q (w 0x10f20dcc43b0882 0x1bbc263813b082e 0x166c2c985630bc2 0x2fc0dc829f073a) (w 0x9142798693099e 0xff4362836907b2 0x20c1ff863107fe 0x16641ce4197832e)) (q (w 0x72613a88e28373 0x11743ab88330cc2 0xffc365851508b6 0x7660cb81490106) (w 0x23ba0edc01d0e59 0x7dc31841df8a2a 0x65c04184ed03be 0x7620a4c14907fe)))) (q (q (q (w 0x5240418631048e 0x179c26a419787fe 0xe741be82ad000e 0x17842cc81fb115e) (w 0x1cb42a682050b42 0x106400e85790bfa 0x2fc0cb86cd06d2 0x1b1432f86b30d26)) (q (w 0x1b3c04184df07fa 0x20c05d83ff0292 0x8dc2e8400787fe 0x105419b89488107) (w 0x1ac39680bb8b1a 0x67c3f180830293 0x145414988ff09ba 0x4d4099801d07fa))) (q (q (w 0x20ac05d40838836 0x225c234806b0e5a 0xa7441988ff0716 0x106c1ff800707fa) (w 0x17cc0d784a10a1a 0x143c099812f026a 0x17f205dc2750a2a 0x7405d41978a5a)) (q (w 0x76603581168177 0xf9c08b831d0739 0x78e20e891e83bf 0x12fa0f2c4f90909) (w 0xbc04641e9869e 0x24144d341f780e2 0x7bc2e281f70e82 0x46c0ba887c83ef))))) (q (q (q (q (w 0x130436c88ff03ee 0x14544db411b83de 0x192a08dc64b0236 0x1b5208dc11b04ee) (w 0x18cc048811b06ba 0x23c07f82328237 0x24140cc802f016e 0x14fc3cc82210436)) (q (w 0xd740bd84c102ea 0x1b644db851500ce 0x192c31980910236 0x134343853e816f) (w 0x164047808b0066 0x43c20280dc809b 0x46e017807f0042 0x17c11980ff0f31))) (q (q (w 0xbc08d808902f7 0x46e056851504de 0x46c482817b020d 0x1b6428a8633015a) (w 0x24405b82a904de 0x192c36a89b706ba 0x41c03e80dc816f 0x192c0488277024a)) (q (w 0x10144f2873880fb 0x145403e807a8237 0x192c3198741014e 0xfcc4f2407d936e) (w 0x101c4d289e682f7 0x41c084826f0cb2 0x49406e41998db2 0x49632c8105006a)))) (q (q (q (w 0x2ac29f89a51249 0x277c28a8199024a 0x1b6408d807d0122 0x1d0405389b707fe) (w 0x1a52092c64b0c66 0x9042ba84410ff6 0xd64160817502ce 0x42c119853f04ce)) (q (w 0x29c0bd86d90156 0xd412e80dc8157 0x740558659020a 0x46c04889df07fe) (w 0x192c3198741014e 0x1ac36f81e10db2 0x26dc00381250cfe 0x101c0b740ab816e))) (q (q (w 0x1f409280ab0212 0x1d0405389df0236 0x2dc32580910db2 0x1f631989b707fe) (w 0x664203899f0099 0x18cc28a80b70212 0x244325856500b2 0x7ac4cf40ab936e)) (q (w 0x2b4494853f009a 0x1f42b280ab015e 0x192c04880b70db2 0x1364db86330a2a) (w 0x1f649480d90829 0x1b643258633015e 0x98c0d1899e8157 0x23c03880ab0206)))))) (q (q (q (q (q (w 0x145404880b70112 0x134017800b136e 0x192c31980af1252 0x40411940ab8db2) (w 0x2bc49480ab00be 0x2ae319864b0db2 0x1b6c08581451001 0x23422081e1080e)) (q (w 0x1a540b681750cfe 0x31c29f832d0a4a 0x1e6401380290042 0x2ac4ef811b01ba) (w 0x1c319804d005e 0x1b7c36c89b70a2a 0x192c048801d016e 0x79422086f6809b))) (q (q (w 0xc84222848902f2 0x162c25884af0382 0x45c29e85310eb6 0x43a055c1e100d6) (w 0x24ac196808504de 0xa401080ab033e 0x258406e80b5004e 0x1b7c36c83370812)) (q (w 0x1c07780df003a 0xbc4db83ff016e 0x192c02689050c66 0x9cc4cf40858122) (w 0x224047810f00e2 0x1b64042823300be 0x2414319802f016e 0x216048864b009a)))) (q (q (q (w 0x3fc06e80210111 0x26dc04289a3080e 0x1344828633005e 0x1f2042c0910c96) (w 0x18cc04280af01f6 0x1b5432586d9009a 0x1f61058262809b 0x2162ea86590c05)) (q (w 0x422026c04d0c2d 0xa416e40ab814e 0x2ce1c780b2816f 0x3660e88947039d) (w 0x1d5c07dc3d71049 0x7429b40ff9392 0x25d426283e68207 0x17744c4410585ca))) (q (q (w 0x11ca08dc4f704e2 0x49628987bb05ca 0xcca0bdc1cb11fd 0x14412f41998d0a) (w 0x9bc47c405184c2 0xda44b941cb84e6 0x7de349869b03cb 0x86e2d485630505)) (q (w 0xcc419982d10fb1 0x89e28a89b4843f 0x13211bc01d0bf9 0x1cb42d0859903ba) (w 0xfa4125c01d0bfa 0x27244d883c7076a 0x80c409425387fe 0x976120860684af))))) (q (q (w 0x1afa141c4f505f1 0xaa6144828d08de 0x19e20b4c169010d 0xfd420842ab883a) (w 0x7440b287288563 0x17744d94165831e 0x23340f142c78a1a 0x63c0f5807500da)) (w 0x3b408341e382ca 0xf441eb88b2859b 0x5b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,131956496654414),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,98967590600848),(14,129),(17,9224435015574619824334),(21,1085492869623169240),(24,7969898747490334834823),(29,435807790716392134604403884166),(35,792727552393306248),(38,1753174),(40,75566497648920365718945964),(51,123160269013145),(52,8670987650768647307402),(62,619038935351226215125556199578),(65,1502020750191590029545844966947555780362654906671808462927),(66,8892357587953001930905),(72,14362820694),(73,3959873558),(82,64383048328715367900954771),(84,15089945614031377539106),(85,8117274542246364078220),(89,995394484165582994),(91,70125667467947568205463687),(93,594281949319469244604204146861),(96,14462634693044599930886),(102,69521167570066619963170950),(103,972895730905047175),(108,8486322025807343861928),(113,70370489188366),(116,69521425955103986492752072),(117,806229553235853394),(121,12483526811),(122,1026944424327389391),(124,15503999145),(125,1013431975439179921),(126,13208332681419566997542),(127,1026944424998019217),(129,413),(130,109420552303951541581463578),(138,104584701361470093469990927),(141,129754922918058),(142,24830951459),(144,8412557571358731739286),(145,5838954551),(146,576520133112619050),(147,124804368777350),(148,7674777866107433869448),(149,95117554827398),(150,190230343336010),(156,194620672491619),(158,584374197137547170310356443276),(160,13208413748962376736809),(161,98967590600860),(163,10846928735012546469894),(164,4746653367682757047740609524785199),(168,6863013050369096958087),(171,103915124400186),(172,69823804979453883109982342),(173,8486326530506415587462),(174,1035927981128999046),(175,1035927981531652230),(177,8560329705974331482318),(178,1058448728514699406),(180,6494015114101740650636),(181,13577380161132188794927),(183,72543223806133316550246540),(189,75564800543955937297490063),(191,1080962878159519856),(193,1058442131310518414),(194,247605539200129040543652315146),(200,1058442681200550027),(201,1441222257086529583),(202,9150670557277918281902),(203,70376529477682),(204,67103057766500569101770919),(205,1053944578930204810),(206,203416228519986),(207,1425454),(208,69822365957758154433585297),(210,614091105900292574227858055366),(216,936852637952909448),(220,1932092074401251350),(221,1008909131405549702),(223,936828446481719311),(226,1414189110826254383),(228,1126020866880528557),(229,68915745429563624255717533),(236,1288072927291588630),(237,428),(238,1558433493733277783),(239,856757880894989669439354650646),(241,1058448728514699409),(242,1558304300781395994),(244,1085497266461343889),(251,104580717400733504317603866),(253,190222692925451),(256,68917073752784361059696785),(260,11289668611578937106450),(261,1026919682966642856),(263,71032878404550149320876171),(264,1049464069583937707),(265,102266662445202),(266,1630361895893065770),(269,190771106373687),(270,137453718905011),(271,68916963067817418620002446),(275,9261292469422830854289),(276,1126036262123962580),(280,7969745625102869921927),(281,8412728728487953268889),(282,576490992228941846),(283,416),(293,14362050648),(297,1026944423991386257),(298,1085492868750647441),(299,576493191587774490),(300,1414228693244788762),(302,12282306704),(308,1360130521396797482),(310,127558584156326),(320,71032620078056829302931594),(321,138002401157258),(327,14499591248083033849922),(336,247614305093061503154592694290),(340,199027308986435),(341,75566534731567944361689226),(343,12027736546106405347334),(344,123709957996701),(346,1040453574210543817),(349,1504246261309030447),(350,954862089062776981),(355,75566091964666482544525482),(357,123157383315624),(358,6936818031166705787020),(362,1085489570551292105),(365,9150643531831796506777),(374,262466865186225991416331452422),(378,8670969628123867521163),(384,12483526683),(385,1504253408134668358),(386,8191327264457341853834),(387,1630361895557636173),(394,74962440801695692559442092),(406,8412557569709665730702),(420,1040450275608486038),(429,1026919682631073959),(432,1080987070167130256),(444,1035926881885814886),(450,16443400338),(454,70376865202264),(471,569517707998579934009062768787),(484,136903627759817),(494,5030592245946530158944270576828599),(503,68917073752784910815568017),(525,1917155),(526,1884387),(527,1126029664449683595),(529,2454431560583041301546289728946210),(543,576517383058546767),(549,1080994218401956011),(550,999913480377688079),(552,8634076139426088599690),(553,1396172513293557807),(562,1080992019110232232),(563,1117020816129196200),(565,8412526041763293757582),(572,130305752514731),(573,576527280341049432),(577,1062978720112394410),(591,8892262983769162653838),(593,1080994218401956012),(622,136355885252788),(649,3473536),(655,14351864145614343323654),(656,69521425946094037854437510),(657,14499438098204019736582),(658,8412557569709061038095),(659,14942159955973048975366),(660,15089733908562725388294),(661,15089887040847405711394),(663,3449143),(664,3481969),(665,3514655),(666,3547451),(667,3383424),(668,4722830383870988599310),(669,157786093314074),(671,963869287847886934),(672,2351232),(674,3539072),(676,1818811),(677,3285287),(678,70376529608786),(679,70376529518642),(680,70730646958638296440635439),(681,130302598029450),(682,3547439),(684,16779149493),(685,83568722632727),(686,1666390692912095282),(687,1504245711217672239),(689,3547447),(694,1126029114626760843),(695,13208413754460539248710),(696,1035908187906162790),(699,3547457),(701,2028448957264014187361744988487686),(702,3187015),(704,9224457533572756652236),(705,15052993570294320398402),(706,1126034063167815853),(707,1085494518957400233),(708,1040432130981970062),(709,3481935),(710,3514703),(714,3449175),(716,3514711),(720,3416411),(721,1126002722791047322),(723,3514715),(726,6494033123002691993736),(728,576493741612089370),(729,33853944681719847509622818),(734,3481959),(736,1116991675178483832),(738,9224218816400803995787),(744,127008761258150),(747,1053922586415644778),(750,1126034609567867050),(751,127008761110697),(752,3416435),(757,999913480378728519),(759,3449209),(760,3449191),(761,1067478468093370536),(762,4722758341122505392198),(763,3416427),(767,3440768),(770,1026919683100868776),(773,74962293182703809685225672),(774,9224435015574619922637),(787,83572682735750),(788,188030850195478),(800,8634076139976448901318),(801,1044962122311327951),(812,1026944424931295389),(813,819735405792378934),(814,837749804301860922),(816,927840490828922958),(817,74962256293718160435437736),(818,14315123807345938333762),(820,123155101335686),(823,9224471047120954818764),(825,16617114724944771795730637837180223498),(827,1013431975707648145),(828,75566534713553545852207242),(832,1414228696466153519),(833,190221686292539),(836,1040428282691068039),(837,1085463728873414798),(839,102266795638811),(850,1085494517682217105),(853,126456320278555),(887,170430141227046),(898,196819561537603),(899,196819561537571),(900,125359158403281),(901,1117019166458388585),(902,8670969627573977489550),(903,15033909275),(904,1026940026482163865),(905,1121528264047395029),(906,576519583088295974),(907,100617260703894),(909,125359158263965),(912,68916963049800271264268430),(913,576522881690370096),(914,1026937277300465809),(915,3547423),(916,1058448728514674830),(917,11142297321521979711530),(918,3506304),(920,11142315338119512449038),(921,132506722082992),(923,8523422700980246069390),(924,1026944424662892697),(925,1044962122311065775),(927,1540287703248658454),(929,2744448),(930,4722830401465389539342),(932,3416379),(933,122060220260487),(935,125359426830543),(937,125359426756761),(938,132506923532469),(939,125359426871496),(940,1040432131049119914),(941,3481903),(942,16779092188),(943,4722830383871055749134),(945,1040432131183337622),(947,569519521350406864456052703371),(948,68914564689311472878231689),(949,1058448728581857446),(950,7674750842310646415500),(952,1414163272303042586),(953,16779059407),(955,999913480378474635),(957,576519582752784426),(960,13208413754460270542886),(961,128657893679203),(962,999917329071677587),(963,8892371093803075444872),(964,1126029113016426669),(965,3449203),(966,1126032412759138461),(969,69521425950597084236365958),(970,7969930299079226892424),(971,1085468127255675049),(972,137451504312474),(973,14228807835),(975,11142315338119445266446),(976,1053944579265749130),(977,132505110683753),(978,170428262178838),(979,1085492868750647503),(980,1126029114626662539),(981,16175112400),(982,13355929156954645553199),(983,96218408665131),(984,137453718380605),(987,1666385743700254775),(988,136355885293748),(989,3481963),(990,137454792966325),(991,9224214306203972616334),(992,8486322025257252274310),(993,9187505493132355272908),(994,968367938397724810),(995,8265145765398272155791),(997,67103352950441143818174599),(998,108208048433055081740124230),(1000,131951059410991),(1001,69521425950599287017750662),(1002,14228807815),(1005,74962293209726508034818248),(1006,1026944424662982860),(1007,851282596235452572),(1008,918831641232777354),(1011,16644415640),(1012,14832787602),(1013,1121531012692148424),(1014,1085491219147604166),(1015,1085492869623087313),(1018,123709958062285),(1019,123709958095049),(1022,977398780709625990),(1023,136905573990569),(1025,247613398214211335395356065798),(1026,127007620407462),(1028,188022327369750),(1029,999913480378343563),(1030,9224435015574619799756),(1031,65289816381322892860866696),(1032,1040450275608510671),(1034,13577744960948678787176),(1035,999917878962176135),(1037,8191286724913869807751),(1038,69521425977624183921295560),(1039,69521425946094587946287304),(1040,999917878961627271),(1041,13208413754460270772294),(1046,8523413693231168815209),(1050,7969961800084342595720),(1055,70374918905882),(1057,1288072928097067030),(1058,138003810582744),(1061,8191322759208446902418),(1064,1126036262123962585),(1065,190221015138363),(1066,999917878962192582),(1067,1085494518957547718),(1068,15772401851),(1069,129757137567931),(1070,9224489058769745641677),(1071,132506990485703),(1072,132506990485680),(1073,8191327264457341984921),(1074,103916064104594),(1075,9224214310052061986962),(1076,1085496718115152076),(1077,842269349196734606),(1079,1558304300445851707),(1080,1558304300781396027),(1081,824254950418817166),(1083,1085492869623152855),(1084,1026944424931434711),(1086,1026919682631098536),(1087,1126036811879882940),(1090,129207381745837),(1091,136903963140277),(1092,9224218816401273946282),(1093,129207381631133),(1094,1925342),(1097,594280738806801738289658585130),(1098,1085463728604979342),(1100,1013428677844304070),(1101,1013431976379154585),(1102,1504311682318065711),(1103,8670969628123868012742),(1106,13355924648406880313355),(1107,1040449725315375251),(1108,1126036262459506893),(1110,576504187979350030),(1112,188022394642502),(1113,9150643531831796465864),(1116,1013431976714690705),(1117,235851150450710),(1119,576493741612023834),(1122,137453718962357),(1123,70374650470422),(1124,990895282651816076),(1125,8597218666330316988586),(1126,1040428282691272873),(1129,96218677100583),(1130,128658364219558),(1131,68916999808162835327156380),(1134,1040455773166624934),(1135,1666395639640449079),(1136,68917073752787660064809117),(1141,1035947225669755014),(1144,1126029114627170474),(1145,1540279456911474743),(1146,1008920677552586888),(1148,8412526042313250930856),(1149,56826413423925238221193362),(1150,842269349062525062),(1151,9224218816400871252138),(1152,9224218816400871252141),(1156,1126003273486483626),(1157,128655344132265),(1159,842273197957423274),(1160,129207784300717),(1161,963883583378350231),(1163,96768432914478),(1164,1504261104783188038),(1165,1504261104783187982),(1166,1504311682250915854),(1167,8670987641421523443850),(1168,8191327264458281238674),(1169,4722848401019082498074),(1171,9224430507025579335855),(1172,1026944424327389329),(1173,96768768532615),(1177,7969898747490334834833),(1179,96768768688143),(1181,231453774987314),(1183,1067475719784120493),(1186,9187528014429429596364),(1188,100953940049993599566864398),(1189,1612347497450889254),(1190,1117024664621293736),(1191,1080981022584717456),(1192,190221350682650),(1193,96768768655499),(1194,941344690761965702),(1195,75565981140078054104793232),(1196,8117274542246028517515),(1197,8412728729587934691532),(1198,8744810635517526139046),(1202,137454725931214),(1203,16175112368),(1205,4503209977636267161068575451136026),(1206,9150666051479267508390),(1207,1008906933389033625),(1208,1540354232225038358),(1211,10470252679),(1212,596756015861439356207826583692),(1213,203417436569687),(1214,4624936612328326437093035213947016),(1215,71335294353921087464898728),(1216,124806650757288),(1217,1085490120508268717),(1218,66498631664601462463430801),(1219,1058449279075877039),(1220,134156257820859),(1221,1062978719843836074),(1222,1126002723126591549),(1223,98967590600856),(1224,1053941280395296874),(1228,137453718904989),(1229,123159127121935),(1235,9224218816401206624403),(1236,990887036314665105),(1237,1085481323140030609),(1238,1914089222441812010),(1239,932341891634380939),(1241,8228094636420958159018),(1242,8412728729584041926801),(1244,132506923532405),(1245,15975673097578116210731),(1247,8412728726838752960665),(1248,8412719704244858716314),(1249,1085496718316142761),(1251,224307486441571),(1254,8412728728488490205329),(1255,75264672202551208669552785),(1256,576493741612130330),(1260,9187505493132355174557),(1264,12483518599),(1266,8117490716677812420753),(1268,166029410197518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee44289830175 0x1f0a16ec7830dcd 0x722175c6590cee 0x6120e4c3f109ee) (w 0x3bc4ac4185891a 0x1862184c64d0c32 0x63c4c54087810e 0x9660bc82588617)) (q (w 0xd641a686cb0539 0x104416a8756861b 0xc761a587ab0e9e 0x112c2518133121d) (w 0xcf621685f2864f 0xc3219fc4f9124d 0x2c066430d86a6 0xc761ff831c819b))) (q (q (w 0x207a1a0c7ab0fb5 0x13d42c043458ece 0x28e05183ae868f 0xb6a1a8c3fd12b5) (w 0xff410042db87b2 0xd5621789ce8403 0x74201dc12f0075 0x146423d41d1831e)) (q (w 0x28e04d80a286cf 0xea163c4f7058d 0xa7c1ce403b83ce 0xa044b2801086e3) (w 0x1d1436f42818a2a 0x1ea40b2438b8df2 0xe6610e8604871f 0xa021c7c38f123d)))) (q (q (q (w 0x84425d439b8ffe 0x23c42498023097e 0x3cc022810e8423 0x24fc42d40f381ee) (w 0x39c351439d84ea 0xebe2c285088753 0xbea1dec04b01ed 0x3c03c43bf809e)) (q (w 0x8441a340798016 0xf0e38888348423 0x121a079c0f30215 0x1d8a19ec47f067a) (w 0x105c20e84cd03f2 0xf4e13b8622879f 0x42c13083910579 0xf560bc8124857b))) (q (q (w 0xbae4ec835905d5 0xfba166c0a70599 0xf7e33b83510fba 0xf8e16b84b908c9) (w 0x6ac0d788450a1d 0xb5c3f5894c87cb 0x251216bc135025e 0xf941f883ed026a)) (q (w 0x1c320864887df 0xfce1f283f107ea 0xf841fdc5a1046d 0xf8c1f9840b85ca) (w 0xfbc3ab82d308be 0x4d41f2812f07d2 0x7441f412f86d2 0xfd4097865287c7))))) (q (q (q (q (w 0x13b44c4412f87ca 0xb4c09788990122 0x6bc1f681350eae 0x21fa097c3e50356) (w 0x6ac0d7812f09ea 0xda41018196825f 0x133c1f283f50c8a 0x65e00e812f09e6)) (q (w 0x9141f283f50c45 0xda40754197832e 0x68c323826304be 0x13f426783f507d2) (w 0x6ac1f2812f09e6 0x104a075c04d032e 0xff442a8757059e 0xf941f6813501d6))) (q (q (w 0x4be153856e81d7 0x192a0cbc22301b9 0x191a0d1c01d107e 0x68c06f80e704c6) (w 0x10c03181b1034e 0xfd41f483fd0a2a 0x1f20d1c40707e2 0x39c32387991382)) (q (w 0x1f60b6851501be 0x69e1f4853b022d 0x2c00781e700f5 0x6c60cb880f0286) (w 0x192c0d880b5034d 0x23c03e816d00ca 0xfd41fe83ff0346 0xa54202840707da)))) (q (q (q (w 0x203c11e80d080fb 0x1f84004800f0022 0x224046816d035a 0xfb41fa83fd00fa) (w 0xa54202840707e2 0x68e327875680fb 0xfd430483f500fa 0x68e1fa81a280fb)) (q (w 0x1f41fa8609006a 0x191203ec3f50c46 0x1e2c0a188df0482 0x133c323801d0bfe) (w 0xff404886230a1a 0x1434112851500fa 0x194a0a1c51500fa 0x69e39685a710e2))) (q (q (w 0x169c0d381e50d59 0x126424e80070e5a 0x1f428a850f0286 0xff40488301003a) (w 0x1e2411e827c8287 0x27441f3864505be 0x1cb42d381a706d2 0x99c28a86230c8e)) (q (w 0x741fe80910286 0x50e1ff86490602 0x69e032806b122d 0x8ca0d6c9290465) (w 0x4ec22041b186ba 0x1dc43d888de8447 0x263a13ec5e10e92 0x278401d43e59332)))))) (q (q (q (q (q (w 0x67c43983e51352 0x45c032806b0c0e 0x18ac00e854101ce 0x1f41ff85150c62) (w 0x4e42a6403b8286 0xfac1bf837b087e 0x147c29385ab0b6a 0xf9c34182e105ce)) (q (w 0xda40ed85a710de 0x1894317801d01ce 0xec05e80b90c62 0xee1fe809107fe) (w 0x24401d855b0125 0x4a01dc62d07fa 0x6d403080dd0066 0x42c087800f0132))) (q (q (w 0x1ee414b80af01e6 0x17c0d6406189ba 0x1f43ae810f12ae 0x42e0a1803b0a2a) (w 0x14320d6c7431291 0x1f43ae850f00c2 0x1860a1803b0a2a 0x183a0dac0e704f9)) (q (w 0x24428a81b50482 0x8dc01d807d0c22 0xec3ae81b107fa 0x6d628a807d1152) (w 0x55c07381e51321 0x16840da86610502 0x18413d83ff046e 0x6d61fe80910286)))) (q (q (q (w 0x11020f2c1750881 0x3740ba81671226 0x201213ec293015e 0xffc13e88b302ce) (w 0x1d7416d841507fa 0x50c01d807d0a2a 0xcc4a788b287cb 0x1f43ae83ff05b2)) (q (w 0x2741ba43ed8a2a 0x2bc06e839306eb 0x1884223861c87df 0xfbc494861f0956) (w 0x107401184890a0a 0x105419b83ed07ca 0x1f43ae83ff05b6 0x1840a1803b0a2a))) (q (q (w 0x742898531036a 0x1c5c0fb402387fa 0x4221f2c0b5017e 0x25e109809f012e) (w 0x1c5c05f868f07c9 0xed404b88c7016a 0x19bc1888317082a 0x1f41ff84dd0452)) (q (w 0x6d400e81430a2a 0xff404882370b42 0x1ac0d640978046 0xcdc48580f9033e) (w 0x106c04b83d1082a 0xec03e83fd0046 0x8e0da8007003a 0x26444b6812f0ae1))))) (q (q (q (q (w 0x4c006898102fe 0x1704140835b0022 0x1c2ff85f10046 0xffc030827b036a) (w 0x24428a807d0eba 0x8e00e814307fa 0x2b428684db0215 0x1f428a813304f2)) (q (w 0xa02030c1430076 0xffc3f784a30492 0x105428783110eba 0x143426b803b07b2) (w 0x184011851500fa 0x69c0b18948812f 0x106c396858d05ae 0x222c07581a9000e))) (q (q (w 0x143418880970f1a 0xff41ff85150a1e 0xf6420a8337003a 0xec03e80610046) (w 0xe6c25140978286 0x52075c5050622 0x3ac28483550492 0xf6420a851507fe)) (q (w 0xec03e80610046 0x3ae0a1809704f6 0x3426b803907dd 0x9243f7835d06ae) (w 0x14543ae83fd01d6 0x18401183d9082a 0x25c13d803b00fa 0x55c12f40238286)))) (q (q (q (w 0x1d7446b839910fa 0x26ca01dc24f0a2a 0x96c15e40618486 0x14544ab40978ffe) (w 0x2734011827700fa 0x25c13080ed0162 0x1d74124827700c2 0xec3ff84d70a2a)) (q (w 0x18603e8023110e 0x221c01d82490c45 0x186030807d0046 0x145427783d30a19) (w 0x1841ec802300fa 0x25e0f689c280c3 0x49c025825d10cd 0x23340b88441004a))) (q (q (w 0x59420e80790296 0x14540c781e3071e 0x12c1e9826280f3 0x1ec01281e48163) (w 0x1074119814f0162 0xb7c2428487092e 0x1d741918325066e 0x76c2c6851500fa)) (q (w 0x8c003807900ca 0x5d4136402587fe 0x3ae004814d00d2 0x2c422288150465) (w 0x122424b814f0882 0x13c3d48485083a 0x9414f80eb00f6 0x1e428a807d0eba))))))) (q (q (q (q (q (q (w 0x14dc2ec83ff0046 0xb3c20a4025803a 0x1f41ff82c10ffa 0x53c0f240b187fa) (w 0xd6401b808881d7 0x5bc19b816a806f 0x12413182770c12 0x1a424384890ada)) (q (w 0x2c4075841d0902 0xffc03c819f0a2a 0x9400e85370bb2 0x2c603e80230076) (w 0x12ac222889d0881 0x67430b40eb803a 0x1c5c0b681f9011a 0xcdc1fe801f0052))) (q (q (w 0x12b404687d0803f 0x1104222817102ee 0x12240758337003e 0x1c28a82f7090a) (w 0x163411b85e1003a 0x107420b814d03b6 0x261ff800900d2 0x2414882971165)) (q (w 0x14543ae80250162 0x1f401d8079033e 0x14dc2ec83ff0046 0x219a004c061003a) (w 0x5a200fc00b12ee 0xcdc25780eb03ae 0x1074244860902de 0x114025856d083e)))) (q (q (q (w 0x76c2c6886701e2 0x9dc00e85370bb2 0x67c28a8009058e 0x1c03e803b00f2) (w 0x5ba012c3ff0046 0x121428283930812 0x145414b82f700c6 0x8c13b807d07fe)) (q (w 0x22cc2a980368053 0x28430480290452 0x145403e875d012a 0x8c13b806100f2) (w 0x672014c3ff001e 0x105c014826503f2 0x94007806900f6 0x1341638277003e))) (q (q (w 0x8dc2f085150012 0x8c03e803b00f2 0x1952004c3fd07fe 0xcdc494838b04fa) (w 0xb6c30f8033082a 0x74004806b0c7a 0x1e40cf85150eba 0xff4003807d0076)) (q (w 0x1392004c3ff0046 0x743808893105a 0xa60f08268804b 0x14dc2f68007004a) (w 0xff400e85450aaa 0xa4003402587fe 0xde00e85450aaa 0x9401b82410c79))))) (q (q (q (q (w 0x11dc26784dd0526 0x67c28a850f0a1a 0x8c03e803b00f2 0xffc030800902f2) (w 0x9dc0148654804b 0x15140cf8555004a 0x1f401d8079003a 0x5e41ff8023000e)) (q (w 0x9c446240098012 0x8c28a807d0012 0x145418a850c8013 0x740928652804b) (w 0x246c0b385248053 0x16340038415066e 0x1d74329801d0e5a 0x9dc138851500fa))) (q (q (w 0x12c03d40378046 0x5e40f5801f04ca 0xa4044808f0242 0x231c2448317016a) (w 0xed420488510e72 0x188c3048033006e 0xec28a875d009a 0x8c012827704e2)) (q (w 0x1c004801d00fa 0x7e1ff83fd00c2 0x1824019816d011d 0xa4414b831707b6) (w 0x145420488510946 0x9413b82710076 0x184004807d0046 0x904432402987fa)))) (q (q (q (w 0xf4c01980dd0136 0x24a41a9866f0722 0x7c0148609082a 0x9413882770076) (w 0x18400480230eba 0x38a004c51500fa 0x7dc0e980bf00ca 0x7b41208167009a)) (q (w 0x14406f82250076 0x143401183ff04c2 0x8dc2d0851500fa 0x7e1fe8009003a) (w 0x74092854f0db9 0xa62a786c4804b 0x940bc82411111 0x7e41cc821d0052))) (q (q (w 0x8c3ae83ff003e 0x1434267850f0912 0xff400e851500fa 0x161c0a4819e803f) (w 0x222401d87b90f2e 0x143420d80230bba 0x2400e851500fa 0x12241ea83fd00c2)) (q (w 0x145403e863b0a1e 0x7c318801d003e 0x6c4304401f87fe 0x1d7400f82770c46) (w 0x1f400488a90046 0x270a00fc0610a2a 0x1d544bf841d02da 0x22a400f8491068e)))))) (q (q (q (q (q (w 0x1f43ae83ff0012 0x2ec004c0610a2a 0xc9a00fc07d0046 0x143c44289830392) (w 0x2428a807d04ea 0x20c00f40258046 0x143c0d781a9004a 0xe740e48275000e)) (q (w 0x241d78983110a 0x2628a807d0046 0x151200fc1810e55 0x18341a34023803a) (w 0x212012c4f50922 0x8c2014c6070c36 0xe0406e4037805e 0x10844bd86d68077))) (q (q (w 0xa43044045884e 0x784385872280a3 0x542030c6eb003a 0xe244c240638016) (w 0x22439280af01ba 0x1e62d6805d0356 0x8f403c82410019 0x1cc017864d0dca)) (q (w 0x692039c0c70c32 0xe1c01d40798f4e 0x1ce03986348077 0x1824209864f0401) (w 0x193431183c707fa 0x20e31180cb00fb 0x193204ac3fd1135 0x94c326409b8826)))) (q (q (q (w 0x2c630486230c9e 0xbc402d877700ad 0x3fa02bc06f1016 0x2c4324405b8012) (w 0x18e06380628177 0x103a063c3b511e5 0x662075c411137e 0xae432188dd0972)) (q (w 0x3e61e2841281e3 0x88a07fc3370f45 0x2e40ef410b853e 0x154228412586d6) (w 0x12d44654055866a 0x4be00e838c824f 0x66c09580c30fcd 0x4ae42f88548187))) (q (q (w 0x21da099c7431231 0xae004802b10f2 0x1e207cc3fd01f1 0x1e6233829305a6) (w 0x9320a1c5a70d05 0x16c31f41498196 0x74142414d8dea 0x5463e38066829f)) (q (w 0x64a0abc03702b9 0xb9c1f34163803a 0x38409240e581ca 0x496150832081c3) (w 0x95c10181bd0469 0x742744167803a 0x5ae00e84e482d3 0x12c20b8c01d0955))))) (q (q (q (q (w 0x742fa4175803a 0x5fe00e85fe82ef 0x10fa0c9c01d0a25 0x7438a4199803a) (w 0x67600e854c8337 0x22b20d2c01d0b61 0x743af41a9803a 0x6b600e88be8357)) (q (w 0x14e20d7c01d13a1 0x7412b41b1803a 0x6f600e877a836b 0x248a071c01d01c5) (w 0x7409941c9803a 0x4ce004840e803b 0x77e0f581e70021 0x78e0c984191359))) (q (q (w 0x7964ae84b50879 0x3de46480f70219 0x8e44a980c3039d 0x30e49584f509ee) (w 0x76a086c4471295 0x16c34b41cf9176 0x7b6307862b0d32 0x7de0a781030ae5)) (q (w 0x1a5c34c89b50c89 0xffc34b42018c1e 0x238409942018402 0xac4188885a8427) (w 0x144210ec00904ee 0x217c42b42238346 0xd14141881e844b 0x15440cf42318a2a)))) (q (q (q (w 0x21840eb81ef047a 0x13dc09b871b044a 0x18d427a841b09fe 0x1ba2112c6190c9a) (w 0x12441b486c70816 0xf0c02683e90ab2 0x1b9438d8035044a 0x8ce1fc86350c32)) (q (w 0xb541688151065d 0x19c0a88894846b 0x1e403f84c082a3 0x26408381510a42) (w 0x65c3c3823d02ae 0xbe40098247046a 0x2c248849d0a0e 0x29c1fb8255001e))) (q (q (w 0x26ac1fc80350786 0x8942ac40798e36 0x1e40f481f10026 0x1864372871b1356) (w 0x23a03cc2330c6a 0x1302047c1f100ba 0x23c00981f308c6 0x1c6c12a803500f2)) (q (w 0xfdc30c86e50c6a 0x32433440798c9a 0x40402c80dd0133 0x3240dd83bc82a3) (w 0x9e40568197020e 0x23d44bc81f30596 0x18d401a808f02a2 0x1e414e861904aa)))))))) (q (q (q (q (q (q (q (w 0x54632683f707f2 0x156406884b5016d 0xb2c112823d032e 0xd4047807903e6) (w 0x84334408f8c9a 0x234080805901ba 0xd40a8808f11ea 0xa7430c82550c6a)) (q (w 0x19341fb83f900f2 0xed41e5824a8043 0xfa431a829d0042 0x1b9432683f907ee) (w 0x1e60b380e28043 0x23631183f50c69 0x2404680fb0345 0x672046c64d0c12))) (q (q (w 0x8ba047c36506fe 0x14bc0da817911a6 0x5fa05bc20302fe 0x6e40ed40d18f16) (w 0xfa420586ca81c7 0x1bc427b875d0ee6 0x3ee21684290616 0x10bc14a82670445)) (q (w 0xd7400a4151885a 0x4c409b81d70986 0x1bcc216842b026a 0x91431b415783c2) (w 0x3ee1b480fa8373 0x13dc2858267029d 0x15cc07d819f02ae 0x14fc216842f0206)))) (q (q (q (w 0x3ee0988137026a 0x40c2b98157029d 0xcdc0b841e982a2 0x1fb43ae82310de6) (w 0x11b404786cb0846 0x1bc420c886f02fa 0x67c03182c50906 0x18dc16f82ff03d2)) (q (w 0x7fc0bc83e912a2 0x6b41f185a10a62 0xa5411b8193034a 0x1aec335842d0532) (w 0x1aa4073815106f2 0x4dc09a853f06d2 0x6e437a80fb0262 0x12fc0eb814e80c7))) (q (q (w 0x4c4216801506ba 0x120200ac135026e 0x3ee216842909ea 0x43409d81490475) (w 0x5437980fb0de2 0x40c2b9817f0be2 0x5e437a81a503f2 0x4c40a88379035a)) (q (w 0x1aa40738135026e 0x93200ac0630372 0x4c409b83ad078e 0x32c31b40fb87fa) (w 0xc2c066837301f6 0x18c0dc842d0536 0x5a200ac429002a 0x208c14f8855076a))))) (q (q (q (q (w 0x111c00a86f10832 0xff40dc86f50536 0x5fc2f885ef00c6 0x4dc098813506f2) (w 0x18dc1ae889a802b 0x1bcc1fe864f0052 0x7d200ac063002a 0x4c425d896706ba)) (q (w 0xa6216842b026a 0x1ac0e1810b0575 0xa6c19b861b061a 0x10ac39d819f02ae) (w 0x4ec21e40638852 0x10ac214806b0386 0xb7c1b48114819b 0xa7c0e180650662))) (q (q (w 0x10f421d853f0276 0x33436580070c86 0x16843ad858b00c6 0x5fc11b81930b2a) (w 0x1cec0cf81570052 0x4c42158429002a 0x232003c135026e 0x6ba00ac75d07ea)) (q (w 0x13dc354815101ce 0x1e0038699002a 0x1b9200ac26703ed 0xa602d8007800e) (w 0x16e30c806f0cd1 0x18e0378725065d 0x189a046c0cb0c0d 0x32c1d080cf013a)))) (q (q (q (w 0x33e2098634819b 0x1004199834d0c69 0x334046806f0196 0x14c084408d86ea) (w 0x1c03140cd8092 0x2341d3837480c7 0xdd4200888c811b 0x42e3d7847481f7)) (q (w 0x3c403b8055135d 0x3c620d840102b2 0x57c03b80550f81 0x3c6200830501e2) (w 0xcd402989590c99 0x1904078836100de 0x3ec0468305004e 0x21541c18387052e))) (q (q (w 0xdd420083a1074e 0x1dc02a81d4804f 0x334021833480ab 0x59c35340438212) (w 0x7b40218301022e 0x12c02983348087 0x67c0ed85330086 0xe0c1c380b500aa)) (q (w 0x10041d083a710aa 0x23407d8375004e 0x5fc101893a8087 0x175c2b8865d0832) (w 0x14e200881a8097 0xbe4029804b0cb5 0xa5c04e83630086 0x10041d083a710aa)))))) (q (q (q (q (q (w 0x106c1ba802711ba 0x18d2013c08d01f6 0xdd404e86690192 0xe1c1c180270612) (w 0xe9c1d0840110aa 0x1db414e402786ea 0x1bc03182f10092 0x1032021c0070e4a)) (q (w 0xdd41d084010fd2 0x145a024c09d004e 0xe0c099404b88fa 0xdd41d0804901ea) (w 0x1c82013c007004e 0x1c20083a50782 0x14e00383de8093 0x1d4a02ac0070539))) (q (q (w 0x1c3884063800e 0x4e003801280df 0x32008c0070021 0x1c434400d800e) (w 0x236003870880ef 0x1cda04ec0070e35 0x1c30240cd800e 0x3d600388f881e3)) (q (w 0x48207dc0071369 0x1c3054115800e 0x4c6003832c8243 0x95209ac0070cb1) (w 0x1c4be4137800e 0x53e003846a8293 0x2120a8c0070395 0x1c1134085800e)))) (q (q (q (w 0x566003821e82af 0x94a0afc00706a1 0x1c1054167800e 0x5f6003872482d3) (w 0xbaa0dcc00706b5 0x1c10841c3800e 0x3ae00380ea8397 0x77a015c0070055)) (q (w 0x1c3b441df800e 0x7c6003821283d3 0xc8a003c0070785 0xe7c4754125824a) (w 0x1ad405f862883e7 0x67c0c081bc83eb 0x7fe350828d0512 0x9e40880270691))) (q (q (w 0x16340bc89370649 0xa2414381db037a 0x7bc309420b851a 0x157a109c20b0423) (w 0xa2414381db0b1a 0x1acc109819f043f 0x166405f88088427 0xa3410184cd0bca)) (q (w 0x88e2a486a10516 0x18bc01383c70d6d 0x88e10982230d6a 0x84c11183ff0d6d) (w 0x1acc0bb86b48427 0x1adc0bbc3ff07fa 0x88e1458289050e 0x896145828d0f6d))))) (q (q (q (q (w 0x89e145828910a5 0x1afa112c0d10449 0x1a84111821310b2 0x87c3594213844a) (w 0x49c10884c0843f 0x894350818f0616 0x49e109841d0456 0x362108c2250d41)) (q (w 0xc2c19484b7071e 0x894350818f067e 0x84c20e822b0a2a 0x216410840d9824e) (w 0x16f40c940d981b2 0x36433d81450872 0x84c35e828d050e 0xc7c07f846e81b3))) (q (q (w 0x17c42c587bb0866 0xa24143817f0326 0x1afc10986bd051a 0xd2c35b40ff81b2) (w 0x17c421984450976 0x11bc244828702fe 0x1afc14681930f76 0xa2410986bd01b2)) (q (w 0x7da06cc0ff0d66 0x13340fc84f7131a 0x5fc0de878b02f2 0x784145828d0512) (w 0x143207fc0d90d82 0x76c26785a7025a 0xa2c1468289033a 0x1b040f0801509f2)))) (q (q (q (w 0x19ec07f86bf01b2 0xfec11340158422 0xaa40c281bc81ff 0x18a420088590d7e) (w 0x133422481fd045a 0x1e2c3dd84330872 0x5fc0c985950be2 0xa341448287049e)) (q (w 0x6dc14580030d72 0x84406c86c1002a 0x1ca415440038d7a 0xc7c09d8065094e) (w 0x1eec2198439064a 0x5fc0c985f10b16 0x541468289050e 0x1acc06c86c10d7a))) (q (q (w 0x1332001c2110006 0x16640fa40d981a2 0x124317412783b6 0xc0938027019a) (w 0xc03a86128007 0x46c0dc4003802a 0x42c244817903d6 0x1afc15481bd0416)) (q (w 0x21ac0c987bb051a 0x5411286a10c26 0x76c2c6832500ca 0xa2414380030d66) (w 0x1a840fa83fd10b2 0x76c2cc82250d6e 0xa2c14680d88007 0x12607f86a0802b))))))) (q (q (q (q (q (q (w 0x223435f854903fd 0x3341ff821e819b 0x1ad2066c67b0d6e 0x138436083970056) (w 0x16642f887051046 0xa1c0ed819d02fe 0x1af435b828b051a 0x5dc2a4402b8d86)) (q (w 0x1adc1458289050e 0x93404287de81b3 0x14443b182210186 0x131c26684cf03f2) (w 0x68c33181e501a2 0x223420d85d10bbe 0x54c06c82230a2e 0x1adc145828d0056))) (q (q (w 0xae0018691019a 0x10e43828161028d 0xc000828d050e 0x4c2000c0cd036e) (w 0x435e8153047e 0x82403285570a96 0x163410c85f1064a 0x76c00a819d02fe)) (q (w 0x141468289050e 0x33400186910516 0x1acc024824f0056 0xffc2a480488003) (w 0xd7a000c0010d6e 0x18c10e8411010a 0xfd400487f70052 0x1613789a68007)))) (q (q (q (w 0x56394816502b9 0x18d431180530c0d 0x1261b780a48057 0x1efc47e800501e1) (w 0x1d52052c26104c6 0x13dc2d14025804a 0xf4181857a8187 0x200c0d483e107ce)) (q (w 0x41b483b9076e 0x47c07e866c807b 0x940e540cd8232 0x3460008672804b) (w 0x36630f81570dd5 0x3c61e381731069 0x49207ec3d70269 0x3fe19b81db0b1a))) (q (q (w 0x3f60f880fd01d5 0x57a085c3e907c5 0x3c401c829105b2 0xffc45c4039906a) (w 0x14e1fe80528233 0x199208dc0010a51 0x42c1411f8002 0x49e000828e824b)) (q (w 0x148a096c0010a3d 0xffc07540018002 0x9627a802481d7 0x2252028c0510c31) (w 0x2292098c15300ea 0x3ec31e414785d2 0x55e32a861f0dd6 0x3d20aec1af03d9))))) (q (q (q (q (w 0x30207ac23d0482 0x41411740018002 0x30634b81790dd2 0x30406f80050c99) (w 0x1a240a586690596 0x1ba417281bd05ba 0x5e40c3818d0276 0x69c0e981d10c32)) (q (w 0x76c2d3851500ca 0x64c3dd80230ac6 0x5440bd80a48183 0x29628a814b02aa) (w 0x1ba422182e51239 0x296052876b0836 0x39c01189bb0369 0x4161fe863500ce))) (q (q (w 0x163416e81a10149 0xb940ed80c1037a 0x23fc4c381790dd2 0x18d403386c70a2a) (w 0x1a9c13b86190c9a 0x1004115864d020a 0x9ec16540a587fa 0x18d41208083047a)) (q (w 0x20e1fe80a50d2e 0x45c192801b0001 0x8540a38179034e 0x39c33386e705ba) (w 0x9643b1400185ca 0xdb4000401b8eb2 0xb2a000c6e910de 0x644034823d0312)))) (q (q (q (w 0x1eec00d841d0002 0x14cc2c685a70a6a 0x1b1c0ed80230326 0x1a5c30c863500ce) (w 0x240408a400181ce 0x90404180010d4e 0xe5405286970196 0x100431a80670a2a)) (q (w 0x79c4b7400187fa 0x18d403382410c32 0x27200dc00107fa 0x1b40cb80f70796) (w 0x193405b808100fe 0x431a80670c32 0x7b40d78267049e 0x1a61fe80e70036))) (q (q (w 0x186203fc1e70c31 0x2d43d2408183d6 0x7b4011856300d2 0x1fc04082cb0036) (w 0xff4000863500ce 0x20e062809880d3 0x24241d181c70059 0x6c038802f032e)) (q (w 0x9bc28a85c50106 0x186432680690d4e 0x19c03f80810596 0x6e1fe86350002) (w 0x6c0dd80050cd1 0x1a4353826f0b8a 0x1fc04082cb0c9a 0x145431a80670002)))))) (q (q (q (q (q (w 0xbc0cb400187fa 0x43a540058192 0xf2c06480308037 0xeb40578372805b) (w 0xee01d83728063 0x15400682b70f29 0x222006c05f00ba 0x1a6000802f1042)) (q (w 0x403484130c31 0x33a034c001019e 0x40401640718002 0x32016c415026a) (w 0xbc00280dd015e 0x1c4064802d0c32 0x16000809b00d2 0x17c017801b0111))) (q (q (w 0xf1c30c864d00de 0x14c3034005800a 0x6e31a800d8c46 0x4d42074005800a) (w 0x181c30c8609078e 0xb600282d90002 0x18d4029c0530c45 0xb6016802f00d3)) (q (w 0x74c0ea816d02d1 0x4d41b987ca805f 0x2c00080af081e 0x341e380c901ba) (w 0x2cc2074071805a 0xf1c0cb80dd00e2 0x2c000800d0192 0x1f5440b400d805a)))) (q (q (q (w 0xb406480dd015e 0x34000864d0c6a 0x1b9c15f884a805b 0xed4064800b06ce) (w 0x4dc0ab83cd0dda 0x1430c83c10002 0x160068635005a 0x14a005c0010825)) (q (w 0x3c44aa400d8052 0xb61e38005106a 0xf1c00087f506bd 0xb6401d83aa80a7) (w 0xf1c0008053059e 0x14e05a80928077 0xb404286110076 0x3400086070c12))) (q (q (w 0x7b406589208077 0xb4042894f0076 0x343038609078e 0x2ac1b9400d8002) (w 0xb614b830f0626 0xee41a80a103d1 0x1c613d82790021 0x2232016c79b0059)) (q (w 0xa7c00e86e90002 0x7600686c7066e 0x193401680010765 0xb631a806f0782) (w 0xef40fb81d7010d 0x34c079810904ce 0x193401680d7018a 0x1bc189808d003a))))) (q (q (q (q (w 0x218a016c00d0c6a 0x14c1d840818002 0x2040f686a70002 0x3431a801d005a) (w 0x32c04981ec801b 0x9c389401d816a 0xeec1648780805b 0x2a40e6859f0276)) (q (w 0x6b4097821902f2 0x1d40eb827f034a 0x1c2c0cf817502d6 0x17c401686ed00c2) (w 0x40c0bf85d90bda 0x199c37186eb01ce 0x1bc1bb80270dce 0x1a9c1a1834f02fa))) (q (q (w 0xcdc1ca86350c32 0x3f43044027801a 0x34013834d0c0e 0x226c30c400d8002) (w 0x2a013c0010c0e 0x11e4345400b801a 0x1e82016c0750682 0x74c0ea87770096)) (q (w 0x401380750662 0x55c3c0813b001a 0xcc4199829f005a 0x9c0bf85f100ea) (w 0x1b9c3768001001a 0x28c0ad402d8016 0x12c22981ec8097 0x1402d804b818a)))) (q (q (q (w 0x67c37380230ac6 0x67c002804a80a7 0x32c340815a8097 0x1ba40eb801f0402) (w 0x19a402c82f50116 0xb40cf80530096 0x8c3a485550ac6 0x9c0028001046e)) (q (w 0x1b9c353864d001a 0x1c334402d8016 0xb414880350252 0x9c002800b0c9a) (w 0x208c2d9402d801a 0x78c10b813f04d6 0x7140cd81c90832 0x8dc3a486e90302))) (q (q (w 0x12e073817f0be2 0x12c17784f50555 0x1a9c1ee8667053e 0x9c000805705fa) (w 0xf2c1e08055001a 0xf1c37386ed033e 0x1ccc06c404b805a 0x75c222841711e2)) (q (w 0x1e0421b843902f2 0x19414f81b10356 0x5fc2f8870d113e 0x6fc3cf4053828a) (w 0x51402986e9003e 0x8c2aa804b03da 0x1b9c3538001033e 0xf2c1e0805500be))))))))) (q (q (q (q (q (q (q (w 0x1bb4326800d004e 0x4a00fc02d078e 0xcc03f80f704f2 0x1d4044808b02b2) (w 0x402b8669003e 0xf0402a805f000a 0x193400680270796 0x50a00fc02d078e)) (q (w 0x28408481db07d2 0x7cc0218669014e 0x15402f801f06c6 0xf041e5864d0d4e) (w 0x9c002802d078e 0x340138069001a 0x6c0068094803f 0xd04149812a804f))) (q (q (w 0xefc469402d8002 0x17c0ab8319021a 0xf2c0378121013a 0x19a2021c0010782) (w 0x7541d8806d018a 0x434411813b053e 0x67c021802d02ae 0x11bc0bc81810912)) (q (w 0x1ba420c82e5042a 0x1934002800109ea 0x8dc2fb86ed0c32 0x1b1c373817f0be2) (w 0x13442958124805b 0x80c0a084c909a6 0xa7c151808103da 0x1064245848d1046)))) (q (q (q (w 0x5fc2f884470e0e 0xec1d54043884a 0xa4433487c50586 0x11fc406848105e6) (w 0x186432680050002 0xb94021846e8077 0x49c2ce40438832 0xd9c0b5837d0776)) (q (w 0x5c437183390676 0x10c374803b0912 0x1bb420e8395088e 0x17dc08185ed0bb2) (w 0x1b1c37382370bc2 0x6c01386a7005a 0x9c375800d003e 0x8a414983408077))) (q (q (w 0x1064172846f0912 0x8445483470dd2 0x1b9c11b85f7083a 0x77c04540438d8e) (w 0xc6413c83bf05f6 0x604244819f027a 0x1064172821508de 0x17c36386a70dd2)) (q (w 0x27442e864d0c32 0xec1e083cb00de 0x8dc2fb802d0086 0x9c32686a70dce) (w 0x7e00d801f001a 0x3e432683c90139 0x7600e8792804f 0x20741488035000e))))) (q (q (q (q (w 0x19340028001004e 0x3e431a83cd0c32 0x14000801c804f 0x1f4c49980e8803b) (w 0x7406280a70f0a 0x186432680050002 0x279200ec635079a 0x1e141d680550142)) (q (w 0xb600080c5014e 0xec41c2829f0f99 0x17c406a8001075a 0x4a4374841902fe) (w 0xf24016866905ea 0x19340028001003a 0x18d41e686e70c32 0x7c07c86a7004e))) (q (q (w 0xf2c499401d801a 0x1ec24d816e803f 0x6cc0d781ed0ec6 0x6a2013c267000a) (w 0x1d8c0ae40359336 0xc6416f8035033e 0xecc363829f004e 0x27c45382670d4e)) (q (w 0x43c1e380df0142 0x27402f802d0212 0x3c006801f00aa 0x400e8785018a) (w 0xf1c01c401f814e 0x1f4002801f0c32 0xad404e401f818a 0x2c326801d0002)))) (q (q (q (w 0x2d4018810e803b 0x40d7809304ce 0x16435381ed01ce 0x1934002801f0cd2) (w 0x9e005801d0c32 0xdcc057807101e5 0x40658241075a 0x7c00586690c9a)) (q (w 0x2e013801d000a 0x1ba200ec09d0c99 0xc6424484970f5a 0x1a9c11b85f7003a) (w 0x67c30c864d00b2 0x16c027806d0d8e 0xf041e58055001a 0x1864002801f0cd2))) (q (q (w 0x22200ec00b078e 0x19a402c801d01b6 0x2c1e3864d0c32 0x6c0068005003e) (w 0x2b413781068017 0x3bc0c580c2801b 0x17413982cd0cd2 0x193431a800b000a)) (q (w 0x90447d401b8c32 0x3c13b800b001a 0x1934077800d0022 0x3e00d800b0c6a) (w 0xcc007816d008d 0x2c077800d0022 0x6c30c864d0c6a 0xcc0b68148801f)))))) (q (q (q (q (q (w 0x29c00681090026 0x3c33480ed018a 0x193431a800b000a 0x122006c01b0c32) (w 0xcc02a8013041a 0x3b406280a71266 0x17c334806f000e 0x186400d800d00b2)) (q (w 0x2c00286350c9a 0xc0148608800b 0x1400580010056 0x47c2be82ae8007) (w 0x5c00c819a800b 0x2e0008402800f 0xcfc1958165029d 0x3e0048634801b))) (q (q (w 0x21cc0e9823d02d1 0x1d400781530b12 0xa7c39488d48023 0x1e9407186a70276) (w 0x4410080bf0dde 0x19c03a80230ac6 0x2c1b48619001e 0x198a008c001009a)) (q (w 0x3d400740138bbe 0x6e120800e802f 0x6c19e832b029d 0x244428a800f047a) (w 0x107400780670016 0x4ec086401b8022 0x8f4122802f0dda 0x1b9c00780670dd6)))) (q (q (q (w 0x6e00d86e90022 0x6c0f7849f002d 0x193430c800b00ea 0x5fc2f8800f00ce) (w 0x1a9c38780b6802f 0x2c03a801703da 0x6e30c800f00ce 0x5400680ad006d)) (q (w 0x1d400781830e52 0xb8c18383e0801b 0x814096837d023e 0xb742ae81fb033a) (w 0xab400d800d0dd2 0xda41da80e3054a 0x186405f800b12e2 0x107400780670c9a))) (q (q (w 0x199c00b81ed009a 0x169c2cc86e70dc6 0x8dc2f085f703b6 0x600480010022) (w 0xed4088810b0829 0x76c2cc88b101c6 0x4d420a400986d2 0x1e343de89808017)) (q (w 0x1dc15a8090801b 0xfa41fc809d07c6 0x12440128097001a 0x21bc374800109ea) (w 0x134353836901ce 0x1684326831b0006 0x26e40ce400f846e 0x1ba408d85b70272))))) (q (q (q (q (w 0x21bc07280bd07d2 0xda407088430d06 0x10c4001804d0d4e 0x166429982370b42) (w 0x67c03589e903b6 0x3e0118555001e 0x772008c0011119 0x16842cc83e9076a)) (q (w 0x8dc0ed84110826 0xc026805106ba 0xcca007c001001e 0x192200ac00112d6) (w 0x431886c7010a 0x13d40068194802f 0x1134398400d8922 0x169c2aa827f07ce))) (q (q (w 0x1ba40ed80230392 0x1a9c010870f001a 0x2c41a7831d0d4a 0x3c00b8131033e) (w 0xc026836900a2 0x24c353400d8002 0x2fc0078017063a 0xc026800d03da)) (q (w 0x3e0008157001b 0x23c05a80d101c5 0x1340098417079e 0x271c26640178006) (w 0x70405e82510236 0x266c0f081d902c6 0x1342188017033e 0x15542bb86e30cce)))) (q (q (q (w 0x6e00180230e4e 0x6c00ec12303d9 0xf9c43780e505c2 0x16642d385e101c2) (w 0x76c11b83e30e4e 0x1a9c38783690046 0xc026800d0d8e 0xa4316401b801e)) (q (w 0x23c1f5401f8c22 0x46c2d585b70272 0x210c05e8021825a 0x21bc0728017033e) (w 0x1c9c218861501c2 0x178408e85990046 0x169c1f382ff046e 0x1341f1836903b6))) (q (q (w 0x4b200bc0e70006 0x45c2d58019007e 0x2d41f5820701c6 0x105c1e7808f099a) (w 0x47401187270026 0x76c2d383e705fe 0x4e07383e306d2 0xb2400c83b70009)) (q (w 0x76407181cf022e 0xf9c17f80230e4e 0xf8c1b481db0b4e 0x1cc40208020800b) (w 0x44c05e80b90382 0x4c0cf81e1000a 0x47417f8017029a 0x169c2f083e7008a))))))) (q (q (q (q (q (w 0x76c11b83e30aaa 0x39c1b4800d0046 0x134007801b003e 0x7a007c4310006) (w 0xc02680bf0126 0x3e00d800f03da 0x1cc40e0804105d9 0x1408980bd0172)) (q (w 0x4c17f819f03c2 0x15542d385e107ce 0x8c0ed823707c6 0xc02683690862) (w 0x1bb4353831b000b 0x4e37586e30cce 0x166403a83710669 0xf9c2b0819f05be))) (q (q (w 0x2fc10d87a500f2 0x1c3c1b4801303da 0x13400686a70c32 0x4e000800f0006) (w 0x5e30f81670c79 0x18841a685eb0011 0x11408e82df000a 0x8dc2d385e107ce)) (q (w 0x1341b4831b03b6 0x5c00f80e70006 0x4006800f0026 0x184407d862c800b) (w 0x18c303400d8002 0xed4159800a802f 0xd3403a80150666 0x39c03c819f002e)))) (q (q (q (w 0x7b405f80bb001a 0xc0268369000a 0x4009800f0636 0x1a9c00e804c800b) (w 0x464303400b8006 0x1cfc05e803c801b 0x14cc0cc82a701c2 0x76c2d385990b1a)) (q (w 0x1d427a8678801f 0x1864001820f0a42 0x45a009c00100e6 0x16ac0968007017a) (w 0x7ec047820707d6 0x4c37482dd0aba 0xb7c17f800f0d8e 0x14cc2d3878b12a2))) (q (q (w 0x2c0ed817f07c6 0x1a9c00286e7083a 0xda437186670dda 0x1e3878003009a) (w 0x4441d4873f0d55 0xc0ed8599009a 0xdec08980fe8017 0x1cfc07081990012)) (q (w 0x1bec36982a707c6 0x1664299804d0cea 0x1e2c02281db0b4e 0x18e2004c00302fe) (w 0x1c30e865101f6 0x3340078001000a 0x1e2c02285f1009a 0x2c004800302fe))))) (q (q (q (w 0x1852002c005000e 0x1c00286310052 0x1c073801e800b 0xfa4075800c8013) (w 0x24001804d07c6 0x132002c007000a 0x1522003c0030246 0x40e140098002)) (q (w 0xe001804c8003 0x4ca005c0630c59 0xda41f083e9018e 0x1a9c00586a305ca) (w 0x169c2cc80030d5a 0xe003801103b6 0x91431a400783da 0x188a003c007000a))) (q (w 0x181a000c001048a 0xc0f68005048a 0x2c00080068017 0x2400181ed000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1247,(R u127 Z2425 127),Z3884⟩,⟨Z385,(R u32 (R u16 Z1622 16) 32),(R Z2748 u119 119),(R Z4025 u48 48)⟩,⟨Z715,(R u34 Z1911 34),(R u126 Z3212 126),Z4163⟩,⟨Z1038,(R u98 Z2145 98),Z3639,Z1038⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R u82 Z1325 82) 92),(R u34 (R u18 Z2551 18) 34),(R Z3916 u8 8)⟩,⟨(R u65 Z450 65),Z1751,(R u126 Z2799 126),Z4051⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1982 u47 47) u55 55),Z3318,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1094 18),Z2200,Z3735,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1428 92),(R (R Z2645 u119 119) u123 123),(R Z3942 u14 14)⟩,⟨(R Z536 u12 12),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z4095⟩,⟨Z926,Z2040,Z3467,Z926⟩,⟨(R (R Z1153 u31 31) u55 55),Z2253,Z3795,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1496 u95 95),Z2691,Z3994⟩,⟨(R u45 (R u15 Z631 15) 45),(R u45 Z1854 45),Z3085,Z4122⟩,⟨(R u18 Z974 18),Z2063,Z3578,(R u18 Z974 18)⟩,⟨(R u32 Z1191 32),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3835,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1256,Z2466,(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1666 1) 34),Z2753,Z4029⟩,⟨(R Z719 u80 80),(R u98 Z1932 98),(R (R u126 Z3224 126) u128 128),(R Z719 u80 80)⟩,⟨Z1053,(R u98 Z2154 98),Z3683,Z1053⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),(R Z3922 u12 12)⟩,⟨Z489,Z1764,Z2872,Z4058⟩,⟨(R u18 (R Z900 u2 2) 18),Z1986,Z3327,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1109 82),(R Z2217 u123 123),Z3741,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1440 92),Z2654,(R Z3949 u14 14)⟩,⟨Z547,(R u34 Z1801 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4106⟩,⟨Z948,Z2044,Z3496,Z948⟩,⟨Z1161,Z2257,Z3806,Z1161⟩⟩,⟨⟨(R u15 Z317 15),(R u32 Z1501 32),Z2699,(R Z4000 u48 48)⟩,⟨(R u45 Z637 45),Z1868,(R (R Z3096 u28 28) u59 59),(R Z4136 u48 48)⟩,⟨(R u82 Z999 82),(R u57 (R u45 Z2076 45) 57),Z3593,(R u82 Z999 82)⟩,⟨Z1212,Z2329,Z3849,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1285 u121 121),(R (R Z2485 u80 80) u128 128),(R Z3902 u8 8)⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),(R u126 Z2781 126),Z4036⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1943 98),(R (R u126 Z3229 126) u128 128),(R u16 (R u15 Z725 15) 16)⟩,⟨Z1065,(R u98 Z2163 98),Z3691,Z1065⟩⟩,⟨⟨Z176,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2594,(R Z3928 u12 12)⟩,⟨(R Z509 u66 66),Z1777,(R Z2884 u55 55),Z4063⟩,⟨(R u82 Z909 82),(R Z2008 u119 119),Z3335,(R u82 Z909 82)⟩,⟨(R u82 Z1119 82),(R Z2221 u123 123),Z3763,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1452,Z2665,(R Z3955 u14 14)⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),(R u57 Z2968 57),Z4110⟩,⟨Z960,Z2051,Z3539,Z960⟩,⟨(R (R Z1179 u95 95) u119 119),Z2262,Z3813,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R u126 Z1533 126),(R (R Z2722 u55 55) u61 61),Z4008⟩,⟨(R (R Z666 u79 79) u109 109),Z1882,(R u92 Z3117 92),Z4144⟩,⟨(R u82 Z1009 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3613,(R u82 Z1009 82)⟩,⟨Z1224,(R u126 Z2369 126),Z3861,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R u57 Z2499 57),(R (R Z3909 u8 8) u48 48)⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),(R u126 Z2788 126),Z4043⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R u63 Z3269 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1072,(R (R Z2193 u47 47) u59 59),Z3722,Z1072⟩⟩,⟨⟨(R Z190 u66 66),(R u92 Z1375 92),(R (R Z2620 u55 55) u59 59),(R Z3934 u12 12)⟩,⟨(R u15 Z525 15),Z1789,Z2904,Z4087⟩,⟨(R u82 (R Z916 u66 66) 82),Z2014,Z3424,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1130,Z2231,Z3786,Z1130⟩⟩,⟨⟨Z275,(R (R Z1473 u31 31) u61 61),Z2680,Z3982⟩,⟨(R u92 Z607 92),(R u98 Z1838 98),(R u126 Z3004 126),Z4117⟩,⟨Z964,Z2055,Z3572,Z964⟩,⟨(R u32 Z1184 32),Z2268,Z3826,(R u32 Z1184 32)⟩⟩,⟨⟨(R Z348 u79 79),(R u126 Z1545 126),Z2736,Z4018⟩,⟨Z703,(R (R Z1903 u97 97) u109 109),(R u127 Z3165 127),Z4154⟩,⟨Z1023,(R u34 Z2125 34),Z3620,Z1023⟩,⟨Z1235,(R u126 Z2375 126),Z3880,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z1248 57),(R (R Z2430 u79 79) u109 109),Z3885⟩,⟨Z389,(R u32 (R u16 Z1626 16) 32),(R Z2749 u119 119),Z4026⟩,⟨Z716,(R u34 Z1916 34),(R u126 Z3220 126),Z716⟩,⟨Z1043,(R u98 Z2148 98),Z3641,Z1043⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2557 18) 34),(R (R Z3918 u12 12) u14 14)⟩,⟨(R u65 Z452 65),Z1752,Z2802,Z4053⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1983 u47 47) u55 55),Z3319,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1103 82),Z2201,Z3737,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1429 92),(R (R Z2646 u119 119) u123 123),(R Z3943 u14 14)⟩,⟨Z541,(R Z1795 u97 97),(R Z2911 u128 128),Z4099⟩,⟨Z934,Z2041,Z3488,Z934⟩,⟨(R (R Z1154 u31 31) u55 55),Z2254,Z3799,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1497 u95 95),Z2692,Z3995⟩,⟨(R u15 Z632 15),(R u45 Z1860 45),(R Z3092 u59 59),(R Z4133 u48 48)⟩,⟨(R u18 Z983 18),Z2064,Z3579,(R u18 Z983 18)⟩,⟨(R u32 Z1197 32),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3837,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1262,Z2472,(R Z3899 u8 8)⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1668 1) 34),Z2756,Z4030⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),(R (R u126 Z3225 126) u128 128),(R Z720 u80 80)⟩,⟨Z1057,(R u98 Z2157 98),Z3684,Z1057⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u98 (R u82 Z2583 82) 98),(R Z3923 u12 12)⟩,⟨Z491,Z1765,(R Z2880 u55 55),Z4059⟩,⟨(R u82 Z902 82),Z1999,Z3328,(R u82 Z902 82)⟩,⟨(R u82 Z1113 82),Z2218,Z3742,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u92 Z1441 92) u96 96),Z2655,(R Z3950 u14 14)⟩,⟨Z548,(R u34 Z1802 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4107⟩,⟨Z950,Z2045,Z3503,Z950⟩,⟨Z1167,Z2258,Z3808,Z1167⟩⟩,⟨⟨(R u15 Z320 15),(R u32 Z1502 32),Z2700,Z4002⟩,⟨(R u45 Z638 45),(R u45 Z1872 45),Z3111,(R Z4137 u48 48)⟩,⟨(R u82 Z1000 82),(R u45 Z2077 45),Z3594,(R u82 Z1000 82)⟩,⟨Z1214,(R (R (R Z2355 u14 14) u48 48) u62 62),Z3854,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1286 u121 121),(R (R Z2486 u80 80) u128 128),(R Z3904 u8 8)⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2782,Z4038⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1944 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1069,Z2166,Z3718,Z1069⟩⟩,⟨⟨Z184,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),(R Z3929 u12 12)⟩,⟨(R Z510 u66 66),Z1778,Z2897,Z4079⟩,⟨(R u82 Z910 82),(R Z2009 u119 119),Z3337,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),(R Z2222 u123 123),Z3765,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),Z2673,(R Z3956 u14 14)⟩,⟨Z595,(R u98 Z1828 98),(R u57 Z2969 57),Z4112⟩,⟨Z961,Z2052,Z3540,Z961⟩,⟨(R (R Z1180 u95 95) u119 119),Z2265,Z3816,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1534,(R (R Z2724 u55 55) u61 61),Z4010⟩,⟨(R (R Z667 u79 79) u109 109),Z1888,(R (R Z3118 u123 123) u128 128),Z4146⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3614,(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1227,Z2370,Z3866,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 (R u82 Z1316 82) 92),Z2511,(R Z3911 u8 8)⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),(R u126 Z2793 126),Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u63 (R u32 Z3271 32) 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1074,(R (R Z2195 u47 47) u59 59),Z3724,Z1074⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3935 u12 12)⟩,⟨(R u15 Z529 15),Z1790,(R (R Z2906 u119 119) u128 128),Z4088⟩,⟨Z917,Z2017,Z3462,Z917⟩,⟨Z1135,(R (R Z2245 u12 12) u48 48),Z3787,Z1135⟩⟩,⟨⟨Z277,Z1490,Z2681,Z3984⟩,⟨(R u92 Z611 92),(R u98 Z1839 98),(R u126 Z3010 126),Z4118⟩,⟨Z966,Z2056,Z3574,Z966⟩,⟨Z1186,Z2273,Z3829,Z1186⟩⟩,⟨⟨(R Z352 u79 79),(R u126 Z1546 126),Z2745,Z4020⟩,⟨Z704,(R (R Z1904 u97 97) u109 109),(R u126 Z3208 126),Z4156⟩,⟨Z1025,(R u34 Z2128 34),Z3632,Z1025⟩,⟨Z1236,(R Z2377 u109 109),Z3881,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1251 57),Z2462,Z3886⟩,⟨Z395,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2750 u119 119),Z4027⟩,⟨Z717,(R u34 Z1917 34),(R u126 Z3221 126),Z717⟩,⟨Z1044,(R u98 Z2151 98),Z3642,Z1044⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2560 18) 34),(R Z3920 u12 12)⟩,⟨Z455,Z1754,Z2859,Z4054⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1984 u47 47) u55 55),Z3323,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),Z2205,Z3738,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1430 92),Z2647,(R Z3944 u14 14)⟩,⟨Z542,(R Z1796 u97 97),(R u57 Z2932 57),Z4103⟩,⟨Z935,Z2042,Z3493,Z935⟩,⟨(R (R Z1155 u31 31) u55 55),Z2255,Z3803,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R Z1499 u95 95),Z2696,Z3996⟩,⟨(R u45 (R u15 Z633 15) 45),(R u45 Z1866 45),(R (R Z3093 u28 28) u59 59),(R Z4134 u48 48)⟩,⟨(R u82 Z997 82),(R u57 Z2067 57),Z3589,(R u82 Z997 82)⟩,⟨(R u32 Z1200 32),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3840,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1267,(R Z2482 u128 128),(R Z3900 u8 8)⟩,⟨(R Z404 u80 80),(R u34 (R u1 Z1669 1) 34),Z2757,Z4032⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),(R (R u126 Z3226 126) u128 128),(R Z721 u80 80)⟩,⟨Z1063,(R u98 Z2160 98),Z3686,Z1063⟩⟩,⟨⟨Z139,Z1355,(R u98 (R u82 Z2586 82) 98),(R Z3924 u12 12)⟩,⟨Z497,Z1766,(R Z2881 u55 55),Z4060⟩,⟨(R u82 Z903 82),(R Z2005 u119 119),Z3331,(R u82 Z903 82)⟩,⟨(R u82 Z1114 82),(R Z2219 u123 123),Z3745,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u92 Z1446 92) u96 96),Z2656,(R (R Z3952 u14 14) u48 48)⟩,⟨Z554,(R u34 Z1811 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4108⟩,⟨Z951,Z2046,Z3517,Z951⟩,⟨(R Z1176 u95 95),Z2259,Z3809,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,(R (R Z1525 u14 14) u62 62),Z2710,Z4005⟩,⟨Z650,Z1875,(R u92 Z3112 92),(R Z4139 u48 48)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u57 (R u45 Z2083 45) 57),Z3596,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1215,(R u126 Z2367 126),Z3858,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1288,(R (R Z2487 u80 80) u128 128),(R Z3906 u8 8)⟩,⟨(R u65 Z437 65),(R u98 Z1737 98),Z2783,Z4039⟩,⟨(R u15 Z735 15),(R u98 Z1948 98),(R u127 Z3255 127),(R u15 Z735 15)⟩,⟨Z1070,Z2170,Z3719,Z1070⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),(R (R Z3931 u12 12) u48 48)⟩,⟨Z512,Z1780,Z2898,Z4081⟩,⟨(R u82 Z912 82),(R Z2010 u119 119),Z3339,(R u82 Z912 82)⟩,⟨(R u82 Z1121 82),Z2223,Z3773,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),Z2678,(R Z3957 u14 14)⟩,⟨(R u92 Z599 92),(R u98 Z1836 98),(R Z2991 u62 62),(R Z4115 u48 48)⟩,⟨Z962,Z2053,Z3543,Z962⟩,⟨(R (R Z1181 u95 95) u119 119),Z2266,Z3817,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u126 Z1535 126),(R (R Z2726 u55 55) u61 61),Z4013⟩,⟨(R (R Z668 u79 79) u109 109),Z1894,(R u127 (R u126 Z3152 126) 127),Z4150⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3617,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R Z1229 u96 96),(R u126 Z2371 126),Z3868,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1319 82),(R (R Z2538 u97 97) u121 121),(R Z3912 u8 8)⟩,⟨(R u65 Z447 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2794 126),Z4046⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,(R u63 (R u32 Z3273 32) 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3726,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1423 92),(R (R Z2642 u119 119) u123 123),(R Z3936 u12 12)⟩,⟨(R u15 Z530 15),Z1791,(R (R Z2907 u119 119) u128 128),Z4091⟩,⟨Z922,(R (R Z2033 u8 8) u48 48),Z3464,Z922⟩,⟨Z1141,Z2250,Z3789,Z1141⟩⟩,⟨⟨Z287,(R Z1494 u95 95),Z2682,Z3986⟩,⟨(R Z613 u80 80),Z1850,(R Z3015 u121 121),Z4119⟩,⟨Z967,Z2057,Z3575,Z967⟩,⟨(R u32 Z1187 32),Z2275,Z3830,(R u32 Z1187 32)⟩⟩,⟨⟨Z380,(R Z1547 u96 96),Z2746,Z4022⟩,⟨Z705,Z1905,(R u126 Z3209 126),Z4158⟩,⟨Z1032,(R u34 Z2131 34),Z3633,Z1032⟩,⟨(R u57 Z1239 57),(R u127 Z2414 127),Z3882,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u57 Z1254 57),Z2463,(R (R Z3895 u8 8) u12 12)⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1663 1) 34),(R Z2752 u119 119),Z4028⟩,⟨(R Z718 u80 80),(R u34 Z1922 34),(R u126 Z3223 126),(R Z718 u80 80)⟩,⟨Z1051,(R u98 Z2152 98),Z3670,Z1051⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),(R Z3921 u12 12)⟩,⟨Z486,Z1763,Z2871,(R Z4056 u48 48)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z3325,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1108 82),Z2211,Z3739,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1436 92),Z2652,(R Z3945 u14 14)⟩,⟨Z546,(R u34 Z1800 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4105 u48 48)⟩,⟨Z938,Z2043,Z3495,Z938⟩,⟨Z1156,Z2256,Z3805,Z1156⟩⟩,⟨⟨(R u15 Z314 15),Z1500,Z2697,(R Z3999 u48 48)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u45 Z1867 45),(R (R Z3094 u28 28) u59 59),(R Z4135 u48 48)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u57 (R u45 Z2070 45) 57),Z3591,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1211,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3847,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R (R Z2484 u80 80) u128 128),(R Z3901 u8 8)⟩,⟨(R Z405 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2779 u62 62),Z4034⟩,⟨(R Z723 u80 80),(R u98 Z1942 98),(R (R u126 Z3227 126) u128 128),(R Z723 u80 80)⟩,⟨Z1064,(R u98 Z2161 98),Z3689,Z1064⟩⟩,⟨⟨Z172,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),(R Z3926 u12 12)⟩,⟨Z498,Z1769,(R Z2883 u55 55),Z4061⟩,⟨(R u82 Z906 82),(R Z2007 u119 119),Z3333,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R Z2220 u123 123),Z3756,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2664,(R Z3954 u14 14)⟩,⟨Z558,(R u98 Z1826 98),Z2965,Z4109⟩,⟨Z952,Z2047,Z3538,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2261,Z3810,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1532,(R (R Z2721 u55 55) u61 61),Z4006⟩,⟨Z652,Z1881,(R u92 Z3113 92),Z4142⟩,⟨(R u82 Z1008 82),Z2094,Z3602,(R u82 Z1008 82)⟩,⟨Z1218,Z2368,Z3860,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),Z2488,(R Z3907 u8 8)⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),(R u126 Z2787 126),(R Z4041 u48 48)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1071,(R (R Z2191 u47 47) u59 59),Z3721,Z1071⟩⟩,⟨⟨Z186,(R u92 Z1369 92),(R (R Z2619 u55 55) u59 59),(R Z3933 u12 12)⟩,⟨(R u15 Z524 15),Z1781,Z2901,(R Z4085 u48 48)⟩,⟨(R u82 Z914 82),Z2011,Z3341,(R u82 Z914 82)⟩,⟨Z1129,Z2226,Z3774,Z1129⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u61 61),Z2679,(R Z3959 u14 14)⟩,⟨Z600,(R u98 Z1837 98),(R u126 Z3003 126),Z4116⟩,⟨Z963,Z2054,Z3559,Z963⟩,⟨Z1182,Z2267,Z3823,Z1182⟩⟩,⟨⟨Z342,(R u126 Z1536 126),Z2733,Z4014⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1900 u97 97) u109 109),(R u127 (R u126 Z3154 126) 127),Z4153⟩,⟨(R u82 Z1012 82),Z2117,Z3619,(R u82 Z1012 82)⟩,⟨(R Z1230 u96 96),(R u126 Z2374 126),Z3875,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R (R Z2539 u97 97) u121 121),(R Z3914 u8 8)⟩,⟨(R u65 Z449 65),Z1746,Z2795,Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),Z3317,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1083 18),Z2198,Z3732,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1424 92),(R Z2644 u123 123),(R Z3938 u12 12)⟩,⟨(R u15 Z531 15),Z1792,(R (R Z2909 u119 119) u128 128),Z4093⟩,⟨Z924,Z2039,Z3465,Z924⟩,⟨(R (R Z1151 u31 31) u55 55),Z2252,Z3791,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z288,(R Z1495 u95 95),Z2690,Z3993⟩,⟨Z618,Z1852,Z3071,Z4120⟩,⟨Z969,Z2060,Z3577,Z969⟩,⟨Z1189,(R u45 Z2283 45),Z3833,Z1189⟩⟩,⟨⟨Z382,(R u32 (R u16 Z1620 16) 32),(R Z2747 u119 119),Z4023⟩,⟨Z706,(R u34 Z1910 34),(R u126 Z3211 126),Z4160⟩,⟨Z1037,(R u34 Z2134 34),Z3635,Z1037⟩,⟨(R u57 Z1242 57),(R u127 Z2416 127),Z3883,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
