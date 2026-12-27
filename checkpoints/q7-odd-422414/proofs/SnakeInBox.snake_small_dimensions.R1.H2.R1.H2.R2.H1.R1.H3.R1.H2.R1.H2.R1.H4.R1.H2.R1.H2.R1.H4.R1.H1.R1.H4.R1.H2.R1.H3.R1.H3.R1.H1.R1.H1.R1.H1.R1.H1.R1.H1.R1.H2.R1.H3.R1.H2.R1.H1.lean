import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2082154 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 15704342614) (lf 286731) (lf 286731)) (lf 7046766631) (lf 15638143177) (lf 136905641074869)) (node (lf 1140973575) (lf 25841342136334) (lf 7852466261) (lf 3326247)) (node (lf 3691192343) (lf 16443220149) (lf 53332555800657) (lf 16107307024)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 129758144315562) (lf 16912769148))) (node (node (node (lf 2617434119) (lf 1966181) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 7315628109) (lf 136905574121688)) (node (lf 95667109314694) (lf 97318524526737) (lf 48384350765126) (lf 3178821)) (node (lf 396347555212083220) (lf 101167352135846) (lf 893029) (lf 126454038577176)) (node (lf 811043) (lf 851282596235411612) (lf 132507057627309) (lf 12214337590))) (node (node (node (lf 110512261243017) (lf 138554169589866) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 5033746447) (lf 139104664395965)) (node (lf 7674566190327676371080) (lf 92487031301390908245950482) (lf 66526963769417) (lf 3309923)) (node (lf 7969822190145161576596) (lf 94300641405253634983526424) (lf 127558852591782) (lf 15369207836)) (node (lf 1876149) (lf 1679561) (lf 64329148424243) (lf 12483076154))) (node (node (lf 11476787339) (lf 15906218155) (lf 131955422757008) (lf 3293449)) (node (lf 12013723795) (lf 8929061901273685835922) (lf 1663131) (lf 3219847)) (node (lf 12550643867) (lf 32989308665898) (lf 8855486620552901755048) (lf 704547)) (node (lf 100616656707719) (lf 5436416071) (lf 66528306159669) (lf 16241279040)))) (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 7181279307) (lf 9298262528114529304756)) (node (lf 3154239499) (lf 96768768688294) (lf 14832804051) (lf 3326251)) (node (lf 5838659603) (lf 31339772796967) (lf 6510280784) (lf 85772107743256)) (node (lf 213014) (lf 68723839311925) (lf 68726792478797) (lf 11677491246))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 15906480331) (lf 1121530463204868280)) (node (lf 360314359609671692) (lf 132503030849681) (lf 1777753) (lf 3293509)) (node (lf 119307280507029) (lf 1515577) (lf 1941733) (lf 136349643374616)) (node (lf 1859747) (lf 1135011022027194524) (lf 9298240007367613317292) (lf 12214640694))) (node (node (node (lf 1812045835) (lf 136355683172466) (lf 1812045835) (lf 1812045835)) (lf 8633859947400709554314) (lf 4966629390) (lf 139104597278908)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 136903761928345) (lf 3309929)) (node (lf 1269787) (lf 136901614297257) (lf 66527500754985) (lf 133051376877596)) (node (lf 56628003282983) (lf 1876173) (lf 63228495937586) (lf 16107651130))) (node (node (lf 7453250302387237781643) (lf 12684992653) (lf 63227757748243) (lf 3244315)) (node (lf 14161436819) (lf 3825639445) (lf 53332555767837) (lf 10939924496)) (node (lf 1286173) (lf 103916399648939) (lf 59930565173323) (lf 1876003)) (node (lf 127005875364007) (lf 7047094345) (lf 66528305913909) (lf 786499)))) (node (node (node (node (lf 1335443) (lf 15704342624) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 15772246155) (lf 66528305946681)) (node (lf 122887) (lf 1450033) (lf 14564368533) (lf 3162419)) (node (lf 5838921751) (lf 30790016974886) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 139104396091627) (lf 15369355310))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 14027432077) (lf 68727329235005)) (node (lf 114908697059469) (lf 1080961228892078224) (lf 53332287348809) (lf 3162451)) (node (lf 119307817394325) (lf 66524816023607) (lf 57181517660230) (lf 95667980976156)) (node (lf 1384611) (lf 4362567736) (lf 132506990739664) (lf 16107618358))) (node (node (lf 2885902347) (lf 4094009387) (lf 5436416017) (lf 3187075)) (node (lf 5570224147) (lf 102816619585683) (lf 136354006106264) (lf 3244397)) (node (lf 32437539397651) (lf 833265998702641304) (lf 132506789404873) (lf 11678277678)) (node (lf 56628003266567) (lf 5839069255) (lf 133605898215603) (lf 548928))) (node (node (lf 112710479093899) (lf 1433647) (lf 14295916691) (lf 3227941)) (node (lf 86321931657363) (lf 4279914871868140961812) (lf 12839492372788570325020) (lf 9664200720)) (node (lf 88521223397525) (lf 103366643826842) (lf 59380809154602) (lf 15436374118)) (node (lf 8486322024707362447522) (lf 3837319128084159971336) (lf 139104933028083) (lf 1966147)))) (node (node (node (node (lf 4764803079) (lf 16912449632) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 6241755211) (lf 66527433523256)) (node (lf 96216999387271) (lf 35737416605713) (lf 9003002018649834406036) (lf 3277113)) (node (lf 83573018345606) (lf 101717107957927) (lf 1089999767986790562) (lf 10201251864)) (node (lf 1335331) (lf 139100906021037) (lf 139104127639725) (lf 133052584837166))) (node (node (node (lf 9740205152083657170950) (lf 138553901154406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102815948431499) (lf 8707854109071898132620) (lf 68727262117948)) (node (lf 114909770817677) (lf 63225878454323) (lf 48934106505241) (lf 3244381)) (node (lf 119307817394313) (lf 66524816023605) (lf 128108608643239) (lf 10469531676)) (node (lf 1482921) (lf 614467) (lf 132506722107568) (lf 12482773050))) (node (node (lf 10403029131) (lf 7315365933) (lf 132505178579089) (lf 3293443)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 14832787659) (lf 3309941)) (node (lf 102814874558611) (lf 33539064487979) (lf 136905372803273) (lf 12483584058)) (node (lf 88859811120682653817520134) (lf 6912794631) (lf 133605831098546) (lf 1876032))) (node (node (lf 112711552966797) (lf 216198623455920142) (lf 5973385299) (lf 3162407)) (node (lf 954862087519248530) (lf 16443154611) (lf 14832738461) (lf 9664503824)) (node (lf 121508719763613) (lf 35738222026805) (lf 130307900137643) (lf 16241680498)) (node (lf 1384489) (lf 13490512009) (lf 139104664576181) (lf 786518))))) (node (node (node (node (node (lf 286739) (lf 1966166) (lf 286739) (lf 286739)) (lf 3825606697) (lf 15638012041) (lf 139104664330421)) (node (lf 3154255887) (lf 97318524510375) (lf 5973385237) (lf 3162411)) (node (lf 5838675991) (lf 16443154581) (lf 53332488683600) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 1062978719843958954) (lf 100067235512366))) (node (node (node (lf 4764917767) (lf 1966309) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 6241755149) (lf 136905574121656)) (node (lf 1187857) (lf 132503030849709) (lf 48384350765078) (lf 3195205)) (node (lf 396347555212083208) (lf 101167352135830) (lf 958565) (lf 128653061865496)) (node (lf 1368227) (lf 1135011022429913260) (lf 139104127393965) (lf 12214362166))) (node (node (node (lf 900812294115631238) (lf 16242311282) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 5369315398) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 92487031319405306755432466) (lf 53332287234073) (lf 3342691)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 127008761233574) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 1745097) (lf 63779392733266) (lf 15369453626))) (node (node (lf 13624270987) (lf 12685025453) (lf 131955422724240) (lf 3326217)) (node (lf 14161207443) (lf 1482805) (lf 120960373571738) (lf 83572547584016)) (node (lf 12550627475) (lf 32989308665882) (lf 9150634525732254580904) (lf 1335382)) (node (lf 127005875314855) (lf 5973286983) (lf 68727329415253) (lf 16643981376)))) (node (node (node (node (lf 1335431) (lf 827488) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 7181262859) (lf 9298276040562678857908)) (node (lf 122891) (lf 96768768688270) (lf 16443416787) (lf 3178801)) (node (lf 47832446984211) (lf 31339772796951) (lf 1859683) (lf 10200834072)) (node (lf 213006) (lf 35738221912093) (lf 68726792478765) (lf 11677646894))) (node (node (node (lf 11208351879) (lf 16644874360) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 13758980237) (lf 2072701)) (node (lf 360314359609671688) (lf 132503030833297) (lf 53332287348821) (lf 3342661)) (node (lf 101715631349911) (lf 35737953558581) (lf 2007269) (lf 138548666662936)) (node (lf 434217) (lf 35738222010417) (lf 132507057856721) (lf 15369420854))) (node (node (node (lf 1812062219) (lf 138554706460786) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 1712209) (lf 139104060407996)) (node (lf 1204243) (lf 102816485367955) (lf 136354006204616) (lf 3342697)) (node (lf 1946378259) (lf 136901614297241) (lf 13282128667113555558440) (lf 136349911810076)) (node (lf 56628540153895) (lf 1876181) (lf 134706483716307) (lf 133053390143546))) (node (node (lf 1155085) (lf 15906349229) (lf 12470386349580669698066) (lf 3326235)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 68725987057741) (lf 95667175669776)) (node (lf 51131384569883) (lf 103916399648923) (lf 59930565173291) (lf 1335397)) (node (lf 127005338427527) (lf 5436416009) (lf 112434528969722038816768052) (lf 1876035)))) (node (node (node (node (lf 89070240874630) (lf 1966176) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 128656552321162) (lf 66528238960728)) (node (lf 3154239495) (lf 35737416622125) (lf 16443482325) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 30790016974870) (lf 133606435250403) (lf 102264782405656)) (node (lf 10805805208) (lf 103916399665309) (lf 132507057873101) (lf 126455514972206))) (node (node (node (lf 13356032135) (lf 16108011622) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 15906611405) (lf 68726792364093)) (node (lf 88520417992841) (lf 1466419) (lf 66526963769431) (lf 3277139)) (node (lf 101715094446217) (lf 66524279136297) (lf 57181517660198) (lf 100066027552796)) (node (lf 1417379) (lf 4362567728) (lf 132506990739632) (lf 133053121708086))) (node (node (lf 5033385995) (lf 4094042157) (lf 6510223377) (lf 3195139)) (node (lf 3422773267) (lf 133603213631667) (lf 1810643) (lf 3342701)) (node (lf 3959644179) (lf 1116994424628740264) (lf 132506789404841) (lf 12214255651)) (node (lf 56628540137479) (lf 6912811079) (lf 134156727894226) (lf 704576))) (node (node (lf 112711552835723) (lf 26941189349415) (lf 16309182611) (lf 3260709)) (node (lf 99516339658901) (lf 12416622771) (lf 16980353237) (lf 9664225296)) (node (lf 103914654638235) (lf 103366643761306) (lf 58830449360938) (lf 1966115)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 136905641320661) (lf 16241279043)))) (node (node (node (node (lf 1543626759) (lf 15435874405) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 7315497035) (lf 136905641238745)) (node (lf 79174434898054) (lf 35737416572945) (lf 48934106587159) (lf 3326265)) (node (lf 100065692762246) (lf 101717107957911) (lf 1876069) (lf 10201333784)) (node (lf 319523) (lf 139100906021021) (lf 130307900154029) (lf 136351119769646))) (node (node (node (lf 84122371432583) (lf 16108044394) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 5436432455) (lf 68726725247036)) (node (lf 114910844559501) (lf 32439284424723) (lf 66526426882073) (lf 3293533)) (node (lf 119309428072601) (lf 35737953443865) (lf 127558852821190) (lf 10469687324)) (node (lf 1876137) (lf 680003) (lf 1085497268139327664) (lf 12482797626))) (node (node (lf 11476770955) (lf 11879686315) (lf 132505178546321) (lf 3326211)) (node (lf 12013707411) (lf 8929061901273753084066) (lf 14832787611) (lf 3342709)) (node (lf 10537361555) (lf 33539064487963) (lf 136905372803241) (lf 524323)) (node (lf 100617059377319) (lf 127007083520135) (lf 2007157) (lf 15435874368))) (node (node (lf 918828891648401546) (lf 26391433527334) (lf 6241820755) (lf 3211559)) (node (lf 1237015) (lf 12685090997) (lf 16980353181) (lf 15369109520)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 129207851638955) (lf 16643981347)) (node (lf 3288670247) (lf 14564335817) (lf 134706483601589) (lf 827478))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279062) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 8560262142083443769480) (lf 9298276040563618513076)) (node (lf 139279) (lf 96218744414351) (lf 7852499029) (lf 3244331)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 6510313560) (lf 136349106503696)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 129207784521898) (lf 102266258800686))) (node (node (node (lf 9597689991) (lf 16241279077) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 14027432139) (lf 136905573990584)) (node (lf 216182128902242312) (lf 97318524493969) (lf 48384350666774) (lf 3227973)) (node (lf 88520954929301) (lf 101167352037526) (lf 1876195) (lf 16107372568)) (node (lf 1400995) (lf 1135011022429913244) (lf 8855504637150434525356) (lf 12214517814))) (node (node (node (lf 900812294652502150) (lf 16644964472) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 5369315342) (lf 139104597410012)) (node (lf 7674638256168252850316) (lf 102816619602099) (lf 66526963769369) (lf 3178857)) (node (lf 7969822190145161576584) (lf 136901614297269) (lf 1908841) (lf 128653330300956)) (node (lf 1368103) (lf 1876169) (lf 63779392733234) (lf 126456320278586))) (node (node (lf 11476885643) (lf 11879686285) (lf 1728595) (lf 3277077)) (node (lf 12013756563) (lf 3825639475) (lf 1810525) (lf 85771570872336)) (node (lf 12550627467) (lf 32989308600346) (lf 9150666052578913616040) (lf 786467)) (node (lf 127004935774343) (lf 7047028807) (lf 68727329415221) (lf 16912449600)))) (node (node (node (node (lf 1204363) (lf 1876064) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 12175328511995280900106) (lf 2039929)) (node (lf 3154239499) (lf 96768768655502) (lf 14832836821) (lf 3211569)) (node (lf 3691175943) (lf 31339772698647) (lf 63229100089443) (lf 10939990040)) (node (lf 180238) (lf 68723839311917) (lf 13429720636300764741676) (lf 11677728814))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 90067113590792198824411146) (lf 14832771277) (lf 68727329366109)) (node (lf 360314359609655304) (lf 132503030800529) (lf 66526426882133) (lf 3244363)) (node (lf 119307817394327) (lf 35737953558569) (lf 1892455) (lf 10469269532)) (node (lf 434221) (lf 35738154893360) (lf 132507057856689) (lf 126456051843126))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 6510223437) (lf 1139544861982818492)) (node (lf 1812111379) (lf 133603213615283) (lf 119311240331416) (lf 3178861)) (node (lf 1946378251) (lf 136901614280857) (lf 13282196222757233557544) (lf 138548935098396)) (node (lf 30239724199943) (lf 125358554317000) (lf 134706483716275) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 15906218125) (lf 12470512450370236071954) (lf 3178789)) (node (lf 46732801122323) (lf 4094074901) (lf 53332555702301) (lf 100065222246416)) (node (lf 414364153013288980) (lf 102816351084699) (lf 59380809351242) (lf 1876131)) (node (lf 127005875298439) (lf 7047159881) (lf 112434676543674628493180980) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 16241279072) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 1679437) (lf 66528238960696)) (node (lf 385039) (lf 35737416622121) (lf 14832803989) (lf 3326259)) (node (lf 100615582834835) (lf 30790016876566) (lf 1053968771944571042) (lf 10201071640)) (node (lf 10805805200) (lf 139100906021045) (lf 132507057873069) (lf 128654538260526))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 14832738445) (lf 68727262249052)) (node (lf 114908697059465) (lf 32439284441139) (lf 53332287348761) (lf 3293523)) (node (lf 119307280490633) (lf 66524279136281) (lf 57181517430822) (lf 102265050841116)) (node (lf 1482915) (lf 4362534960) (lf 1085497268139327664) (lf 136351656640566))) (node (node (lf 5033517067) (lf 3288702989) (lf 53331750395921) (lf 3227907)) (node (lf 5570256915) (lf 133602945163411) (lf 1810635) (lf 3285391)) (node (lf 3959644171) (lf 1116994424494424216) (lf 136904835915977) (lf 12215148598)) (node (lf 88858040197222780681601030) (lf 6912925767) (lf 134156727894194) (lf 786496))) (node (node (lf 95118293082253) (lf 26941189349391) (lf 133055135768722) (lf 3309861)) (node (lf 117108525703317) (lf 12685058227) (lf 14832803997) (lf 9664380944)) (node (lf 121506840682651) (lf 102816283967642) (lf 130307900334283) (lf 1966243)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 136905641320629) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 15436914790) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 6241787981) (lf 136905641238713)) (node (lf 95667176464522) (lf 11215841098488869093392) (lf 48934106488855) (lf 3277117)) (node (lf 1253401) (lf 100617327796375) (lf 827491) (lf 10201374744)) (node (lf 352291) (lf 139100905971869) (lf 139104396091597) (lf 138550143057966))) (node (node (node (lf 92919001391241) (lf 133056611369066) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 5436432399) (lf 139104664527069)) (node (lf 114910844690577) (lf 63225878470707) (lf 66526963769429) (lf 3318163)) (node (lf 6789122479188201341064) (lf 66524816023593) (lf 127558852821158) (lf 10469769244)) (node (lf 1482925) (lf 811075) (lf 1990771) (lf 12482953274))) (node (node (lf 13624254603) (lf 12684992683) (lf 131955422757064) (lf 3350935)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 1728715) (lf 3252619)) (node (lf 102814874558603) (lf 33539064422427) (lf 132506789159081) (lf 1335360)) (node (lf 96218610196615) (lf 15436677319) (lf 68727597867123) (lf 15704342592))) (node (node (lf 1171471) (lf 26391433527310) (lf 7852433491) (lf 3260711)) (node (lf 1677910035) (lf 16443187381) (lf 139103053717661) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 129758144512202) (lf 16644333688)) (node (lf 3825541159) (lf 15638077641) (lf 139104933028053) (lf 1876054))))) (node (node (node (node (node (lf 1138823) (lf 16643981398) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 1663051) (lf 9150688575524852891828)) (node (lf 3154255887) (lf 792729753094504590) (lf 14564368595) (lf 3309867)) (node (lf 3691175955) (lf 1499191) (lf 6510313552) (lf 138548129792016)) (node (lf 1812127759) (lf 35738221977629) (lf 1941613) (lf 11677466670))) (node (node (node (lf 11208302727) (lf 16242221170) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 14832738507) (lf 136904768684216)) (node (lf 360297316978098184) (lf 132503030849705) (lf 47834259308566) (lf 3260741)) (node (lf 84122774184073) (lf 100617260679318) (lf 1908965) (lf 133051108442136)) (node (lf 1466531) (lf 1135011022429847708) (lf 9298226494919463764140) (lf 12214599734))) (node (node (node (lf 1138699) (lf 16913399932) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 5369282574) (lf 139104597409980)) (node (lf 7674638256168252850312) (lf 100617462112403) (lf 136903762026649) (lf 3211625)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 66527500755017) (lf 16107405340)) (node (lf 30239724216359) (lf 1745101) (lf 63779392602162) (lf 128655343566906))) (node (node (lf 13624500363) (lf 15906250925) (lf 63227757764691) (lf 3293463)) (node (lf 14161240211) (lf 4094107701) (lf 68725987057749) (lf 9663963152)) (node (lf 837755303000948874) (lf 32438948806682) (lf 1925227) (lf 1335392)) (node (lf 100617059360903) (lf 5973352521) (lf 68727597867061) (lf 704579)))) (node (node (node (node (lf 1335435) (lf 15435874400) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 15772262603) (lf 66528306077753)) (node (lf 3154239495) (lf 96218677297294) (lf 16443449557) (lf 3244337)) (node (lf 5838659591) (lf 30239992635415) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 1745010702) (lf 68723839311901) (lf 13429788191944442740780) (lf 11677769774))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 15906513101) (lf 68727329366077)) (node (lf 79724190736521) (lf 797232803100295312) (lf 48934106603545) (lf 3342667)) (node (lf 101715631349909) (lf 35737953558553) (lf 57731273482279) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 35738154893360) (lf 132506789224625) (lf 128655075131446))) (node (node (lf 5033287691) (lf 3288703019) (lf 6510223433) (lf 3162371)) (node (lf 1812127763) (lf 133602810945683) (lf 136354006204568) (lf 3195245)) (node (lf 3959660571) (lf 136901614182553) (lf 136905372803303) (lf 11677319203)) (node (lf 56628540203047) (lf 1630279) (lf 134706483585203) (lf 138550948364346))) (node (node (lf 95117487743115) (lf 8707709976289488486540) (lf 16309199059) (lf 3195173)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 68725987057693) (lf 102264245534736)) (node (lf 414364153013288972) (lf 103366643826858) (lf 59380809351210) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 5973286921) (lf 112434676557187076642734132) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 16643981408) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 5436448843) (lf 66528238829624)) (node (lf 96216999387275) (lf 35737416622097) (lf 16443416725) (lf 3211577)) (node (lf 100615582834823) (lf 30239925518358) (lf 1089997568963535010) (lf 10201096216)) (node (lf 10805772432) (lf 103916399599773) (lf 139104127639757) (lf 16107552814))) (node (node (node (lf 9740205152083120300038) (lf 136354877866086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361732267) (lf 15906480269) (lf 68727262249020)) (node (lf 114909770817679) (lf 32439150206995) (lf 66526426882121) (lf 3342675)) (node (lf 119309428007061) (lf 35737953542169) (lf 56631426072614) (lf 10469507100)) (node (lf 1417385) (lf 581699) (lf 132506990543024) (lf 138550679928886))) (node (node (lf 9597722763) (lf 7315267629) (lf 53331750363153) (lf 3260675)) (node (lf 5570453523) (lf 133603213598867) (lf 1810587) (lf 3178869)) (node (lf 10404224881745549475850) (lf 1531963) (lf 136904835915945) (lf 12482723875)) (node (lf 88859811084653856798556166) (lf 5839052807) (lf 134156727763122) (lf 827456))) (node (node (lf 112710479126669) (lf 26941189316623) (lf 1744981) (lf 3326245)) (node (lf 954862087250813074) (lf 12148170901) (lf 16980353229) (lf 9664462864)) (node (lf 103914386186389) (lf 1548349) (lf 130307900334251) (lf 16241279011)) (node (lf 8486322024707295297670) (lf 15638012103) (lf 139104664576213) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 5436448781) (lf 136905641107641)) (node (lf 95667176464518) (lf 11215908654132547092496) (lf 47834326425623) (lf 3350935)) (node (lf 396330512580509704) (lf 828762948696850582) (lf 860261) (lf 15369175064)) (node (lf 417827) (lf 139100905906333) (lf 139104396091565) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 136355146301546) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 5436399631) (lf 139104664527037)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 53332287332377) (lf 3162467)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 1044962122311188646) (lf 10469810204)) (node (lf 1876141) (lf 11953940565911115726914) (lf 64329148555315) (lf 12483035194))) (node (node (lf 10403045515) (lf 11611234445) (lf 114912656949392) (lf 3211529)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 1728667) (lf 3187075)) (node (lf 10537361547) (lf 32439015923739) (lf 136904835670185) (lf 1335363)) (node (lf 127005338443943) (lf 13423403142) (lf 66528306159701) (lf 1966144))) (node (node (lf 1140973575) (lf 26391433494542) (lf 6241853525) (lf 3309863)) (node (lf 1677910023) (lf 12685058197) (lf 139103053652125) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 129758144512170) (lf 16912449571)) (node (lf 2751782921) (lf 14027399305) (lf 139104933028021) (lf 15435874390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2427c3fb0799 0x37c1b848518106 0x21560a4837090a7 0x19d242bc5130a75) (w 0x21660d786a90d7a 0x834191485b877e 0xc8a42fc32710bb 0x109442748618652)) (q (w 0x2196120828e90c7 0xc92433c21d06e5 0x15f2434c11703ce 0xb4c1b7486b8b96) (w 0x21be1be874690db 0xc8a438c3cf0941 0x89c13e4873822a 0x21de259850890eb))) (q (q (w 0x21e63de87bf0f9a 0x21ee0d382d70025 0xb0433686df0d21 0xcc41884691835e) (w 0x21fe1bf83ae90fb 0x1602440c2fd0c15 0x1654441c28b00c6 0x2152442c2370546)) (q (w 0x4040c6485586ee 0x222617982d8910f 0x16c2445c37f0761 0x7a429e488d8b22) (w 0x1e843ed854f111f 0x175a448c7df0f0e 0x16442be48938be2 0x225e2ac8620912b)))) (q (q (q (w 0xc5a44cc7630025 0x57c009489b86be 0x1e04009489d82b6 0x1d763ae8012913f) (w 0x4a3b3c7670025 0x7a414447598eb2 0x1db63b680129143 0x228e294852b0c89)) (q (w 0x201a3aac7550025 0x22963e987a50662 0xf32453c1e9064d 0x12cc3da48a989ee) (w 0x70a455c7a70f4a 0xcc440b48ad8422 0x19ba457c7a70faa 0x1a5e0d786970dc2))) (q (q (w 0x70a458c34b0645 0xefa3b1c7fd0ec6 0x14ac32348b38d42 0x1e040e148b58a52) (w 0x197433b4781905e 0xba442c465d835e 0x17c14742e9877e 0x21662f886248cef)) (q (w 0x189c29585f51159 0x1752456c1a30c4a 0x1941b748b78a56 0x1d9a45dc3711173) (w 0xa2245ec78d047e 0x9042c048bf8482 0x230e2f885d49183 0x211a462c5130afd))))) (q (q (q (q (w 0x1882463c8390a9e 0x153c3ff48c98be2 0x7a42a048cb9006 0x233e0f4828e919b) (w 0x23461bf837d0e99 0x1f2a469c38f0765 0xa3a46ac74906fa 0xe3c3ce48d7847e)) (q (w 0x1a5c1a048d98e62 0x19dc1b946979052 0x1d440094677847e 0x2376286881091b7) (w 0x5f246fc2f701f1 0x14ac2e948e189f2 0x8fc14548e38a4a 0x7ce0d181f291cb))) (q (q (w 0x158a473c2110b71 0x23a62db85b307fa 0x23ae3e2814f0e85 0x23b6293852b0c45) (w 0x23be08a82d10645 0x23c61fd84010b71 0x23ce3c584b30f35 0x23d612e826b0b01)) (q (w 0x2fa47bc2970769 0x23a247cc05b00c2 0x161c2d948fb842e 0x6dc0de835291fb) (w 0x240610982ae91ff 0xdc22d3c5290b4d 0x193a481c2f305f6 0x1433689058dbe)))) (q (q (q (w 0x8841148907835e 0x8a62a286148443 0x9f2484c2270501 0x193c002490b852e) (w 0x96c125464f8ca2 0x24361bb83b08ca3 0x243e19783310e51 0x1e6a0f8c1a303e1)) (q (w 0x1e1a488c7cd044e 0x219a489c7830662 0x73c140486786ee 0x245e2ee8638922b) (w 0x145e0d485250a2d 0x18dc10e85870afd 0x16dc1fe845e9233 0x18c2c2491b8b66))) (q (q (w 0xcc41da491d80c2 0x24862c8857e923f 0xa3a491c5db0b89 0xddc3244925843a) (w 0x164432249278bb6 0x22a627988a89253 0x1922495c48f0c0d 0xa2a496c4e50bb6)) (q (w 0xd8a497c25d04c6 0x122c23a4931857a 0x24d6152828c9267 0x16c249bc5870c95) (w 0x161c2d849398aa2 0x24f6249864a9277 0x1a84358c6df0d61 0x25062a28530927f)))))) (q (q (q (q (q (w 0x1e5c4a1c2970e01 0x251e19a87e2928b 0x1cda42ec85d03e5 0x8542b14949870a) (w 0xe824a5c5b10b6e 0xacc193494d84c6 0x25460db8354929f 0x18224a9c4890799)) (q (w 0x2556310862705fa 0x17744abc4bb0c2d 0x189410b856092b3 0x854313495b8c42) (w 0x257e2ed861492bb 0x4a42ec85d064d 0x2414350470d8e1a 0x241a350c3bf000a))) (q (q (w 0x182a15ac2b50576 0x4a482c6410602 0x14ac4aa41b18362 0x142c2ea49618c42) (w 0x2596169832692c7 0x16ea4b3c2d306e9 0x123c32249698522 0x25b60e787fe92d7)) (q (w 0x25be32083010751 0xf7a28ac5250a29 0x85c312497187ea 0x20c37649738c42) (w 0x40c0c449758f06 0x25e616985d892ef 0xd8a4bdc2c70645 0x177430b497d86fe)))) (q (q (q (w 0xff41f9854092ff 0x260e28985d29303 0x181a4c2c38f0761 0x16e24c3c2f90b9e) (w 0x15142dc49898a9e 0xcfc1da86190522 0x26362d083cc9317 0xdba4c7c8f10b66)) (q (w 0x62a4c8c2f90602 0x53c0c44993810a 0x265e1948616932b 0x15f24ccc0950315) (w 0xb4c2ea499b8b2e 0x70c2ca8564933b 0x16124cfc5fb0be6 0x268e28989a18822))) (q (q (w 0x176412285fb05b1 0x1d4428989a30ba6 0x12ec25249a5801a 0x26a61bb8372934f) (w 0x70a4d5c0850319 0x25cc4ad82f30b2a 0x41438749ad8c4a 0x26be1ea84a5098e)) (q (w 0x175c4d684a90f16 0x1e0c3c887510be6 0x44425249b18f26 0x26d61ea88f31367) (w 0x1e4c4d8878b0f1a 0x6224d2c783134a 0x26de0a489b18222 0x259a4dcc06d00d1))))) (q (q (q (q (w 0x154c29e49bb848a 0x16a44dfc1e3137b 0x8f42fd85f70386 0x1d4428989a30ba6) (w 0x14224d1c3c70f22 0x131428249c1889e 0x26b424684e29387 0x1e443a885f30bae)) (q (w 0x14124e2c9a51346 0x272627189c789ca 0x27144e5c78d11e6 0x131c4bb870e938b) (w 0x1d442f985d7135a 0x27364d181490f22 0x1a7c35b846d0941 0x43c08480050cb6))) (q (q (w 0x11c0c4874f0f12 0x23cc3c583d50292 0x1e4c23b85bd0f1a 0x1e2c4e289cd1346) (w 0x6324d1c411134a 0xf5425249a580fa 0x1e4c25489ae938b 0x175c3c58513135a)) (q (w 0x1d443c885f30ba6 0x27362778504935f 0x1d44479889d0e62 0x175c2fb879d0f1a) (w 0x268c00989cb01ca 0x91a44ec9af0ea2 0x17642c2887b04c2 0x4544d3870e935f)))) (q (q (q (w 0x4c16a80eb01f6 0x37c42e49a78ea2 0x1e6c3c583d5134e 0xb542eb85f3092e) (w 0x144c3c9889d0f06 0x1d444d18013135e 0x1e4c4da878a90bb 0x1d4400982d50f06)) (q (w 0x174c2ec85f30f1a 0x22764d1885d0aea 0x14ec2a18211133d 0x15d42e9889d07be) (w 0x21763c8875110ba 0x138c44ec14912ed 0x131c246870f0f16 0x1d442f985d7135a))) (q (q (w 0xd1c19249a38f22 0x1aac1df49a783c2 0xea24d6c44d0d57 0x17ec2fb88f502c2) (w 0x15dc2eb836f06ea 0x70a4d7c97905a6 0x3ec192859503c2 0x185c25283290f2e)) (q (w 0x1e443a885db0bf6 0x23d41368184936b 0x269c07a81910386 0x264c38786eb022e) (w 0x5240b384d712ee 0x1c3c887511392 0x26d42eb82c90012 0x1e2c1ea8783135e))))))) (q (q (q (q (q (q (w 0x26be0a4818882cf 0x1e6c47989b302cd 0x268c3c6878b07aa 0x1e6a0b3c79310ba) (w 0x268e2e985f3136a 0x23cc4d189b30f05 0x17cc3c5878d07aa 0x1e4c0b385750ba6)) (q (w 0x7944de416790ba 0x14f20f2c1c30b52 0x6dc4cf853b0066 0x174c2fd85f703ca) (w 0x21740b383c70a26 0x18ea0b3c7910ea2 0x142c29841e586fe 0x267e088818c90bb))) (q (q (w 0xd2c31249a3810a 0x26f60888312936b 0x272e38781030949 0xc84191802f03e5) (w 0x27464a08626939f 0x274e1e685930f2d 0x1c3a0b3c79102ce 0x11bc4e949d58696)) (q (w 0x12820b3c1670f22 0x84c19249d387aa 0x14f4106862693af 0x78c29e49d98aae) (w 0x17524eec55713b7 0x1e0a4efc5f50592 0x1a941df49d593aa 0x14f401983de8d4b)))) (q (q (q (w 0xdc24f1c53b13c3 0x153c31049e58602 0x27a62f8864493cf 0x13944f5c4a90a09) (w 0x27be45489e893db 0x18e24f8c2110ac1 0x21437549f38bb6 0x17d416485d693eb)) (q (w 0x27e6081870e93ef 0x182a354c6a9077d 0x27ee2e985d905f2 0x14224fec3d50a61) (w 0x8042a649ff8952 0x16c2500c5310a6e 0x2142234a039282 0x280c22584590dd6))) (q (q (w 0x15f4285878b07aa 0x24fc1df4a03881e 0xf345018796927f 0x280e3c981670f22) (w 0x272a502c3b30f0d 0x18824e5c4a9098e 0xf544e589419282 0x17cc2e9850b0f16)) (q (w 0x14224e5ca030f26 0x281e4a58a038896 0x1e5a504c4f30c89 0x1e344798791140e) (w 0x141a4e5c9cb02ce 0x15142d94a0789ca 0xda412e82469417 0x23cc2a28612941b))))) (q (q (q (q (w 0x1e342f9879b13c6 0x272c28985d30bb6 0x28461bf8360941f 0x70c11d87850f0e) (w 0x8743c887510aae 0x27ec4f182f90566 0x28342e9864b0f3a 0x1d4446285d900ce)) (q (w 0x1e4450783cd084e 0x272c0b385130afa 0x272e2a785b08ea3 0xc82506c32f0769) (w 0x237a507c323005e 0x6a428a48df81b6 0xb7e0d382de8a2b 0x7da0f7c1a303dd))) (q (q (w 0x14ac30341f78346 0x182629586088c0f 0xb7228cc1a90a31 0x69412342dd834e) (w 0x92e0d2824a848f 0x7d2124c1a50491 0x69c17041f58346 0x1816295860485c3)) (q (w 0xb6216dc1a705b5 0x14ac44042d9834e 0x182e295860a9103 0x15822d2c5290b49) (w 0x149c2b245618a4e 0x16a629485a88acb 0x22222b1c5270ac5 0x14ac4954889834e)))) (q (q (q (w 0x19460d286509257 0x24124c3c52b130d 0x67411749058926 0x152e28f854a845f) (w 0x10322f6c5230bd9 0x674118440d8772 0x153628f854c8463 0x17aa2f7c5230bdd)) (q (w 0x67c16145eb8a46 0xb060cf82c08587 0x163a0eac19b03a9 0x14842c6458f8a42) (w 0x11b61dd846c8b1b 0x8b2235c3bb08d5 0x66c0ec422d833a 0x75e0cd81d683b3))) (q (q (w 0x143a288c1a10a21 0x45c4d3450f8342 0x1a460cf8690934f 0x88234bc77b0d2d) (w 0x19640024221833a 0x196e32d80048cb3 0x12329c6530009 0x195c00246558caa)) (q (w 0x195e33681ae800b 0x6ba336c66f035d 0x19cc0d7466f8ce2 0x6be33a81ae8ce3) (w 0xefa339c6a3077d 0x1b7c35f43bf8d4e 0x19e636f86788ceb 0x1b3a341c6df0d05)))))) (q (q (q (q (q (w 0x1b8432946a38dc2 0x19b6370866c8ca7 0x1952339c6e10ce5 0x1b7433746558dba) (w 0x1a9636e86a48cdf 0x1233ec6d50cf9 0x1b5433840058daa 0xefe36a83be8ce3)) (q (w 0x199a330c6bd0cc1 0x1af435a46678d7a 0x1ad635e86ba8d4f 0x1aa232cc6bd0cb1) (w 0x1a7c33146a98d7a 0x19ae34f866a8cc7 0x1a22340c69f0d01 0x1a7c34a46898d3e))) (q (q (w 0x1a6e34f869a8d2b 0x4a32dc69f0cb5 0x6d400941a38346 0x6a60d48012836b) (w 0x4a0ccc1990025 0x69c00941a5834a 0x6ce0d98012834f 0x4a34fc75f0025)) (q (w 0x1dc400946bb8ed6 0x1afe3bc80128d7b 0x4a367c7750025 0x1df400946d58e5e) (w 0x4e37480128dbb 0x70a005c00b0385 0x440e1400f801e 0x70e1de85108023)))) (q (q (q (w 0x70a287c3bd0a1d 0x147428741c38a3a 0x144629285188a1f 0x241228cc48b130d) (w 0x12b435446df8a56 0x2c0d346e1896e 0xdf41d846e9801e 0x1d7e21985b68e5f)) (q (w 0x9223b5c2911409 0x9741d4477180ca 0xdc412e82488eeb 0x1964349477986ea) (w 0x1df60a783628d27 0x40c251490586fa 0x281637081ae930f 0x284e2ea848b0bb1))) (q (q (w 0x16c42dc82670b4d 0x192413585a4942b 0x43c084865a942f 0xe3432e4a19831a) (w 0x28762f989e69437 0x287e1eb83d10d41 0x15b2510c4bb1315 0x40c4d54a238a16)) (q (w 0x289e45d8248944b 0xed2438c46510e1 0x28ae2db8a298522 0x236a516c65b0d6d) (w 0x236e00780110016 0x258a517c3350c2d 0x14e419049638566 0xacc4304a318c46))))) (q (q (q (q (w 0x28ce14883b290c3 0x28de2a78a358b72 0x1c3a51cc9450765 0xf64223489d913a) (w 0x12ec4c343d98102 0x28ee07a817e930f 0x62251ec38f0c71 0xddc1d94a3f81f6)) (q (w 0x290e01581a29483 0x152a522c65b0d95 0x128a523c66d0d8e 0x28fc1914a4988ca) (w 0x29360a489929497 0x2612527c14f1325 0x285c3224a518652 0x26c44ea4a178bfa))) (q (q (w 0x294e2fe864493ab 0x16ca52ac54f13c5 0x176c3124a578b2a 0xeca52cc6390652) (w 0xc043254a5b86fe 0x297e180860694bb 0x6140c080d901ed 0x191452f864a81b3)) (q (w 0x236e3c888da94bf 0x152a530c0910d41 0x185c531c6130412 0x299e1d8878694cb) (w 0x13f627e84ff0799 0x25aa534c65d0da5 0xaac46d496b891a 0x1e32536c2ad14d7)))) (q (q (q (w 0x25ac52f4a6f93d6 0x18e412c858c94e3 0x154429d4a738c6a 0x24ee2a2893a94eb) (w 0x16c253bc2f906e1 0x16ca53cc3f707e6 0x1e1a53dc5b707fa 0x1e1a53ec291076a)) (q (w 0x1e7253fc1af071a 0x11f41e686350b3a 0x2a062c3879108ee 0x1122541c51313f5) (w 0x2a161eb84a50036 0x17b2543c5130af9 0x2a26309861905d6 0x17524b4c44b12d1))) (q (q (w 0x78c1924a8b8bf2 0x102c0458448951b 0x113c22686ab0cb6 0x16443ca810f0a12) (w 0x2a3e3a787890f1e 0x7fc00b830d03a9 0xfc422385350c32 0x19f41df844f0a8e)) (q (w 0x29fa0ffc7890f1e 0x8242a382e70d52 0x17744bf86130c6e 0x13ac0ff86b308da) (w 0x1e3c2c38a8f0f3a 0x34423d874f0f12 0xfc61ea84a1094a 0x19f620e84190885)))))))) (q (q (q (q (q (q (q (w 0x16c42d98a6d08bd 0x151452f83c3078e 0x19142ed83010c26 0x196a536c79b0c96) (w 0x110c375804f0102 0x16c4225845b088e 0x252a040c74f0f12 0x252e29687910896)) (q (w 0x110c027801b0cb5 0x2044a54a7f888e 0x129425080d114fe 0x1d3c3c583d511e6) (w 0x15142a386ab0f12 0x29b43ce85dd0c26 0x7fc359846d0b7a 0x11ec06883f10cfa))) (q (q (w 0x1e3c1ea84a1094a 0x1e2c272879b0f12 0x17b430b408191e6 0x2a242a581ab0412) (w 0x19cc35486c70db2 0x10ec511853a8357 0xf342508551079e 0x1e440d5847708f6)) (q (w 0x7fe3c987890f1e 0xe2c1f8c33d035d 0x236c1d983b505c6 0x1e3c14882ad0f0e) (w 0x16fc2b745478e9e 0xcf414e824f06c2 0xe543c287870766 0x236c2ed864906ee)))) (q (q (q (w 0x15142a986130c32 0x1ae427885470b72 0x19cc35286a90d1a 0x1bac27287890f1e) (w 0xf3c29d45478c56 0x11ec1e684a10aa2 0x16f4288854708ee 0x16442ce879503fe)) (q (w 0x1e4c3c8862b0b3e 0x215a0ffc44b0b0e 0x154450a8a8310e2 0x11b22a3c3c10786) (w 0x1b6625084a501a2 0x59c3ca856d0876 0x1e443cc81c30a8e 0x151e22585870f26))) (q (q (w 0x151c2ee8a6312fd 0x22cc36386c10d62 0x1e7427386730d52 0x113c226845303fe) (w 0x1e2c3cd87890f1e 0x1ada0ffc08111e6 0x1294068846d14fe 0x154442b45478942)) (q (w 0x7fc284487182ce 0x15b43ca41ff91e6 0x1b641e7843b10e2 0x22cc36086b10386) (w 0x1e243c7844f0d52 0x21c63cc85870f26 0x151a4a5c4290825 0x632511c44f07a2))))) (q (q (q (q (w 0xcf42a54a63893e 0x236a544c6170c26 0xc8c2a9824d0592 0xca448985b5035e) (w 0xecc1d882910406 0x3ec54485e70c62 0x10fc3c38a630946 0x1e4c3a7878f0896)) (q (w 0x1b1c35886d90a12 0x19cc35488b30356 0x1d3c51187990f1e 0x107428441ab8f12) (w 0x1b1c53241ab8356 0x17744e085b58ce6 0x16f4536879d09d6 0x1e6c3c4878f0356))) (q (q (w 0x204479878b09ca 0x82c46d41ab83fe 0x16cc1cf839d0a82 0x184c32583cf0a8a) (w 0x1214398879d0942 0x6ac27484e708f6 0x1e2c272879b03fe 0x206040879311e6)) (q (w 0x1d420d5c93f0db1 0x7fe3c883cd08de 0x13c23cdc2630b65 0x1e5a35cc6a50d72) (w 0x35c23540818102 0x15f206bc5c50b86 0x1032489c593081e 0x24fe2238443009e)))) (q (q (q (w 0x141a040c0810a09 0x23cc0404a23889a 0x298e20384448103 0xf6e0f683db0a85) (w 0xfde2a183f70a79 0x29b632485cf06e1 0x21ae2c8886b1251 0xb72544c08b0d41)) (q (w 0xdd41b98a8f85ea 0xfec200888c9523 0x2a560ae83729527 0x3c40754a97848a) (w 0x1dae3b58a7a9533 0x128254dc9d30f25 0x184431c4a9d88ca 0x15f411d85a88c23))) (q (q (w 0x2043c64a9f8b0a 0xf042a88a148103 0x2a8e2ed86169543 0x2232552c2d30641) (w 0x249c1d84aa78aa2 0xa4447e49278c2e 0x2aa619483b091fb 0x2aae27c84f50799)) (q (w 0x141a556c5db0c45 0x28de51b8aaf8896 0x2ac63378685045d 0xddc207876b0799) (w 0x24a4325857d0bfa 0x15b23b5c7910b22 0x13bc283462d8c5a 0x14ec01981ee9567)))))) (q (q (q (q (q (w 0xbcc16f40338a7a 0x189255ac327064a 0x14141948ab78952 0x29f42dd4ab98762) (w 0x1884313863d0652 0x112c25487970ab2 0x20427285070a0a 0x84c535845e9577)) (q (w 0x129a55ec5b30b62 0xf3255fc4690212 0x11345444ac18ab2 0x110c2248467089e) (w 0xf545428abf0942 0x138c1a7889c9513 0x2af42ca857511b6 0xf0c1e3848b13c6))) (q (q (w 0x279c4aa86270c02 0x2b0e3c587910a9e 0x2b1627384ab0a05 0x2b0e0408ac30f2d) (w 0x2b1e29d83f513c5 0x15d4564ca030b61 0xf32565c4a90f1a 0x138a566c4c9098e)) (q (w 0x227624384c7113a 0xc8c567c2f90c11 0x1c3c3c1834b0c46 0x2b4607d81030222) (w 0x2b4e52489af09c5 0x12a43c5889d15a2 0x153c5638acb0a9e 0x227656187970102)))) (q (q (q (w 0x1124255808b14c1 0x113c1ea8abf1512 0x1abc2064a61889a 0x10f40c580531432) (w 0x1e243c7844d14c2 0x2a263c585670e9e 0x1ab449f84eb0a0d 0x111c04580910caa)) (q (w 0x159c3a787891512 0x1e4c3c583d5157e 0x1e343cc889d0d5b 0x27ac4aa489d8f3a) (w 0x1e1c51b88d909ea 0x2042a784e50f22 0x1234216884e91b3 0xf0c2ac8954909f))) (q (q (w 0x1ab446c8796946f 0x1e343cc879d113a 0x98c10988da8d5b 0x192c2d985ff0c4e) (w 0x22762c889290a9e 0x192a46cc2fb11b5 0x1e5a544c59911ea 0x2b2244ec081113a)) (q (w 0x1e5c25485910a9e 0x1e5a44ec081113a 0x20444e85170ed6 0x29ea3b5c6ad0f1a) (w 0x22a244ec32914fa 0x1ab43b58a7d9576 0x278a356c78d0f22 0x1e443cb854f146e))))) (q (q (q (q (w 0x153c563476b8102 0x14443b580811577 0xd643c24ac38f2e 0x15bc31b826b06de) (w 0xacc2c385a704c2 0x18042ed85c5157a 0x25543108627078e 0x28dc3ce87950f32)) (q (w 0xf543c54abd8f22 0x20455e85450a62 0x1e6456187930a1a 0x18b406b4abd8f2a) (w 0x35e50083d50876 0x1aa445986c90d62 0x1414227844d09ce 0x2af4254850d0a12))) (q (q (w 0x1e7456187930f2e 0x20430687890f1e 0x1ab43ca878d0f32 0x167c44e89e28c5b) (w 0x276431385ff11b6 0x110a44ec54f13ce 0x2752530c3d514c2 0x101c271814912ee)) (q (w 0x176c2e1846514c2 0x14c42a286270c42 0x1d3c3c4878f07aa 0x1e4c28680810f16) (w 0x18b43cb8081113a 0x1e6435687950a22 0xd14311462d8f1a 0x2aec3cb489d8bfe)))) (q (q (q (w 0x196433f49d58102 0x102c100802103aa 0x14dc55f89b3094a 0x1e3c1ea8a610a62) (w 0x2af6286874f0f12 0x12a44ea87930f16 0x14443c687990c5a 0x1daa316c6ad0f2a)) (q (w 0x1b24500476b8a22 0x102425884ab0d52 0x1e3c1ea8a61157a 0x1e2c286874f0f12) (w 0x204306876b0f26 0x13944f587950f32 0x1e44356862d14fa 0x103c4cd462d8f1a))) (q (q (w 0x17fc1ca86488d5b 0xdcc07282dc8ed7 0x25524eac36f1337 0x8b24aac3c307fa) (w 0xc9a116c6570d06 0xd14312468385a2 0xe4c162837094c3 0x2af6180860894fb)) (q (w 0x1664561c39f0c95 0x2b2e1a486269593 0x112c2dc4ad18aae 0x2b5e018897095ab) (w 0x2b1a56cc5050f19 0x17d45304adb8a26 0x16dc15586ea94c3 0xca56ec44b08a6))))))) (q (q (q (q (q (q (w 0x11cc2ec4adf93b2 0x2b8e1fd8aa095c3 0x1e5a572c26b0c91 0x12d42844ae78a9e) (w 0x2bae1a5870f15d3 0x2a6a576c2d306e1 0x7fc232840f150e 0x174a0b3c75102ce)) (q (w 0x1e4c28a83d5153a 0x59c3cb854f1537 0x12a404084010c36 0x27e20b3c78b0c5a) (w 0x129423287510992 0x175a3a8c4a90942 0x1d424fcc5f5059a 0x20456d879307aa))) (q (q (w 0x1d460b3878b0c5a 0x139c21d8a810941 0x16c42c388710ada 0x142c4ff844b089a) (w 0x16f43c98ae3158e 0x1e543ce878b0952 0x151e56285468877 0x113456c84e70355)) (q (w 0x10ec1ea8547089e 0x1e2c0b387510f2e 0x1d3c3c4878f0f3a 0x12a43c6862d0b7a) (w 0x188c1948a6682cf 0x1394324837715ce 0x18b40b385f114de 0x1d443c58a9b0102)))) (q (q (q (w 0x18b425481670be2 0x84c53541678102 0x112c22985bb0dd6 0xf5442e89128877) (w 0x153c2ac879303fe 0x2043cb81ff8a8a 0xec22a3c78b0c5a 0x72c32e87518712)) (q (w 0x1c3c1a587870f06 0x12d420a824d0d56 0xf3446d84b10956 0x119423782f30942) (w 0x18942e985d50652 0x1d3c3c4878f0f22 0x1e740b3878d0102 0x110a42ec3d50c5a))) (q (q (w 0x236c2c3856915ba 0x21742ed85f50c6a 0x14541ea85310a6a 0x153c2ad85590f26) (w 0x15142a387950f2e 0x1e743c6862d0102 0x10ec28345478f16 0x176c2fa86350b0e)) (q (w 0x151c3cb86210c4e 0x59c3c680810c5a 0x11644fa443b8f3a 0x110c22384070872) (w 0x1e74277873100f2 0x17d446d85a10f1a 0x14d442e85f3079a 0x7fc28a854507aa))))) (q (q (q (q (w 0x1e2c2ad854f0f26 0x1564316843b09ca 0x7fe3c880810f2e 0x7fc22785010355) (w 0x1e5c2a7879307aa 0x139c2de87890f1e 0x1e2c3c6879d09d6 0x7fe31680810876)) (q (w 0xc4418a810b0585 0xdfc1c4865d03f6 0x1e1c12683b50762 0x1c3c34a834f11b6) (w 0x142425884b50d56 0x1e243c78aeb0f06 0x18842fa85bd0e9e 0x1e2c0ff86270652))) (q (q (w 0x10ec3ce84e709d6 0x18b43c6808102ce 0xf5443885b08217 0x14041df86b30db2) (w 0x1e5c085844b089e 0x139c275878b03fe 0x16f43c4878f0876 0x42e316879d0f1a)) (q (w 0x191a0ffc075017d 0x2b7446c443b8b3e 0x27a22a3c5910c8e 0x11bc45483cd0b3a) (w 0x151c28a85d30ad3 0x1e5c2a785590a0e 0x18844b9878d0f22 0x59c08585f10c4a)))) (q (q (q (w 0x23622a3c0810c5a 0x13944f4864904d6 0x17c44b986250a8e 0x20431681670216) (w 0x42e06786588103 0x6320b3c2d3139d 0x164c1e645478206 0x1c3e2ce8acc8c5b)) (q (w 0x18923a7c261048d 0x19b4346478f8c02 0x17f44ad468d853a 0x153c0f947918786) (w 0x17f41e647938ab6 0x165415585b68f2b 0x189c1a58ade8f2f 0x21c650b83cc90bb))) (q (q (w 0x23664548a530799 0x236e0c5814d1431 0x132a4adc2f913c9 0x27d62c88a9312d6) (w 0x62a50bc0fb0319 0xb943484a538292 0x26ee0b289ba94cf 0xf32535c5f30ba5)) (q (w 0x25ae2c88a9312d6 0x29be31182130b71 0x2a061e083c70995 0x217254dc2d706e9) (w 0x8ac2b9485d8a9e 0xf1c2ce8a5e953b 0x2b161a7862694bf 0xce432e4ad98aae)))))) (q (q (q (q (q (w 0x2b761e385a495b7 0x189256fc2b30641 0x213c3104ae78bfe 0x186c3224aeb8c8a) (w 0x1822577c59d0b62 0x2bce3118af1891e 0x68a215c42b00f5 0xdca57ac02f01c6)) (q (w 0x120c1744af7847e 0x5b41018255083e 0x87413e416d82de 0x9561be83b282df) (w 0xdd2174c33f0f69 0x144c2c2441f8482 0x2be610e828a8907 0x196a57dc393001d))) (q (q (w 0x1d4257ec15302aa 0xbac31c47518672 0x195a57fc3890762 0xec2580c293052a) (w 0x6ba19bc379066e 0xdd2581c293052a 0x1d52582c37305ea 0x2c1e3d58011001e)) (q (w 0x2c1a584c16106e5 0x121c2e94b078016 0x2641464b0b891e 0x2c3e1208372961b) (w 0x2c2a588c29714b5 0xa8c1454b138a26 0x2c5e17a8648962b 0x19461468651051d)))) (q (q (q (w 0x134258cc1df0a79 0x2c1a267c4cf0786 0xb5c1b844d18f56 0xe6c0ac817e960f) (w 0x2c7610881f49637 0x2b1c58fc4010799 0x2b82589c5131626 0x1752590c75510f6)) (q (w 0xa22591c2cd0bea 0x3941b74b2583be 0x98c2db4b2786e6 0x2cae0e2827e9653) (w 0x2cb60db82a311d1 0xea2597c42508bd 0x3840d34b3185ea 0x174c17c82d89667))) (q (q (w 0x9444834b358bb2 0x2ce611f8a90966f 0x1ef259dc1e90649 0x2cf61bb837f06e2) (w 0x2cfe0d281a3051d 0x7ba5a0c2610b65 0x7be29d85430422 0x16a25a1c22704f5)) (q (w 0x1d3c2be4b458866 0x23b4415474f8b0a 0x2d262a28532968f 0x241a5a5c2bd0621) (w 0xd825a6c3bd0a3a 0x190455e427384e6 0xac0168542957b 0x2d460188542969f))))) (q (q (q (q (w 0x2d4e2b785bf0c6d 0x14f256fc1c515bd 0x168c3254b558a9e 0x18b6478862c96af) (w 0x17124a7c1c5129d 0x17c44ce4b598a1a 0x70458f862296b7 0xb6258fc2d91112)) (q (w 0x109c17a858306d2 0x2d762cb86450c8e 0x191c26c83690b05 0x134c32444d98c8a) (w 0x222426e858506d2 0x2d741e684010c46 0x17c42ea85d301d2 0x136416c4b5d9616))) (q (q (w 0x3a45ae81c10a52 0x13662f885d50ba6 0x1ba42cc83990c8d 0x188444482f30a4e) (w 0x3a426c862512e6 0x13662f885d50ba6 0x2d762bf84290b09 0x2d7e3d889151065)) (q (w 0x2d7a5b0c3d5088d 0x8741208081012a 0x10042b081b905b2 0x2d7e2ea85d301d2) (w 0x4045b1c0950319 0x2d9e0be83a896cb 0x2c2c2008b5d0799 0x4442514b698a4e)))) (q (q (q (w 0x2db603e818a96d7 0x160a5afcb5f16d1 0xd3c374859b0476 0xf041e4840f099a) (w 0x2544cf458385e6 0x2a7a5b4c0810b37 0x2c2c26c858309ba 0x3a45af86231112)) (q (w 0x1d1a2c1c5d50ba6 0x232a54fc7c9029e 0x14b456387b116d6 0x160c25485d308ca) (w 0x23c410986228b07 0x14a437483cd0abe 0x15f42c28b230476 0x160c48984dd163e))) (q (q (w 0x17542e980e91616 0x2c7e2ca857e8b07 0x5245afc9990101 0x2dc65b1808096df) (w 0x11225b9c0fb16c5 0x26f43d84b7587aa 0x2c7c194880316ef 0xbcc29386e90476)) (q (w 0x18944b986211112 0x174c07482b30b06 0x2c35f45838baa 0x1d62444c827001e) (w 0x1d663e1800f0016 0x2c0d281a30511 0x17c5214b79801e 0x1d62521c28b0512))))))))) (q (q (q (q (q (q (q (q (w 0x2c9c52147598022 0x2de60088b7896f7 0x8cc5bdcb7b06e5 0x191c249860696fb) (w 0x443ae4b7f8c96 0x2e063ec800b001e 0xc9a5c1c2a31485 0x22025c2c1e7022e)) (q (w 0x169a440c5d51426 0x16cc2dc8b87885e 0x2e2e22985069713 0x2e361ba825d06e1) (w 0x834179831906a5 0x2e461fb83de971f 0x1f4a5c9c5130a85 0x14f25cac7db07aa))) (q (q (w 0xbec1b74b978a26 0x39e07385d69733 0x2e6e109820d0511 0x181a5cec39913a9) (w 0x2b94322493d927a 0xa3c11b865095cb 0x2e862cf8b2c973f 0x2e8e11b85990afd)) (q (w 0x2e96119892f06e5 0x18125ccc2f31731 0x68c1934605927a 0x2e9e1798326927b) (w 0xdca5d4c5910b65 0x17c43234bab80c2 0x2ebe28687ac975b 0x16125d8c4330b49)))) (q (q (q (w 0x149c4f14bb38482 0x9045cd4bb5878a 0x39e0738b06976f 0x2ec63238bb10c91) (w 0x2ee65a781eb0519 0xa325ddc1dd1619 0x2ccc5dec029005e 0x2f061928321177f)) (q (w 0x145c5e1c237163d 0x2f1616a82c70022 0x188c312840113e1 0xf0c4f88626978f) (w 0x2f265e38609091e 0x118623083c108c5 0x117a231c4b30c2d 0x1941b84bcb878e))) (q (q (w 0x2f3617c83011322 0x2f3e13082670511 0x2f4614680610495 0x84c10681b71736) (w 0x2f5601f813e97a7 0xe2584c39b1611 0x142422383ef0032 0x24a200cc4530156)) (q (w 0x192a055c59114ba 0x153c2d943ef9152 0x2f5e03e828a94bb 0x2f662ff83950c8d) (w 0xf325edc5910c8d 0xe743244bdd88b6 0x2f86113856e97bf 0xa325f1c5570a79))))) (q (q (q (q (w 0x189a5f2c53d042a 0x2f9e2aa83f70632 0xe9a5f4c4e50c95 0x19321d2c3a5037a) (w 0x14da1d3c4fd073e 0x23cc3c64beb8a1a 0x20342598b4691e7 0x12cc25d871a97db)) (q (w 0x1ca425a881697df 0x131438c4bf197de 0x3a416f44c58ff2 0x201a5f9c2f90b9e) (w 0xc825f8cbf1098a 0x100c0614bf585f2 0x204425a872297ef 0x1c9c25a881497f3))) (q (q (w 0x2ff6030828897f7 0xc9419080e105bd 0x220e121888297ff 0x1ea5fecbfd0519) (w 0x192c02c8c01886e 0x18b202cc17f030a 0x189c5c48623091e 0x854108828c8c5b)) (q (w 0x30162ad8b889807 0x2fc2603c2cb06e1 0x2de2604c4a90c4e 0x302e292851503be) (w 0xf2c29384cd0c41 0x2cca606c3c50a56 0x303e1b88373047e 0x512608c6010799)))) (q (q (q (w 0x3cc0a34c1381f6 0x305e30183cc982b 0x3066566834d1829 0x306e1e083c70999) (w 0x10aa55ec4931579 0x149c4f8405d80ba 0x13165f784c48857 0x1ba24f8c5f71411)) (q (w 0x6fc5d046e98022 0x2e8611b8b149413 0x2d3251bc3c5146d 0x238c4fd4b4d8342) (w 0x1e461e5879093f7 0xe9a5e3c8ed178d 0x6dc60243a7837e 0x30160e08c1897df))) (q (q (w 0x27a4c7c1bf131d 0x39a04ec09d000e 0x6fc596409f85ae 0x2cb60068b3881cf) (w 0xf542298087088d 0x1d663e187589673 0x3066509860b0ba9 0x2ad23c2c9990f09)) (q (w 0x144c4f04c1d83ce 0x10bc22f49e190ae 0x30862868532983f 0x1b92611c4530e0d) (w 0x9841254c2588a6 0x169a613c28917fa 0xf5429a45a78782 0x1f40e2828c9853)))))) (q (q (q (q (q (w 0x30b617a83229857 0x30be16f800903e5 0x30c629385290b65 0x23a2619c3d51071) (w 0x158a61ac1e903b6 0x7a45e345a78b4e 0x2e0411a81b2986f 0xc9261cc2c905aa)) (q (w 0x1945214c37986e 0x14f41fb85649877 0x15141e788cc8acb 0x15f40338246987b) (w 0x91a620c57f187f 0x2314543806704b6 0x311618086229887 0x311e31182f90645))) (q (q (w 0x16a62bf8b5d0b51 0x1b72624c011167d 0x20ac005800f0022 0x2e465c885429897) (w 0x313640285dd1011 0xa22627c24116f5 0x11940754c51846e 0x314e2bb85b281d7)) (q (w 0x192a62ac2d31101 0x78c28a4c578b3e 0x31661698aa51832 0x18162cf86050875) (w 0x2a9262dc26106dd 0x20ba62ec1670416 0x317e41588270bba 0x1b7444f85dd1111)))) (q (q (q (w 0x317c005800f0022 0xa1c18c836e98bf 0x3c00881a898c3 0x1ba2631c5250016) (w 0x440d14c65858a 0x211c2ee884298cf 0x154128822c98d3 0x19c434e4055833a)) (q (w 0x9462ee87b4845b 0x1a760a6814b0cb5 0x31ae632839706e5 0xdd2636c2a90515) (w 0x31be0ed8c6b98d6 0xc8a638c099051d 0x31ce1698aa5005e 0xbc0f08c650645))) (q (q (w 0x2dfc56e860698eb 0x45c0a14add9762 0xac014832498ef 0xff41fd862698f3) (w 0xb4c162860898f7 0xdd402f892e8c13 0x31fe0f3828e98fb 0x2ff263ecc7d06dd)) (q (w 0x37c1ba4c8184c6 0x321616883231907 0x15fa643c91d10c9 0x2e22644c5a904ce) (w 0x7a419045a78b4e 0xc940f18c649917 0x78c5c84c8d8646 0x32460b18a42991f))))) (q (q (q (q (w 0x318a649c2bd0625 0xdc264ac3450692 0x443864c97872a 0x1c7c005871f001e) (w 0xd1c0ed83249933 0x32761198b269937 0x327e008800b0349 0x117a650cc631831)) (q (w 0x328e2d985b90b3a 0x17f41e6859d07dd 0x329e1638320994b 0x188a019c54f0065) (w 0x11641e64ca98be2 0x44408087189957 0x32b630e85b28203 0x3c008800b0ecd))) (q (q (w 0xac125828a995f 0x40c3de4cb1800e 0x40c3d24cb38e26 0x4a080c1010e22) (w 0x20346574cb5801e 0x4400586bc995f 0x222240ec81d001e 0x73c13f4cb78022)) (q (w 0xeca65dc0831973 0x1f5437b8cbd852e 0x330604a8448997f 0x44418a4cc387aa) (w 0x14cc2ed8962998b 0xec24b1c61510fa 0x31d41924cc7865e 0xd8c028822e9993)))) (q (q (q (w 0x17e440a422f86c2 0x214c0d14ccb9032 0xc8c0178301179a 0x333617c82fd0642) (w 0x9fa667c5f51029 0x2dcc1914cd1812a 0x1e3417e82f919a7 0x1e9c457831299ab)) (q (w 0x336615e8cce99af 0x185c30a83ed0a95 0x18b21f6c817115e 0xfb42ff8a5d0a9e) (w 0x1974409880f0d96 0xa440fd8293039e 0x202c406827d0502 0x176c17181bd0eca))) (q (q (w 0x1e9c3ea878d05fa 0x336445743ed99aa 0x33663d38315062e 0x143c66b85c5199d) (w 0x197432c86c30576 0x894113821f035e 0xb8c3b2880b0fd2 0x73c0e681c70bb6)) (q (w 0x284210fc7a719b2 0x206440a8ccf857a 0x332a66bc5ff0bea 0x335c4578c9310fe) (w 0x336410f83ed04ee 0x1f5466a87a70f1a 0xc5413b83b4843f 0x1e9c3c688af07da))))))) (q (q (q (q (q (q (w 0x264410e87d519aa 0x196243fc21f0f7e 0xe340d78ccb8112 0x71c0e68277075e) (w 0x1fa41898315057e 0x204a66bc7651016 0x203c2e2850b0066 0x6e413d81cf0612)) (q (w 0x163266cc7a70f1a 0x18dc369858d8842 0xa4c1d5865d0c72 0xfb466b832d19b2) (w 0x17fc2fa8819102a 0x874124856710fe 0x87c3df8bcd1322 0xb8c0de87651016))) (q (q (w 0x33543d3878d0bb6 0x4443fc421f8faa 0x33543d3821f07db 0x18542978b4a843f) (w 0x1cec27d86488a5f 0x176c55b487f9012 0x1fe427786390a0a 0xffc05a8042956f)) (q (w 0x14ac2938620816b 0x250e4a187de99ab 0x254266bc2d30bad 0x7a45e74951837a) (w 0x336e272818099b3 0x1bd266ec1dd0519 0x139c3544cdf8106 0x286e1c48a1a99c3)))) (q (q (q (w 0x2dea671cc791131 0x139c3554ce584d6 0x13044e04ce789d6 0x33862758ce099d3) (w 0xc92675c2c90ec5 0x2ffa676c1ed022e 0x22941d84cef8b7a 0x33ce1f4861299e3)) (q (w 0x76267ac0f508e9 0x33de13d827d003a 0x159267cc159180d 0x1d8a67dc53d1806) (w 0x8fc63e4cfd83b6 0x33e667c889898fb 0x33da67fc06d02f5 0x50267bc6570cf2))) (q (q (w 0x19e40eb4d01822e 0x90c1454d038cae 0x239604b88e49a0b 0x339a683cb4f1721) (w 0x13bc39d4d098cb6 0x184630885049a17 0xec4674865d19ce 0x18441d84d0d8ea2)) (q (w 0x16cc1848b488c23 0x296c50882910762 0x142c2bb85130ffe 0x200c10e837f0baa) (w 0x2d263e988010f4a 0x296a687c1550c9d 0x153c3114d118522 0x345667887d29a27))))) (q (q (q (q (w 0x200a667cccf1009 0xdfc6784d178ab6 0x77c5f14d198fa6 0x554048890697c7) (w 0x18dc1b2818d04ae 0x284452d82bb0616 0xdfc3b087fb0fce 0x8744458d1b8656)) (q (w 0x34642fa876303f2 0x1f4c3d28b490bb6 0x1e946678801046e 0x2e225a4c21d0fa6) (w 0x232c667ca5d04c2 0x1d8a68ec52d1006 0x2b8c24384cd069a 0x344c4f382a70546))) (q (q (w 0x18ac68c88031a3a 0x175c2b385150ace 0x2d263de8b490baa 0xdfc1d8832d1a35) (w 0xa9c15187629a37 0x1f4c68d87a49a3b 0x2d243de85db043a 0xaf410e8a109693)) (q (w 0x1f4c3d28b49100a 0x103c2c04b498f7a 0x1ff45668d1f8b26 0x160421285b69a43) (w 0x1d8c1e685950546 0x17d42f9855b0ab2 0x1c6469086250c4e 0x1ff44458329065e)))) (q (q (q (w 0x348e1f185309a43 0x34644008d211005 0x18da68cc7d30f4a 0x222c3e94d21989a) (w 0x19bc342822e9a4b 0x1fec5088a5b049e 0xcb4195837f0ec2 0x201415e87d31a4a)) (q (w 0x1a161388d190f4a 0x115c2a28d230a11 0x1a3c67385b3053a 0x19742c3856b1006) (w 0x18dc31c82910cde 0x1fe468d8a5b0446 0x9c43b087fb0fce 0x17542ed87ff06fe))) (q (q (w 0x1454445832d0656 0x34662b387d30f4a 0x114c68dc9ff13cd 0xaa431b86f50bb6) (w 0x153c4e585b90b0e 0x161c68e8a5c9a47 0x279c2ed85f50c6e 0x348c22585090952)) (q (w 0x22943fc837f1006 0x1a143e98d191116 0x178c359846a9a33 0x54c2e285c90ce2) (w 0xdfc50883630446 0xc5c00e818c9a47 0x88c0a98b4d021a 0x28441b18d230456)))))) (q (q (q (q (q (w 0xaf41bf87610ff6 0x2014692832d0656 0x1e945a486851a32 0x622342c7bd0fa6) (w 0xc5a185c3630616 0x1f457c4b49838a 0xa3257cc18b06ca 0x2f445924d1980fa)) (q (w 0x349657e86aa9a47 0x349e3d28cc70e31 0x632694c10d0c9d 0x195c327810d00fe) (w 0xec414d82990656 0x1cea695c37f14b6 0x1a3c14e4d2d8efa 0x54c0aa866f1a56))) (q (q (w 0xd8c127832d0656 0x1f9c52d8a110762 0x9c43d287610ff6 0x1a1415987d306fe) (w 0xe143be429d8f7a 0xe741cf8762870b 0x229468b8ca88cdf 0x1a163e983b10652)) (q (w 0x200a347c5531751 0x17c43128bad0e1e 0xec4387c329114a 0x13f23bec7d30ffa) (w 0x345e2cf864b14f6 0x84c654891f100d 0xa44404866f042a 0x34ac38783b49a57)))) (q (q (q (w 0x20243d287fd0522 0x8a2387c7d3053a 0x1a1433742298bb6 0x1a1614e880906ee) (w 0x71443e835b1325 0x17c42c88807184e 0x1e943de86490c96 0x1df427d829d1012)) (q (w 0x1a143e9829d1012 0x200c0c886f50e1e 0x100c1ff85b88d0b 0x34ae45283b48efb) (w 0xa7440489e919e1 0x165c6134d2f8fa6 0x25cc6548acd0422 0x34bc31f8cf1069e))) (q (q (w 0x202433783770ffa 0x13ec3e9870f053a 0x46a697c29d1012 0x32c40a2814701e2) (w 0x309c5e988f10082 0x16742c883cd0ec6 0x192432585f70bf2 0x1ff414e88091a2e)) (q (w 0x200c14e880909f6 0x1a16342870f1a5e 0x1a1439d82550fa5 0x2be2387c2910f7a) (w 0x33c2697c14f06fa 0x34bc39d4d318be2 0x1a1438787bd0fa6 0x1c3e53d88a88d0b))))) (q (q (q (q (w 0x175a58ec02b1639 0xa445064d2f89a6 0xeb61bb83ac9a67 0x62469ac35b0625) (w 0x4043d2832f1a4e 0x1f4c3428d278e32 0x71414446858f7a 0xecc3e94d37843a)) (q (w 0x11f42f74d398522 0x1d8c153880288fb 0x21fc2ff864b04ce 0x1e94404891f100e) (w 0x1f4c1bb829102d2 0x7ec68145ef9a72 0xaf443e8c930042 0xc5a0fdc37906f6))) (q (q (w 0x1ffc32781d3021a 0x8741278b250cae 0xcac0a9815506c2 0x1f9c1d983b106c6) (w 0x201415e87610ff6 0x19bc3244d0383f2 0x4345a44d3b9a06 0x93c3b18b4d179e)) (q (w 0xd842e285ff0c96 0xcac0a981550cde 0xd8c68188a5065a 0xaf43e983b30762) (w 0x34ec2ed87a5100a 0xa7440487d30bde 0x7ea2f7c7bd0f4a 0x201c452891f0a5e)))) (q (q (q (w 0x17143e987610ff6 0x7ee3d28805057a 0x189a297c59f1005 0x16742ad8b49959a) (w 0x1d8c4018d03869e 0x7ec2ff87fd0a5e 0x19242ed864b04e2 0x1ef414e880906ee)) (q (w 0x192a0fdc6850bde 0x167c3b1452f84c2 0x7ec482873a8bdf 0x1a1440282bd0fa6) (w 0x30020fdc7bd0f4a 0x5fc0c1864d0322 0x39406d81bd05f2 0xb8617082db001a))) (q (q (w 0x60c0c8826d1801 0x3407280db02fe 0x192c2e68bf3166a 0x2012170c2e10c92) (w 0x1e943de82bd0d0a 0x7ec69387d28d0b 0x13ec69641fb8f7a 0xdf427d873a920b)) (q (w 0x1a140fd87d3120a 0x7ee14e88090f7a 0x1d8a14ec5f10c91 0x2ea45e94685869e) (w 0x17be2f78905842e 0x193c047810d0319 0xc2c580815302aa 0x2aa2185c3b10766)))))))) (q (q (q (q (q (q (q (w 0xcac1d84c0186fe 0x123c4c7430b8616 0x2974689862d0c4e 0x1ffc3fe88031196) (w 0x34b604a827c9a4f 0x1d843fd87e70615 0xdfc3c587a50617 0x7ec3de88090fa6)) (q (w 0x14dc1f2854c9a77 0xc340c64d3d8a66 0xccc0e38310861b 0xa040c383168667) (w 0x343e0a98d0e9a7f 0x41c6944d418cae 0x34a61138360820f 0x1ef43d2830b0fa5))) (q (q (w 0x1722185c1fb0f16 0x143c23ec5c508fa 0x195c32e86750db6 0x13626a1c32d0656) (w 0x22415a44d98a26 0xa0413d801b052a 0x351643e831506b2 0x35126a3c37b039e)) (q (w 0xdec3b087fb0fce 0x1754114853c9a8b 0x106c2c742298a26 0x20042b9856f1a93) (w 0x1b4c15983590452 0x1d841bd87fb0cba 0xb845f84d4b86f2 0xfdc2a284fd0c32)))) (q (q (q (w 0x1ff428982290a7a 0xc2c1be873b06ee 0x229440387d30f7a 0x14c08542299a76) (w 0x2004113857306ce 0x70c6a583130452 0x71c0d786570cea 0x16f46a281c5039a)) (q (w 0x351c3ff837906f6 0x1f4c1858807114a 0x7ec3c58d3b0c56 0x1fec3b087bd0f4a) (w 0x344235410b8fce 0x1a9c2e285c90bbe 0x89c68783668453 0x195c33a82290a1e))) (q (q (w 0x2d2c19981cd035e 0x42c40282bd0626 0x1d843fd87e71a8e 0xdec0fd878b0f4a) (w 0x1f4c3de830b06f2 0x1c62085c8a5100e 0xa72114cacd141a 0x176c43f42e189f6)) (q (w 0x196406883338b8e 0x9ec13f82250036 0xc5c19683ab035e 0xb8440282bd1696) (w 0x1d843fd87e7039e 0xde41bd83770c56 0x350a112c37d0e76 0xdec18883ab1686))))) (q (q (q (q (w 0x13ec49b446b857a 0xcca2efc0530ae2 0xd9c2ef865901aa 0x1b6c23e850f044e) (w 0x6bc32b865d0cea 0xaf423581cd038e 0x1f9c11282e1100a 0xddc31587610ff6)) (q (w 0xdf439d837906f6 0x1f4c185810b0c1a 0x7ec3c587a50f7a 0x260449c410b9a76) (w 0x7ee4f88caa838f 0xb62047c08f1995 0x16442db422581d2 0x191c285892285b3))) (q (q (w 0x89c40085911242 0x6ba185c367043a 0x24457e43338bc2 0x2022235c189031a) (w 0x2e4223ec7bd1116 0x1a54160450f8a26 0x2be45088ce702a6 0x3434148824f19d2)) (q (w 0x1f9c1bf861114b6 0x1ef418387610ff6 0x16f44038339067a 0x3432160c7f90216) (w 0x177e1bf8a5b0526 0xcf43b087fb0fce 0x1ef440382c10f16 0xb06404847d0ff2)))) (q (q (q (w 0x339c2608cf30a11 0x296c31b82570cba 0x1fec3f3837f122e 0x201c3de87f90ec2) (w 0xce41608c4d100a 0x2024403847d067a 0xd141a487628583 0x1a562ad87628ceb)) (q (w 0xf343b1846f13ed 0x16542c9855b0ab2 0x1a9e3fe85b70b72 0x103c43fc2370b01) (w 0x156c2d583cd0ec6 0x298431286270be6 0x112c4ff8c7b0ffa 0x11f4194810b0d4e))) (q (q (w 0x1fe44048a5b0522 0x2632491c2c10f7a 0x24de31288ad0be6 0xf342ea85a119d5) (w 0x156449b8b0b0c36 0x1ff42db85b9184e 0xb944be49378216 0xf4c673865d15fa)) (q (w 0x1bd404283d9088e 0x17cc12683cd08b2 0x12a453086250ec6 0x1fec3f385070a12) (w 0x112c10187610ffa 0x14b428a893718f6 0xa444918bef1a4e 0x1ef43fc880914b6)))))) (q (q (q (q (q (w 0xb0423e83290216 0x17cc585862487b3 0xf661ec880288fb 0x248e3de8d111011) (w 0x24de12d82670b01 0x26363de8c011011 0x16dc2dc85a11581 0x2b0622c8bdc9423)) (q (w 0x1d8c23e8b439422 0x349c296851513be 0x17cc4ff862488fb 0xa5c37a8459079a) (w 0x112c4c68c7b0766 0xf643c587fd0d4e 0x1fe4404837f0582 0x1a9e49187bd0216))) (q (q (w 0x222c37a832908f9 0x20045f782271216 0x1e2c04a87fd0d4e 0x42c40482c107b2) (w 0xf6640189230f7a 0x11f615682ab0ec5 0xa4413e80870dea 0xd840698a668d4f)) (q (w 0x27cc55c49ff86ca 0xf4c227844294cf 0x103635786ab081a 0xd0415981ad045d) (w 0x2bf407d80ff0646 0x1034344869b08d6 0x55453384eb09ce 0xca41018d2715f2)))) (q (q (q (w 0x159c49183b114b6 0xc1c3b087fb0fce 0x1ef4404837f0ff2 0x42c3c582c10c1a) (w 0xf9467086c881ff 0x14345f585331a7a 0x2ff46538ce2835b 0x6b40e2828d17fe)) (q (w 0xca41018d2714ce 0x200449183b114b6 0x1fe43fd87e701fe 0x18343de880906fe) (w 0x1e2c1ec88050582 0x2ef444c40ff8216 0xc845fe8bbe835b 0x1f4a117c1e91676))) (q (q (w 0x179448c43e59246 0x1034159865d06c2 0x62c07d81550646 0x1fec3f38095031a) (w 0x1ef42b3810b0ec2 0xa4c53384eb09ce 0x145c1d88a5b0406 0xf944c68d270a5a)) (q (w 0x1ef4404837f0ff2 0x3fc1ec88050582 0xacc4e743d98fa6 0x2fbc693852d1a52) (w 0x200c4c68a5b0522 0x42c160880906fe 0x3fc3de880104e2 0x2f2207fc7d307b2))))) (q (q (q (q (w 0x2f02160cbc705f2 0x191a1eccc351106 0xa9c48243e585f6 0x8dc61a8288881b) (w 0xbf41f2446b8546 0x2fc4501898a87cb 0x1a263fc88070e32 0x29ec2a2895f074d)) (q (w 0xd0c3b185ef0b66 0xed439d82910d12 0xca420683b106fa 0x1a6e403810b0f7a) (w 0xdec35483f10769 0xecc22a8457097a 0x2ac27285070a0a 0xaa43b186f505c6))) (q (q (w 0xf642358291054e 0x1ff43fd87e70b22 0x42c3fc87bd0ec2 0x322c28a43d9900e) (w 0x2f021f8c2c91516 0x11ae0ed845597fa 0x34741178a090ec6 0x13ec32543f187e2)) (q (w 0x34403f8112920b 0xd742e481890316 0x1ffc286856f06b2 0xc1c2c385ad111e) (w 0xaa437a87bd0216 0xcf40d78667120a 0xb8c39d837706f6 0x347412a83b3076a)))) (q (q (q (w 0x1ef43b087fb0522 0x62c0118d0e8227 0x152403e8657031a 0x88c5f585330516) (w 0x309c2b781c5043a 0x6e417188e90b0e 0x33f45ff43598a1a 0x8bc3ff8a0906b2)) (q (w 0x1444344811d0226 0xf6440083f1100a 0x1ff43fd87e70d36 0x201c08587bd0ec2) (w 0x29ec1f741139006 0x3fc08987d286b3 0xe9c397873a8227 0x17bc2d98a7b0c3a))) (q (q (w 0xca41a286751a3a 0x18921ecc10b0f7a 0x17fc05583f193da 0x53c52545499a3a) (w 0x19bc44c873b178a 0x156c5e083ef03ce 0x8bc5d4888314f6 0x1ef43fe85910a92)) (q (w 0x19322a4c3d90216 0x14141d984e506ee 0x17fc2d686250952 0x200c1488d1d113a) (w 0x71461345ef8216 0x139432285330c3b 0x2014254850d0a0a 0x17fc4ef85450c4a))))))) (q (q (q (q (q (q (w 0x8bc3ff8515113a 0x15a2326c8010216 0x17c442c85d311e2 0x167c50545698ffa) (w 0x7140ed87630a66 0x15a44028bff0a1a 0x8bc3ff85150c9a 0x15242f788010216)) (q (w 0x1fe4089880307b2 0x28a2089c0ff0fa6 0xd1c3b143d98652 0x45444c45498686) (w 0x193651482888bdf 0x32a414e840109f9 0x22a4324466790b2 0x220e503864a8d37))) (q (q (w 0x2ea2089c1130f15 0x16443fe83d911f6 0x1d8c131860491f7 0xf941098c43120b) (w 0x24341f749198b22 0x164447d891914f6 0x23ee19482710ffa 0x200a48cc21713b5)) (q (w 0x290432348fb91f6 0x30fc49049238bf2 0x23a414889230a2e 0x9c43fe81b9037a) (w 0x44c07f85910fa6 0x257e52087d29247 0x854446844b1106 0x3fc2c887f90ec6)))) (q (q (q (w 0x17344e7498d8522 0x96c13189210876 0x3fc138898d036e 0x257a4c6c10b0226) (w 0xf3422c86f5052e 0xe8427e89290bee 0x23a453d81b707de 0x23ec3fe898d05b2)) (q (w 0x44c07f85910fa6 0x974302495f9246 0x24842be8067048e 0x9c4491895f0a2e) (w 0x248e07f85910226 0x144c4afc2c91515 0x13f412a873a931b 0x116c49c49db8ffa))) (q (q (w 0x1f4c14882af13b6 0x2abc16c49db8b22 0x6f405584e513b6 0x9c43fc87bd0372) (w 0xfba4edc0ff0226 0x1a3c53d876304ba 0x16443fe8c43118a 0x23ec1058bfe9517)) (q (w 0x24141388a8b0216 0x2ffa482c2711516 0xfbc12e89210a72 0x2ea43478a7b0ec6) (w 0x248c4ed8a8b120a 0x9c408587fd0b22 0x1f4c07f811311f6 0x24160e2853491f7))))) (q (q (q (q (w 0x101247dc8fb1005 0x1574020844b0952 0x1d8c283850514f2 0x192c2fc84e509fa) (w 0x31a020c7fd0c8e 0x64401e821b0b56 0x10404186f5055a 0x1cec1bb807d038a)) (q (w 0x9541d9887504f6 0x42c1a387bd044e 0x248e4ff83b084ab 0x185430c84810bd9) (w 0x102425e84f08903 0x16e422585070a12 0x161c2b884810a8a 0x197402086b50db6))) (q (q (w 0xde41d5873b1606 0xa4c491837706fa 0x1d8c0fc82550522 0x42c18387610ff6) (w 0x16f43de82270c56 0xaac66f88748083 0x6dc2cf88e90522 0x10212ac7bd0ffa)) (q (w 0x163a020c10b12be 0xde419e848194d2 0x13c61d983b506f6 0x14c423b83d30d49) (w 0x151422c83cd0da2 0x16dc53d86f50b1e 0xa4414b82930b66 0x15cc2c3841b09e2)))) (q (q (q (w 0x104402850d17c2 0x1fec3f3868904aa 0x201c31587610ffa 0x1fe43de87ff044e) (w 0x10640085151006 0x9565f08d490ae5 0xde41da833d19ed 0x1d843fd83b306f6)) (q (w 0x89c403810b060e 0x1a42278c52d0f7a 0x1cec1b0836502a2 0xc1c3fd82e3073a) (w 0x16f43de82270216 0x161c2858be082a3 0x154c0f185b30a7a 0x154422d85b88bdb))) (q (q (w 0x19242ce89528d23 0x17e40a885d70c8e 0x1ff42f687630592 0x546348810b0f7a) (w 0x19242ce85f70799 0xdf439d84fd0c96 0x16da352c7fd06ee 0x1a940a8859f03f6)) (q (w 0x54634887bd0ffa 0x7ee3de814f0e75 0x13f40c880f302fd 0x1d8c0a481fb0cde) (w 0x42c3fe85ed06ca 0x1a9634887bd044e 0xf3415986030609 0x6140a480770616)))))) (q (q (q (q (w 0x1ef41a180f302fe 0x6443fe84fd0216 0x19bc0fd83648617 0x602301c7bd06ee) (w 0x7ec03a84fd0322 0x1ff41b286a50292 0x7ee34887bd044e 0xe9c0c284970c0d)) (q (w 0xc2c3b1859f00ea 0xdf439d84fd0322 0x1a244df860303f6 0x1a440a888050a22) (w 0xa5c14a82930dea 0x42c3fe84f10522 0x1043de8801044e 0x3fc3e988fb1006))) (q (q (w 0x29045d640418226 0x96c68b41518b22 0xddc1be82470e76 0x24842be83b300ce) (w 0x1ef43fe81510a2e 0x116446c41518b22 0xa5c16c8a7b0dea 0x1ff42c881510522)) (q (w 0x10ec33a415184e2 0x7ee3fe85f10cce 0x9ec20d81c90901 0x20142868be10ae6) (w 0xdf41bc873b03f6 0x1fec1d9837706f6 0x89c315810b0ec2 0x2aa42b442478f7a)))) (q (q (q (w 0x106c369858e8617 0xae45f085730cba 0xc2c402850d1a52 0x89c31587610ff6) (w 0xa4c14a82910f7a 0x143412a430b848e 0x19740fd86d3100a 0xddc1be83790e76)) (q (w 0x91c14a82930616 0x5444008515044e 0x1ef43b087fb0ffe 0x16020a8c62b0216) (w 0x19d410e862710c6 0x220c3fe82630d4e 0x2ea42258aeb0bfa 0x22743fe8591111a))) (w 0x7ee08581510a9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(25,75264524642109965081100456),(32,16644522070),(42,247610677466957843638193053736),(44,626464157735231702525732356240),(46,111611974123661),(64,1425454),(71,14942159963120948363279),(78,11678122127),(79,1099011912359174291),(85,1139543212648267957),(90,941344690694856838),(107,32887555836044991548041888464164121765243184095304),(108,544757697290793403921059741836),(115,9150670557827942441133),(117,6567734527056520831059),(127,16912957526),(128,12215058455),(131,14351864157160289263626),(133,12483739734),(137,12482953262),(168,626472924403040003467734687791),(179,73450729886136926427529384),(182,1115162498626862568999740453831568170053509146),(183,94011465785358),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,2312442309423725647719788750356546),(214,6494042126903478927446),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(227,1085497268072161446),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(242,563009333223759931),(247,8523413684433464967302),(248,1035927981531660455),(249,1035923583082487942),(250,1035927981128999046),(251,1035927981531652230),(253,5132066196709888175854468381286447),(255,53199119357155448965939336),(271,134702322532448),(272,2170465435547780508135207559380998),(274,950361788171845811),(276,616563056342643120360013619248),(278,11695686131284848214050),(279,1040432681274704047),(280,10994736881380184383498),(292,1053937981860438154),(293,1053944578930204810),(296,9150404784419448447030),(313,2213875028714240466983),(334,1139547611231649980),(346,16616688732438838669006218255830958086),(352,5111783787408652626005323712716967),(353,11289920815357093109778),(364,1139543212648169648),(365,1089973376620331187),(366,1089971177462849682),(367,1089973376486105234),(368,1139547611231387805),(372,9150404751430072582169),(390,31339772698638),(409,1000292126065686686834744426530),(411,35738087759897),(428,9335137998564903846064),(450,68723436568605),(466,138551150198940),(470,103908211359792),(479,14794739153262386675778),(492,12416589889),(493,1040455772226904199),(498,139104060121269),(502,6442901527),(503,1139540463399272636),(504,1121530462466408545),(507,127008761258150),(518,9335137971074227364009),(527,1058448728716075162),(533,1080992019110232231),(541,1139544862318100653),(554,828762948562706598),(560,16107839632),(561,544999333096513592),(565,828762948562706601),(566,1522279351851835410),(574,1085466478122246230),(576,307042076661049923723839471650),(577,1094503917571096746),(610,10201538649),(615,16644776088),(616,819754099772031030),(620,9335174031210683621558),(638,1139536064882999453),(647,1094503917570801798),(648,16242262243),(650,15705358563),(651,16242229475),(652,136355885244595),(663,1139531664621674667),(675,5838675982),(676,833266547921461334),(677,1621353597059530792),(678,1621361843598065704),(688,1080992019110232232),(689,1117020816129196200),(690,9150666051479267508390),(705,9187577560622870315190),(710,1639370194860875820),(711,1639378441399271468),(717,5838921775),(722,1080994218401956012),(723,5111781311226231937892171847663784),(724,9298240006267967209642),(730,2454458794962264474872131665592386),(751,20771641853318679109707976815784820770),(757,13724918087124272185396),(758,596756921153937094764243935279),(759,6752197464743073595478),(770,76473708765689468830515373),(771,1117027414004367540),(772,9298262511619103187123),(773,1135043461982617780),(776,4612231007314788229180),(782,8744810635517526138919),(790,5111783787106310499644423416447148),(806,788223404418801720),(807,14351864145614343323654),(808,8633913992245169733770),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(816,3318025),(817,3350793),(819,76473745663674069051441309),(821,3350811),(822,14499591230488700059682),(824,14794739135668052885538),(825,14499591248083033849922),(826,1121498024323154006),(827,846779546028261515),(828,3186983),(830,6241755206),(832,3350823),(833,842273746773524627),(834,9187311813606010724438),(838,247603725700719154157431570448),(839,9335137998015349260457),(840,1085494517279621265),(841,11326598117525976858630),(842,9187564044322738634838),(843,614054529363309102598229131288),(845,1139544861445783740),(846,15089733908563463725062),(847,80273610948675),(848,2028448957264014187361744988487686),(849,3219821),(852,14942313105852063088706),(853,15052993570294320398402),(854,139103993348301),(856,3187027),(860,307039356319737415769300418588),(861,80273610948709),(862,1035908187906162790),(863,1089951383434608754),(871,131951194357894),(874,702641815480746012),(876,12470512452569527910470),(878,1116972981198831736),(879,136355885326525),(880,122408203798455938494070850),(884,1026919683100868776),(902,684627416971264024),(903,9335137998564904116400),(919,35738087784477),(935,8670987639222433071242),(936,68727597441077),(938,819735405792378934),(940,837768498281513018),(942,80273610948672),(943,1085489020191482032),(945,98967590600790),(947,80273610948704),(949,1139547609687875765),(950,125903880405126),(952,1053937981860438171),(954,1135011022027186332),(956,8633918497494601515146),(958,132504641470601),(960,1135006073687965820),(962,102266258800666),(967,1121515068766748853),(968,9335174029561080512725),(969,9187564044322335940742),(970,9335174032309725266120),(971,1085496716772614289),(973,1085497268139172013),(1038,1035926881885814886),(1063,125359158403281),(1064,26391433527313),(1065,846779546229465235),(1066,102816283074587),(1067,1094503917638443206),(1068,1139547611231617208),(1069,2028448957264014187371642338213922),(1070,75264524642109967362801817),(1071,100617260703894),(1072,100615380738099),(1073,1026940026280878283),(1074,1058448728514674830),(1075,102814672461867),(1076,828762948495417479),(1077,76473524293741835720483018),(1078,1094478076094898346),(1079,1080949676838461499),(1080,626472924366164552817562976456),(1081,828762948696744083),(1082,481917598943272974),(1083,66526963753040),(1084,136351924748346),(1085,1094477525801844870),(1086,544971292731129894),(1087,1062978718233125037),(1088,9298276039463032791218),(1090,1085496714558021771),(1091,3691192334),(1092,8929034874177625145458),(1093,68723839295544),(1094,1139543212648366288),(1095,1044962122311065775),(1096,9187496418302530863150),(1097,1139547611231568050),(1098,1139543212648317130),(1099,1121530463808848073),(1100,80273610948694),(1101,2176963522319282823190),(1102,1139547610493149365),(1103,1134987379708313724),(1104,1040432131049119914),(1105,16980418780),(1106,136351656362041),(1107,1040432131183337622),(1108,139103523545288),(1109,136351656386614),(1110,9187573042176412975271),(1111,136351656443961),(1112,1121496924475826326),(1113,14315123807345938333762),(1114,16980418748),(1115,133606032556210),(1116,846779546229497995),(1117,103366643826827),(1118,6899852479376994861102),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1139547611231699122),(1122,1094504467595583658),(1123,1135044010932404326),(1124,1139547611231748312),(1125,136904834859094),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,68723839205405),(1130,8929061886975671803965),(1131,842269348726947979),(1132,9335174027361922941128),(1133,15089828501748160110606),(1134,1053905541636317280),(1135,116560246309013),(1136,7563885732483294199948),(1137,16309330130),(1138,842269899086766219),(1139,1085481871218122919),(1140,74962293209726508034556072),(1141,1035930179346415643),(1142,16711983288),(1143,842274297670213779),(1144,132505715417264),(1145,136351119515694),(1146,129206173802669),(1147,35737886384145),(1148,6494024117452704669832),(1150,132506721296433),(1151,136351858475181),(1152,833263249520951440),(1153,102816753819802),(1154,91816201084998),(1155,2028404384168011861222355525255174),(1156,481917598876090382),(1157,292759817121046542),(1158,12684107832),(1159,1116976274834137143),(1160,9150422825756194070571),(1161,132506923581645),(1162,463901001343385614),(1163,563016481593065532),(1164,1040455771153162409),(1165,1085497266260017296),(1166,129207784038539),(1167,66524816007216),(1168,1139543212648317098),(1170,96218408665131),(1171,9335043359741414219832),(1172,1139544862318485724),(1173,1117027414004408500),(1174,139100838338653),(1175,103915594293390),(1176,517946946456313882),(1177,134706416476306),(1178,788222854663643278),(1179,129206173704365),(1180,1085497268072218825),(1181,132505110683753),(1182,6752310054184538947718),(1183,1486246156517867590),(1184,9187577545770603921478),(1185,131951059410991),(1186,1080959577744744497),(1187,1116927895785627673),(1188,702630265642000443),(1189,130307833028746),(1190,851282596235452572),(1191,100615380688935),(1192,136351858401432),(1194,76171514204266814009647305),(1195,544999332425170969),(1196,4612231017210057261081),(1197,134702725243034),(1198,1121515066820534441),(1199,1139544311555612853),(1200,9298280542513307254996),(1201,601675432936124829964601581606),(1202,1094477526070509718),(1203,1094477526070542490),(1204,1085497268138287153),(1205,9335137998015148269772),(1206,1035875196986581031),(1207,1103503417425625244),(1208,14564253830),(1209,136905573990569),(1210,819750799357165583),(1211,5838684185),(1212,1094498968359362743),(1213,828762948898046099),(1214,562985691509047322),(1215,563016481593032760),(1216,127007620407462),(1217,1099011915513651410),(1218,68723839270941),(1219,66526292623385),(1220,1121528813870252208),(1221,8892267458776856535065),(1222,9335147005214604058805),(1223,8892375597952793968813),(1224,134702725243050),(1225,213009),(1226,3959660566),(1227,101712946692184),(1228,385050),(1229,73146948904729977818603690),(1230,1099011914909311159),(1231,5838921742),(1232,129207784259723),(1233,5838921745),(1234,1171478),(1235,100616656593031),(1236,102815746965565),(1237,180241),(1238,123314123386402266510065730),(1239,1269782),(1240,5838921754),(1241,48384350666807),(1242,1121530462130856089),(1243,10402586679),(1244,61057026490673648194666635),(1245,1094503914618151051),(1246,47832514355250),(1247,1085494518957400233),(1248,6510280777),(1249,66526963793945),(1250,56630755123222),(1251,14831853656),(1252,945866982757769304),(1253,1121528814205984976),(1254,68725987016733),(1255,8486331036855090659496),(1256,9187451427388851503174),(1257,56630755123282),(1258,8929070911221921120426),(1259,824256049930616982),(1260,1121523315976634537),(1262,1121523315976364201),(1263,1121529913046130869),(1264,1094503917638443208),(1265,127558852821192),(1266,1103484725191131290),(1267,1121530463808970968),(1268,1139547611231781084),(1269,14563418204),(1270,14832836705),(1271,9335174031210750705864),(1272,139104530301141),(1273,134698563764284),(1274,1139547061341741273),(1275,1121529911972389045),(1276,1121529911972421813),(1277,9298276039463033012434),(1278,57181517660247),(1280,108807751447820059793752134),(1281,14026547288),(1282,20106601897586841678289148997976522786),(1283,14831853648),(1284,9335169526511208620205),(1285,132506990280809),(1286,35737819283481),(1287,101167352135815),(1288,75264524628591471362441389),(1289,133605831123122),(1290,9298244509318241714380),(1291,1237006),(1292,15089828501748159987722),(1293,123617277192009961460531234),(1294,9187573055923462799573),(1295,2028456387322249135360833805762570),(1296,8892267458776789426201),(1297,6510313549),(1298,5838675985),(1299,70729097265498520043225259),(1300,11878801464),(1301,1085497266527543352),(1302,12507189738243388162054),(1303,544999332492271641),(1304,75264635322574957228515506),(1305,11878801468),(1306,1085495067504287804),(1307,9298280542513911234761),(1308,1080959577744744508),(1309,66498779238544706291056793),(1310,563013731270271005),(1311,1237018),(1312,12684107824),(1313,792729753094414482),(1314,13318846477486608433158),(1315,259998239548003133278107533346),(1316,116004383023126),(1317,101167352135706),(1318,1269777),(1319,3959660561),(1320,101713214709789),(1321,1269774),(1322,1121528813870399688),(1323,1085496718383251629),(1324,9187451394952519974969),(1325,68723839295536),(1326,1121528814205984944),(1327,9335169527061703000269),(1328,1121529912375042229),(1329,13623754766),(1330,13282200732404309229640),(1331,9187041551993266511932),(1333,1121529913046376658),(1334,76473524199153047258488986),(1335,9187577559523157213353),(1336,9335169527061367455961),(1337,13429792699392763592780),(1338,1085494518957547718),(1339,1103485275349622938),(1340,132506990485703),(1341,132506990485680),(1342,842273747780214938),(1343,123615616849935886723506194),(1344,16644776141),(1345,623996742166823858302160109778),(1346,48384350699527),(1347,1094504467595583690),(1348,1139539913106604205),(1350,1040432681274646678),(1351,1089975025887764626),(1352,8929066404872709161106),(1353,1139543212648243401),(1354,846779545692643467),(1355,1058449279075721355),(1356,63475173277808086433841299),(1357,1094477525197996179),(1358,481939041164943371),(1359,131953878859803),(1360,9298244509318174605513),(1361,134698295296056),(1362,1094477526137757862),(1363,9335137998015349522633),(1364,12415672380),(1365,125359158263965),(1366,136904768422005),(1367,14026547292),(1368,2150183021712667094620374800023562),(1369,68725986951197),(1370,8929061901822569136274),(1371,9187307279764041465885),(1372,9187577480348923600956),(1373,1121528813870399705),(1374,134706416558269),(1375,63227757641747),(1376,1085492868750647441),(1377,1139540462862180509),(1378,1121523865060974745),(1379,127558852821209),(1380,1139539913106366621),(1381,1121523865061089449),(1382,1121521666105114777),(1383,1135041812513849523),(1384,1121523315305275561),(1385,990902974602207254),(1386,132506721845329),(1387,14564253847),(1388,1121523315305160857),(1389,1012671525831125987456742391842),(1390,626472622208523650349258932396),(1391,101167351095335),(1392,133605830836371),(1393,9298244509318174679241),(1394,139104597278893),(1395,1139547609419415733),(1396,53332153073689),(1397,76473745668182069678473425),(1398,1094478076094898330),(1399,76473745654662473696542925),(1400,1135041812513890484),(1401,76171514204269013099806900),(1402,116009685147786),(1403,846779546028163211),(1405,68915745429561424762609803),(1406,15089733922307694616582),(1407,68725651284021),(1408,117269494144196338226946082),(1409,122105197422654854925770786),(1410,102816485294234),(1411,1094478076094660755),(1412,139100771664029),(1413,133605831155925),(1414,792729752825897095),(1415,1058449279075868826),(1416,562985691509022737),(1417,8966176092744169758924),(1418,1085463729074946190),(1419,1139544860908757171),(1420,1044962122311000233),(1421,76472675500278829288685715),(1422,1049465169229701263),(1423,1085496717980573866),(1424,73450582312183234219262006),(1425,1121529913046163637),(1426,1040428282691272873),(1427,103366643761299),(1428,1085497266528559277),(1429,91812442529806),(1430,8929066404873044705419),(1431,114912589840528),(1432,1135011021960085660),(1433,98416425255046),(1434,8966135548799832473746),(1435,16616688737389691836617105506075492358),(1436,463924093771964433),(1437,1040432681274695830),(1438,6567734513308464062525),(1439,788210208669253766),(1440,1085495065357689003),(1441,75264524628591469214933137),(1442,1135039063399309484),(1443,15369437304),(1444,9187523509178923942041),(1445,517946396499173414),(1446,29922832695026112912244742),(1447,127008760782983),(1448,1040455769877831815),(1449,37783175100541702561488938),(1450,1121528813870399654),(1451,1139531665762648237),(1452,522480785875066930),(1453,9335174031210079281335),(1454,129207784546474),(1455,1425434),(1456,56630687957006),(1457,385046),(1458,3691372569),(1459,5111711970865893093520534056108172),(1460,11677655095),(1461,48384350765111),(1462,1171482),(1463,1425563),(1464,1425430),(1465,1237039),(1466,56630687907854),(1467,1080963971965976626),(1468,8412526042313250930856),(1469,846779546095444138),(1470,846779546095444141),(1471,9335169527061367193780),(1472,98967590600768),(1473,8892118868581959295122),(1474,824256600088977543),(1475,1135037413930442924),(1476,9298244509318241452204),(1477,6510313489),(1478,102816283992218),(1479,136351858450599),(1480,127008760971398),(1481,1094503917571063974),(1482,15435620416),(1483,1094503917638443174),(1484,102816753819818),(1485,101716571013289),(1486,76473487157030168680571050),(1487,6862977020473640075402),(1488,1085496714558021774),(1489,1139539913509036205),(1490,842269349196808334),(1491,833266548525547670),(1492,1139543212648366256),(1493,846779544618786955),(1494,1139547611231781052),(1495,8486321992267675230262),(1496,9335151511563211866284),(1497,1058470170803527855),(1498,15504023778),(1499,1058448729185837225),(1500,1040455770549117063),(1501,792729753027223687),(1502,96768768532615),(1505,1085496717980590253),(1507,9187577558973266985127),(1508,5111783787408652626005323712725159),(1509,117112015749264),(1510,134702725243019),(1511,130303873360038),(1512,70729023428980979902275750),(1513,1053944579802652841),(1514,65289410570967669760229521),(1515,96768768688143),(1516,1139547610761617589),(1517,1139544862318485692),(1519,1139544860908757149),(1520,486447590205251631),(1521,1121523315976298665),(1522,8523413671788208767118),(1523,75264155684704996470218931),(1524,139104060145757),(1525,517972787932479526),(1526,125906430140503),(1527,9298280541963685331113),(1528,16644243545),(1529,134704335896755),(1530,1103483076057931942),(1531,70427603743407104456769676),(1532,1053925882802675799),(1533,1089954680358510679),(1534,96768768655499),(1535,8929061902373466046630),(1536,101713214709819),(1537,128104850071694),(1538,75263159357832243644145800),(1539,846779546430816403),(1540,127555698098265),(1541,70730536080009972552138919),(1542,16711983256),(1543,6936818041062713122950),(1544,9187582055974079889589),(1545,7969822190145161461783),(1546,65288783476248604570755208),(1547,9335156008563756302517),(1548,9298276039463032750258),(1549,14564303000),(1550,73146875099735434166681735),(1551,130306155282576),(1552,517972787999858726),(1553,1134986279256858705),(1554,702640713217220636),(1555,8744810635517526139046),(1556,57181517570086),(1557,96768767614991),(1558,851281496925184150),(1559,599232499111751435999570624679),(1560,16175112368),(1561,1135033558256771143),(1562,614091105974070521880817033383),(1563,75264635363083714307678358),(1564,601694174053664785228046057536),(1565,792729752087707787),(1566,1040432130981437511),(1568,8707921672960638042284),(1570,1121523863249158325),(1571,9187523484988258820246),(1572,564555066033151200969620537478),(1573,1116991675178483832),(1574,1135040155125456982),(1575,1058449279075877039),(1576,1058442681200779430),(1577,8892389116999019921579),(1578,76171477315281164759933111),(1579,1139543211641372845),(1580,5111781311830583955540573393682601),(1581,1067456478330634413),(1582,73450729886136926427553966),(1583,76171477310752275358351477),(1584,465521978879489530049099808910),(1585,124806650757288),(1586,8412557571359201657000),(1587,68915413320611904489603206),(1588,1135040163111444597),(1589,68915671624569631903293594),(1590,1085463728873414798),(1591,564557181948496943650100715674),(1592,788223404419457159),(1593,1094477526137757831),(1594,68915671629080378624761991),(1595,65288783485251954930679943),(1596,101167351849095),(1597,136903225057464),(1598,842270998598623371),(1599,824254950485901447),(1600,851276548451647627),(1601,842270998262898835),(1602,842274297670353043),(1603,8670987630975357599883),(1604,9298240006267967250602),(1605,1040432681274720431),(1606,69823878640316744065187990),(1607,1040455771018829958),(1608,842269899086971035),(1609,517946396499173398),(1610,1121521114201645228),(1611,1139513522210095258),(1612,810742502202212376),(1613,824254950418882710),(1614,846779546028318867),(1615,8412526040113959207050),(1616,76171477315255875388407976),(1617,9335137996364001443984),(1618,76473745672688417816248508),(1620,1139547611231748280),(1621,8892357580805304287377),(1622,9187582063123052830896),(1623,98967590600800),(1624,70729023428980979902242951),(1625,102264782405655),(1626,564555065922452710034360025104),(1627,8929251051358054056050),(1628,463901001410535438),(1629,463901001410535441),(1630,35738154819601),(1631,79171280142383),(1632,4966629423),(1633,56630687907887),(1634,47832514355238),(1635,35738154885145),(1636,68915671629080378624622727),(1638,134702725259445),(1639,623997044324487282614945054891),(1640,3221610534),(1641,101167352135727),(1642,16711983320),(1643,1099011913835569335),(1644,1067480117562171565),(1645,6936696433977169379421),(1646,792729753027199111),(1647,79170608947215),(1648,122408351372412926619615298),(1650,8744598960837414461610),(1651,123315045737123898500644930),(1652,8120967241),(1654,1040432681274515591),(1655,6863017558368784269427),(1656,1116992768917905468),(1658,8929174477518729814162),(1660,56826413419408992062455894),(1661,74962256293718159898493070),(1663,56825417187140972093513867),(1664,65288783485255803557019783),(1665,76473745654671820283256985),(1666,1058442681200525451),(1667,127008760971407),(1668,20771215915288153484462596383238602758),(1669,702630267856855126),(1670,20771641853318679109707977365339308066),(1671,14351864159359312551942),(1672,97315168198715),(1673,1121530463808970936),(1674,136351656362044),(1675,76473450448192904250106013),(1676,96768768655375),(1677,9187577559523089195088),(1678,1085466478122491990),(1679,132506923409578),(1680,76171255422869794552725564),(1681,579425760714622238660811366566),(1682,2028448957264014187375489957715974),(1684,481918149437308975),(1685,1116992768917905456),(1686,3221610538),(1687,134156727853234),(1688,76473598089696183761510460),(1689,97311141584921),(1690,2250768520160596942870),(1691,96768767647783),(1692,11878973500),(1694,13282196221657587449894),(1695,2029367053930761338907),(1696,2028404386283927211470834052063238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082154,get4 s2082154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29742cf85ed0ec5 0x22743de83b30522 0x91e400810b0a9e 0x1d8c2cf8a7913c5) (w 0xb8428889dd0a76 0x91c1bb837d0e76 0x5442a7889d03f6 0x54608587f90f7a)) (q (w 0x2ec20fdc9eb0c4d 0x54440142478bfe 0x3fc3e981130082 0x3fe51d83cc8083) (w 0xd2c2aa84c90c4d 0x6340108d0e8227 0x54604a82810316 0xc9212ac1db17fd))) (q (q (w 0xe8a170c1c501f6 0x18b42d9430b81e6 0x13c614b8850874f 0x1edc2b4c3310761) (w 0xcc439945ed8fca 0xb0e34982c28c07 0x50a316c4530a11 0xacc18b466f804e)) (q (w 0x8cc5c44689838a 0x1a9614b891e8d27 0x1a9e1d9886704f9 0x1ad631689a31155) (w 0x1db4635823318c9 0xc8c1928c9b03ce 0x62c0c6814901f6 0x71413c46d191de)))) (q (q (q (w 0x3ec1b98325043a 0x62c0c683770292 0x1b4e14b82798766 0x1fac32a46db8102) (w 0x55c63586690ed2 0x424023823f1936 0x63436880fb021e 0x5840b483570316)) (q (w 0x79c22a46d18db6 0x5746378bfc8db7 0x20c369476d847e 0x2a52428c0810da7) (w 0x9e2433ca41047e 0x31aa441c0810522 0xc9247dc2af04b6 0x20c4414923942e))) (q (q (w 0x57463548838102 0x115436e81db047e 0x12cc5f688510db6 0x21a443386dc90a3) (w 0x1f8c441829111de 0x12cc3f1888390a2 0x65435a88ef0c5a 0x267c6158cc48d6b)) (q (w 0x276e486837092a7 0xc4c0a489ff8566 0x1bb419881111362 0x1db40094a3b8de2) (w 0xdc23b6c6fb0db6 0x31d4632801315f6 0x248c1088c6b04c2 0x112c38085b70b72))))) (q (q (q (q (w 0x58404a86fb0a12 0x4a3b6c76d0dd6 0xa44477886910ce 0x254105892290cf) (w 0x219c375816111f6 0x1bc437d81950eda 0x12cc51d86eb91de 0x331235ac6b50e0a)) (q (w 0x23cc194828d038a 0x267c03e83d90106 0x18b2433c62d1156 0x1ad443387e30966) (w 0x219c51d870490cf 0x23ce62f861690cf 0x23ee14489650466 0xca447d831913b5))) (q (q (w 0x20247dc3d902c2 0xca447d892391ee 0x3c49e48fb832a 0x24f663280110016) (w 0x31aa47dc4b311f5 0x29a61198a3b82c2 0x2a2e635825f0305 0x20ac6258a691245)) (q (w 0x23ee0ca832911f6 0x2a2a491c7d914d1 0x20c5298a8b872e 0x1f645c089230102) (w 0x23ca47dc19511f6 0x312c63184b318aa 0x4ac47d48f38652 0x219c1a18347025e)))) (q (q (q (w 0x58454548fb8d6a 0x23ec37d893d032a 0x4bc43383470686 0x1cca35ac6b50256) (w 0x12cc19888fb939a 0xacc52083709247 0x254c08882910626 0x1ccc4db84b311f6)) (q (w 0x248e2598923139a 0x1dd61b8877506e9 0x5241b883770bd9 0x44418982b30312) (w 0x17b649187b70662 0xa32491c9cd1099 0x1dd43448a95934a 0x50a344c1b9054a))) (q (q (w 0x2cc36e8b3301b6 0x312c5d28099012e 0x141a57cc1910eea 0x26c4048869d135a) (w 0x1dec41487f5133e 0x21343da89ad89de 0x1d2c49184ab0962 0x2bee35a81910bda)) (q (w 0x1f8c39b84b31399 0x12cc47d4bbf8fca 0x1954334815691f7 0x73404480d30cab) (w 0x6340c487390e5a 0x4444e68cc50626 0x22625988fb0662 0x2240e6c59b0f6d)))))) (q (q (q (q (q (w 0x166c3da466986ae 0x2bec040866911f7 0x2bee35a8191177e 0x31945e0c16506e9) (w 0xa3c14581db0542 0x1b545e2c23f012e 0xdb41454bdd8e82 0x62c07d807d0646)) (q (w 0x2f7261fc1490312 0x2f7643488ef139a 0x2f744178bc5113d 0x2f1643488ef0966) (w 0x8fc04b8a330515 0x21343a586dd071e 0x2f164778869178a 0x16c0308a030185))) (q (q (w 0x269c1d486d506e6 0x2f760dc81b7007a 0x310e0e2821d0501 0x343262ac32106ea) (w 0x9e2637c3b1067a 0x934637897f0756 0x31541698c650e92 0x2044778bdd012a)) (q (w 0x1d04396873f0e72 0x329e0a4899897bb 0xa44665c09504f1 0x2f140408ca717ba) (w 0x2f7625989cd0966 0x9ac671c26106e5 0xea420888f499d7 0x1aaa679c24506e6)))) (q (q (q (w 0x2546748cf791b6 0x33f628284e909da 0x1fdc2598bc50102 0x2f743a6877f105a) (w 0x21344e6874a97bb 0xa4c57f86969a4f 0x47446983b1052a 0x13bc5e28081060e)) (q (w 0x2f74426874b071e 0x2fac41f4bc58322 0x2f145df4d3b87aa 0x1ad40c88afb178b) (w 0x1cc41ec895295f7 0x27341ab80890e66 0x1d22398c3290966 0x27343ba82d312fe))) (q (q (w 0x22c2278d0892a7 0x43c08485050a12 0x254c0a481890316 0x1cfc39687310686) (w 0x12cc19489cd0e72 0x1cc44e687368e63 0x240c3ba47318966 0xc4c0a482b312a7)) (q (w 0x342619481110312 0x211c1558ceb0b6d 0x62a6a1c5090896 0x1aac6a2c65b0116) (w 0x142427484ed089e 0x62408781090a0a 0xd0c49e8d430292 0x1d3468487b7068e))))) (q (q (q (q (w 0x1fdc416882f0efe 0x1d2a398c4b30e62 0x1f8c684c84d130a 0x350e194812b0e62) (w 0x1ad635a819115f6 0x22bc0b089ff1379 0x9fa4ffc7d50f4e 0x22f40e282970106)) (q (w 0xd1c4d388ef0642 0xdc41c98397195e 0xfac01c4afb86ea 0x196402480a50152) (w 0x62c0c6810f0212 0x21a445e40498cc2 0x1240418081014b 0xe341d58373035e))) (q (q (w 0x47448b83eb86ee 0xb443f487651016 0xce457d82d3102a 0x30d422a4917867a) (w 0x161c04082911026 0x203431b8cbf0766 0x202c08e83eb0faa 0x177416887e90eca)) (q (w 0x1bdc57d82d3102a 0x205c3ea833d0672 0xb4c40a85dd0c2e 0x205c3ea86f715f6) (w 0xd1c5458cae87d7 0x281261ac80d025e 0x18dc1d9842104ae 0xe405644218ea2)))) (q (q (q (w 0x12420e842300fe 0xeac0d786610dc2 0xcf448b8421071a 0x1fa43b2880b023a) (w 0x20542ee8751096e 0xdca024cafb05a6 0x23dc1bb8081014a 0x2bec16880490762)) (q (w 0xb1461a804987d6 0x1f5437b881715f6 0x29a447b878c80ff 0x58403f40a5995e) (w 0x1fe35a881913fe 0x652056c8af1309 0x2b439e407f80fe 0x3152056c8190faa))) (q (q (w 0x45c45e83eb812a 0x198647783750646 0x10844098a0b0c25 0x18dc19e82910b0e) (w 0x17744c283b30c72 0x1984210c2d3102a 0xe3c3f487651016 0x294440c87d50e7a)) (q (w 0x1b8640c87d50e7a 0x202c21081491495 0x1cf41c787e90eca 0x261440c44219032) (w 0x1b8421083290e7a 0x205c03f8191015a 0x1ec203fc6b50faa 0x1ada210c4d10ab6))))))) (q (q (q (q (q (q (w 0x35423681570cd6 0x1e3622986ec8d6b 0x26c402586b516d5 0x245e284878d133e) (w 0x19ac001c00302ad 0xedc67086ab035e 0x26c402586b5094e 0x1084088832b133e)) (q (w 0x176c31b852104ae 0x12a425886250c4e 0x299c27584e7122e 0xa0abc3b30406) (w 0x1aac0d7866b0002 0x627384eb19c2 0xe1db83bb094d 0x1e344cf843f1365))) (q (q (w 0xeec2e1466b8a12 0xcac4d88001077a 0x80c210852104ae 0x189c2ed83b30c6e) (w 0x19ac25484b10c4a 0x61d8815714ce 0x71413b828d0101 0xb0a0abc29100fa)) (q (w 0x213bc19f01a6 0xdc41bb8393072e 0x34fa161c16906ae 0x4440c4818d02ae) (w 0x2041d982970dda 0xe5c1b9821d0466 0xacc0b483570002 0x138a000c1910586)))) (q (q (q (w 0x189402e84c708ea 0xb3417c82cb0306 0x6f41c9847581e6 0x1fc0c882c30002) (w 0x60c02e84e28003 0x189c57881310b9e 0x2540408c030c46 0x1ba40c8899f00fa)) (q (w 0x1fc23a807f11da 0x2dc202ec3770322 0x44402e84758466 0xdcc03f81910586) (w 0x2fba02ec00106ee 0x23dc3d880810482 0x1a641a083b50522 0x183408e81f90ce2))) (q (q (w 0x14221a0c7530f52 0x173e25485c38f1a 0x8cc04089751215 0x189417c86e90cd7) (w 0x17437683410b9e 0xe341c48373043a 0x644161800106ee 0xed2000c07f11da)) (q (w 0xb0e196805d8536 0x1ea000c1610001 0x97c02d86e90792 0x276c48683730306) (w 0xd341a7812f02c2 0x64403f80010652 0x4be11683908003 0x1c1a116c9b70f6d))))) (q (q (q (q (w 0x43db81911346 0xb041518c648003 0xc9461f8b3b03b6 0x62404180fb0102) (w 0xb4c0a488ed0316 0x19bc19243918696 0x4c37581170952 0x292c1a588ef0722)) (q (w 0x6440a4815d02e2 0x2a2c63241718696 0x4b409883250422 0xd2c47686250c46) (w 0x269c545800a8723 0xdcc02d81828b9f 0x156c1448a388cdf 0xda46328211042a))) (q (q (w 0x69c3378377072e 0x2bc407a86270b9e 0xb4c16283910c12 0xd2c47788ed0322) (w 0x84400781a48cdf 0xe5c09681170c4e 0xdc419183210726 0x23b40b8866f06ea)) (q (w 0x403f834b11de 0x13bc08887328003 0xe3c53341718312 0x5c44d887330cdf) (w 0x1ec421083a682e3 0x156c1d346718522 0x5c235ac2ad0d33 0x5c6000807f0292)))) (q (q (q (w 0x8b248bcb43108d 0x8fc36a417182e2 0x25d64f58624845b 0xcac32b49b78bea) (w 0x28160ab831693b7 0x3372505c2f912e9 0x8fc37486d5054a 0x1f404a8081174a)) (q (w 0x23b41bb8373133e 0x30d65d280809473 0x299a61fc07d012a 0x2dc251cc66f1472) (w 0x32fe1bb83730482 0x1dd451cc2d71471 0x24432a49b7936e 0x32c0c68d3f8116))) (q (q (w 0x4441ab877505ba 0x2ae26a3c72d0e72 0xdc41bb8d498602 0x351e4d88d471416) (w 0x282e5058d4906e1 0xdd2337c66f1a8d 0x2cc612083731662 0x1b524dbc9b70cdd)) (q (w 0xdcc152823f19ba 0x2045d283a90dd2 0xb5c4cf807d012a 0x12a425142d78eea) (w 0x17d44fc862508ca 0xb5e08888ed05ae 0x142c0e285430e85 0x172418b83cf07aa)))))) (q (q (q (q (q (w 0x34fc06a82bf157e 0xb5c3a48189031a 0x1cb439c811106ae 0x31c61208c7085af) (w 0x5c44db84ef05ad 0xb5e03f8001032a 0x26de1d98aff1605 0xe3c6a3c4ef14cd)) (q (w 0xb5c6a5c7331a93 0x26f216bc00100fe 0x26143994d4d8566 0xd343ba8d4d1a9f) (w 0x403f82d70652 0x2b3431242d782e2 0x354e2af86269aa3 0xcb44208b4d0ae5))) (q (q (w 0x5340a5843d0122 0x6342838313197e 0x8741c3838b0312 0xddc1b882b306e6) (w 0x98c52e438b8222 0x28141d94cbf84d6 0x1dd41598d55831a 0x1d34088838b1416)) (q (w 0x282e61185068717 0x26ca6abc16b0311 0x196c35583d10962 0x6340a6814b0122) (w 0x13a427681110312 0x1dfc41687f70716 0x35343ba438b8e9a 0xe2e1c58329069a)))) (q (q (q (w 0x35661e884b10949 0xb5c1c5c38b0f6d 0x5c6000807f02e2 0x23b40f48c6d0581) (w 0x1b544348b5e85af 0xd2c0b28d4911de 0x21a41164b5f8292 0x4b4530422d91de)) (q (w 0xd2c16987750646 0x69c01d8c769ab7 0x23bc3128609092e 0x4b43124c778696) (w 0x1dd41b883230602 0xb841404d5d8696 0x8b40408095031a 0xddc1c78373043a))) (q (q (w 0x2e9464d8c64845b 0x8fc16b828e85c3 0x21a436a82d7812e 0xa026afc34b11de) (w 0x19546b0c1c500a2 0x3ec0878109064a 0x20404a818d0316 0x13bc39c872d1abe)) (q (w 0xd5c116819514ce 0x2d7c6ae8d5b0696 0x2d7e4f58c76845b 0x10ac6afc2ab1685) (w 0x2bc4192862303da 0x269c00584c9098e 0x59444f8c77022e 0x23bc47682d3058a))))) (q (q (q (q (w 0xd2c52541ed8696 0x8b40ca81ed0292 0x156c61f8c6483db 0x1aac423862711b6) (w 0x113c22684a90956 0x1fdc47685070a0a 0x10ae3a6877f105a 0x1f404a82e10f39)) (q (w 0x5ac6ab818b01f6 0x131c48b8c6485c3 0x23b444f8c77134e 0x1e76148834b11de) (w 0x286435584b11381 0x11c16b8081012a 0x13b417083b30f3a 0x23b40ca842b09d2))) (q (q (w 0x1dfc41687f70696 0x7b46ad8d5d0e9a 0x1fc0008171045a 0x1bc44d187a08003) (w 0x7b60ca81718322 0x8b622684ab0d41 0x14140a6814b0122 0x35640c4818d0a0e)) (q (w 0x13bc3e8875b0fae 0xb8608887e50e6e 0xb82215c55b0fbd 0x5c600087a102e2) (w 0x5745e68a8b1701 0x189c312875d0422 0xc840968125022e 0xd2c47787d90646)))) (q (q (q (w 0x19c2158c6a8f3b 0x189c27185cf0eba 0x1824578893301ea 0x23bc3ec81610722) (w 0x1e7416982c50696 0x40b8807f032a 0x424227822c8857 0x2dc42838505021e)) (q (w 0xb4c5af804705ae 0xd2c3e8875b0fae 0x1f940c8873709de 0x357407d89ae845b) (w 0xd2c11685cf8646 0x40b8842b0322 0x268c3d3400180fe 0x35520b8c0010dee))) (q (q (w 0x206439e838f0222 0x20442c58b52845b 0x87412081af04ee 0xa2c32c832d0656) (w 0x244045814b130a 0x6340c4829100fa 0x166c040822d0766 0x1fa43b2880b06ae)) (q (w 0x44440c873d071e 0x1e9c0b881910297 0x1d9a0b8c0010faa 0x2bec191815d022e) (w 0x257422a422d91de 0x31ac1c881db15e2 0x21a43b388bd02ba 0xb4c16286d30102)))))))) (q (q (q (q (q (q (q (w 0x440687d5045a 0x5c403f834b11de 0x8b600086f7032a 0xbac31b856b0b89) (w 0x19643438b030462 0x62c0e2814d0502 0x4241498325130a 0x2d8c1d980fb021e)) (q (w 0x1d944058357012a 0x2054159838f0fd2 0xb5c3b3423185a6 0xb4c118808110d2) (w 0x8c61a588ef1032 0x64439e834b0b9e 0x411682d78faa 0x1c12000c17100fe))) (q (q (w 0x1fe5c585050966 0x5c63a58c2510ed 0x13bc4268c2310ed 0x1ec20b8c07f02e2) (w 0x10a116c7ad0a9e 0x114c38043918806 0x63424e84468857 0x13c404045cf8a12)) (q (w 0x1e7610e82330d0f 0x7ea48bc21d09e1 0x292e03e895d9806 0x267c1c683890681) (w 0x155c2a0434194ce 0x20452583408713 0x23b416686e9122e 0x124c56743418f3a)))) (q (q (q (w 0x13941a089eb0c4a 0x257404a80808683 0xb34374899f00fa 0x1bb4088847511da) (w 0x18942648aaa8f3b 0x189a48bc8ed05f2 0x1ba4601895d95e6 0x2044d288ed122e)) (q (w 0x44423a879d16c6 0x282c1a084e50dda 0x5d41b984e503da 0xd06000819502f2) (w 0x14123cec4e51715 0xcc418949179156 0x1edc4268a0b8222 0xd044334a4b8fca))) (q (q (w 0x19bc1668a388683 0x1e82170c19105c2 0x13940c882e11a96 0xb86000834109ae) (w 0x135c170838b0fc9 0xb8600083410322 0xec0a18a331779 0xbdc1658b2d0dba)) (q (w 0x248c2548af9059a 0x17b43a58689071e 0xd040c88bbf09ae 0x415982e11496) (w 0xe2e0888b710222 0xd5c04485ed0101 0xe2c3da4089977e 0x6441708a4b0112))))) (q (q (q (q (w 0xdc2170c2b30682 0xfc21a0c17902ea 0x1dd40de837112de 0x4170834109ae) (w 0x248c25589ac8717 0x1d2c3da81111ab2 0x19a404040898112 0x2efc044884d0bda)) (q (w 0x417083410716 0x1bb433584d08113 0x5d41b9821d1a9a 0x40ca81ed02f2) (w 0x2241a7834d0652 0x35346a787a083db 0xb844de87b685c3 0xca415981ed0322))) (q (q (w 0x135c3ba41ed8112 0x41a681ed0682 0x26f448b41ed8112 0xacc194800109ca) (w 0x254a0f6c08903da 0x7b41c5c34109ae 0x1822044c0010112 0xd2c4ba41ed8926)) (q (w 0x404481ed09ca 0x12cc428870487e3 0x1c122f6c25b0a0a 0x1baa334c4b31106) (w 0x19ae0c880890c5a 0x19ac25986690fc5 0x1a1a334c0890322 0x20ac3828c4b14d2)))) (q (q (q (w 0x1412335c21d058a 0x1394335866f8966 0x5d40bc83730322 0xfc433483470002) (w 0x1f8a334c08905a2 0x427286690cde 0x2f14044466987e2 0x350c1f88669032a)) (q (w 0xfc61f88669032a 0x65426b8d5d1789 0x41f883410716 0x26ac37b40898112) (w 0x224088819107e3 0x2240a587d48cd3 0x79c45e46698cd2 0x1b4c19283730102))) (q (q (w 0x1bdc096817902ea 0xd2c16b8625032a 0x19a43d382d103da 0x5e600080890faa) (w 0x2b604489ff0159 0x1bdc40b80490fa9 0xca41a380a48093 0x6440ba86f70092)) (q (w 0x1b82024c7d5101a 0x2b4162804909ae 0x22440c8179102e 0x52c3d340498002) (w 0xd041c584d70cc2 0x404487d50092 0x123420084cc8003 0x16e2024c6250c46)))))) (q (q (q (q (q (w 0xa2a044c55b055a 0x2b611980a58542 0xf320a5cc7b17ed 0x4045b1417580ee) (w 0x7b604a828082f3 0xb5e48782e90e21 0xba648789470e29 0x7621a0c23b163d)) (q (w 0x330c13e8281052a 0x1954340805300a2 0x13ac227818b0d56 0x424282850909ce) (w 0xe2e5b18095021e 0x2d8a330c10316e1 0x76c14646698206 0x3c64f466b854a))) (q (q (w 0x17fc1a686248d03 0x60c2cb807a8d0f 0x98400680f10492 0x1a2614e864b05ba) (w 0xb7446f80e10285 0xd3c4b988590bfa 0x1ae2375c687007a 0x1bac374485188f6)) (q (w 0x16e2433ccd50d0e 0x22ec0d248839406 0x16da45eca0f06de 0x165c566490f8b3e) (w 0xe641ca8cae922f 0xaac15686e89247 0x254e19488f6928f 0x20fa4b7c29704f2)))) (q (q (q (w 0x25ba4bac8450b22 0xd0c49e49ad8106 0xe6462d49ff868e 0x27fe4ff83229473) (w 0xdc2525caa30c8d 0xe6c0b0876b0d12 0x1a260ca8b0909f6 0x98457284d706e5)) (q (w 0x2dac3d84a698732 0x156c28a85d308ca 0x12a409d86230aae 0xb3453488670dd2) (w 0x2a2e29481910be2 0x266e0de82611335 0xb740068249164d 0x2b3e4cd8bb10bfe))) (q (q (w 0xb7421480e909c5 0xe541b586430b4a 0x2faa214cacf0732 0x2b34433464387aa) (w 0x10a42ce859f159f 0x14a400081911516 0x16642cb8ace8853 0x40c885290852)) (q (w 0x219c4718acc8853 0x27a41cc84d309ee 0x2abc06148e3975a 0x22a412d825f007e) (w 0xe64325837309ca 0x28cc10d4a8b837e 0x2c9c0f7837703ee 0x3400485110492))))) (q (q (q (q (w 0x1914271861b081e 0x23b43748acd1152 0x132409c813b12e2 0x3a40508a8b10ce) (w 0xb74004800d02c6 0x6442148bd911c6 0xdba074c0010d12 0x166c3d84139944e)) (q (w 0x16745548d508277 0x4e41bb863f0276 0x7de51c85290102 0x2040fb85910275) (w 0xdc2214c0e90002 0x27a2471c64b09ae 0x16ca4b8c5f11a5e 0x32da513c55b055a))) (q (q (w 0x166c2684a8b904e 0x2be609d8a27159f 0x2bee223849d0a11 0x2d4e63186810afd) (w 0x2f64471839915f1 0x20434480e90852 0x166c3d040e98002 0x3a604080e90853)) (q (w 0x3a43d383ed16c5 0xe6467140e98102 0xdcc12d83588d13 0x315a5afc3990d12) (w 0x340c5134b6b8732 0x2f1626b8b6a977f 0x13244544bcd96be 0x1bb25fbc76b0d0e)))) (q (q (q (w 0x92261fc7050662 0x1a2427180670af2 0x19241b8864b0a32 0x2c2427d839b02c2) (w 0x185c19887b098b7 0x1ec264fc8fb0966 0x1924671c3770ad2 0x327e26b8c9f0bb6)) (q (w 0xdc41598a0b0f61 0x282e47d8c9f19c6 0x141264fc8fb0101 0x138a496c617125a) (w 0x271c28cc6490a32 0x338e1b9824900ce 0x338a697c54515a9 0x20409c809514a6))) (q (q (w 0x13a467b4ce38966 0x33de2848505089a 0x33f43994d4399d2 0x15a43d487530f46) (w 0x327c2598ce306ee 0x204505859f0b22 0xddc2b44c9f98b6 0x292e25983311496)) (q (w 0x16da671c9c70c95 0xe5426882ad1406 0x12cc5258ce30732 0x20464f8a0b11f6) (w 0x1e9a214c0810852 0x65421488fb8b36 0x20400080e918b6 0x19c2bc894a81d3))))))) (q (q (q (q (q (q (w 0xa74325893309c6 0x13ec1cd81610c92 0x329c34444299612 0x13dc49984e28af3) (w 0x91403385a51762 0xb1437489a70d9e 0x329c1b9837105a6 0x15e41a588ef11da)) (q (w 0xb145df86e88af3 0x16442cf81391297 0x2041a588ed0af2 0xc94108893c9417) (w 0x18fc3128623025a 0x23b45058399072a 0x8e45994a0b8696 0x157c0a18c65022e))) (q (q (w 0x2b341e68627007e 0xdcc07c834b11da 0x238c26b84f70926 0x10a4471c64b0c8e) (w 0x292e5ec834b11de 0x1b3a584c4110b01 0x327e0b2836b141e 0x143446d86cb1401)) (q (w 0x173c419844f07aa 0x183441d851113ba 0x210c3f888210ee6 0x269c3678b0919c7) (w 0x315416983690dd2 0x23b43a38095193e 0xc8264fc34b11de 0x2c0078cfd8346)))) (q (q (q (w 0x327c5138c651a9b 0x282c5ec8a4b0732 0xd2c477842911da 0x45c6644a0b8102) (w 0x52a664c34b11da 0x21c43b3862718f2 0x99c26b8165159a 0x16642cf826d0b46)) (q (w 0xd2c47788ed0d12 0x353e5df881290e3 0x1d9c45d82c50dd2 0xd2c47788ed1992) (w 0x6f443888e29993 0x21c61a588ef1992 0x282c4388d4f1245 0x23bc214819511da))) (q (q (w 0x238e00080e90696 0x2dfa505cd030b65 0xdc437482d30d12 0x340e1cc8cc9916a) (w 0x353e1a38343127a 0x69c01d8c790185 0x21b430383c308ba 0x28e413685a304ce)) (q (w 0x23bc0de826116d6 0x6c222ec64b0c92 0xc9416286e918ea 0x59422e8a3f0646) (w 0x22d4477814909ae 0x2b7412286ce8b47 0x22a422d80c28c0f 0xab402d80610187))))) (q (q (q (q (w 0x164412480670a32 0x1a2401e89a70c0e 0xb4c1628b7f1992 0x22d42d1837306e2) (w 0xdac66945a391de 0x28fe16983ea8d13 0x1fac3a08bed1a85 0x312c04a851b0ed2)) (q (w 0x190c4ba451b927a 0x1d1a3b4c849106e 0x1dcc41087f119ee 0x12cc67488830fd7) (w 0x20da3b4c0950ed2 0x1faa441c8491a76 0x16cc44184b319d2 0x69a3b4c0950ed2))) (q (q (w 0x145c3b485850822 0x269c10581e30422 0x23bc19281c50a36 0x2dcc1b483950732) (w 0x28fc1f580010a37 0x316c04085a30d12 0x238c62d81950002 0x11723b4c0e90002)) (q (w 0x6dc66484d702ca 0xab4061445d837a 0x16c0308add0a32 0xb4c1b9824500ce) (w 0x269c3b388bb02ca 0x16e4068caf007a 0x87c19181250609 0x23bc22e805b058a)))) (q (q (q (w 0x2fac4d0881080b7 0x714407851707aa 0x20544068325191a 0xda4092cb730187) (w 0xfac3b382d3043f 0xe644918689134e 0x204477876900b6 0x238c62d819501d2)) (q (w 0x12cc496405b8002 0x2dac4098845060b 0x22d4664893d09ae 0xec45c0445d8652) (w 0xd0c22e83770732 0x16c194812b068e 0x600080e911c6 0x1f7a02dc1b71a05))) (q (q (w 0x211c3a380e991a6 0x1f4c48586f48257 0xe5c04a8373043a 0x6545b780810002) (w 0x1a2624b88de88bb 0x2abc401847d0b6d 0x1fae5a188028ed3 0x202439d84ef0ed1)) (q (w 0x11740c88ceb0ff2 0x11760de800116de 0x1cea3b4c42b0a0d 0x1f4c4048883930a) (w 0x238e32786cc9177 0xdd2485c39314ed 0x9fa491c6e90d02 0xc3614b88f7061a)))))) (q (q (q (q (q (w 0x28fe3d288f78dea 0x20404a80010fa6 0x2abe374877494ef 0x2ade404838f156d) (w 0x1cec55b834d0d09 0x29dc0c886858fa6 0x2c0a22ec00108ba 0x2541864ab78d52)) (q (w 0x1f4c186c7a50dea 0x2fb622686a095bb 0x1f4c40488a51105 0x117456e81911107) (w 0x1d8a22ec0810002 0x1ff45fb8bbf179a 0x2f360b5818a95bb 0x2daa56ecadd1005))) (q (q (w 0x1c3e2cf82ab0e1e 0x195c083814d0315 0x25409c82b30626 0xe1c1d84c8d8102) (w 0x1e944018591191a 0xa4c3fd87e70ec2 0x1d8c0fc8081076a 0x200c387847d06b2)) (q (w 0x9241b94c8d8ffa 0x192408384d7008e 0x4e415982f90626 0xb8c1ac86570b22) (w 0xa4c6468291052a 0x1f9c401870f076a 0x1e943b087fd0ff6 0x13a43554c8d8102)))) (q (q (q (w 0x24346464cd389da 0x32363e988a50e76 0x3232681c3870cb9 0x117453b819115ba) (w 0x26b437a445d8002 0x20422e80010fa6 0x34ee6a4880894ef 0x2b740c8873b0fa6)) (q (w 0x350e53b80010ff2 0x1842595cb2b0649 0x201c404838f09de 0xed419482789a93) (w 0x11343544279812a 0x141c25e84c11aa3 0x1f9c1c38b030a0a 0x355604087610ff6))) (q (q (w 0x13042268339156d 0x141428383b1097a 0x2043b087fb0fce 0x8445b98324897b) (w 0x355425e44c18b72 0x2040c8873b04f2 0xecc04a8bcc897b 0x24ac5b98142956f)) (q (w 0xb4c344803d068e 0x164466681390ec6 0x4e6040864b0c92 0x2e405b8a6300d1) (w 0x31541b484c10896 0x269c477889902ca 0x4e41ca8763068e 0x2adc14888030e1e))))) (q (q (q (q (w 0x2546a484bd09ca 0x201c53b81910e76 0x11743fe87f90fa6 0x66a180010102) (w 0xc9205cc3771551 0x4e61a382ad11ce 0x1e7a22ecc6513fd 0x2c443db44bd933e)) (q (w 0x25425e859b0dda 0x25425e48e78082 0x166c3c685ce897b 0x298e47d892b812a) (w 0x29de00080810082 0x25455bc14f0315 0x20425e859b0e66 0x10453b81911623))) (q (q (w 0x3ec5954a778002 0x20c1a58b2b831a 0x20453b86ef052e 0x12ac3554bcd8002) (w 0x113c2268a1919ee 0x1d5c3c285cf029a 0x20404a87c10f76 0xa445a187c88f0b)) (q (w 0x714108875919a2 0x216434385fd17fe 0x20425486270c4a 0x334a62ac34b11da) (w 0x236c2848505089e 0x6443c2873499ef 0x1e160008041179a 0x1ba25e6c2971655)))) (q (q (q (w 0x153c4e78ca5073e 0x189434385590ab6 0x32961a588ed0c4e 0x173a333c8ed0ccd) (w 0x2541d9837f1846 0x113c692818a9a87 0x173c27384eb021e 0x299e1bf8a67031a)) (q (w 0x1c1a60fcc1f14b9 0x1bcc37386f914ce 0x2546a182971a4b 0x1cb4533874c9aab) (w 0x62c0a787390e7e 0x35540c88d57812a 0x2545954d558102 0x2b941ce86e89ab7))) (q (q (w 0x328c2ad861b0c92 0x329409684c90646 0x13ec6ad8291128a 0x2041a588ed032a) (w 0x10453b87851aaa 0xd2c6ad412d8002 0x328e54f818a8c37 0x53c0e289090e89)) (q (w 0x112c0c5832505b2 0x328c0c685cf01f6 0xa4404a834b0102 0x4b40c887458c36) (w 0x402080811aaa 0x315a096c78514ee 0x2f3437b4785873e 0x2f3655b873c9213))))))))) (q (q (q (q (q (q (q (q (w 0x2544848c578322 0x1efc53b834b0102 0xaba096c001025a 0xca45954909842a) (w 0x1bba652c6171947 0x25467b4d558c5a 0x33dc39a4d5d8966 0x12cc04a8d550322)) (q (w 0x1f343ab87bb0f82 0x114c2e74d558082 0x32926b2c7051ac7 0x19242ed8d650966) (w 0x13ec1d9809506ee 0xeac4964ca59a86 0x343c5804d4386ee 0xec408783390316))) (q (q (w 0x350e6a18d6596c6 0x1c1425985df0e0e 0xa5437986e70df2 0x65404a8ca5052e) (w 0x29dc0968d550082 0x9f2652c0010102 0xecc04a818b06ba 0xeac182874a86bb)) (q (w 0xc161bb88d106fa 0x35926b3cab70e95 0x53c39c873f0e5a 0x147c30947398316) (w 0x1ce46b345238a46 0x6441ae8305012a 0x1040408d55194a 0x2caa096c12d0002)))) (q (q (q (w 0x64437b830592a6 0xecc04a837d0e7a 0xa5c62b86f68e73 0x4b43df80950e72) (w 0x4b653b80010102 0x113c6698adb0761 0x1bc239cc5090a0a 0x1cda4a9c7d51ac6)) (q (w 0x2544a98191156e 0x4b43dc80410102 0xde41d840018002 0x112c222412d8672) (w 0x153c3134953880e 0xc94621837294ef 0x2b6e0c580fb0292 0x1ebc282859117d1))) (q (q (w 0xc125f4c8ab0f62 0x28e43404305852e 0x266c3744a3986de 0x318a4cdc8b51472) (w 0xaac5a94a39869a 0x192a5a9c59105b2 0x18924cdc29d1336 0x10d45664c439216)) (q (w 0x242c0bf817b0c4a 0x10d6079834d0726 0x96c0d2803b017d 0x1d41b98b070472) (w 0x2784578490b872e 0x153c68986270992 0x329611c837298af 0x1d40c04d558732))))) (q (q (q (q (w 0x4f424888de9ac7 0x45c5078491828a 0x319464b4d678076 0x96c05f4d69801e) (w 0x3226b5cc6b00ea 0x35ac0054d6d8896 0x29f401d89a718f2 0x1da463d8a109ad7)) (q (w 0x60427284f51556 0xe5c1b9825f04b6 0x23b40b084350016 0x156c51983a68ed3) (w 0x24ae49580809adf 0xe5c1b9825f02f5 0x32961cb8ca49ae3 0xc36040892b0619))) (q (q (w 0x201a495c99f0dd9 0x31ec0644d738d4a 0xdcc0c0825b1556 0xec005839700ea) (w 0x1d526bac8ed02c2 0x35c465280f10b36 0x23b40b08d751246 0x35e647684349aef)) (q (w 0xdca338c8ed0ce1 0xeca0b7c67102de 0x267c0b783770ce2 0x2546bc8d77036e) (w 0x3c40d9416f82c2 0x1d8c6ba8d71194a 0x19c64768161086a 0x23b414886991005)))) (q (q (q (w 0x8746964699836e 0x1a643534d2d86e6 0x20404a816f0ce2 0x2d0c5bb416f82c2) (w 0xdcc07a82b304b6 0x6fc1cb8d7106e2 0x96c3f54671959e 0xe5c6b8837301ea)) (q (w 0xd3c33887fd0ec6 0x2040b783291206 0x3c458d416f82c2 0x5be0b784fb0852) (w 0xac28a89810191 0x242c4fd83cd0076 0x96c26984f910f6 0x3d407882dd0476))) (q (q (w 0x32941b883730302 0x6fc1cb80751ae2 0x27ac60a42dd82c2 0x132c08d81408ce3) (w 0x13d4338803f0076 0xdc40bf82cb09ca 0x19c60b0839301e6 0x1e8c3db88ab0715)) (q (w 0xd5c2cd87a90ea6 0x5bc62d81690102 0x3d447884ca8d33 0x200c07d813d028a) (w 0xed415982910626 0x1d8c01e890d06e2 0xb7434c87a5114a 0x5bc62d81610ce2)))))) (q (q (q (q (q (w 0x3fa16ec001061a 0x16e422d84591556 0x243407fc1611006 0x1a640dd82170426) (w 0xb74194890306a6 0x584000830d02de 0xb76182801282df 0x2043b48c65194a)) (q (w 0x23bc3068b4702c2 0x2a5c5f743058696 0xa4414b89450026 0x25418289a71996) (w 0x5841a583eb11de 0x35bc38043058102 0xddc1cb8cbd18ca 0xfac3068b47060a))) (q (q (w 0xc1604081610696 0xc12186c96f0de9 0xc161a588ef0852 0x31dc0508135017d) (w 0x1d46b88ca504b6 0x2d1c6b58c6b18ca 0x2bca1a9c34b0c1a 0x23e43678c770ab6)) (q (w 0x23bc1b98ccb0522 0xf41a583eb05a6 0x2d9c67a84e28ce3 0x3240318c7b1556) (w 0xa440d8806d017e 0x10a453e83770766 0x35ac1f582d311de 0xd2c3068b4702c2)))) (q (q (q (w 0xd4c338803d036e 0xfac21483051ad6 0x18341a58b4711de 0xc160b08a7d0102) (w 0x19c663286d10df5 0x19c412f8cdb0bd9 0xdc416883730002 0x12cc4bf425f82c2)) (q (w 0x1c1c38187050bdb 0x97c19483b5052e 0x584040837105a6 0x19c41f5425f98b6) (w 0x23cc0b08081012a 0x20404a825f072e 0x97e62d816114fa 0xa5c38284b30ed9))) (q (q (w 0xd1c4778b2b0522 0x97e040809504be 0xc32338ca1b19cd 0xc14040809504be) (w 0x6ca12fc00102de 0x20ac6258d6b194a 0xe2a186c8ef14fa 0x35ac34f81990d76)) (q (w 0x5a41ab81bf194a 0x208a34cc8ef060e 0xa4434c8c651862 0xc3425983eb1ab6) (w 0x35ac652889e861b 0x23bc53e882f0f02 0x112c2e7430d861a 0x4cc353c0c90d33))))) (q (q (q (q (w 0x20404a80751ae2 0x312c2f688888da3 0x6022f6c3290da2 0x1d46758a7b1556) (w 0x17b44178781108e 0xed416982d10522 0xc341948a7d06e2 0x2434040816118b6)) (q (w 0x584040830d0652 0x12cc1c5430d98b6 0x1b7434f81990d76 0xd5c6ad829111f2) (w 0xa4459545ed860e 0xdcc2f6889f11f2 0x1a9a2f6c169012a 0x1b4636e86a780da))) (q (q (w 0x1a7c0cc86bb18dd 0xa4404a86d10d4e 0x3d45b341998526 0x116422d8aab079a) (w 0x227c423806d0192 0xddc1d982910332 0xd1c4d388ef0bda 0xc340db81bb007a)) (q (w 0x316c0b08a7d0102 0x23e44d48d0c8333 0xf459582910526 0x2264652800f03f2) (w 0x29f404a88ef1ad6 0x1d843fe87fb0fce 0x3fc1fe8aaa861b 0x96c0c081330192)))) (q (q (q (w 0x31ac1cb80751ae2 0x202418683470ec6 0x97c0cc87fd100e 0x5bc53e830518b6) (w 0x3fe040800102c2 0x32d2099c76b1335 0x24aa0b7c00b0022 0x29046964199852e)) (q (w 0x20404a8b6f0332 0x6660408095147e 0x4ea12fc59b1a95 0x96c1b886e91686) (w 0x2fdc182c37309a2 0x166c3db813309e6 0x12a467b430d91da 0x1ccc3db86eb0bdb))) (q (q (w 0x267c3d487530f46 0xc361868371012a 0x1a9e1ca83991245 0x219a35dc99f0f6d) (w 0x1d4c3d480950bda 0x7da2f6c7330f46 0x108451382ad1752 0x1a9c4cf85ed0f62)) (q (w 0xc3435d83950732 0x2544768b6f04be 0x7de0cc80ff0102 0x97e31582e10ee9) (w 0x1edc09984f30609 0xdc415989bd0f56 0xd3c529825f121a 0x2540fb8329069a))))))) (q (q (q (q (q (q (w 0x4ce0cc80ff0102 0x26640a681070319 0x22ec196832b0cae 0x1cec56e8685049a) (w 0x1f9c3fd87610f4a 0x20404a81990266 0xbe4374413381fe 0x1ccc4558cf68333)) (q (w 0x2da43d487530f46 0x4cc07f8081012a 0x220c64688f683ef 0x25409981f70f4a) (w 0x1242099c0ff0102 0x45c5078325004e 0x97e1c78cbc83ef 0x2512170c6d50026))) (q (q (w 0x2abc665829117de 0xb14476823919e6 0x254529837307d6 0xb8444f43058102) (w 0x29ec59785b685c3 0x98c134894500d2 0xea41b483b304d6 0x274170830506ee)) (q (w 0x25452983eb058a 0x355416e409d8102 0x25142ad8a0a85bb 0x23b40408ccb0522) (w 0x23bc16e42e18696 0xb741708c6485bb 0x23b404083eb012a 0x254529809d0696)))) (q (q (q (w 0xd2c0fb88ef0102 0x27600080ff0266 0x23e410a8af31595 0x23b411c800f007a) (w 0x1a642db42dd8696 0xc166a3874705c3 0x98c18282e1108d 0xdcc1bb83a904d6)) (q (w 0xb4c47781a705ba 0x7dc52983eb058a 0x252a170c34b012a 0x23b4525857919d6) (w 0xc16040834b07d6 0x18fc312891719c5 0x1a9c5df8747193e 0xb1417083050732))) (q (q (w 0x27452983eb05a6 0x254000834b11da 0x27609980ff0102 0x12ac2e78d51136d) (w 0x349c277838f0962 0x20a43bd874b109a 0x2540b88bdd0fea 0x3fc099809d0102)) (q (w 0x5c43988d0885c3 0xca41a187750636 0x4cc04e8b6f05c2 0x139403f42e181fe) (w 0x164412480670a32 0x23bc1b98b7f0c0e 0xb1402d82d303ee 0xb4c28d808107d6))))) (q (q (q (q (w 0x168a03fc08107d6 0xfac169807f0a36 0x2434664407f8102 0x1fc19483470686) (w 0x404e8b6f05c2 0x200a03fc13301fe 0x1d8c4d686f5177e 0xfac1628d3b1aaa)) (q (w 0x23bc0fb889902ca 0x27639d87fd0696 0xc7439c84a90289 0x1fec3f385ab0436) (w 0x51a124c1f90ec2 0x9243228a710d12 0x23e4454837306ee 0x1d8c260803d08b6))) (q (q (w 0x226416982c51aaa 0x1ff447781f707d6 0xa4c148809514a6 0x9e414b86f51006) (w 0x92639d809d100e 0x1bd4124870f0a91 0x352413c82971006 0x1fc3fe873b013a)) (q (w 0x20400080ff0266 0x2761bb826e80ff 0x2b3401f8c110c49 0x13fc32440ff980a) (w 0xd342ff839d01fe 0x304014811a8267 0x2c08d4249828a 0xf3401f855f028a)))) (q (q (q (w 0x2b3431386250bfa 0xb861cf8d6284f3 0x2b341e685590c4d 0xc362ad8626860b) (w 0x1ec2210c59b0f55 0x31ec1244491933e 0x13e45558acd007e 0x98c07a8b428493)) (q (w 0x9240c0817d0922 0x52c313424980ea 0x5f456682631556 0x3c405088e102f6) (w 0x1d41248009001a 0x1d448681808143 0x1fc4533414b8652 0x211c3e488210ee6))) (q (q (w 0x52c27a8d5f0493 0x20421080950142 0x604185817c8143 0xc2e18282488297) (w 0x3fc1d1817f01ea 0x130604a814b00ee 0x130427c84f50615 0xd3c567430b812a)) (q (w 0x2dbc050830b069a 0x20400088e70842 0x51a050c07f0082 0x5f401e8077159a) (w 0x2be2185c0f10022 0xc2c13c813b0b3a 0x13ec17088a30266 0x230c15e86be8277)))))) (q (q (q (q (q (w 0x3c00581110626 0x134463180110dd2 0x4ec194834f0eb2 0x298c0998b6f05c2) (w 0x405084fb1146 0x28603f80410102 0xf0c07a8043028d 0x4ee4768acd060a)) (q (w 0xd2c4768acd061a 0xb86072887284f3 0xc1409d80f51a01 0x269c1a588ed159a) (w 0x24242d8413b84f2 0x1ba44e742798b6e 0xd2c47681130abe 0x3d4249817e8617))) (q (q (w 0x189c312830b079a 0x23b407f8acd0746 0x3d40be40ff8696 0x3cc09e43a389ea) (w 0x273c18e81448843 0x17f41e681130806 0x23b456686270c4a 0x13fc5ab44038696)) (q (w 0x100c5ff44c1873e 0x6dc1cf84c10cce 0x1e5227ac34b037a 0x1a1c31386250616) (w 0xc2e1a588ed159a 0x189c42c821117fd 0x3cc1ce80588a33 0x3c00581a280b3)))) (q (q (q (w 0x23b442c851917fe 0x15263748d4c8a37 0xc9416f82111951 0x1c40be81290646) (w 0x146c2a489a70362 0x4a627f834b11da 0x44192820f0279 0x4a609480f1022a)) (q (w 0xd2c09d89431655 0x1bba09dc081012a 0x2541bb8cbd1a4a 0x1e40c0420f8102) (w 0x20409d8ca709f2 0x285c0a2420f841e 0x23b456683cd007e 0x146e04080950696))) (q (q (w 0x6041318b430491 0x294c1d1851b09f2 0x20404a834b11da 0x1082107c20f00ea) (w 0x269c192800b004e 0x69c67e4249822e 0x146e0af815b0843 0x3cc07881b10a91)) (q (w 0x250c1d9837702fe 0x1c421b843104f2 0x20409d84f90296 0x23b410782490a36) (w 0x13e40a540718696 0x146c03880ff00ee 0xd2c476820f0492 0xd2c476812880e3))))) (q (q (q (q (w 0x3fc099805881ff 0x13d418582490a36 0x16627d834b11da 0x10400080a100e2) (w 0x2c44020407180fe 0x1cd2050c07100fe 0x3fe3e786ef04be 0x234465e8ab70dc9)) (q (w 0x3fe040809501fe 0x18943c985f317fd 0x6f45a184c70c4e 0x2ae2094c34b11da) (w 0x153c3ac89cf05f2 0xa4409483a70ab6 0xe3c27783b30f92 0xd2c47687cf0e6a))) (q (q (w 0x3fe04080ff1aae 0x29744f781f317fd 0x6f40db859f14f6 0xc041d0412991da) (w 0x13dc2ce864b0c8a 0x25141a581290616 0x4a6040861b0522 0x1cd404a8c5519ed)) (q (w 0x4a43ab87bb0f82 0x7dc07f87450102 0x403880a10696 0x1c603f80410102) (w 0x1eda050ca5b0399 0x1d4c3d187b50bbe 0x28414a859b0f52 0x2860208081097a)))) (q (q (q (w 0x2fa2055c4e50155 0x2541d9837710ea 0x3fc04a8d4281ff 0x1d4c3d188ab0f6a) (w 0x20425e859b0f52 0x20fa050c0a10082 0x2bf467340ff9222 0xc1c4e6838a8253)) (q (w 0x328c1da41338966 0xbbc30b413b812a 0x1d5c6ae83ab025e 0xa4c25987c10f76) (w 0x358432c412f852a 0x3ec0878109064a 0xce4581818b031a 0x4bc1d880950652))) (q (q (w 0x1f043e681330276 0x202097c7570f76 0x24440a8413386ba 0x2c04426835912ea) (w 0x1fd41bb837906fe 0xa443bd88291056 0x2bfa0a5c081108a 0x113c34b818b0252)) (q (w 0x2d8c2e783b1021e 0x2543bd88290fea 0xb8c2cf86e88253 0x1a5c09c85b70646) (w 0xec407d844b0652 0x4a44268b630b9e 0x20ac183811d0296 0xa541498291012a)))))))) (q (q (q (q (q (q (w 0x20414b8705108a 0x4a6040812f0266 0x1ae2047c0d3011d 0x141430b844d090a) (w 0x20b467484b30b9e 0xdfc1d5892d0fee 0x254259837706fa 0xedc1dc844881a7)) (q (w 0xacc1b0819d1aca 0x3ec19483230a46 0x2542598b630762 0x4bc094813301a6) (w 0x1fc02080710142 0x2b6c0c640718102 0x23ec040407f812a 0x492050c0710ff2))) (q (q (w 0xb4c0db876705ba 0x10d41f583531ad6 0x1fe440681610852 0x34e040834b11de) (w 0xb4c4388d55043d 0x1d9c0b283eb0462 0x1bdc069873d1ace 0xd2c47787f90da6)) (q (w 0x205c00080a10102 0xd1c54640a180e2 0x2c0433c81d881a7 0x14c3a882811986) (w 0x316c32a881900a2 0x1fa43b2880b02d2 0xa5404a860d06ae 0x30c3b341258102)))) (q (q (q (w 0x1fc0fb82d306d2 0x353c38788ef07d6 0x1bdc40981250dc2 0x62c09d89ad0292) (w 0xfb408781090f4e 0x404a8b6301f6 0x284306880d0102 0x273a03fc0710ff2)) (q (w 0x34a42c640a18686 0xbac1728aff0c6e 0x62c68786cd0cae 0xa4c14a810f0762) (w 0x206409d8b6306fe 0x2543f487651016 0x343c09686568187 0xa4c14a810f0316))) (q (q (w 0x202c40b813b16c6 0x49604a87e90eca 0x30c09280591799 0x1fc3df88fb012a) (w 0x404080710ff2 0x34a456f828080b3 0x144c6474071844e 0x30e304862480ff)) (q (w 0xc32092cac710b9 0x17d43124129869e 0xf5429b412d869a 0x16441fe83ee825f) (w 0x1962099cba905b2 0x213c0be404d809a 0x52e1c987628277 0x312a0a8c6030e95))))) (q (q (q (q (w 0x1ad20e6c4d10662 0x4436741d991da 0x216a0fbc00f0016 0x83e3b988210fe2) (w 0x87e62b854f188d 0x8c62d9826b1711 0x2d2a124c3431859 0x175212fc2bd04e6)) (q (w 0x492112c5d3044a 0x9ac2bf41258a9e 0x9e649087de84e7 0x114c2db82ab0de1) (w 0x2da43e942dd8896 0x138a175c0590f42 0x1114281840709ca 0xd4e23284e2861b))) (q (q (w 0x7441008a450a99 0x2fac298840b089e 0xf546618b61157e 0x1f443ad87d30a1a) (w 0x1e1c04a860d0faa 0x2543c3420180b2 0x3ec687818e86bb 0x72414f83250d16)) (q (w 0xa0412981c503a2 0x726113807110ea 0x31745ad8bef02cd 0x2ce43ef81c90f72) (w 0x14543ee87d10eb6 0xd743e987870fb6 0x1f541a582010fc2 0x1643ee87db05d6)))) (q (q (q (w 0xa7e23386a08403 0x102c204844f03a2 0x2d8455f8beb0942 0x1f4c1ea84b31986) (w 0x1f443ad87d7012a 0x265c0e441d18f0e 0x25e42e987b90bb6 0x1d6c59c84a108ca)) (q (w 0xd7425983d50fa2 0x14543ea81d10fc2 0x1f7410087e305d6 0x1f4c02c87db0f0e) (w 0x1e3c5c041c980b2 0x16440ec8acd060a 0x15f43ef85950b26 0x330c59c84070de2))) (q (q (w 0xd2c3ea81d18fb2 0x1f4c02c82eb0f0e 0x145c02c81c90fb6 0x1174023874e8403) (w 0x1aac2ca81390cb6 0x43c233857d0fbe 0x112c226844f01f6 0x129425084070de2)) (q (w 0x330c59c8447157e 0x1f443ad87d70fb2 0x12cc04a83d50f0e 0x145c3f087db0f0e) (w 0x1f5410087d30fc6 0x80602c81c905d6 0x151419085cd0c45 0x142c29b8531038a)))))) (q (q (w 0x1f541ea834b03a2 0xbac02c87870fa6 0x2e0416480a083a3 0x3ec3ef87970272) (w 0x2d8425286f10896 0x1f6c1ea87871672 0xa0410e82788143 0x9e626a864a8273)) (q (w 0x1f8c3ea84b30141 0x72410081d1012a 0x1643c382eb0fb6 0x1f7a050c0590fa6) (w 0x7262888125824a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11678261401),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(25,75264524642109965081100456),(32,1523798),(36,1121530462466408600),(38,122406174399872410482499590),(42,247610677466957843638193053736),(44,11678195777),(45,76473708517959602951004314),(46,35737886334993),(56,55617339692522069169659918),(63,8966176092741149466758),(64,1425454),(68,1121528812326428817),(71,122406174435908355400884239),(78,8707655931444491026493),(79,1099011912359174291),(80,15436464281),(82,788225053955334286),(85,1139543212647948381),(86,842269349196734606),(90,941344690694856838),(92,12685090881),(97,623997043402050974995499638963),(105,1040432130579177622),(107,32887555836044991548041888464164121765243184095304),(108,544757697290793403921059741836),(115,9150670557827942441133),(116,131949784334365),(117,6567734527056520831059),(127,9150639005139001606187),(128,12215058455),(131,14351864157160289263626),(133,12483739734),(137,1121523314298642585),(146,9187519004477771423808),(148,1121528812863299737),(149,138554572505136),(150,1121529912375025817),(151,56631426211878),(153,9335137998015148032176),(156,76473229078188642101673998),(157,564566249851307184059699069068),(165,6973711527561804357718),(168,9150404801458388541468),(171,3288653839),(179,73450729886136926427529384),(182,1115162498626862568999740453831568170053509146),(183,8412526040113757683728),(184,9298275991628773335127),(186,8412670170694258139277),(188,12215058479),(204,1103507265045233832),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,2312442309423725647719788750356546),(214,6494042126903478927446),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(227,1085497268072161446),(228,75264561549111659624341568),(230,74960116241692341310070841),(234,10846928735012546469894),(235,10847144907794660253702),(236,76171514199739022173347985),(242,563009333223759931),(246,3154460710),(247,8523413684433464967302),(248,1035927981531660455),(249,1035923583082487942),(250,1035927981128999046),(251,1080989266975490216),(253,1121523862912901212),(255,53199119357155448965939336),(263,72538648572195291275821096),(271,5111783787106236708140339627761814),(272,2170465435547780508135207559380998),(274,9003105606937009897652),(276,616563056342643120360013619248),(278,1121524412534538294),(279,1040432681274704047),(280,9298244509318241558704),(291,76473745650166568704188588),(292,851280947034923158),(293,1053944578930204810),(296,9150404784419448447030),(298,73146875104243433854066857),(303,34758831188952601950822447),(313,1058470169930997930),(315,282270278373146871828672757766),(316,139104060268732),(334,1139547611231649980),(335,156546505898354161178027518096747805097990),(346,16616688732438838669006218255830958086),(352,5111783787408652626005323712716967),(353,35737819226129),(363,1116992773347090489),(364,1139543212648169648),(365,1089973376620331187),(366,8892393588154329342016),(367,1089973376486105234),(368,828762947153240211),(372,136349642858551),(373,12215238809),(389,76473745488008943632744601),(390,7748326118632846917646),(409,1000292126065686686834744426530),(411,35738087759897),(416,1085496717980688557),(425,120959836307539),(428,9335137998564903846064),(450,68723436568605),(452,1121523314097201318),(456,1049431081818857606),(465,7859033637662647066764),(466,138551150198940),(467,623997044324478273213512941740),(470,103908211359792),(479,14794739153262386675778),(492,12416589889),(493,1040455772226904199),(498,139104060121269),(502,6442901527),(503,1139540463399272636),(504,9664462870),(507,127008761258150),(513,5132066185525405829031325292822681),(518,9335137971074227364009),(527,1058448728716075162),(528,828762946549137542),(533,131951059804241),(541,1139544862318100653),(554,828762948562706598),(558,68915671624570731414888598),(560,16107839632),(561,544999333096513592),(565,828762948562706601),(566,1522279351851835410),(570,102815948431382),(574,1085466478122246230),(576,307042076661049923723839471650),(577,1094503917571096746),(584,131953609859086),(608,139101979648157),(610,10201538649),(615,16644776088),(616,819754099772031030),(620,9335174031210683621558),(632,35737282363409),(638,1139536064882999453),(647,1094503917570801798),(648,16242262243),(650,15705358563),(651,16242229475),(652,626472923480504640305651679401),(653,828762947287474310),(657,8121000024),(663,1139531664621674667),(675,5838675982),(676,68915560944110687472648338),(677,1621353597059530792),(688,1080992019110232232),(689,1117020816129196200),(690,9150666051479267508390),(692,66524816048183),(705,9187577560622870315190),(711,1639378441399271468),(717,5838921775),(722,1080994218401956012),(723,5111781311226231937892171847663784),(724,9298240006267967209642),(730,2454458794962264474872131665592386),(737,819734303528910902),(757,13724918087124272185396),(759,6752197464743073595478),(770,76473708765689468830515373),(772,9298262511619103187123),(773,1135043461982617780),(776,4612231007314788229180),(782,8744810635517526138919),(790,6510280721),(801,517972787932618790),(806,788223404418801720),(807,14351864145614343323654),(808,8633913992245169733770),(809,14499438098204019736582),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(816,11677655065),(817,3350793),(820,5838856217),(821,824254950418817166),(822,14499591230488700059682),(823,66526963794007),(824,20771215915288153484462613428554760226),(825,14499591248083033849922),(826,1121498024323154006),(827,846779546028261515),(830,6241755206),(832,1026919682631098536),(833,842273746773524627),(835,1139547609419391129),(836,134702188167317),(838,247603725700719154157431570448),(839,9335137998015349260457),(840,1085494517279621265),(841,623994626214584604382704558251),(842,9187564044322738634838),(845,1139544861445783740),(846,15089733908563463725062),(847,80273610948675),(848,2028448957264014187361744988487686),(849,3219821),(850,544971292731105297),(851,9335079425928473149594),(852,14942313105852063088706),(853,15052993570294320398402),(854,139103993348301),(856,3187027),(860,307039356319737415769300418588),(862,1035908187906162790),(863,1089951383434608754),(871,131951194357894),(876,12470512452569527910470),(877,828762948562706567),(878,1116972981198831736),(879,136355885326525),(884,1026919683100868776),(902,684627416971264024),(919,35738087784477),(936,68727597441077),(938,819735405792378934),(940,837768498281513018),(942,80273610948672),(943,1085489020191482032),(945,98967590600790),(947,80273610948704),(949,1139547609687875765),(952,1053937981860438171),(954,9298001285247925452954),(956,8633918497494601515146),(958,132504641470601),(960,1135006073687965820),(962,1139543211641249949),(966,819734303528853558),(968,9335174029561080512725),(971,1085496716772614289),(973,1085497268139172013),(974,14831853585),(1038,1035926881885814886),(1063,125359158403281),(1064,307039356319732912169673048092),(1065,846779546229465235),(1066,102816283074587),(1067,1094503917638443206),(1068,1139547611231617208),(1071,100617260703894),(1072,100615380738099),(1073,1026940026280878283),(1074,1058448728514674830),(1076,828762948495417479),(1077,76473524293741835720483018),(1078,1094478076094898346),(1079,1080949676838461499),(1082,481917598943272974),(1083,66526963753040),(1084,136351924748346),(1085,1094477525801844870),(1086,544971292731129894),(1087,1062978718233125037),(1088,9298276039463032791218),(1090,1085496714558021771),(1091,3691192334),(1093,68723839295544),(1094,1139543212648366288),(1095,1044962122311065775),(1096,9187496418302530863150),(1097,1139547611231568050),(1098,1139543212648317130),(1099,1121530463808848073),(1100,80273610948694),(1101,2176963522319282823190),(1102,1139547610493149365),(1103,1134987379708313724),(1104,1040432131049119914),(1105,16980418780),(1106,136351656362041),(1107,1040432131183337622),(1108,139103523545288),(1109,136351656386614),(1110,9187573042176412975271),(1111,136351656443961),(1112,1121496924475826326),(1113,14315123807345938333762),(1114,16980418748),(1115,133606032556210),(1116,846779546229497995),(1117,138548934787128),(1118,6936818046012461826194),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1139547611231699122),(1122,1094504467595583658),(1123,1135044010932404326),(1124,1139547611231748312),(1125,136904834859094),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,68723839205405),(1130,8929061886975671803965),(1131,842269348726947979),(1132,9335174027361922941128),(1133,15089828501748160110606),(1134,1053905541636317280),(1135,116560246309013),(1136,7563885732483294199948),(1137,13466420430076284846086),(1138,842269899086766219),(1140,74962293209726508034556072),(1141,1035930179346415643),(1142,16711983288),(1143,842274297670213779),(1144,132505715417264),(1146,129206173802669),(1148,6494024117452704669832),(1150,132506721296433),(1151,136351858475181),(1152,833263249520951440),(1153,102816753819802),(1154,91816201084998),(1155,2028404384168011861222355525255174),(1158,12684107832),(1159,1139543210835968173),(1161,132506923581645),(1162,463901001343385614),(1164,1040455771153162409),(1165,1085497266260017296),(1166,129207784038539),(1167,66524816007216),(1168,1139543212648317098),(1170,96218408665131),(1171,9335043359741414219832),(1172,1139544862318485724),(1175,103915594293390),(1176,517946946456313882),(1177,134706416476306),(1178,788222854663643278),(1179,129206173704365),(1180,1085497268072218825),(1181,132505110683753),(1182,68915671624575129729958038),(1183,1486246156517867590),(1184,9187577545770603921478),(1187,8892357563211104788625),(1188,702630265642000443),(1190,851282596235452572),(1191,100615380688935),(1192,136351858401432),(1193,14027415566),(1194,76171514204266814009647305),(1195,544999332425170969),(1196,4612231017210057261081),(1197,134702725243034),(1198,9298280542513306992820),(1199,1139544311555612853),(1200,9298280542513307254996),(1201,601675432936124829964601581606),(1202,1094477526070509718),(1203,1094477526070542490),(1204,1085497268138287153),(1205,9335137998015148269772),(1206,1035875196986581031),(1208,1139547611231781042),(1209,136905573990569),(1211,5838684185),(1212,1094498968359362743),(1213,828762948898046099),(1214,562985691509047322),(1215,563016481593032760),(1216,127007620407462),(1217,1099011915513651410),(1218,68723839270941),(1219,66526292623385),(1220,1121528813870252208),(1221,8892267458776856535065),(1222,9335147005214604058805),(1223,8892375597952793968813),(1224,134702725243050),(1225,213009),(1226,3959660566),(1228,385050),(1230,1099011914909311159),(1231,5838921742),(1232,129207784259723),(1233,5838921745),(1234,1171478),(1235,100616656593031),(1237,180241),(1239,1269782),(1240,5838921754),(1241,48384350666807),(1242,1121530462130856089),(1244,61057026490673648194666635),(1245,1094503914618151051),(1246,47832514355250),(1247,1085494518957400233),(1248,6510280777),(1249,66526963793945),(1250,56630755123222),(1251,14831853656),(1252,945866982757769304),(1253,1121528814205984976),(1254,68725987016733),(1255,8486331036855090659496),(1256,9187451427388851503174),(1257,56630755123282),(1258,8929070911221921120426),(1259,824256049930616982),(1260,1121523315976634537),(1261,960671696029278924051612762146),(1262,1121523315976364201),(1263,1121529913046130869),(1264,1094503917638443208),(1265,127558852821192),(1266,1103484725191131290),(1267,1121530463808970968),(1268,1139547611231781084),(1269,14563418204),(1270,14832836705),(1271,9335174031210750705864),(1272,139104530301141),(1273,134698563764284),(1274,1139547061341741273),(1275,1121529911972389045),(1276,1121529911972421813),(1278,57181517660247),(1279,68915671624574030218207382),(1280,108807751447820059793752134),(1281,14026547288),(1282,247725470584586255),(1283,14831853648),(1284,9335169526511208620205),(1286,35737819283481),(1287,101167352135815),(1288,75264524628591471362441389),(1289,133605831123122),(1290,9298244509318241714380),(1291,1237006),(1292,15089828501748159987722),(1293,123617277192009961460531234),(1294,9187573055923462799573),(1295,2028456387322249135360833805762570),(1296,8892267458776789426201),(1297,6510313549),(1298,5838675985),(1300,11878801464),(1301,1085497266527543352),(1302,12507189738243388162054),(1303,544999332492271641),(1304,75264635322574957228515506),(1305,11878801468),(1306,1085495067504287804),(1307,9298280542513911234761),(1308,9187500967539139477657),(1309,8412557571358597644445),(1310,563013731270271005),(1312,12684107824),(1313,792729753094414482),(1315,259998239548003133278107533346),(1316,116004383023126),(1318,1269777),(1319,3959660561),(1320,101713214709789),(1322,1121528813870399688),(1323,1085496718383251629),(1324,9187451394952519974969),(1325,68723839295536),(1326,1121528814205984944),(1327,9335169527061703000269),(1328,1121529912375042229),(1330,13282200732404309229640),(1332,1139544862049657005),(1333,1121529913046376658),(1334,76473524199153047258488986),(1335,9187577559523157213353),(1337,13429792699392763592780),(1338,1085494518957547718),(1339,1121528813870317752),(1340,132506990485703),(1341,132506990485680),(1342,842273747780214938),(1343,123615616849935886723506194),(1344,16644776141),(1345,623996742166823858302160109778),(1346,48384350699527),(1347,1094504467595583690),(1348,1139539913106604205),(1349,1089970077414260850),(1351,1089975025887764626),(1352,8929066404872709161106),(1353,1139543212648243401),(1354,96768768655382),(1356,63475173277808086433841299),(1357,1094477525197996179),(1358,481939041164943371),(1359,131953878859803),(1360,9298244509318174605513),(1361,134698295296056),(1362,1094477526137757862),(1363,9335137998015349522633),(1364,12415672380),(1365,125359158263965),(1366,136904768422005),(1368,2150183021712667094620374800023562),(1369,68725986951197),(1370,8929061901822569136274),(1371,3959660558),(1373,1121528813870399705),(1374,134706416558269),(1375,63227757641747),(1376,1085492868750647441),(1377,1139540462862180509),(1378,1121523865060974745),(1379,127558852821209),(1380,1139539913106366621),(1381,1121523865061089449),(1382,1121521666105114777),(1384,1121523315305275561),(1385,990902974602207254),(1386,132506721845329),(1387,14564253847),(1388,1121523315305160857),(1392,133605830836371),(1393,9298244509318174679241),(1394,139104597278893),(1395,1139547609419415733),(1396,53332153073689),(1397,76473745668182069678473425),(1398,1094478076094898330),(1399,76473745654662473696542925),(1400,1135041812513890484),(1402,116009685147786),(1403,846779546028163211),(1405,436896997979643918),(1406,15089733922307694616582),(1407,68725651284021),(1409,122105197422654854925770786),(1410,102816485294234),(1411,1094478076094660755),(1412,129758144053387),(1413,133605831155925),(1414,792729752825897095),(1415,1058449279075868826),(1417,8966176092744169758924),(1418,1085463729074946190),(1419,1139544860908757171),(1420,1044962122311000233),(1422,1049465169229701263),(1423,1085496717980573866),(1424,73450582312183234219262006),(1425,1121529913046163637),(1426,1040428282691272873),(1427,103366643761299),(1428,1085497266528559277),(1430,8929066404873044705419),(1431,114912589840528),(1432,76170997447705630625464474),(1433,98416425255046),(1434,8966135548799832473746),(1435,16616688737389691836617105506075492358),(1437,1040432681274695830),(1438,6567734513308464062525),(1439,788210208669253766),(1440,1085495065357689003),(1441,75264524628591469214933137),(1442,1135039063399309484),(1444,9187523509178923942041),(1445,517946396499173414),(1446,29922832695026112912244742),(1447,127008760782983),(1448,1040455769877831815),(1449,626470506330030850226552897681),(1450,1121528813870399654),(1452,522480785875066930),(1454,129207784546474),(1455,9335137994164105748634),(1456,56630687957006),(1457,385046),(1458,3691372569),(1460,11677655095),(1461,1139543211641364653),(1462,1171482),(1464,1425430),(1465,1237039),(1466,56630687907854),(1468,8412526042313250930856),(1469,846779546095444138),(1470,846779546095444141),(1472,98967590600768),(1473,8892118868581959295122),(1474,824256600088977543),(1475,1135037413930442924),(1476,9298244509318241452204),(1477,6510313489),(1478,102816283992218),(1479,136351858450599),(1480,127008760971398),(1481,1094503917571063974),(1482,15435620416),(1483,1094503917638443174),(1484,102816753819818),(1485,101716571013289),(1486,76473487157030168680571050),(1487,6862977020473640075402),(1488,1085496714558021774),(1489,1139539913509036205),(1490,842269349196808334),(1491,833266548525547670),(1492,1139543212648366256),(1493,846779544618786955),(1494,1139547611231781052),(1495,8486321992267675230262),(1496,9335151511563211866284),(1497,1058470170803527855),(1498,15504023778),(1499,1058448729185837225),(1500,1040455770549117063),(1501,792729753027223687),(1502,96768768532615),(1504,102816283967627),(1505,1085496717980590253),(1506,1139543209426657435),(1507,9187577558973266985127),(1508,5111783787408652626005323712725159),(1509,117112015749264),(1511,130303873360038),(1512,70729023428980979902275750),(1513,1053944579802652841),(1514,65289410570967669760229521),(1515,96768768688143),(1516,1139547610761617589),(1517,1139544862318485692),(1519,1139544860908757149),(1520,486447590205251631),(1521,1121523315976298665),(1522,8523413671788208767118),(1523,75264155684704996470218931),(1525,517972787932479526),(1526,16617317549041412627748196443207319558),(1527,9298280541963685331113),(1528,16644243545),(1529,134704335896755),(1530,1103483076057931942),(1532,1053925882802675799),(1533,1089954680358510679),(1534,96768768655499),(1535,8929061902373466046630),(1536,101713214709819),(1537,128104850071694),(1539,846779546430816403),(1540,127555698098265),(1541,70730536080009972552138919),(1542,16711983256),(1543,6936818041062713122950),(1545,7969822190145161461783),(1546,65288783476248604570755208),(1547,9335156008563756302517),(1548,9298276039463032750258),(1549,14564303000),(1550,73146875099735434166681735),(1551,75264524642100620440240272),(1552,517972787999858726),(1553,1134986279256858705),(1554,702640713217220636),(1555,8744810635517526139046),(1556,57181517570086),(1557,96768767614991),(1558,851281496925184150),(1559,599232499111751435999570624679),(1560,16175112368),(1561,1135033558256771143),(1562,842268248410013742),(1563,75264635363083714307678358),(1564,601694174053664785228046057536),(1565,792729752087707787),(1566,1040432130981437511),(1567,9150404794861318774800),(1568,8707921672960638042284),(1569,75263602106724806187786394),(1570,1121523863249158325),(1571,9187523484988258820246),(1572,564555066033151200969620537478),(1573,1116991675178483832),(1574,1135040155125456982),(1575,1058449279075877039),(1576,1058442681200779430),(1577,8892389116999019921579),(1579,623997044324491785661662527641),(1580,5111781311830583955540573393682601),(1583,76171477310752275358351477),(1584,465521978879489530049099808910),(1585,124806650757288),(1586,8412557571359201657000),(1587,68915413320611904489603206),(1588,1135040163111444597),(1589,68915671624569631903293594),(1590,1085463728873414798),(1592,8670811983992216232071),(1593,1094477526137757831),(1594,68915671629080378624761991),(1596,101167351849095),(1598,842270998598623371),(1599,824254950485901447),(1600,851276548451647627),(1601,842270998262898835),(1602,842274297670353043),(1603,8670987630975357599883),(1604,9298240006267967250602),(1605,1040432681274720431),(1607,1040455771018829958),(1608,842269899086971035),(1609,517946396499173398),(1610,1121521114201645228),(1611,1139513522210095258),(1612,810742502202212376),(1613,824254950418882710),(1614,846779546028318867),(1616,76171477315255875388407976),(1618,842268248611438731),(1619,1269807),(1620,1139547611231748280),(1621,8892357580805304287377),(1622,9187582063123052830896),(1623,98967590600800),(1624,70729023428980979902242951),(1625,102264782405655),(1627,8929251051358054056050),(1628,463901001410535438),(1629,463901001410535441),(1630,35738154819601),(1631,1121528813870096557),(1632,4966629423),(1634,47832514355238),(1635,35738154885145),(1638,134702725259445),(1639,623997044324487282614945054891),(1640,3221610534),(1641,123314123386407213708361757),(1642,16711983320),(1643,1099011913835569335),(1644,1067480117562171565),(1646,792729753027199111),(1647,79170608947215),(1648,122408351372412926619615298),(1650,8744598960837414461610),(1651,123315045737123898500644930),(1652,8120967241),(1653,130304678666394),(1654,1040432681274515591),(1655,6863017558368784269427),(1656,1116992768917905468),(1660,56826413419408992062455894),(1661,74962256293718159898493070),(1663,56825417187140972093513867),(1665,1012665177679282903948303024157),(1666,1058442681200525451),(1667,127008760971407),(1669,702630267856855126),(1671,14351864159359312551942),(1672,97315168198715),(1673,1121530463808970936),(1674,136351656362044),(1675,76473450448192904250106013),(1676,96768768655375),(1677,9187577559523089195088),(1678,1085466478122491990),(1679,132506923409578),(1680,76171255422869794552725564),(1681,579425760714622238660811366566),(1684,481918149437308975),(1685,1116992768917905456),(1687,132502963167313),(1688,76473598089696183761510460),(1689,97311141584921),(1690,2250768520160596942870),(1691,96768767647783),(1692,11878973500),(1694,13282196221657587449894),(1695,19949415999091713996111887),(1696,2028404386283927211470834052063238),(1698,15089733908563262324742),(1705,1121515067961442473),(1708,53332153016342),(1716,626466575550026989830371754123),(1718,6493974569610130817105),(1721,9149972405865710739473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e044c7829119a1 0x17cc2fa81c503c6 0x153c68986270a82 0xbac1a580a10f0e) (w 0xf7c0e487df00b2 0x2841a58ced0226 0x87a0e4c05905d6 0x100c5c841d18696)) (q (w 0xd2c67686ad13ba 0x165c17a864a8403 0x1044544830b1702 0xc9419085571666) (w 0x22a41a58ced0a82 0x2e0210fc7d90226 0x14e4207889d1512 0x80410f81e30806))) (q (q (w 0x44c3ec83df1152 0xa02100c34b19da 0x17143dc818f06be 0x176c66680fb038a) (w 0x344c62b81d10a82 0x44c1ef87870a9e 0x142c3ef834b19da 0x1e1c04a87e1024a)) (q (w 0x744289812483a3 0x402c81c90402 0xdca092c2eb0142 0x23bc3ae81650d4e) (w 0xa0410e82270f72 0x323c5c881c5012a 0x1e1c3ee87d90a22 0xbac0508ced00b2)))) (q (q (q (w 0xb7443b87d48393 0x78c5c087d50b3e 0x74619183250592 0x1f7a100c0fb16e1) (w 0xbac0e4820103a2 0x4943f187d30142 0x81c11041c980b2 0x254087828104fe)) (q (w 0xf3c25284a108d2 0x151429e853b038a 0x144430b85e10c32 0x1f743e887d70fc2) (w 0x151418c853c83a3 0x185c2ed86190baa 0x1e6c21d421f8652 0x18642a287df0b3e))) (q (q (w 0x2e04110c6170bb6 0x72419483470686 0xbac3ea87d30966 0x72602c81250fc6) (w 0xf3c1fc8c130949 0x151456389e30a76 0x1f8428885dd0c26 0x333460c43058fa6)) (q (w 0x89c3dc82d3133a 0x1e1c5c881c50502 0xb2410083228617 0xe0c1eb8d4086bb) (w 0x34a4252818f0702 0xc843dc80fb0566 0x7e40f18c59064a 0x1f943e8875b0fae))))) (q (q (q (q (w 0xb74281435f8fba 0x2f843ef85870c66 0x9745e0407180e2 0xb4c47788bd0eba) (w 0xd7c5c080710f72 0xc14185850b06ba 0xbac0008ced012a 0x1f4c3ea84b30142)) (q (w 0x1f9409287870fc6 0x1c602c87dd0392 0x21d45f088fd0fbd 0x335c26f8b8c8393) (w 0x2540e487b905a6 0x87c2ed85450a16 0x74430b86191702 0x1c419483470686))) (q (q (w 0xbac3ea87d30966 0x1e1c09287e30142 0x1f92038c0590fba 0x2ea43ef41c98442) (w 0x4e413f85390522 0x1c41008325038a 0xbac0508787012a 0x2fb4186413980b2)) (q (w 0xf5c1e8814900a2 0xa04232846908ce 0x71425184a5031e 0x746191832101f6) (w 0x2b1c18e83f90289 0x142c5c8853b13c6 0x15140e882b30b8a 0x4e43f285dd0c26)))) (q (q (q (w 0x1f443ad87d70002 0x1f8c3e984b30fc2 0x1e1c04a87d5024a 0xbac0508ced00b2) (w 0x25fc0e48b808003 0x419483470686 0xbac3ea87d30966 0x49402c87e10fc6)) (q (w 0x176416a81a68003 0x87424184dd0822 0x1643c380950502 0xbac6768b91038a) (w 0x28403880010a26 0x1f543e984b3043e 0x16409287e305d6 0x1c405080010a26))) (q (q (w 0x16612d86808003 0x1752038c1cf1841 0x20ea050c2f50602 0x3282092c7c9044e) (w 0x442a441398dd2 0x283c08a81a28393 0x6c20e8c3230642 0x17e45d8421f8822)) (q (w 0x32a45ff4221837a 0x7da113c1e30aae 0xf5441941f79046 0x1c5433487d28503) (w 0x2b9a16ec2710002 0x1bec0b742eb868a 0x120c1308a8682df 0xc2e334872a860b)))))) (q (q (q (q (q (w 0x1d1a186cd0b1011 0x20221aec84709de 0x47a1afc72b096a 0x12d43904037806e) (w 0x4e609c8cb6823f 0x31021c0c6e91185 0x114c38143838b22 0x211c4bf88428717)) (q (w 0x2c63343a1908a 0x17c45e343eb801e 0xff617c82de87f3 0x2ffa201c11512f5) (w 0x2ffa214c8ed1792 0x2d6221ac9cf185e 0x10de421883b18d2 0x12f60f182150a79))) (q (q (w 0x13d639284b51005 0x140e38984b50f79 0x152638484b50e75 0x2fc06283ff0089) (w 0x2fe0438704808b 0x329205ac0250169 0xd14623454d82ba 0x15e607088528abf)) (q (w 0x23a202dc1bd00b5 0xf144aa458d9862 0x16ae17d8c2c8b47 0x2d7a2e7c1bd0c09) (w 0xd2428c45df837e 0x89e1a482268a33 0x12020ecc1b703b1 0x67c15a44818a42)))) (q (q (q (w 0x14860df8a10856b 0x2f222f0c1bf1685 0x23b416045ed91da 0x180e0df8d168583) (w 0x168a1d3cc31074d 0x6e428c45a387f6 0x89e0dc82268a33 0x180a2f0c2ab0bc1)) (q (w 0x114c5b04603873e 0x181e1e18bca8c0b 0x186e42284371065 0x1a02319c1a706e9) (w 0x297c60b465584c2 0x199e0e088a90c92 0x1f9a33cc1031329 0x68c5c840038006))) (q (q (w 0x46005800f0022 0x69a342c1db117d 0x7a42b2468b85a2 0x1ef425987be8d2f) (w 0x169e2d3858c8d33 0x2022021c77d0085 0xa2a35ac8190966 0x6e412a46bb846e)) (q (w 0x1f3c55b874c84ab 0x1b465e882888d9b 0x1d8c62584b3195d 0x200c25988128da7) (w 0x1a643e646d5908a 0x1bae4a785368dc3 0x1c3e08c80df181d 0x1a02141c28306dd))))) (q (q (q (q (w 0x76c5fe47318466 0x1d1604b8d048e73 0x35a23a7c1a50b51 0x35a23b4c3730732) (w 0x6923b4c7690472 0x1db61b9837105a2 0x4f23bec1630d9d 0xa1a3c7c0f10322)) (q (w 0x90c4d04793934a 0x1eee0c8817a8f2b 0x1ef612082d106e9 0x14123f5c1c51851) (w 0x1f450b47f78daa 0x214e01e878e905f 0x6e0d7801b0099 0x2182026c2d515c1))) (q (q (w 0x6241d8836301f6 0x31b242ec37d10b7 0x9043194861812e 0xcf402e46338f7a) (w 0x1ce6153873880bb 0xe0c490825d0b9d 0x1ef663687028707 0xa22321c1c50c85)) (q (w 0xc8a433c2a703b6 0x165407348718686 0x21d657b876c90e7 0x2142441c2f9162d) (w 0xfc65548518776 0x25c47c83a3018a 0x316154886100da 0x194214fc469053d)))) (q (q (q (w 0x84c39843a38052 0xdd2398c28d051e 0x14a42d84889847e 0x73c43e489d8a4e) (w 0x6a40d9874e90fb 0x6ec1a888ec8e9f 0x82c5f748bd8382 0xce019854f0a7a)) (q (w 0x1b92473cc270b6d 0x21438348e9810a 0x23de198888a91e7 0x1d7a47dc5f513cd) (w 0x156c565442d885a 0x23f6171860a8ebf 0xa32484c37f0fbd 0xaa4348490b8552))) (q (q (w 0x245e2c88a7a9223 0x1f7a491c3b50fa9 0xb5c1da486f90de 0x24b604a89149257) (w 0xdc416682330dd1 0x7ac586494386e6 0xe260ef8388928b 0x1c922a6c54d001d)) (q (w 0x6924a5c7b116ca 0xddc5bd494f847e 0x258a4aac3b10522 0xa4448f49638662) (w 0x25d61ec862692df 0xe024aac9550769 0x194436438198c6 0x2e64191497b95da))))))) (q (q (q (q (q (q (w 0xc9249ec93d18ca 0x24f649e81db1736 0xc740d38029051d 0xa463f498f85a2) (w 0x266e6408676932f 0x2024d0c7310101 0xac0fa49a98516 0x26de03e8b60935b)) (q (w 0x27761448b1d0515 0x12fe25f84c30d55 0x27ee1a28bf50c49 0x84c48c86850a21) (w 0x2cec193895118ca 0x9b40c1468583d2 0x339c029865a9233 0x952505c507088a))) (q (q (w 0x2fd46894a0f8426 0x3408c4a11868a 0x3543504a27800e 0x7f459b46a188f6) (w 0x9f406780510042 0xb9c0c6818b04fe 0xb9e2cf8b288043 0x262251ec4ef1479)) (q (w 0x297251fc9cb04ce 0x841d94a458b2a 0x3340c44021876a 0x302066c0fd0242) (w 0x49e09380f51582 0x292e09f884f0191 0x30ea529c37f06c9 0x4d40644a63801a)))) (q (q (q (w 0x2a2a09ac07702fa 0x263c1924a678686 0x263e12081db0642 0x166449b826304f1) (w 0x29c6481835484f3 0x320a543c0970159 0xc6463e4a8985a2 0xb440d14a8d9336)) (q (w 0x2a5e192832303ce 0x2682557c1e90a85 0x29ba4d0c07d012a 0x2b340944a6f8ab6) (w 0x189417d86489573 0x1dac3b14acf8bfe 0x238c2c74adb8082 0x3c0058c488b1f))) (q (q (w 0x2c5256ecba111c7 0x1a0256fc2a31682 0x189417d897304ba 0xd3c1a6868095c3) (w 0x2bde5cc89d495e7 0x163a57cc2bd0f91 0x4fa2c7c22b0446 0x11c424c4b0181f2)) (q (w 0x2df217fc2ff036a 0xd2423544718546 0x278c1f9853a8933 0x2c3611b868093c7) (w 0x2c462b28d0717c9 0x25da052c2370149 0x175a42ac3b110aa 0x9ca58bc30105ea))))) (q (q (q (q (w 0x28943844273846e 0xc9456b8626944b 0x16bc29c82889637 0x2c7666f818a8b5f) (w 0x2c9429c8a570ec5 0x295e1208d1d0512 0x2ca604c803b018d 0x2cae01e82170f1d)) (q (w 0x32259bc1610081 0x63259cc80308fa 0xe5c0a549a19342 0x2d060b0810a8297) (w 0x4fa058c0b10275 0x200a09dc07d142e 0x84c0648b439582 0x46c0d8814500da))) (q (q (w 0x4ec07880f50ffa 0x5d25a3c191007a 0x85c5a180c9080a 0xa401681450426) (w 0x1ff409d80f5168e 0x8209dc03d0322 0x1f4c3f387610ff6 0x2d1e2a985b882eb)) (q (w 0x32603b84590191 0x64405880f51581 0x16e42a286188163 0x2b3440388a50162) (w 0xf40c887fd0192 0x200c09d84a91682 0x326078817c8163 0xa4415281750f15)))) (q (q (q (w 0x31a058c07d0162 0x644401847d1406 0x2c401e81b90ff2 0xddc503817e8277) (w 0x84c063844b0762 0x1fe40c881470652 0x2c45a087d3007a 0x2d0a0bac13b0952)) (q (w 0x2d5e0ba80f50ffa 0x6c41e680310809 0x8540368077028a 0x2d5c06380c10426) (w 0x12a40ba80f501e2 0x6443fe80b10276 0x27b460a40b1807a 0x3065a180c08277))) (q (q (w 0x1a421383cd007e 0x3d407888990472 0x1ff403a817b0302 0x2cdc08580b10296) (w 0x1b467c41458322 0x2cdc3b180f302f6 0x42c058814b0322 0x240c3b14145828a)) (q (w 0x64459b817b00ea 0x4ec08580b10296 0x5fc0bd80750ec6 0x42c058814b0ff2) (w 0x51401d8191166e 0x1d409388028277 0x1ff409d80f30ec6 0x302093c1910162)))))) (q (q (q (q (q (w 0x3d4079876300ea 0x4fa060c1910ffa 0x49c060817f13da 0x52c3fc81450076) (w 0x64459b810b0162 0x4fa07ac82f0183 0x5ec27280af13d6 0x52c3fc819102fe)) (q (w 0x3d4060810b0162 0x141c2258b3881eb 0x2eac44c41278076 0x1d40c084e5024e) (w 0x3d407880f30ec6 0x2c40a580c11682 0x2c608581910ff2 0x2c02060c49501f1))) (q (q (w 0x311207ac3c307f6 0x2c438c412785f6 0x5162548a028277 0x17c456d88c914de) (w 0xb41ef417596d6 0x101600084cc87f7 0x3452213ccbf08e1 0x137c2ec449586ee)) (q (w 0x27b616680a106e2 0x2c061358267189d 0xa2259bcd2b0fa5 0x107a4d6c28b135a) (w 0xcbc09d4b399922 0x1e9446983b50e76 0x234e12089548277 0x23062cb840f1181)))) (q (q (q (w 0x191a123c1bd048d 0x1e925a0c3951322 0x9044904b43923e 0x2d0e5a187d296af) (w 0x291a142c28516f5 0xfcc1fd4a47840e 0x77c5a3828d0a7e 0x58c1b843f38aa6)) (q (w 0x1d8c5dc88990596 0xddc119823f07e6 0x42c40183b112aa 0x22943e98b430522) (w 0x161c1ac43fb8c1a 0x25541bb821d0ade 0xfec3ff850d0762 0x2d0c14887d3114a))) (q (q (w 0x200440287fd0c1a 0xfee085880316ae 0x161c5ec86950b65 0x14fe10e82330ade) (w 0x1c6434acacd0c51 0xcbc2ce863f1687 0x27744aa8b9b0b66 0x1e9429f8b7b135a)) (q (w 0x200c3e9810b0ffa 0x16742d68b428a7f 0x17fc5ec8329065e 0x14fc1488d1d076a) (w 0x1e9408587ff0a1a 0x200c3e988010ffa 0xfd424684cc8a7f 0x17fc31189e7069a))))) (q (q (q (q (w 0x109c29d8adb0ec6 0x201c29f8be30a9e 0x42c4028b5707f6 0x2b1c4f343f59006) (w 0x29521fdc8070a9e 0x109e403861f146e 0xc0417c8283074d 0x109c53b8af1037a)) (q (w 0x14f41fa810b07f6 0xa0e40188070a9e 0x16e41fdc291166d 0x229430a44279006) (w 0x14ee3068545091b 0x183429d89e3084d 0x16cc6728b88884f 0x1236306848c8a7f))) (q (q (w 0x18343e988a51309 0x14ee29d8b888c2b 0xfd41418c4d084d 0x904119853a8507) (w 0x2e22213c8030216 0x26b44ee81b711a6 0x1f4c401810b084e 0x1f4c4b7860d114a)) (q (w 0x14ee14183f50f4a 0x26442d682290c51 0x1ff45ae857f1732 0x34f2114cd1d0522) (w 0x286c2e286cb0612 0x14341da83b3065a 0x1ffc3b087fb1002 0x187c12082288c3f)))) (q (q (q (w 0x18a640388030522 0x16e403e89530b09 0x26b44ee828b17de 0xc3c0c646cb9006) (w 0x151429985c502ae 0x20045c4861f0a1a 0x18a436582410466 0x42c40287a50fa6)) (q (w 0x1ffc1fa88091006 0xc3e29d88070506 0x162432e83d30d55 0x14cc2b781cb0b16) (w 0x2e2428685450a62 0x87412082331002 0x1d843fd810b0d96 0x1ffc40187a50fce))) (q (q (w 0x177440385e30bca 0x18bc2b7453b9012 0x904400850d0766 0x15ba2c4c7ff043a) (w 0xcb4317856d00aa 0x200428683b50766 0x14ec14885890452 0x17742f288070fa6)) (q (w 0x202414187ff061e 0xd5c3d287fb07ea 0x9c440288030216 0x2dec17a8b3880ab) (w 0x2e644c88d1307f6 0x904401851714ae 0x15608580550a22 0x275434783771a71)))))))) (q (q (q (q (q (q (q (w 0x145c5a08b9d0ec6 0x200c28885910216 0x2b0415789168453 0x17fc4528a2b07de) (w 0x124c3e987fd0ec6 0x200c2c886470c96 0xab427886f48507 0xe54141430f8fa6)) (q (w 0x1a3a141c10b0ec6 0x1543c58283061e 0x8ec10e85171006 0x8a6288810b0452) (w 0x2022187c1491639 0x58427143f59a42 0x23c4266848707f7 0x344c4f38213069e))) (q (q (w 0x18ec31b84e50bb6 0x1d8c1d483f5100e 0x14442c385750b2a 0xfd61bb88090a2e) (w 0x124e6898af114ed 0x297465f847d1202 0xddc1fa8569100e 0x1bd21fac7d30a2e)) (q (w 0x14ee05884f18d4a 0x1543c58617098a 0x31343e987a50662 0x1fe451e873b0452) (w 0x8a462687d31012 0x16264ea810a8ad3 0x8ec2bb890114b9 0x1541fa85110b12)))) (q (q (q (w 0x201c249810b0f4a 0x200c28b82290ad2 0x29742bb89d48b13 0x144428b858908fa) (w 0x200c02a822907ea 0x15a4403810b0f4a 0x49c2bb8af687eb 0x200c2a78a5d074e)) (q (w 0x8a408585110a2e 0xfd40de81b9055e 0x1e9437a8d7300aa 0x49e3e980550f16) (w 0x20222b4c569100d 0x49c3e982290276 0xbf468d87f8824f 0xa442dc83a70896))) (q (q (w 0x6f42b4854f024e 0x200c28b822907ea 0x12fc50d83b0824f 0x1cec0588719065e) (w 0x1d843fd84eb09de 0x1892114c7a50fce 0x2e62fe86490172 0x2c439d8d0319a5)) (q (w 0x22945f88ce90762 0x8a440480b9100e 0x1d843fd82950526 0x1ff4560878b0fce) (w 0x12a427288030ff2 0x202405c88068453 0x1e94114813b123e 0x141c27287fd1582))))) (q (q (q (q (w 0x200c3fc85090952 0x2e63e980550896 0xa5c1618a0d0031 0xf8c35587d30cc6) (w 0x141c284847f0832 0x21c22284470ff2 0x1f9c3fd80b90dea 0x112c02a878b0f4a)) (q (w 0x8ec10a82828033 0x42c49082d9111a 0x2e602a81271006 0x1232114ccdf04f9) (w 0xec01a427d989a 0xc5c19780fb0e32 0x32c15f88990622 0xa5414986f5169a))) (q (q (w 0x1f40468093010e 0x7c4171827b0a66 0x1d8c0e7891507ba 0x156c465854f0ab2) (w 0x1e942a2827d100e 0x1543c588051006 0x4ec11440358fa6 0xd42dc8291011b)) (q (w 0x874122823b0fa6 0x2e440488030216 0x24e00c80550f16 0x23602a808d0f15) (w 0xa442dc84110069 0x6405c8809011a 0x24c2c28803163e 0xc4201ac7d3024e)))) (q (q (q (w 0x18d431d85bf0756 0x2c0c22286a9083a 0x337c65c41f184ea 0x7c4122c13b0453) (w 0x14d4299847707a6 0x1d8c0e783cd05c6 0x201c2ad88cb0ab2 0x1d843fd854504fa)) (q (w 0x200c3fe87a50fce 0x202402a878b100a 0x6e44ea41f18fa6 0xecc157837704eb) (w 0x7c42dc82910276 0x2e440487d3006a 0x200c58f801900aa 0x161c2c2840716ba))) (q (q (w 0x42c09380930afe 0x10cc2d68694806b 0x24e3b585ff17b2 0x7143ff88cb0a79) (w 0x1bd4043827f1972 0xcbc38c809308fa 0x247c1da88070652 0x21e40187fd0522)) (q (w 0x15443b183950ccd 0x1c43ff88cb168e 0x16e42db85450b3e 0x200c3d2810b010e) (w 0x200400c8127100a 0x1f4c02a878b006a 0x1c44658806810f 0x20143d2854504fa)))))) (q (q (q (q (q (w 0x9d2038c0550f16 0x2341578377043a 0x1684148813b0766 0x1c450a85b10b72) (w 0x20043e980871012 0x154401810b006a 0x2fc428440198032 0x136c2eb40358ff2)) (q (w 0x1560dc82cd1286 0x23c4229813f0069 0x22a43fc80c1032a 0x26401286f509f6) (w 0x8fc44c8bbd19ba 0x1543b18d1d16f6 0xd63fe8649013e 0x1561ff819501e9))) (q (q (w 0x152038ca6d09c5 0x1c40b08163035a 0x2b0430b841317e2 0x18f41e6855d0b72) (w 0x176c40387fd0b3a 0x2dec120823f0bee 0x34741ac85f91a3a 0x229401a85f90ec6)) (q (w 0x200c08580190ffa 0x25cc4278a6e806b 0x15426b894280ab 0x1ff401a85f1053a) (w 0xd608580191006 0x156c02a81750ff1 0x200c00c8cf10ffa 0x34c43e983770216)))) (q (q (q (w 0xd41bb83950ec6 0xd63e980190216 0x1ff45158ac109e1 0xa4456085b880e3) (w 0x157435283b50dea 0x1c42ce8087879a 0x17c42fb8807114a 0x6440187fd0f4a)) (q (w 0x23601a878b0fa6 0x192421987fd010d 0x25b2043c78b0c8e 0x112c1488311168e) (w 0x175c1598507123e 0x139404384890ff2 0x201a043c78b0c92 0x21a02ac7fd00aa))) (q (q (w 0x243432480550662 0x1f4c3d288030032 0x22942ad8ca880ab 0x1d8c04680550652) (w 0x15601a80191006 0xa0c64b877106dd 0x1540dc82cd072a 0xd601a810b0032)) (q (w 0x1e2c40388a500e1 0x10ec2388bad0bee 0x1e9401a83990b3e 0x1f4c08580191006) (w 0x200c2ad8cf0806b 0x261440440558fa6 0x21e0a588ba80e3 0x189425489cd0ff1))))) (q (q (q (q (w 0x21c194808d914a 0x202402a814b0e76 0x21e1bb810b006a 0x23601a808d1011) (w 0x73c299856b1259 0x232c24688068127 0x20243d286370126 0x176c1bb8545006a)) (q (w 0x185439d4093810e 0x232c2a988070296 0x2024401810b0ffe 0x109429040b9806a) (w 0x1d8c1e6826311ea 0x12542ad85590be6 0x6440187fd1002 0x24e04980870602))) (q (q (w 0x277411980550ec5 0x200c04980811a3a 0x21c18083770216 0x1c2043c0b90a5a) (w 0x1cea038c7d3006a 0x1f4c3d280710a76 0x634047831280e3 0x1d444958b030312)) (q (w 0x1f9c3b087fb0202 0x201c01a88090f4a 0x201c03888a50fa6 0x2db41464071914a) (w 0x5242d389ed0a72 0x2dec4a182410ec6 0x1ff4038808108e2 0x42c40180350032)))) (q (q (q (w 0x102c0834071810e 0x15c404c86f51356 0xe3431788990cae 0x176c2f38055013e) (w 0x87421387d31002 0x2dec11f82411806 0x1e943f387610ff6 0x42c01a88090032)) (q (w 0x1c40fc8807010e 0x15144b1801880ab 0x1543c587a5039e 0x200c2a987ff100e) (w 0x14ca02ac0710fa6 0x73c2c180718a16 0x642a280551196 0x10c4137408f8f4a))) (q (q (w 0xf3411d85950a42 0x1ff42fa85f30ec6 0x21c0858019011e 0x15440185590ab6) (w 0x60c0988180811f 0x1c640b08aab00f2 0x121c197873b079a 0xca431287d3011a)) (q (w 0x17542e982b30622 0x156404387fd0f4a 0x640858b230ec6 0x1bd2046c8030ab6) (w 0x1e9412282970bc2 0xd4404855b0ec6 0x17cc3e988cb1006 0x23c28a8b23011a))))))) (q (q (q (q (q (q (w 0x42c00c87a5039e 0x15446588030a9e 0x1d8c28a8b22811b 0x2340408471189e) (w 0x200c02a855b0a9e 0x156043810b0032 0x2c8c1b782410a29 0x2c8a046cd1d059a)) (q (w 0x11f4114407180e2 0x2343c581cf00e2 0x643d2854f1196 0xa4404385450216) (w 0xa4459b880300aa 0x115c670405580aa 0x6bc25485050a12 0xcac1c686270ff2))) (q (q (w 0x1bd44038329065a 0x4ec48f83b50766 0x1e943f387610ff6 0xd4404829100aa) (w 0x273439d40718fa6 0x2360588178810f 0x1bd414b8cdf04fd 0x2363d281cf011a)) (q (w 0x261419481fb1149 0x1f4c046873b09de 0x1fe402a80351012 0x9ac1878372811b) (w 0x200c2d9810b04c2 0x23e051807100aa 0x23c5c4851313c5 0x1c404687ff0b72)))) (q (q (q (w 0x200c00c803500aa 0x101c23783fa811f 0x1394277856d0e76 0x278428588010a0e) (w 0x1a4456089e30ff2 0x161c225808f0dea 0x2343ff85b30b72 0xd440480190ffa)) (q (w 0x1c402a810b1006 0x23e349853e811b 0x22641ba81590751 0x26b40ee81b910f6) (w 0x16e422d89e10e8a 0xa242d98595189e 0xd402a808f0482 0x1e2c40180710032))) (q (q (w 0x26a049c10b011a 0x138a04fc28b14c6 0x18c2e887f9140e 0x27c20f887b123a) (w 0xac04985b90896 0x23c12082890516 0x200c00c803500aa 0x42c046878b00e2)) (q (w 0xe5c1c98b788033 0x12ac25886aa806b 0x94c176890680ab 0x3340908205002e) (w 0x5e0c68123076a 0x1b3a038c50d1401 0x21d4593808d82ca 0x8cc22e408f83ce))))) (q (q (q (q (w 0x24e0ed8823011e 0x211419f89571005 0x2ec412385db0fbe 0x90411986810e4a) (w 0x76c411808f0126 0xe541cc81f6811f 0x23e0ed808f0127 0x31940fb82fb0645)) (q (w 0xc8a04fc1db1046 0x23c423836b14a2 0x27c1cb87470fbe 0xacc160861a8163) (w 0xddc1d883290646 0x2c44b385170afe 0x27c135825d0fbe 0x21d204fc08f03d2))) (q (q (w 0x232058c09f03ce 0x2360f380b101ca 0x2e60ac815d0d9d 0x3a2060c09f1939) (w 0x8cc3a38c610522 0x3340468322819b 0x211c06086cf00be 0x2c405c809f011e)) (q (w 0x22e43be408d83ce 0x76c411808d18ca 0x2360f380b1013e 0xec43ef408f864a) (w 0x27e04783770652 0x2c6003816510e9 0xca4326409f813e 0x2e63ef808f011a)))) (q (q (q (w 0x1714177841b0901 0xec42b785730c56 0x20cc14c84370a1a 0x31945a781f9076a) (w 0x904119883b0a22 0x26438080b9043a 0x210c41187730e62 0xb4436782c50566)) (q (w 0x23c19487df013e 0x2e60468965108a 0x2641b98a4d0e01 0xa441d8828706ee) (w 0x8cc19487df076a 0x23c05c834903ee 0x27c16886cf058a 0xd1c0fb408f811a))) (q (q (w 0x23c193409f8686 0x5c1d8408d811a 0x6340c4804b002f 0x1f7c41087730fe2) (w 0x23c25d8802811f 0x2114046832901f6 0xac204fc09f0e4a 0x2e65fe828f012e)) (q (w 0xd240fb40c1847e 0xdba04fc09f068a 0x23418d8329121a 0x27e3ef809f0466) (w 0x23407d89af06e9 0xa441d987de819b 0xddc066831d0512 0x26bc1b940e9811a)))))) (q (q (q (q (q (w 0x23407d80e901eb 0x2bd428a897881d3 0x8fc1208aa503d2 0x1f7c19f808e8217) (w 0x23e39288030976 0x3ec1908b33022e 0x23404f823f108a 0x454047412181d2)) (q (w 0x3ec09081e70d9e 0x3a4046823f108a 0x271425489d0811f 0x1b3a074c3d50a1a) (w 0x234639810b1512 0x2d445c84121813e 0x3ec074883303d2 0x1444047809f011a))) (q (q (w 0x200c41d81211086 0x2a244cb86ce81d3 0x3a6074808d0482 0x145c6438b591075) (w 0xacc42180e91066 0x27c55285db0642 0x2b4456b83888243 0x188c10a87928247)) (q (w 0x23407d81230242 0x27c04780e9047e 0x31941318792811f 0x23407d8823011e) (w 0x27c19080e9047e 0x23c11f80f4811f 0x23e074808d01f6 0xc74074823f0199)))) (q (q (q (w 0x1ee2046c08f011a 0x1e82047c7cd0662 0xa9c592409f876a 0x2ff436d8012819b) (w 0x1bc4520867681d3 0xc8416880e90522 0x2ab438240f583b6 0x14341da833f0b8a)) (q (w 0x1b8c46686ff0dfa 0x4c4348031131e 0x3a4148821501ea 0xc9415982d10e06) (w 0x76c3788321154a 0x196412c833281d3 0x15bc2e283b10816 0x14340c6857301fa))) (q (q (w 0x1a1415987030dfa 0x545de832712ca 0x1bec37986e70df2 0x1f438286e30de2) (w 0x243438740f58dfe 0x90407a80130d06 0x84c398821d047e 0xca41a38b9b0692)) (q (w 0x6e437d80e90de2 0x11b2009c1db03f2 0x3a625284a708f2 0x79431b84850bd5) (w 0x35040c540f586fe 0x434195832d06f6 0x4360c683b50766 0x41c1b183790cad))))) (q (q (q (q (w 0x343c4ed4121830e 0xad409081890626 0xcb404580910243 0xecc1da810d06f6) (w 0x48e0c88bd4821b 0x49e16c82151119 0x904145820b10c9 0x4ee08b85ee8263)) (q (w 0x2ce0a180b30281 0x15841e184010185 0x30e16282d312ba 0xa2409fc2a30dd1) (w 0x4a0a5c2c510ce 0x265c02c866b1356 0x31e407d82c50db6 0x80418d88ed0d16))) (q (q (w 0x56646e880e8027 0x5762ad83410015 0x1520bac4b50dc5 0x8fc0a541798cb6) (w 0x6be5668118835b 0xc7447681ad0401 0x204a0e7c31b0026 0x2c400941e589ea)) (q (w 0x85406140b18102 0x257441788cf050e 0xc7418d82c505a6 0x30e009823f039e) (w 0x7c618e88d70025 0x7c403180570871 0x11840d78abd0c7e 0x85415286270c46)))) (q (q (q (w 0x73c00382d105a6 0xc6c476836b0ed2 0x20406180b10026 0x8fc18e80fb0f26) (w 0x4e5b980810026 0x204a02bc23904dd 0x1bc02240b18856 0x124c0f94045800e)) (q (w 0x156c4ae406f864a 0xec416e40c38692 0x30c03780810652 0xb4c1628013000e) (w 0x18402f837306ee 0x30c451487d880bf 0x98c0b28372835f 0x15a0f8c239039f))) (q (q (w 0x1684039806906d6 0x64c022845f165e 0x8e402f85a303e2 0xca40d7854d0dd2) (w 0x1c061806f0696 0x11616282d30026 0x73c2db8ca719d5 0x6bc3748239008a)) (q (w 0x4c03783290102 0xb4c16280c3000e 0xf2422f889c808b 0x4f42664057878a) (w 0x181c30488df0c4a 0x15642db8013032a 0xa8c4ae8ceb0086 0x24f42a683191706))))))))) (q (q (q (q (q (q (q (q (w 0x8fc4308057035a 0xb4416980c3008a 0x10e0038013058a 0x266c54681e90bd9) (w 0x23b418c80c0808b 0x8fc022893d0376 0x11600982c505a6 0x200c33480010e49)) (q (w 0x10c022808100af 0x23b41a58c0c8087 0x17e120857e808b 0x21c2034c4d30ba5) (w 0x131c1a8406f8592 0x17842f98a1d1a26 0x1a02039c1b7037a 0x344a060c20d1206))) (q (q (w 0x2e7a061c3450bea 0x7a45c88007169e 0x123c47884cc8327 0x1b420cacd1314ee) (w 0xc920d7cb7903b6 0x12ec30c41cf8026 0x30463188b683e3 0x834169896704ba)) (q (w 0x15e40d241fb85f6 0x7ec576420190da 0x7ee1698323064e 0x16e2114c1eb07ed) (w 0xa7c25042398552 0x236c0458091087e 0x73c190424599a6 0x7860f08349039f)))) (q (q (q (w 0x1c12123c5290ca9 0x11cc08c4259810a 0x9d6645800084df 0x100a13dc5f10ba5) (w 0x13dc52f427d8686 0x8064bd820084ff 0x17a141c1bb1571 0x22d41f742879602)) (q (w 0xad60938b528527 0x291a160c19d1561 0xc0417f42c38a3e 0xb361dd86a0858b) (w 0xfca09ac1910269 0xeec14f42ed854e 0x3160c880c4853f 0xa2a0cec19d0b1d))) (q (q (w 0x335457042ff8482 0x3160af80c4861f 0x29744c48073170d 0xc460b2888880e7) (w 0xe1c025801d04ed 0x267c4d88cc5137a 0x55c662401d8762 0xc761488d188637)) (q (w 0x1f404a86bb0101 0xd064bb87268667 0x14241af8ab30a91 0xd8c65e86ee86b3) (w 0xacc0cb817d0292 0x20416e8001139e 0x3dc56083cd085a 0xddc0df85f30002))))) (q (q (q (q (w 0x9ac13185b704d2 0x6f421a82d5074a 0x3de65f81b7139e 0x203a1b5cb0b0809) (w 0x142c02089fd0a12 0x1514254844b06d6 0x10d413582630b6e 0x189465f81b7037a)) (q (w 0x14ca07bc55901ee 0xdae407881502b2 0x40e781c506b2 0x6dc65f839702ce) (w 0x59c0f9851702ba 0x16dc22580f7039e 0x9ac13181bf037a 0x3de2a28cbf036e))) (q (q (w 0x3de07b826b0f35 0x32a44f485591151 0x6f407b8399086a 0x9ac65f81bf036e) (w 0x14245b0880e81ef 0x12a42258cbf0082 0x1f413582630b6e 0x57607b825d162a)) (q (w 0x18942f98ac10135 0x285c191416783ce 0xf3421684e317e6 0x17cc0b38a6300c6) (w 0x29ec0df815d0c4a 0x97458a807d0512 0x98c13580f70b6e 0x6a457a897882bb)))) (q (q (q (w 0xb4c642832318fa 0x97414481e702ba 0x2c520aec0f704c6 0x59e07b825d105e) (w 0x59c1918043152d 0xd620b3c0f70732 0x1394312817d0bfa 0x4f428485070952)) (q (w 0x26c2f080b706d6 0x6dc05a8269197e 0x16dc22585b30a8a 0x71458a826b04c6) (w 0x3dc12e828903ce 0x36c072800d04c6 0xc8c0b381bd05be 0x145c2bf8a1702ba))) (q (q (w 0x9ac58a807d02ba 0x2d665f80f704ba 0xa2a05bc8830dd1 0x85459240f79912) (w 0x8dc4d6413d9632 0x59e10589d682bb 0x8d63288235051d 0x2020f6c1ed0101)) (q (w 0x3404d436b846a 0x8cc147437b8012 0xe1e03e80950102 0x1ba2172c2e504ed) (w 0x230c14e89e904d6 0x23e047879e871b 0xe563ef83311089 0x123c30543a58f62)))))) (q (q (q (q (q (w 0xa7413589e8874f 0xf4e15087448753 0x348a1eec2a51775 0xf8e0db85151816) (w 0x234439a838f0f9d 0xfce2fc8bde87df 0x211a1fac37f0c21 0x4fa1fbc72b1316)) (q (w 0xcec1da413f854e 0x15f4123858487f7 0x172415988a687ff 0x100e2de850b0a2e) (w 0xd0c13e88690841 0x109e08887ac880b 0x128c3d681050e41 0xfbc3dc442d93a6))) (q (q (w 0x144c4ec83fe8863 0x17d44ef85828867 0x10de2a28904886b 0x128c25083d5084d) (w 0x2e612180b888af 0x1414284844f19cd 0x2bfc12b865688b7 0xecc1d882030c76)) (q (w 0x14412782c088c3 0x5b2160c36306c2 0xa9c235416d87ce 0x26401d81fe87cf) (w 0x11ae2f889728077 0x11f603e80951351 0x62408889930dd9 0x39406d817c88ff)))) (q (q (q (w 0x300c040448185be 0x12160c68b6300fa 0x33b2243c1e3039d 0x16bc2bf44898696) (w 0x238a246c5b30b6e 0x1f8a124c92f0492 0x53c3f1837d10b6 0x102249c74b0f9a)) (q (w 0x53c24987b51362 0x1172249c74b0f9a 0x10bc4c4445d9936 0xbec1c0442f94ba) (w 0xa7442c846b19aa 0xb5406f88a6853b 0x1f1c28687c48703 0x12565d787ae88d7))) (q (q (w 0x2e0226dc9ad0001 0x21ec20f44f18686 0x147e50c805489eb 0x6343d080fb03f5) (w 0xea414e4533933e 0x86610c8390853b 0x8614b80830041 0x2da041c3411009)) (q (w 0x12cc25040b79146 0x20dc43b880e852f 0x85c63243418ffe 0xc9e2938325064e) (w 0x2ee05e80bb02f5 0x27205ec0091839 0x2761da83b10522 0x79c11982a30511))))) (q (q (q (q (w 0x2d3c0f58cfa82f7 0x2f608b80bc8723 0x2d5229dc2870b51 0x203a29fc3eb18c6) (w 0x112c49d411f823e 0x156e19b8d408a9b 0x14ea2aec1031389 0x19a4402453b8482)) (q (w 0xfea2b4c7270f32 0x42b44295852a 0xf5425984a487f7 0x2acc0b683b08ad3) (w 0x107a0b6c4ef139a 0xecc3f0456b9666 0x15de1a68b488adf 0x1afa2b7c2910add))) (q (q (w 0x1f822bcc15b02be 0x2ac283457d94a6 0xb64108844b1516 0x264c38140ab9752) (w 0xa4a16cc3fb0552 0x23c4091429394f6 0xf3407880e30e06 0x20c24589331326)) (q (w 0x13ec2bc864909c6 0x309c658859d104e 0x15c420383fb0b3e 0xa4c2c38591107a) (w 0xddc16c835711aa 0x1f842be884b06ca 0x6dc10886d08107 0x1f2c04188428247)))) (q (q (q (w 0x1c9c22e87b28107 0x3ec40281030222 0x87404182330312 0x2a2a041c3fb104e) (w 0xb661fd8b991736 0x62c4c9807d0f79 0x20e041884307f6 0x2bc25489c702f9)) (q (w 0x52407d878f0166 0x3c40c888150106 0xfec04c80970d7e 0xa2c03e818d015f) (w 0x2ac125448b87f6 0x210c07a80c51096 0x343c09086d704ae 0x1f2c1ad83b30122))) (q (q (w 0x209c41287f30eee 0x20c02587e107f6 0x2fbc2f640ab902a 0xe6c1c9803503be) (w 0x2124055824106e2 0xcac19683310566 0x5244138315062e 0x6341fd828d038a)) (q (w 0x20c3f0848b134a 0x5f401f8aaa8157 0x3cc202806d11f2 0x2ac3d9866b1516) (w 0x5241fd8827134a 0x1b624581910106 0x2a2c17b8cff0809 0x209c33582490646))))))) (q (q (q (q (q (q (w 0x2012055c19107f6 0x2ac3d980f58222 0x52403680fb015e 0x326c533406d8106) (w 0xfec07d80f50f66 0x299a055c70300da 0xfd442540af868e 0x5fc3e584e509f6)) (q (w 0xd3407989031092 0x2a5207ac14905f6 0x2ac07a8a8b041a 0xfec0c887e100da) (w 0x1b638188150106 0x1ecc06081111341 0x209c05782d91206 0x20140a787cb0292))) (q (q (w 0x9dc18b40ab8106 0x86c19580af838a 0x634242801d0122 0x1afc47787b30222) (w 0x5343f983dd007a 0x1f8440283fb11ca 0x76041814f0f96 0x1f404880af0519)) (q (w 0x10143d98111031a 0x2ac00e8a8b05c6 0x5343e588e5100a 0x1c0c0368749029e) (w 0x7604183fb0fe6 0x1b60428afb1355 0x28c40a838b100a 0x214054401d803a)))) (q (q (q (w 0x1d24079818300d6 0x1c0c1bb816b1516 0x210c154856f054e 0x5241fd850709ca) (w 0x205400e82910106 0x28e1c5881480d7 0xfec05182a91085 0x129200ec06b003a)) (q (w 0x1ae284818d087e 0x20544028bfb0206 0x249a00ec01d0e4e 0x16e442140a389ca) (w 0x2d8429a844b0a8a 0x1ecc0f4883507aa 0x7140c688050222 0x98c12e807d0512))) (q (q (w 0x2ae00e83fb125e 0xdfc2588ce708c1 0x210c301884b08b6 0x43c50c8d0f0fc2) (w 0x20943f98777030e 0x20140a7874902aa 0xfec00e8b7d0f96 0x2be40a80830156)) (q (w 0xf5422081c30ae5 0x2bf436186b701d2 0x11f4048883d043a 0x1ddc057818d0666) (w 0x1f2c40281530fe6 0x2ac1fd801d16fa 0xa8c42140838106 0x761fd801d0106))))) (q (q (q (q (w 0xbb4066855318a5 0x28fc2a789e28107 0x20e15380828157 0x333a057c2f3114d) (w 0x125c48c40c18a9e 0x62469a83b081eb 0x322c5cc8b80829b 0x1f640a580cd0546)) (q (w 0x9043ef81e90512 0x3ec4d288ce819b 0x19bc3ea414b914e 0x15ec3f184e309ca) (w 0x8dc6458b91192a 0x37c07181e90fa6 0x229c0a582430eba 0x32540f887e28297))) (q (q (w 0x150c38a87d30a8a 0xa408b8b9f0a82 0xca40a580070062 0x3340f488a71916) (w 0x1bc40428a168297 0x2ef43ef816b8552 0x3340f48ab50eba 0xa3403e854683e3)) (q (w 0x3845ff835502ce 0x52c06681e9058e 0x289c0f84167823a 0x3340f48167156a) (w 0x59e306811d0fa6 0xa240f8c13f0fbd 0x2ffc1a48b81046e 0x52c0f487d9058e)))) (q (q (q (w 0x86e0b387e3019a 0x86c16f8a110fbd 0x52c0f481670fc6 0xb1c0f84167819a) (w 0x86e3c3814b0fb2 0x1f9428585dd0b89 0x28445ed8b910fc6 0x69c0de82f50172)) (q (w 0x283c10d83fd05be 0x740a582b303d2 0x3340b38715017a 0xd1c58640b98f0e) (w 0x2e4117828905e6 0x7a43ec81670e2a 0x30e205cc7870296 0x8bc1448bb9042e))) (q (q (w 0x99c46240cd83d2 0x33410a80591702 0x1f645cb85130592 0x1e1c05c814b03d2) (w 0x52e0f48b908173 0x2e42888b4f0f0e 0x2e4288814a82cf 0x59c32880070f0e)) (q (w 0x59e3c380b903d2 0xc9c60784bd1779 0x8cc1b4836d18ca 0x223c0f487d902ce) (w 0x59e3c380b90a22 0x92c0d9811512a1 0x229c018814a8437 0x2e42888167155e)))))) (q (q (q (q (q (w 0x5ac2b240318f0e 0xa2405c8511027a 0x22443c381e90062 0x2e4288852d060e) (w 0x229c17981f0827b 0xc4144813d1676 0xc63c381e90fb2 0x289a09ecc3d0949)) (q (w 0xa8c00781678686 0xa43ec809b17fa 0x12b420486aa82d7 0x18642b98afd096e) (w 0x142c00a87d306ce 0xa24066821d1872 0x1ee415982f3027e 0x85c0b58965114e))) (q (q (w 0x1f443ad87d90a8a 0xc405c87dd0fae 0xca43f1878703d2 0xd0c51388a6819b) (w 0x2ff4151800f0592 0x2334016809b0e72 0x7a401887d9019a 0xb2409f402d8f0e)) (q (w 0x307a066cc8b045e 0x14fc51f82a31302 0x33401680c30692 0xc43c381e90fb2) (w 0x59c066402d8fbe 0x2e0416488a70fb2 0x233c12d87df054e 0xc40f4802d051a)))) (q (q (q (w 0x11944c341678f0e 0x59c3288cd70fa6 0xbf41a187e30e2a 0x3341538b810186) (w 0x233c146825b0fbe 0x1e1c0f487d9005a 0x13c2016c0310172 0x4f430c40c38426)) (q (w 0x1c543f187d30976 0x3ec19480c3068a 0x2e0416488a71916 0xc43c382a1054a) (w 0x29c410d40c3805a 0x91c52e87de827b 0xe04117813d068a 0xb5445381150172))) (q (q (w 0xa245fe80310eba 0xb4061894503d2 0x12ec551413d8f0e 0xd245e987e319ae) (w 0x4543e98715027a 0x1d7416a88a701c6 0x8bc5fe89450652 0x2e4018802d0186)) (q (w 0x16e2016c78703d2 0x296444540318246 0x244c58940b986fe 0x34dc1b040c38a26) (w 0x72091c2bd1696 0x214376413d9726 0x2fc5b0883682cf 0x5ae2958198817f))))) (q (q (q (q (w 0x720ccc5d90039 0xecc3f141f19126 0xdcc1bb82890522 0xec414c89da842f) (w 0x20a43fa81070766 0x26ac0fc80470ef6 0x1c143da837306ee 0x1c0fa820b11ca)) (q (w 0x41e3f1821712ce 0x21120fcc2910511 0x7740158c4b162a 0xdcc1bb83b303f2) (w 0x41c43d87e3160a 0x7e4520402b86ea 0xac54787e303ce 0x1b72083c3730012))) (q (q (w 0x26a0fcc107164e 0x12a45f8828f0166 0x2fac2528329038a 0x201c1ea89bd0222) (w 0xac00e8837107e 0x1ed406d8b330566 0x85e08386dd05a2 0x1f422483d5100d)) (q (w 0x101c1358c4b0262 0x20dc10b8bb300be 0x1b74165802b0a2e 0x2ff2083c1f9020e) (w 0x20ac3b481db1466 0x7e63f1837306ee 0x8c0688207120d 0x2fac610824d0766)))) (q (q (q (w 0x1c140e28b791356 0x21840d6813f0e72 0x7e442685e5108a 0x20fc28685c90b8a) (w 0x2cb41bb87e30f2a 0x41c0238b0506e6 0x1dec41487f50566 0x145c00e88371056)) (q (w 0x27fa011c3750056 0x1ed439482d1171a 0x20ac07d81110206 0x1f40b18807031a) (w 0x26404b86dc8057 0x16c635817081a3 0x117464d88170466 0x264c3da87290292))) (q (q (w 0x26ac07d81110206 0xac06887051056 0x2a6c00e402b900e 0x1f7c43783b280b7) (w 0x4246a240d18f92 0x6242268055021e 0x1f443ad85070a0a 0x24434e41078fae)) (q (w 0x141422680550a66 0x5240a787b90a0e 0x1f5c3e8875b020e 0x1a746ac8cd2820f) (w 0x1b620b8c091030e 0xb435b8055172a 0x26c408487a10cb6 0x22c04881710312)))))))) (q (q (q (q (q (q (w 0x1f5c3e8875b012a 0x6b627684e90fa6 0x5243dc81fb0f41 0x62c55b899f01f6) (w 0x1f4c2de81ad031a 0x1f543e98737020e 0xd3c6018626820f 0x7e603e899e835b)) (q (w 0x1f40e2889b031d 0x63e10e828b0512 0x85e15282a111c5 0x366132826301b1) (w 0x92600e82d310a9 0x24fc33e841b0c69 0x13c048865b0d5e 0x260a027c443088e))) (q (q (w 0xb0212bca830bf6 0x96e10182bd0656 0xf9a13bc2a318a1 0x25c4dc4299868e) (w 0xb66462801c8583 0xb7a17bc5130869 0xb2400e42df8b7a 0xb3e167801c8593)) (q (w 0x7217dc5f50039 0x174c00e43278bf2 0xdb62eb801c86cf 0x721c0c5130039) (w 0x16f4288438b90f6 0xf9e2e6801c8737 0x721fac5d10039 0x17c400e43fb8b96)))) (q (q (q (w 0x106e2fb801c87fb 0x7221ac46f0039 0xb4c00e445b88e6 0xb6e2de82da85a7) (w 0x72237c5f30039 0x22b400e42d585aa 0x122e2de851688e7 0x7225bc5bd12c1)) (q (w 0x27dc00e44bb92f2 0x13a642b801c897b 0x72278ca130039 0x21ac00e451193e2) (w 0x145e530801c8a27 0x72299c5bd14bd 0x2c8c00e45438b06 0x154e2de8b2c8a8f))) (q (q (w 0x2af22b7cb210039 0x16f42f645798b7a 0x160e583801c8afb 0x722c3c8810039) (w 0x16f42e745899832 0x16862de8c688b1f 0x317a2d1cc730039 0x267400e45a78b7a)) (q (w 0x16b65d6801c8b53 0x722d7ccd70039 0x2cd400e45bf93f2 0x17364f7801c8b97) (w 0x722e7c9df0039 0x263400e45d190b2 0x17564af801c8ba7 0x7226cc4d90039))))) (q (q (q (q (w 0x25c400e44838906 0x896112801c8baf 0x72050c0a10039 0xc1400e407f80fe) (w 0x886110801c860b 0x10a21d0c5bd0741 0x260c00e44298b7a 0xfe61fc801c8bb3)) (q (w 0x7212ac5bd04a9 0x16f41c1404d809a 0x9fe2de827e8707 0x722f1c8fb0039) (w 0x16f450745e592ce 0x9ee13d801c8bcf 0x722f5c8c90039 0x42c00e45ed93da))) (q (q (w 0x17be5cb801c8217 0x722f8cb170039 0x1a400e407380e6 0x7ee0fd801c80d3) (w 0x2a42100c2010039 0x9bc00e45f38b7a 0x17d6535801c84df 0x721d4c3a90039)) (q (w 0xfcc00e44338866 0xe361c6801c87e7 0x72240c5bd0901 0x16f405e45f79626) (w 0xa7614e801c817b 0x7227ac4f50039 0x33400e45bd9376 0x143e287801c819b)))) (q (q (q (w 0x72061c0c30039 0x1bc00e412d825a 0x41e083801c80df 0x7212bc2570039) (w 0x30fc378401d85ee 0x318c293853c85ef 0x21bc3e4453d8dd2 0x17ee0c888e08bf3)) (q (w 0x13d612085f309e9 0x192c324859d182d 0x33a412246098382 0x13b43d187530f52) (w 0x1ccc00c87b50a12 0x2bbc4b542458952 0x1eb408089c48c23 0x2bbc55d8acd0c2b))) (q (q (w 0x1ec412286110736 0x112c27280190f56 0x1e9c4f584a90a12 0x12a44e687a6848b) (w 0x91612287b70e66 0x1ec230dc9ab0dd9 0x1e9c284844b0b6e 0xacc1b6461f8952)) (q (w 0x18be1c080688c53 0x18d63cf888b0f6d 0x118c284845305ed 0x22bc51546378966) (w 0x2fa31bc6370faa 0x18dc40b870508a6 0x141c40b40bf9272 0x118c00082e88c6f)))))) (q (q (q (q (q (w 0x1f54457809c85d3 0x2fc225863705d2 0x20432385db0032 0xa8c02c826304ca) (w 0x6f41838a7b0556 0x22a4272859f036e 0xcc424940bf837e 0x2dac1bb81070762)) (q (w 0x167c05f864b0f0a 0x156457585ba817f 0x13dc13188d905d3 0x2fc1d483fd0b5a) (w 0x22a205fc59f037e 0x98c2cf81bf05d2 0xca404e42e98876 0x99431386f1013b))) (q (q (w 0x114c2dd82ab00b2 0x6dc0de85070896 0x16ea132c559037e 0x10ee2ac859f12ea) (w 0xa441518cbb0101 0x10ec56086f70526 0x13cc13287d5101e 0x139417488a90c82)) (q (w 0x1f52132c59f037e 0x14142dd871b1a66 0x994254884f159a 0x1394454855909ee) (w 0x248a132c1bf0b3e 0xa4431383290a0e 0x272c52e844b109e 0x1394454855904ca)))) (q (q (q (w 0x1712132c59f037e 0x11ac61083b10612 0xa4e3e287b90f8e 0x24c42e3814906a5) (w 0xb9c2128293057a 0x156446c85450bb6 0x32fc12e848b1242 0x2dac2cf864b06ee)) (q (w 0x99457281bf017e 0x99432582630b66 0x23c1d842658b3e 0x21f441842938f72) (w 0xd8469480ff0fba 0xe0c0408293057a 0xddc183848b1412 0x2fc132858f0732))) (q (q (w 0xcc412f83ae85d3 0xaf41b0808101fe 0xddc131812281ff 0x48e05f82650b1e) (w 0x3fc091814f02a1 0xe641bb83071262 0x2fc132858f073e 0x1cdc0a7893081ff)) (q (w 0x163c1cf837701fe 0xc1c14980bf04ca 0x9942c7839906ee 0x97424640ff817e) (w 0x98c07f82e90b3e 0x2da405f82650b1e 0x29d205fc3070032 0x8640a140ff94f2))))) (q (q (q (q (w 0x6dc11989ac8247 0x9762aa85ea8433 0x1a2407c80dd0331 0x18a206ec4970606) (w 0x83426840f98bb6 0x178c5aa80ab14ee 0xf3455387b684bf 0x112c0d5847709ce)) (q (w 0x19bc6748509083a 0x643d587a30f52 0xf32132c3811226 0x244c2c8851101fe) (w 0x22ac13240ff8702 0xe04061825f0f6a 0x11340d540c38f56 0x1ed4455887719d2))) (q (q (w 0x6ae00c87a30f52 0x17d4237850b1281 0x11dc21a81ab098e 0x59c223425f8202) (w 0x1e82132c44b08b2 0x9942dd829114b6 0x164c28585310a8a 0x11ec4e942939226)) (q (w 0x1ed445581ab0cde 0x30043d041ab8032 0x15643d58acd0c4e 0x97c14983cd0356) (w 0x1eb408087ab0f6e 0x97e3cf87b10186 0x17341fe8a93112d 0x1eb412f81ab0b22)))) (q (q (w 0x1e9c3d587b10186 0x245e181ee8187 0x13c42ec85cb02d6 0x244c2a883cd086a) (w 0x4f427482110f62 0xf3c1ea87ad0702 0x30e00c87ab0186 0x16d209ec6c914c9)) (q (w 0x1074273861307d2 0x1ed412885050a12 0x1e8c3d4852d0066 0x1ec431587a70952) (w 0x5143d340338736 0x28b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,548886),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,8523422707025748263080),(9,1121499123834839191),(11,2028458857761755621914343507148810),(12,1491030),(13,16616688715104353277841031299877453839),(14,1121525515335147634),(16,3689646088054599073809),(17,74961887160650264221007992),(21,1116995523670302840),(22,127005874454574),(24,72846414644858892733243561),(25,579425761858347392275657416758),(26,68915745429563624255717533),(27,5354774034573095824041765148688390),(29,435807790716356108556700885127),(32,1523798),(33,9298280512273448853643),(34,16711983287),(36,1121530462466408600),(38,124257096065138),(39,309520072581183963054798553106),(42,123314123386405015691821122),(43,16107552815),(44,1026919682966642856),(45,842266599142613106),(46,66524815892497),(47,1062978719843836079),(52,134155587002482),(53,53332220239894),(54,53332153073681),(55,824258247879999602),(56,891353100303295315547496448070),(57,5111783787106199814651092227203186),(63,8671010146774068281458),(64,1425454),(65,1085496718316134569),(67,702630267856814166),(68,1121528812326428817),(70,131953946189999),(71,1116994974383554617),(73,1139542659805175976),(78,8707696463841137360961),(79,100059316666416),(80,124257498996850),(81,9334597487985141751864),(82,1058442131310518414),(85,1121528813870399661),(86,842269349196734606),(87,8523229028602338467990),(88,16107307089),(89,65288783350142316842197135),(90,9187564020133751349421),(91,1139531664017686696),(92,9187451394952520015931),(93,63173310847859545213141137),(94,6863013050369298194547),(95,139104395567159),(96,76171514199766513923522731),(97,8670807484237389152279),(98,72846193135295276053045387),(100,66496823744058005826723980),(102,72846304054465343981478002),(104,131953878859824),(105,1040432130579177622),(107,32887555836044991548041888464164121765243184095304),(108,544757696995631995089851752600),(110,1103506163989913714),(115,9150670557827942441133),(116,12470512452018630737938),(117,6567734527056520831059),(122,606662256222175263997708968090),(123,76171182131347187582713998),(124,115456573587507),(127,9335137998015349686386),(128,12215058455),(131,10469916736),(133,56524071293057989585592434),(134,30225580753349874091950114),(137,1121523314298642585),(143,1035911484024758359),(144,136123914217843328727649065152279419633670),(145,576945347090337350419834077318),(146,1080992565912002603),(147,1139543212648169641),(148,1121528812863299737),(149,138554572505136),(150,1121515066619011186),(151,56631426211878),(152,1058448728514699406),(153,9335137998015148032176),(154,4462667441652123926058495919726737),(156,76171477247701880575164530),(157,824242854582894678),(158,14905514210890749771848),(159,8892357563211104788655),(162,119311038857270),(165,1040455771018879110),(166,292766415130648598),(168,9150404801458388541468),(171,3288653839),(172,1053968764360220768),(174,71032878224385271357874344),(179,100065222246415),(181,134702188298408),(182,20771215915279992976898767254022496282),(183,810742502202146832),(184,2028481148843523742933278383104015),(186,5608458770086332391440),(188,16617317561422626556905373725637033990),(189,8892172917275381571719),(199,6494042076319836364822),(201,8523413677836462317741),(202,9187564043223495475352),(204,124258908258418),(206,2515288694122941222529935329083398),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(214,9187451422445478813838),(215,579424854020289055635369484460),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(227,1085497268072161446),(228,8412544060560386654376),(230,74960116241692341310070841),(231,1121499123901980838),(232,828762948696744074),(234,10846928735012546469894),(235,10847144907794660253702),(236,9298280541960329830545),(240,1121499123834757255),(242,16107372633),(246,11677286438),(248,1139547609016713330),(249,1035923583082487942),(250,1035927981128999046),(251,131953476337832),(252,9597280311),(253,842273745968218226),(255,53199119357155448965939336),(256,6936818045460558168178),(263,72538648572195291275821096),(267,8412526042863006523534),(268,8486344547104082747565),(269,5030616993865876554747850454548614),(271,1058457524204880006),(272,9335133493863080435826),(274,9003029023752843591794),(275,9335174024610325127337),(276,1040455772226838663),(278,1121524412534538294),(279,1040432681274704047),(280,9298244509318241558704),(282,8633913992245639692430),(284,1085495067505189009),(290,977381185167450166),(291,130304208887976),(292,56524034088773082251984921),(293,1053944578930204810),(296,9150404784419448447030),(298,6863017558368448749683),(299,623996741871657937073822146674),(300,136349106503695),(301,19109802622433807865576990167013924910),(302,9335174024612338540658),(306,8892272008562280546358),(311,950343094393421938),(313,1058470169931014317),(314,1040432681274720409),(315,1085496714558021798),(316,139103992946861),(317,1139547610090717298),(318,100617461899411),(319,1139547061341495411),(320,131956831084615),(321,1121528812057993369),(322,6936818041613878354063),(323,1058470169796796589),(330,35737282355225),(331,544988887064920134),(332,1085468127255666841),(334,1139547609688113266),(335,2332724718724998253256490438705158),(346,76473450479740094021795985),(352,61057211016662830317445259),(353,31738066224962816346259490),(354,66498890031615083761713286),(356,100617462112370),(358,2028471242300489109506482273075206),(359,99517816004722),(361,102816619585650),(362,100617327632498),(363,1116992773347090489),(364,1062978720179241074),(365,837769598330101875),(366,524335),(367,837768498751094899),(368,828762947153240211),(370,282270278373169389826809610246),(371,1139543210836074669),(373,1139547609419407541),(374,1085494518957334697),(379,1116992772810154000),(381,136905640812658),(383,1058448728581857422),(386,1058472919582482546),(389,1134990677303287855),(390,1134992874514653270),(391,1121530462130905259),(392,102816284008587),(397,391843957598199823),(398,96218407903247),(403,139104664068210),(409,129204428840975),(411,35738087759897),(416,136354877718608),(425,120959836307539),(428,1134992878205673552),(430,1135039057962475613),(431,1134990677303369817),(435,134155586912370),(437,8633913991145658105902),(438,134154512908402),(445,9866182799),(448,129208120270962),(450,68723436568605),(451,102815948390415),(452,1121523314097250473),(453,842271545871089778),(454,626472923923406661850783613042),(456,9150666051479267565703),(458,136355548438583),(461,15705333875),(464,9298276037806315470904),(465,70729023424472431063023751),(466,136355549462585),(467,1135043461982658740),(468,1139547609687761010),(470,103908211359792),(479,14794739153262386675778),(489,1058442131310518411),(492,12416589889),(493,1040455772226904199),(494,96218610016391),(497,70730536107033769406750889),(498,139104060121269),(499,134705409581170),(501,1026919682631073959),(502,6442901527),(503,1135009371148263485),(504,9664462870),(505,1139531664151781490),(506,124808731189362),(507,76170001165871622382092353),(508,76473745650164369412382834),(509,134705409843314),(510,139104933027954),(511,1058470170803470504),(513,8375646064413279936594),(514,824258249356419210),(518,9335137971074227364009),(525,139104664330354),(527,1058448728716075162),(528,828762946549137542),(531,1035927976699158551),(532,5111783786803820583133962007117939),(533,131951059804241),(534,8486322012607365177426),(535,1121528813870227632),(536,1135009371148230714),(537,75264303281175584350568562),(538,14295916658),(539,128104312660038),(554,828762948562706598),(555,1035927975759634514),(557,14161174642),(558,68915671624572380950765718),(560,117270416639048001968898082),(566,1522279351851835410),(567,136905641074802),(568,1085470876840091821),(569,9187451427393482580082),(570,102815948431382),(574,11812552719),(575,100065222516762),(576,544749838977813500052443857011),(577,1058472919582457970),(578,15637749782),(579,9187518983037966016681),(580,1121523313090437255),(581,15436898419),(584,131953609859086),(585,136351925371000),(586,8634112154473641828406),(588,1121496924341788841),(603,9298280537014675341427),(605,1017928977057505394),(606,1121511768218574962),(607,123314123386405014953541657),(608,139101979648157),(610,10201538649),(615,16644776088),(616,819754099772031030),(620,9335174026812368273522),(621,8486322025807008301209),(634,581888342461598770553766887558),(638,1139536064882999453),(641,837753100084912186),(647,1058472917166243954),(648,139104060350578),(649,76473450479735696176791666),(650,15705358563),(651,1121515066753458290),(652,9335174016363987919017),(653,828762947287474310),(655,2028481147634597968372238003585034),(656,9187564032779745624237),(657,8121000024),(663,1139531664621674667),(665,9335169526510537777267),(669,9298240006267967332527),(670,8523206508404574322854),(671,75264524642111064458494120),(673,9187577556224219463794),(675,1121520564580032626),(676,702645111263797276),(677,1621353597059530792),(678,132498466873425),(681,6899902034917157068915),(685,16616688747295327807977961454347427846),(686,56630755123225),(687,1121523862846480534),(688,1080992019110232232),(689,1117020816129196200),(690,9150666051479267508390),(692,544992186270933014),(693,71031291772857638706036870),(695,68311208710241123220471862),(699,9187523509178923917465),(700,134705007009907),(702,623997044287575753677314777203),(705,846779544618819698),(707,9298276030114432434290),(708,9298276030114096889970),(710,9150670557827942449320),(717,5838921775),(720,1135039055613829235),(721,842274297670066290),(722,1080994218401956012),(723,76171477031524700146016371),(724,1099002566443196530),(725,103916131229846),(727,1098993770350174322),(734,1058448729051324530),(735,1121511768487010418),(737,819734303528910902),(741,8338874179505261527154),(742,9335174027361922908274),(743,1121520564311597170),(744,1139547609419415666),(745,9335110974215340597362),(746,1139534962821079154),(747,1139547610761543794),(748,1099007517198532722),(751,1139543209426657434),(752,1121528812594897041),(754,842273747041992818),(755,6863013051470286495859),(758,124257364779122),(759,1058473471284396146),(760,115461405974642),(761,6899902032168378056819),(762,1121520566325100658),(763,8671010171516301705330),(764,131953878859837),(765,61963241226527355190780044),(769,1139543208688459933),(770,463924093771718670),(771,14295900304),(772,9335137989766931775669),(773,1135043461982617780),(776,626472924403062544564609556688),(778,8486322012607365177398),(781,100065222246422),(782,8744810635517526138919),(783,1062968821286305846),(790,6510280721),(791,1099007517198622834),(793,71031291808897980798419078),(794,9297996782740225589302),(801,752164366870962263),(807,14351864145614343323654),(808,8633913992245169733770),(809,14499438098204019736582),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(816,11677655065),(820,5838856217),(822,14499591230488700059682),(823,66526963794007),(824,20771215915288153484462613428554760226),(825,14499591248083033849922),(826,1121498024323154006),(827,846779546028261515),(828,47832715468825),(830,6241755206),(832,1026919682631098536),(833,842273746773524627),(835,1139547609419391129),(837,842273747645841542),(838,247603725700719154157431570448),(843,74962256293718160435437736),(844,102262702284858),(845,1139544861445783740),(846,15089733908563463725062),(847,80273610948675),(849,3219821),(851,9335079425928473149594),(852,14942313105852063088706),(853,15052993570294320398402),(854,139103993348301),(856,3187027),(858,138546787590233),(860,307039356319737415769300418588),(862,1035908187906162790),(870,1135009371148746766),(871,131951194357894),(872,8633913992795529773222),(873,1116991675178483801),(874,16644964441),(876,12470512452569527910470),(878,1116972981198831736),(879,136355885326525),(880,136351924822074),(884,1026919683100868776),(885,6752183927553227538483),(902,684627416971264024),(919,35738087784477),(920,68915671633582329186009230),(924,1085468127255666827),(930,1058442681200550027),(935,9298240006262598221958),(936,68727597441077),(938,819735405792378934),(940,837768498281513018),(943,1121528812863414441),(945,98967590600790),(947,80273610948704),(949,1139547609687875765),(950,6936818045460759527558),(954,9298001285247925452954),(956,8633918497494601515146),(960,1135006073687965820),(962,1139543211641249949),(966,819734303528853558),(968,9335174029561080512725),(970,129207784300683),(971,1085496716772614289),(974,14831853585),(989,56825306493165181198278796),(1013,91816201085015),(1019,136355548766300),(1038,1035926881885814886),(1047,1237135),(1063,125359158403281),(1064,37480390175748646505087004),(1065,55616823408919120069157009),(1066,6899883972134162595865),(1069,824194469963718682),(1070,824194469896364058),(1071,100617260703894),(1072,1085463728873414795),(1073,1026940026280878283),(1074,1058448728514674830),(1075,1085468127255675049),(1076,828762948495417479),(1081,9150670557278186627245),(1083,66526963753040),(1084,136351924748346),(1087,1062978718233125037),(1089,139102986346675),(1090,1085496714558021771),(1091,3691192334),(1093,68723839295544),(1095,1044962122311065775),(1098,1139543212648317130),(1103,1134987379708313724),(1104,1040432131049119914),(1105,16980418780),(1107,1040432131183337622),(1108,139103523545288),(1109,136351656386614),(1111,136351656443961),(1112,1121496924475826326),(1113,14315123807345938333762),(1114,16980418748),(1118,136904567079064),(1119,1058448728581857446),(1120,1139539912099848367),(1123,1135044010932404326),(1127,1040432130981970062),(1131,842269348726947979),(1133,15089828501748160110606),(1137,8412526041763293757582),(1138,842269899086766219),(1139,72846414644858892733243558),(1140,85771570872335),(1141,1035930179346415643),(1142,16711983288),(1143,842274297670213779),(1144,132505715417264),(1145,138548129792015),(1147,563016478237351991),(1150,1135043461982617653),(1151,136351858475181),(1153,102816753819802),(1156,131949784440891),(1157,1085463728604979342),(1159,1139543210835968173),(1160,1085494517279613073),(1161,132506923581645),(1163,1139543212648112304),(1164,71636972226331059042861204),(1165,1085497266260017296),(1170,96218408665131),(1171,9335043359741414219832),(1172,1139544862318485724),(1175,103915594293390),(1178,788222854663643278),(1179,129206173704365),(1186,1040428282691068039),(1187,8892357563211104788625),(1188,702630265642000443),(1189,131953610391599),(1190,851282596235452572),(1191,842269349062525062),(1192,136351858401432),(1194,842269348994752568),(1196,4612231017210057261081),(1197,134702725243034),(1204,1085497268138287153),(1205,9335137998015148269772),(1209,136905573990569),(1211,5838684185),(1214,562985691509047322),(1215,563016481593032760),(1218,68723839270941),(1220,1121528813870252208),(1224,134702725243050),(1225,213009),(1226,3959660566),(1227,824254950485975175),(1228,385050),(1229,842269349196906635),(1231,5838921742),(1233,5838921745),(1234,1171478),(1235,100616656593031),(1237,180241),(1238,8486322025807343861928),(1240,5838921754),(1241,48384350666807),(1242,1121530462130856089),(1243,78621994311760),(1246,47832514355250),(1247,1085494518957400233),(1248,6510280777),(1249,66526963793945),(1250,56630755123222),(1251,14831853656),(1252,945866982757769304),(1254,68725987016733),(1257,56630755123282),(1260,1121523315976634537),(1265,127558852821201),(1266,1103484725191131290),(1267,1121530463808970968),(1273,134698563764284),(1274,1139547061341741273),(1277,1121515066753458342),(1280,108807751447820059793752134),(1281,14026547288),(1282,247725470584586255),(1284,9335169526511208620205),(1285,170157800778008366903696169689291595825158),(1292,15089828501748159987722),(1295,2028456387322249135360833805762570),(1296,8892267458776789426201),(1297,6510313549),(1298,702645110592208913),(1301,1085497266527543352),(1302,12507189738243388162054),(1303,544999332492271641),(1304,75264635322574957228515506),(1305,11878801468),(1306,1085495067504287804),(1308,9187500967539139477657),(1309,8412557571358597644445),(1311,1121528813870252205),(1312,12684107824),(1313,792729753094414482),(1314,9187564045425672847533),(1316,116004383023126),(1317,37887480728195765903539943364824760456),(1319,3959660561),(1325,68723839295536),(1332,1139544862049657005),(1337,13429792699392763592780),(1339,1121528813870317752),(1341,132506990485680),(1342,842273747780214938),(1343,123615616849935886723506194),(1344,16644776141),(1346,48384350699527),(1347,842269349196734603),(1356,63475173277808086433841299),(1358,481939041164943371),(1359,131953878859803),(1360,9298244509318174605513),(1364,12415672380),(1365,125359158263965),(1371,3959660558),(1373,1121528813870399705),(1375,63227757641747),(1376,1085492868750647441),(1377,1139540462862180509),(1378,1121523865060974745),(1379,127558852821209),(1380,1139539913106366621),(1381,1121523865061089449),(1382,1121521666105114777),(1383,1139547609688113333),(1385,990902974602207254),(1386,132506721845329),(1388,1121523315305160857),(1389,9335174018562071527510),(1390,72846451628415734097707150),(1391,1085495065290580110),(1393,9298244509318174679241),(1394,139104597278893),(1395,1139547609419415733),(1396,53332153073689),(1399,76473745654662473696542925),(1401,9187505471138766872729),(1404,1080966172868272179),(1406,15089733922307694616582),(1407,68725651284021),(1410,102816485294234),(1412,129758144053387),(1415,1058449279075868826),(1416,9150666051479267565734),(1418,1085463729074946190),(1421,9187523493234663153830),(1428,62870636662092568835793031),(1429,70426164699198327459307665),(1431,114912589840528),(1432,76170997447705630625464474),(1433,98416425255046),(1437,1040432681274695830),(1438,6567734513308464062525),(1439,788210208669253766),(1442,1135039063399309484),(1443,1085494517749383337),(1451,9335137998015013806255),(1452,522480785875066930),(1454,129207784546474),(1456,56630687957006),(1457,385046),(1460,11677655095),(1461,1139543211641364653),(1464,1425430),(1466,56630687907854),(1468,8412526042313250930856),(1472,98967590600768),(1474,824256600088977543),(1476,9298244509318241452204),(1477,6510313489),(1478,102816283992218),(1479,136351858450599),(1480,127008760971398),(1482,15435620416),(1487,6862977020473640075402),(1489,1139539913509036205),(1490,842269349196808334),(1491,833266548525547670),(1492,1139543212648366256),(1497,1058470170803527855),(1498,15504023778),(1499,1058448729185837225),(1500,1040455770549117063),(1505,1085496717980590253),(1506,1139543209426657435),(1511,130303873360038),(1515,96768768688143),(1521,1121523315976298665),(1523,75264155684704996470218931),(1525,517972787932479526),(1528,16644243545),(1532,1053925882802675799),(1534,96768768655499),(1536,101713214709819),(1537,128104850071694),(1539,846779546430816403),(1540,127555698098265),(1549,14564303000),(1552,517972787999858726),(1553,1134986279256858705),(1554,702640713217220636),(1556,57181517570086),(1557,96768767614991),(1560,16175112368),(1561,1135033558256771143),(1562,842268248410013742),(1563,75264635363083714307678358),(1569,75263602106724806187786394),(1573,1116991675178483832),(1585,124806650757288),(1586,8412557571359201657000),(1592,8670811983992216232071),(1594,68915671629080378624761991),(1602,842274297670353043),(1605,1040432681274720431),(1607,1040455771018829958),(1608,842269899086971035),(1609,517946396499173398),(1610,1121521114201645228),(1611,1139513522210095258),(1612,810742502202212376),(1613,824254950418882710),(1614,846779546028318867),(1622,9187582063123052830896),(1623,98967590600800),(1624,70729023428980979902242951),(1625,102264782405655),(1632,4966629423),(1634,47832514355238),(1635,35738154885145),(1638,134702725259445),(1644,1067480117562171565),(1648,122408351372412926619615298),(1651,123315045737123898500644930),(1652,8120967241),(1654,1040432681274515591),(1655,6863017558368784269427),(1667,127008760971407),(1672,97315168198715),(1673,1121530463808970936),(1679,132506923409578),(1687,132502963167313),(1695,19949415999091713996111887),(1705,1121515067961442473),(1708,53332153016342),(1718,6493974569610130817105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082154 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae25486150031 0x344c1488329013d 0xf3424781ab1312 0x1ec43d58acd028a) (w 0xecc14a86708357 0x244414887830f42 0x1e8c3a987a91312 0x1ec437681ab0c2a)) (q (w 0x14140a28453089e 0x643d384a90a12 0x6ae3d58acd0e22 0x1ea421684670d71) (w 0x25ac1cd8abb0f46 0x5a4254844f0f62 0x2b3420e87a7048a 0x6ac3db87ab0032))) (q (q (w 0x12a43d385050a12 0x81c104809e8357 0x9fa04fc52d0a96 0x94430941ef95de) (w 0xaa404f842f0f6a 0x1edc67080330d92 0x13943d187a903de 0x114c376844b0a0a)) (q (w 0x12a43d387b10a12 0x3384128813c813f 0x4f63da87a30f52 0xf344888001099d) (w 0x6ac09e86b908ee 0x1e8c3d4852d013e 0x107412281690f56 0x114c37687b10a0a)))) (q (q (q (w 0x27043d384a90a12 0x1eda04fc7a70952 0x27c227896b027a 0x12a428285090356) (w 0x27e3d387ab0a5a 0x158c3aa80fb1655 0x23c42dc8b29138a 0x27c06282a90f5a)) (q (w 0x422987b10dda 0x12a428482450f56 0x133c00c81450f4e 0x6443c6409f8356) (w 0x142412284cf013e 0x27e0d587a70952 0xe7426882ad0c3d 0x1ec43c2859d0c96))) (q (q (w 0x1bb404f824509fe 0x1e9c3db84a90c5a 0x6ae540809e828b 0x142c48980330929) (w 0x7be3d88145013e 0x1ebc01980d70f59 0x1b240f781ab0c1a 0x113c1df86b319c2)) (q (w 0x141427387a90a12 0x10540a287a70952 0x10e2019c7a3013e 0x1dc019840f0b26) (w 0x112c3d884530dda 0x12a4282850909ca 0xce04f87a7048a 0x1d5206bc2a9085d))))) (q (q (q (q (w 0x4d4594815b02be 0x1ec437682a90322 0x112c28284e508a6 0xcc12284a90a12) (w 0x27c1e383c1099a 0x300c47140338f4e 0x4d617a82da813f 0xa2468382370735)) (q (w 0x5160f48b79051a 0x308c4638239108d 0xe6c17641ab8896 0x90c1cd40838106) (w 0x2ed20f7cb3f1722 0x10bc1e642398a4a 0xb7401642458996 0x5d60ba86f6805b))) (q (q (w 0x341a0a2c2390289 0xa2414682410736 0x2624303824484a3 0xbf429f425f91e2) (w 0xa9c1518a7713ce 0x206450183f684ff 0x14fa149c33f12b2 0x79451f8a77068a)) (q (w 0x652156c4a90896 0x325400842ab8556 0x4611c8349068a 0x8e61e18555096d) (w 0xb761f789490fc9 0x117c08882a916e1 0xf241e285b11862 0x6fc3b185290a4e)))) (q (q (q (w 0x16a43d581bb0382 0x1c7a174c5250a56 0x43b186d30526 0x6fc0e081bb1702) (w 0xa4e17480451056 0xca419f81d10e3d 0x6fc0e081bb1702 0xc26369897e85eb)) (q (w 0x1714159831105ea 0x17c40e881f0a1a 0x20ac2d38293111e 0x14a42938525008a) (w 0x6fc0dd878105d2 0x6ec18440458382 0x20ac17481bf0382 0x7045c081cd0f02))) (q (q (w 0x17e0df80450376 0x2e0415783ad0175 0xa440df81c10376 0xaa422f40bb82c2) (w 0xca44e687410176 0x16c461884a9026e 0x17c25b88bd11da 0xf241e282e9008a)) (q (w 0x203429485270796 0x7040df81bb0f02 0x2e046888c30808b 0x7040df81bb0f02) (w 0x141a022c0450f86 0x14a429383b312d2 0x22d445184e506ee 0x6ec5c0880d008a)))))) (q (q (q (q (q (w 0x11641181bf0382 0x10c202fc6b51099 0x24942b940bb85ba 0x1e4136891a826f) (w 0x6ee02283cc80f3 0x22a20dfc04510c5 0x11400741c1808a 0x2e022800a801f)) (q (w 0x213a0e6c04512d5 0x1145554293808a 0xb760228acc855f 0x1ba2174c04509f9) (w 0x1145bc42f5808a 0xd860228c648613 0x17321c1c04518e9 0x11435343ad808a))) (q (q (w 0xad602282b48787 0x4e21e2c0450d01 0x1140e44139808a 0xf2602287308393) (w 0x251a062c0450189 0x11456e43cb808a 0xfa60228af2879b 0x1a6a1f7c0451581)) (q (w 0x11452543f7808a 0x10b602288e2884b 0xd2217c0451475 0x11402c4035808a) (w 0x6be02281ae80b3 0x11721f5c04507d5 0x1141c64431808a 0x4fe022813e871b)))) (q (q (q (w 0x15da21cc0450bed 0x11410b443b808a 0x95e0228256842f 0x332099c0450265) (w 0x11430840cd808a 0x3fe02280fe88b3 0x91204fc045013d 0x11412f4245808a)) (q (w 0x9fe022827e84bf 0x11b2022c0450559 0x129c23c80d5145a 0x12c04883d5138a) (w 0x138a06ac18d0312 0x17c40bf42ad8dbe 0x73a22ec15b08b6 0xe0e0de83450706))) (q (q (w 0x117e3f381110005 0x15cc10e8bd70891 0x118e1de83b9076e 0x11ae1dc83b71981) (w 0xd6c4de44798102 0xd6e1978cc712ee 0xedc29b8c2b0891 0x15b2246c3bd0772)) (q (w 0xedc29884430a9a 0xa5a247c3bd0772 0x21fa14bc3bb076e 0x219c63144978b2a) (w 0x1262265c4970b0a 0x125c26583c5054e 0x1c5a265c45f0f46 0x13363c480010cd2))))) (q (q (q (q (w 0x7425489d30fd9 0x117c3d183bb0a2e 0xb5434f44cf8fce 0x1c5c1a588b110d2) (w 0x128400184b501f6 0xedc26784cb0822 0x117c3d184cd0776 0xe3f387f10fd2)) (q (w 0x1fb415180110199 0x1e8c266848f08c6 0x1fbc3f387f108be 0xa5c3f340038006) (w 0xc3fa42978fd2 0xef42e44003852e 0x22c2001c0030776 0xaa4379429782d6))) (q (q (w 0x1fb40c6848d010a 0x1bac00143bb8fe2 0xef41db83bb01f6 0x11e43f6845f0f46) (w 0xed418e818c8007 0x1fc448586f2863b 0x110c224845300fa 0x7a43f483b9076e)) (q (w 0x11ac3c4845f0f46 0x58c0d140038006 0xede0f387950c66 0xee605d83b1020d) (w 0x1f423e8b05042d 0xef61c98c068777 0x2a22fc3ef0b6d 0x2343e441e183c2)))) (q (q (q (w 0x11ae30081ba88c7 0x4c45d28b050859 0x6dc0ae41318482 0x331402582e482bb) (w 0xc4d8899f062e 0x11e62ab85ee85cb 0x123607d83250201 0xd240f18b1b0a81)) (q (w 0x11cc246448f8aae 0x12860db81010692 0x1f22265c38113b1 0x1f7c3d8884511ee) (w 0xa5432e44cd908e 0x253c1de82f4852b 0xdce1b88373174a 0x17620f0c38303c1))) (q (q (w 0x211a12bc257064e 0xcb43b988210ce2 0x141c1da83b30f62 0x1f7c1c1c0030162) (w 0xa4413c82a10546 0x44406a44cf82ba 0xc3ad87a10fb6 0x64401381fe89d3)) (q (w 0x85c11a88eb03ea 0x1f40a486fd174a 0x6340c480d51356 0x4b400080190222) (w 0x7fe00181b70952 0x66c0d0812f0edd 0x18d41198954825f 0x2f3c132891a8337))))))) (q (q (q (q (q (q (w 0x71415185e10a42 0x11bc2a285350f62 0x66c19486250c4e 0x4bc0ff87ad07aa) (w 0x13a400080190952 0x642588001099e 0xa74269827a8337 0x426785150336)) (q (w 0x66e25480190962 0x1f440e809f1589 0x4b4088899f01aa 0x1ec20d0c003025e) (w 0x640d084d10252 0x12a40cd812d0002 0x15fc48c83b88337 0x8dc139832901b6))) (q (q (w 0x5ac313838b0366 0x6ec0cc85550452 0x135426e84e108de 0x10cc2a18795081e) (w 0x1ffa0d0c4d90702 0x11bc1b6411f823e 0x29ec24582d50376 0x7a40f381a30b1a)) (q (w 0x9dc151840f09ba 0x6dc44284971786 0x293c37b41ff8b2a 0x3da114c7bf0e7a) (w 0x6640b582371746 0x26c0d1845b06ce 0xe041c887950aca 0x124c43b822881ef)))) (q (q (q (w 0x217437842658082 0x1bbc0a789b10dda 0x1041328c2508a6 0x13bc47442658452) (w 0xa8c487427791e6 0xa76094868702de 0x26c407d88b102cd 0x53c4ca8ab70566)) (q (w 0x114c61186ef070a 0x147c28443b9984a 0x1cd4396818b02aa 0x1b3427784eb0e7e) (w 0x1041dc850704ee 0x9de00182650452 0x194c102865f0071 0x55408780a9014e))) (q (q (w 0x264c4d58423019e 0x1cb437286b9010a 0x18ac08e873f0e6a 0x12ac258850704ee) (w 0xc02082290a12 0x1b9c37c81788073 0x264c08781090116 0xc0a78995156e)) (q (w 0x15404288da814f 0x29c3e086ef0eae 0x141c01c84ed0006 0xe611480410a12) (w 0x132416e81c115dd 0x112c2158453053a 0x8a400082770072 0x2adc659403984ca))))) (q (q (q (q (w 0x10451280851356 0x19e437240a78072 0xe405386e30dde 0x53c42d40a78082) (w 0x11f455b40a986fa 0xecc1b28291043a 0x62067c37d029e 0x8440e7411d884e)) (q (w 0x287a0a7c3491596 0x52409841798006 0x8164cf89b100fa 0x8a6272866f1025) (w 0x9963ef85f90761 0x1f7c19183290e5d 0x58c3e480e501be 0x2ada072c15b0e8e))) (q (q (w 0xae412782030036 0xd8c1b2826501a2 0x1f2441087730312 0x6e00185f90e8e) (w 0x1ec40a489b11005 0x2343bc40d181ca 0x996484863881cb 0x1f7c1b6837f13e5)) (q (w 0x1f24423845b05aa 0x15ec2b9883a84ef 0x139414ec4e3080e 0x211c10e850b0c72) (w 0xddc0cc805b03e2 0xdb42ed80d10b06 0x116c004800d0716 0xae436f829c8573)))) (q (q (q (w 0x160c1b6850b043a 0x241c5819900b6 0xa7622d80d1001a 0xae627287f71025) (w 0x141c3d8843d133d 0x139415c81f104ee 0x8742b9840709c6 0xa74409880301a2)) (q (w 0x20ec22d81990a16 0x2c4150847c84ef 0xe24221844903ee 0x8ac1ef808102f2) (w 0x104c2b983c1024a 0x13ac27384e3080e 0x7c4423826509ca 0x32c006800905f6))) (q (q (w 0x200c06888210ee6 0x142c14e87c91026 0x145441d836d0bb6 0x49613b845b0332) (w 0x193c31588fd0cad 0x10541158223033a 0x15cc2b68a85078e 0x32c00684070826)) (q (w 0x185c10489c90006 0x49442286d50c26 0x34441087731076 0xa743e488131006) (w 0x6641b685db0a16 0xc7c3d8412588b6 0x185c4d980fb0652 0x200c42286d50ad2)))))) (q (q (q (q (q (w 0x3384539419d9026 0x280436386c90d46 0x211c027844d089e 0x7140ce860d03e2) (w 0xe0441982810a6e 0x142c2ed81250ace 0x1dcc065819906da 0x204c401845b1042)) (q (w 0x354419404f8006 0x1dcc18b81c51722 0x49600188030222 0x13540c1826d0afd) (w 0x4920cec273046e 0x1ec400482b307ce 0x632092c04f05aa 0x15cc3ef822b0242))) (q (q (w 0x14f4203883b049a 0xf5c27183810aae 0x27144d982af1066 0x7140fe84a90802) (w 0xc5c31286230e8e 0x142c1898329132a 0x20843b9812506ce 0xa743e4845b01a2)) (q (w 0x1ec408882cf0566 0xc401804f05aa 0x4441d28312824b 0xb5409288030f62) (w 0xc4a027c04f0566 0x200c08882b3072a 0x8264de8802824b 0x155c0fb81f90159)))) (q (q (q (w 0x271428488330162 0x440181110596 0x204c3ef832f0e4a 0x7e615981250412) (w 0xe143a380770f75 0x14241fb80b1108e 0xb740fc87c9026a 0x10043ef832f0e4a)) (q (w 0xca431286230952 0x34418381250412 0x204c06d82b3009e 0x41a58c36826b) (w 0x129421f850883f3 0x40c0c681e50413 0x88e40988030e4a 0x7a4150837b173d))) (q (q (w 0x1202115c00d028a 0x2c427280750322 0x2a443b85050e8e 0x7e40fb88450daa) (w 0x1f2411180011936 0x1ec434582c70fbe 0x13c4018813026a 0x4d6004800d1666)) (q (w 0x1204212803f055d 0xd8a132c0750322 0x9b63e485f9153e 0x6a13bc3a50741) (w 0x2da43d8401b953e 0xe9214ec80305a2 0xec424283290c46 0x404687b10222))))) (q (q (q (q (w 0x200c1e187df0446 0x1b5215cc37106ee 0xb72163c4a9061e 0x5f40a3827700ee) (w 0x3c40c88329011a 0x88c1d8803d0002 0x2c41de87df03ee 0x141428484e506ba)) (q (w 0xddc4098b8d009e 0xae416380d106e2 0x4d4068837506e2 0x3416880e482fb) (w 0x4d417c82da81cb 0x168430b4277809e 0x20ca15cc8450daa 0x5ac0928be316b2))) (q (q (w 0x2c3c64e883b0736 0xacc09a85db053a 0x343b687b1009e 0x3441b8800901a2) (w 0x15e1388056824b 0x1a7425584150d55 0x2441048d3f0826 0x4444d88d5909c6)) (q (w 0x200c4098579133e 0x23420f87b102fa 0x32c00680570102 0xd5c02788210ee6) (w 0x15e00180d1024a 0x204000885f1295 0x34402b80e3083e 0x4942d5849082fb)))) (q (q (q (w 0x25402b880301c6 0x8ec1ba40e38102 0x107c0be80e303ee 0xe5c3ba417d81a2) (w 0x93c2b8423b837a 0x80c34684410b16 0x9c44c2818d1356 0x38c3ef87470256)) (q (w 0x8ec0fb82e30726 0x20843b98093108e 0x444253883b024a 0x11940be80e50f62) (w 0x24e06880571006 0x1f438081df1269 0x166c0c689ab0102 0x129c14080930222))) (q (q (w 0x5f407287b10222 0x34402b880308ca 0x2141dd870080af 0x4442cd8081031a) (w 0x1a2c1b487b11006 0x34004812500ae 0x6741ff405781a2 0x122c2e2850d1076)) (q (w 0x9b40b5822b1066 0x34411180011936 0x2ccc06d82b3009e 0x176c17c8009001a) (w 0x24e02b8277026a 0x6c2e380f101d5 0x13c02b80d10196 0x19f4283401b8126)))))))) (q (q (q (q (q (q (q (w 0x1540eb844d07aa 0x82432c865b0cfe 0x6240c681550122 0x7f4068c00316c6) (w 0x249a072c31701c7 0x211436a82b90452 0x7443ef83290696 0x88c4018093001a)) (q (w 0x3946494093809e 0x24c3d882bd0222 0x1dcc06588031026 0x13c02b87c91042) (w 0x160018004809f 0x2862049c0030cb5 0xc35c40e58006 0x49600183be81d7))) (q (q (w 0x22ca095c0030d51 0xc35541358006 0x676001867282fb 0x194a0ebc0030c9d) (w 0xc53f41f78006 0x8a60018afc83fb 0x3382115c0030d39 0xc673423b8006)) (q (w 0x9b600184be849f 0x48213bc0031415 0xc00b41218006 0x436001810c802f) (w 0x8202ac00300a9 0xc2ad40218006 0x5b6001816c8503 0x5c214ec0030ce1)))) (q (q (q (w 0xc06a41718006 0x185c07c83128007 0x3e61bb846081ab 0xf8a15cc3570081) (w 0x6f406c42c78372 0xb3e65886d081b3 0xb462a281c51841 0xb6e3f280cf0e99)) (q (w 0x113c226885113a5 0xb6c0b4850510ee 0x10440c882d0d6a 0x99417a416986ae) (w 0x101408a80db05aa 0xaa4062889f03a2 0x2064611884703b2 0x36e1a5800110d2))) (q (q (w 0x19f425884ab01d5 0x157216dc5070a12 0xb6c06d872b06be 0x1f9441680cf0e9a) (w 0x36e1ab80411032 0xb6e2258a211099 0xb6c4e281ab16e1 0x40c1af87e5108e)) (q (w 0xd7c28480410e56 0x7bc16442e386ae 0x8bc13a811500b2 0x7a424784891676) (w 0xbe6000834b119e 0x417c882f1675 0x30cc06d430f8696 0x10c18840db9072))))) (q (q (q (q (w 0x21a40e788ef0346 0x202218fc0010696 0xc7c3e7830f01b6 0x131c571824481b7) (w 0x1e042398847003a 0xc5c12681df057a 0xa440ab8121051a 0x5340868329065a)) (q (w 0x1f3c3bf882d0fca 0x634048808b00fa 0x7640487b70222 0x63400e835f0411) (w 0x20243db81111032 0x1f9419680d0803b 0xaf40a989bd062e 0x7441c80030312))) (q (q (w 0x44440c877f105a 0x2dc43e788090f6e 0x7640487b70222 0x202404080010615) (w 0x14b40d58ae88243 0x8264e2883882af 0x444395835f02ae 0x4444e241579012)) (q (w 0xaa409489ac848b 0x4da185c53b0482 0x24414f81c50812 0x14345f5807d0116) (w 0xc2c420818d094e 0x914254819b0916 0x20e461989ab0e0e 0x4446ac877f105a)))) (q (q (q (w 0x5ac4f241378f6e 0xeec3c083e90c4a 0x52403e88f3015a 0x44456c8189031a) (w 0x1edc09081571012 0x6ac284416b9032 0x4dc296816b0952 0x1edc00e812102ae)) (q (w 0xc7200ec8191012 0x1f940f481cf0652 0x198440481030412 0x1cac1af82e30f9e) (w 0x2064404801d01b6 0x2ba416d8462803b 0x1f94404872b05c6 0x39c135847081b7))) (q (q (w 0x5a419187cf06c2 0x20e4423884d0652 0x48440c80db1936 0x23942104137803a) (w 0x4dc43487cf022a 0x151430c832902d2 0x112c61182a90b72 0x48406d884d0a12)) (q (w 0x211c40c801d00be 0xaa45fe41379072 0x45c4d5889f0e0e 0xb0a0abc0fb022a) (w 0xed422782ef04a6 0x21dc30b86190762 0x55c59d832902d3 0x211c09b852d03d2)))))) (q (q (q (q (q (w 0x1dfc3f2812101b6 0x17c42688191012 0x1dfc0b440db803a 0x20643db83311012) (w 0x36c00e805f109a 0x20e202fc7e50a5a 0x1edc088805f0ad2 0x206400e884d01b6)) (q (w 0x804191401d9012 0x128a02fc2d30b46 0x41451783130b82 0x107416640db866a) (w 0x1414025801f07c2 0x128c44389b115d2 0x12a40354121820a 0x55e04c890a826f))) (q (q (w 0xbc20b5c40b1539 0xce42f480ed056e 0x7dc0ce866d06f2 0xac2076c1d50cf6) (w 0x67612189370582 0x161a0d5c1d70cad 0x318c1ff41d58702 0xe3c0b683b28403)) (q (w 0x8260e28bea82db 0x1ec215bc2431611 0xd240ec42c195f2 0x2be0578b3a83b3) (w 0xb0e0c481491719 0xb3619f80a31385 0x141a16dcba70649 0xb8e22684450832)))) (q (q (q (w 0x89e1138349090d 0x1462177c2a90e09 0x281408642f1829e 0xa141b9430f857a) (w 0xd60ef81eb006a 0xa1617e82f306d9 0xbce0d481a70b11 0xa34147821300b1)) (q (w 0x82c10a85408427 0x85604882288417 0xcc62848d2f0c31 0x15ca090c1211365) (w 0x12da028c05100a6 0xc5a19cc6210c02 0x3334312435d857a 0x640208363868a))) (q (q (w 0x1e9c0a687be86cf 0x141c38d414d8faa 0x12740fe436989ca 0x114c1b441fd8212) (w 0x1c642fe85e102ea 0x2d20bac71b17e2 0x1e145b5894d195a 0x167c38881750c96)) (q (w 0x2fc42ff81e5017e 0x84a05fc71b06be 0x20403e8c09041a 0x5d65b1818d090a) (w 0x23045db8d530375 0xbc408081748427 0x12a42ff80bf1932 0x2fe38d835f17e2))))) (q (q (q (q (w 0x25cc5678ae51931 0x7042ac81e485e3 0xd7c05f82f10c42 0x2fe2548bf10e36) (w 0x310a021c0430d15 0x85407242f19206 0x2e442d824f02aa 0x1c2c38e871506fe)) (q (w 0x54c07140e58e32 0xaf44d88c93062e 0x1c7407287110202 0x73a071c7190e16) (w 0x123c3af83490afa 0x1b241ea807081cb 0x1e5c095811f17f2 0x112c0f2844d008a))) (q (q (w 0x13145c585070dc6 0x39464c84ab0e3a 0x38c28183630c56 0x1c6c38c84b1017e) (w 0x10ba022c4a917e2 0x140438481fd08ea 0x326402284ef049e 0x1c2c38e836301ca)) (q (w 0x2fc07185030c56 0x12a45f887190962 0x11340be40458e36 0x1c62a483590456) (w 0x1c417881751931 0x1f40488081174a 0x26c44cf8b630292 0x140c02287110202)))) (q (q (q (w 0x1c745f884a901c6 0x1c6c25884ab0e16 0x11605f862b0e32 0x5e40fe86b101d1) (w 0x13ac1278501026a 0x216c0aa81530172 0x1c74254871506fe 0x1c6c25884ab0e16)) (q (w 0x2fc402280bf0e32 0x288c0be40718e26 0x6340488229049e 0x1c4c03881010312) (w 0x12c4255870b0e3a 0x1c605f87190e36 0x5240b0816d0a91 0x3262071c2d3171a))) (q (q (w 0x145c38a80e3029e 0x1c6c385871d0952 0x1c40228bf1017e 0x137c4818624817f) (w 0x792071c5bf05f6 0x2fc44d586e30bc2 0x189423780bf0202 0x12a40718c9906a2)) (q (w 0x2fc40228071017e 0x3a6225808881cb 0x404071817501c9 0x2fc42548071017e) (w 0x2f142ef4045808a 0x1d8c1af81e500e3 0x64020814f06ce 0x12a45f88045096a))))))) (q (q (q (q (q (q (w 0x58c0b281b2817f 0x202021c043171a 0x11340bd826d052a 0x1042838aff03ca) (w 0x643e987fb0ec2 0x9da072c24d096a 0x2d8c04a899901fa 0x140421782330102)) (q (w 0x10c00a80e5061a 0x53c3b180bf0c56 0x1043b087fb06ce 0x12a425a84c30032) (w 0x11f200ac04517e2 0x32bc10b839f0a5e 0x2fe03e82eb09f6 0x19f411783d5023d))) (q (q (w 0x222c05c82910652 0x5f405f801d14b6 0x24404083f10126 0x2d8c39e815502a6) (w 0x1efc0678189031a 0x202c3b28bf10952 0x40c3ea84af0972 0x204a049c7f9008a)) (q (w 0x24c1b18caf00e2 0x2e600a84a917e2 0x2040c681e7070d 0x32bc05c8b630086) (w 0x12a4081809306c6 0x543fc804517e2 0x1f5419788548087 0x1f5205cc7a70ff2)))) (q (q (q (w 0x1d943df818d061e 0x2fe3fc81051016 0x41418982b30171 0x1e9c3ea832f0ff2) (w 0x2b9c26b89028173 0x2e405f40e5959e 0x5402280430f4e 0x6e408181748087)) (q (w 0x11400a87f90086 0x24e00a80928087 0x1efc3fc835b0fa9 0x145c0ba80928173) (w 0x2fc425480b90f4e 0x1fe402281030086 0x1f461a4093802a 0x6240c68b630292))) (q (q (w 0x1140818caf0173 0x24c07180150ff2 0x5d42548bf10086 0x12a4081809301c6) (w 0x1fe4021804517e2 0x256c3124015802a 0x1160a480439206 0x2024049c0a30a09)) (q (w 0x1fe43e9833f12fe 0x1ac40b40a3900e 0x740498764817f 0x148c19f897f002e) (w 0x38c0168b9481c7 0x63425280bf0096 0x54051810312ee 0x36c03587a68147))))) (q (q (q (q (w 0x28c00c8101017e 0x112c51040a3802a 0x166411e82d8817f 0x174c287807f07d6) (w 0xcfc124407f800e 0x38e07f884481b7 0x38c07ec003106d 0x38e40381030ef6)) (q (w 0x2ba4368845305dd 0x20dc0f480cd12a2 0x201c00a8103138a 0x40c0718b7101ff) (w 0x38e0518845100e 0x33409c82c903a9 0x2c441c089bf03fe 0x2112082c1e90702))) (q (q (w 0x19a4040810501fe 0x5407189c5106e 0x38e40381030146 0xf2448184df0509) (w 0xb4c01581e91916 0x38c4e288370cc2 0x28c00a88070206 0x58459e83b081c7)) (q (w 0xb3400e89cd0e76 0x28c02082d3002a 0x3fe07187d3067e 0x29c2ed84fb1251) (w 0x144451583ef0c2e 0x2fc43b41058b22 0x185c31883b0817f 0x4ae19f811f8a0a)))) (q (q (q (w 0x7209cc55d0fb5 0x5419f812b0126 0x5b4016813882db 0x38e00a80e301fe) (w 0x81c12980910501 0xed41d8818d0312 0x6ea07fc33f0c32 0x1ab420d876707b6)) (q (w 0xe0403f85d9009a 0x36c07f87be80ff 0x1d9405180150206 0x1f5440b87f91016) (w 0x2fc42340db81c6 0x35205fc12b0126 0xb5c05f40d59492 0x36c3da8019002a))) (q (q (w 0x35205fc0db0f42 0x1dec09040e3866a 0x5405f80e31052 0x36c08080190146) (w 0x1e9c0718816817f 0x28c00a8101017e 0x1aa051c0db0032 0x28c38d8719002a)) (q (w 0x32142bd82ac817f 0x1c3425d85af01be 0x168c02f832304de 0x17e2de82d30146) (w 0x13942258797016d 0x8428285090dc6 0x1c7459d81e30102 0x28c00a87250e16)))))) (q (q (q (q (q (w 0x49c64c40218646 0x112c441864b05ce 0x122c44a850909aa 0x3ec24683230042) (w 0x5439285910202 0x24a010c0a30e36 0x1ca400a80210652 0x2fc05187150e36)) (q (w 0x1b8c15a87248043 0xb24284844b08a6 0x1c6c00a83290646 0x2fc08080fb0146) (w 0xf941aa40db8042 0x414169805f10be 0x1c5439480150b22 0x2fc08080fb0146))) (q (q (w 0x28c39280db0042 0xa742a28a348043 0x1424225844f0c26 0x25fc02fc33d0a0a) (w 0x1c7400a85dd0e4a 0x36e38d87290e16 0x13741ff40df8146 0x38e1c081e30bb2)) (q (w 0x183c0718c290e41 0xb24392805f0bb6 0xca42468323038a 0x1ca4385871d002a) (w 0x7406f871b0e32 0x47c05180fb0202 0x1c6c05f8021003a 0x28c38a8729002a)))) (q (q (q (w 0x167c10880b68043 0x220c1e585b70b72 0x139419283230dc6 0x404194844b08a6) (w 0x1424282872501f6 0x1ca400a806b0126 0x1c54051871b0e32 0x36c39540938146)) (q (w 0x2fe05187150126 0x5e40e180510315 0x1b6408483d5087e 0x49436086b300d6) (w 0x113422784e70476 0x1c7400a85090a0a 0x2fc39187190e16 0x8405180930e56))) (q (q (w 0x2b6a010c0a30e36 0x89c28280b909ca 0x10400c8021002a 0x53c0f940518ff2) (w 0x24e3568b57039a 0x14240c6843f17d5 0x73c0e280931002 0x54038867503c2)) (q (w 0x1fe402080190042 0x144401848b0ffe 0x112c04486f480a3 0xc8c28483610c5a) (w 0x8400a80710cea 0x3ec3fc80410032 0x16da028c0511006 0x10bc53e824700b2))))) (q (q (q (q (w 0x1cec22581d902c2 0x273428486f50446 0x14440487f90c5a 0x8400a80190082) (w 0xcec077803680a3 0x33c19b86650cbe 0x7dc00b89ab07a2 0x202c3ea87bf000a)) (q (w 0x11a4233806b0eca 0x63400f804b0946 0x14408184a50312 0xe6c0a54005802a) (w 0x2e4098880f03c2 0x1f404a8081138a 0x6240c6806b0292 0x40c0108015000a))) (q (q (w 0xcbc00b400580a2 0x1d9440587d50f4e 0x6240c6806b0096 0x5402880050206) (w 0x7ec0f08118800b 0x175c26f845b14d2 0xb4c01083fd03e2 0x7b200bc0190082)) (q (w 0x464642821d0216 0x7840e78323038a 0x10416980210cea 0x58404340378032) (w 0x5c00e8037171a 0x10416980150ff2 0x28c200bc0050032 0x72417d85cf0592)))) (q (q (q (w 0x10040dd40118022 0xd1460d8623086a 0x207428b82fb097a 0x6ea01bc0210022) (w 0x6642fa805197ce 0xc1420784dd0872 0xa4c06c40598702 0x29dc05381970c0e)) (q (w 0x841558a3f032a 0x25c04c81a880e3 0x13c0f48193046a 0x28fc21586690102) (w 0x8402c8ae90896 0x1c202cc017000a 0x1643df88131802 0x271401b4059803a))) (q (q (w 0x203a01bc103002a 0x123c038c9c500d6 0x40c0108015006e 0xdaa01bc005002e) (w 0x25403f80490632 0x1ac1fe83a903e2 0xb4251805908ca 0x540c6807100fa)) (q (w 0x1400b81030042 0xb4c1614049806e 0x40c00280370092 0xcbc0a64037802e) (w 0x40c03587d50f4e 0x1ac2df8cae8093 0x5402cc4a308ca 0x714172407f8042))))))))) (q (q (q (q (q (q (q (q (w 0x1ac00f85410f4e 0x1c42ab84a5079e 0x7e0108015031a 0x155c1c08ac70995) (w 0x1400f807e8103 0xdc02483570206 0x2e2002c015002e 0xdc02480050206)) (q (w 0xc52002c015002e 0x72200bc31d038a 0xdba00fc1cf03b6 0x266c144838b04c6) (w 0x1440d040378466 0x137421c85f50332 0x2041c083ff081e 0x14621b855e8093))) (q (q (w 0x544e280fb091a 0x27140808021068a 0x544e383a880ff 0x1ac409a40818042) (w 0x19f4273844f0db2 0x402043c5050a12 0x1ac01080fb0abe 0x8400a87250a9e)) (q (w 0x28fa049c0050e32 0x542478c991406 0x1aa04ac0050042 0x5404a80978202) (w 0x24c39280050e32 0x2dd2049c0050e36 0xa7c045818b00a6 0x43c33e844f13a6)))) (q (q (q (w 0xf544e285050a12 0x54049872100a7 0x1c6c38c870b0e3a 0x4404b4095800a) (w 0x1438c8021002a 0x1fa008c1bd0372 0x54008872107aa 0x1caa008c0050e32)) (q (w 0x112c272872508b2 0x142428280870942 0x1c740108015138a 0x3264002871907aa) (w 0x1caa03fc0050022 0x5403f8081010e 0xf5404a871b0e3a 0x1438c80930e42))) (q (q (w 0x1b8c044838c80ff 0x114c27287250e56 0x142428280870896 0x1c7401080150a2a) (w 0x1438c872107aa 0x254008809300fe 0x1082002c0050e36 0x1f419488d711de)) (q (w 0x46002818d063a 0x33b419086770d15 0xed41d9832906ee 0x1f4c0f482510522) (w 0x5600280190082 0x33b459d811503dd 0xc7403e8329119e 0x860f48005031a))))) (q (q (q (q (w 0x100c34b813f0289 0x126c06980af114e 0x4016802101f6 0x3e4426407f800a) (w 0x75c64b837102e2 0xd406582cb0e96 0xaa421681eb0346 0x24402580831216)) (q (w 0x2e9412c877b1052 0x154c36a814900fa 0x1dec3f1830f0dc2 0x267c08884b31052) (w 0x1fc45589b10292 0xd60028001002a 0x22bc3ea831b0769 0x22ac01a8081933e))) (q (q (w 0x14000801500fe 0x2bc1ec8144806b 0x8407d80d31676 0x860028001005a) (w 0x18240eb80470589 0x167c23b84d1026a 0x14cc4a285b70376 0x1bb400e82a91222)) (q (w 0x33a40418453027a 0x1ec401987530f52 0x112c272841d0f6a 0x14140888109021e) (w 0x14000806b0a12 0x1e9a023c0210a5a 0x84023807f8102 0x140008015006a)))) (q (q (q (w 0x29dc17e83cc802b 0x9e4199403593ce 0x1f40028687085a 0x644157817e808f) (w 0xa4415883b30176 0x20e16083168103 0x1ec4040828d038a 0xd3431283010606)) (q (w 0x6240a48005085a 0xe0a040c18d00fa 0x20405283330522 0x1f401a80470472) (w 0x1f7c0028ad9031a 0x1f40028ad9006a 0x278c4c44035831a 0x6aa023c54f04fe))) (q (q (w 0x67c15e82bf0f82 0x331418b832b065a 0x93411a81c50f62 0x1f40028687085a) (w 0x63404881890096 0x20c3d840898032 0x8e40408235038a 0x1f40028ad90112)) (q (w 0x63401a839b008e 0xd41cd80470fbe 0x10c5d2842c806b 0x52403e80350103) (w 0x1456c8189031a 0x11c5228a38806b 0x1456c827f14ee 0x11c3d840838f62)))))) (q (q (q (q (q (w 0xd408880830736 0xd625480190962 0x1efc0568043195d 0x1f418781490dee) (w 0x4444cf89b11356 0x1f543b2880b0f4e 0x8400c8001006a 0x1400a84a915b2)) (q (w 0x105416e8080806b 0xc3c1c4829f0f7e 0x1e9c1e783d707a2 0x12c3ea87651016) (w 0x1294251814900fa 0x40c4818d00d6 0x8400c8015000a 0x9fc56a4043806a))) (q (q (w 0x1e9c3d885090a9e 0x402181110066 0x8400c8015000a 0xeac12d4015806a) (w 0x10409d84308043 0xd1c3ac4035800a 0x62021c00519de 0x76c0214035806a)) (q (w 0x26c43240438eb2 0x9041db8431132e 0x1e5400284050086 0x1e7c4d186ee8087) (w 0x4c41bd85f2808f 0x12e1208bb309c2 0xd4021848b008e 0x326a023c48b0f2a)))) (q (q (q (w 0x101459f83cd022a 0x1405e809b000a 0x1ea402940838f2a 0x267c21380899156) (w 0x1c2049c12f031a 0x24c0c382590966 0xd5c041809588fe 0x1e544398035008e)) (q (w 0x1400080150916 0x11c1438878812f 0x11e24580050002 0x21dc41b825916c1) (w 0x25c05880470572 0x10c0254047802a 0x10e00280010f7e 0x10c1ab808300fd))) (q (q (w 0x122c002800110e6 0x204c00a80470ff2 0x1d5c0294043808e 0x11e3e686990f82) (w 0x21cc01a80978f8a 0x14000848b0f2a 0x3845c788528147 0x107c59884f5135a)) (q (w 0x22fc6488099076e 0x141208b5705fe 0x2be43982a90f2a 0xc22051c0a30f7d) (w 0x2fe00284050532 0x4441ae40cb8f2a 0x34c04487ac81a7 0x1f4485812f038a))))) (q (q (q (q (w 0x5400280010126 0x28c3ca80350113 0xaa443980af0196 0x400a848b0086) (w 0xd4065807f000a 0x122c3ca82a910e6 0x10c0028001002a 0x28e04b80408127)) (q (w 0x10c42708c710ad5 0x141438bb3076e 0x28c3df40af8f2a 0x122c0028001015e) (w 0x138402b85f28147 0x404b82411766 0x28c00c848b000a 0x15e00a80430126))) (q (q (w 0x15c3df82050f4d 0x1400080a30032 0x1b3a021c043002a 0x122c3ca80bd009e) (w 0x14a02bc0050002 0x4bc36a88331042 0xd5c15c805700fe 0x10e00a80930086)) (q (w 0x15e1548bc30195 0x10ec312855908d5 0xb743ac834d0127 0x12a04bc0050506) (w 0x2d5c16e831f0616 0x12e2458913000a 0x1bf202bc0570105 0x1812041c7ad1346)))) (q (q (q (w 0x342051c6ed02ce 0x34c4d581cb0df2 0x4bc04180a30222 0x25c041c47f02a6) (w 0x109c187899e815f 0x4bc3ed881b0f5a 0xc241f480928197 0x414182dd09b6)) (q (w 0x4343d34093800a 0x2bc3ea87651016 0x15c04982910552 0x244c01a804b012e) (w 0x43ca80431786 0x12e00a848b000a 0x9542148ba305e9 0x141a5840503a2))) (q (q (w 0x8408640578916 0x208416087b1137a 0x4138812f0fbe 0x1f2400a8041000a) (w 0x10c02580570ace 0x400a848b0f2a 0x84c17a4021800a 0x1dac16e841f0f22)) (q (w 0x14ec5ae84e109aa 0x8412082871766 0x1400080430096 0x312a010c0150916) (w 0x1420280bf0bce 0x141a382548087 0x1d0c06286fc8097 0x20740548453080a))))))) (q (q (q (q (q (q (w 0x43ed87c50682 0x11c0204057800a 0x9643028704808f 0x140218493018a) (w 0x82416d40438082 0x12cc29180528127 0x10e020812f0086 0x15a04bc10f03ad)) (q (w 0x14000804b0086 0x114c0364043802a 0x2a43a180c50dfa 0x143ed87c50d7a) (w 0x10dc4fd40578082 0x1b6002834b0c4e 0x1c407d805105b5 0xf54028c06d0952))) (q (q (w 0x72413e805700db 0x2f402080430696 0x5400280010096 0xcc42ee805e8087) (w 0x1f6c40d876f0966 0x741518041106e 0x10c00280011412 0x34bc29a405f802a)) (q (w 0x17c057c3d516c2 0x9840e28b1500fa 0x5402080e7179e 0x1400080430546) (w 0x1bf43ce818280bf 0x744078826500f2 0x3408a82e10e86 0x1f6c3e280570152)))) (q (q (q (w 0xa8c0de8015017a 0x141a580b50002 0x2b7a03cc04300be 0x2bc29a807d0a8a) (w 0x1e4057c2a307aa 0x17c1a58cef038a 0x140008043037a 0x3ec1f840438082)) (q (w 0x32bc36882db0552 0x16ca02fc0050002 0x71402f82a3179e 0xf542988beb0a8a) (w 0x10c408880f02b2 0x12c0208021002a 0xc42021c0050002 0x401a873906c2))) (q (q (w 0xb441184035800a 0x11c411982890732 0x1ffc40080350546 0x8a01ac0050002) (w 0x8e36e823f02ca 0x7c18881a51321 0x8c1a58013136a 0x45c03884a90966)) (q (w 0x421880fb022a 0xc7c0734013800a 0x14238839904d6 0x1400080350026) (w 0x3ec08b80108027 0x1d9a008c0050002 0x10c4341817b1336 0x190c00280010022))))) (q (q (q (q (w 0x1fe43ea8811101e 0x8400a80430026 0x6406587c48023 0x11c04480828027) (w 0x5400880130032 0x242c1818122803f 0x3c0fa86250c4e 0x12a400f812907d2)) (q (w 0x46c00a80050002 0x1840038011001a 0x115c27283528047 0x19403380230a0a) (w 0x8e00a80110032 0xd3407981230c4d 0x12a400f8129001e 0x1c008800d0236))) (q (q (w 0x40118861014e 0xa9c0fa400d800a 0x138c031828b051e 0x141422b84e508ca) (w 0x2184053815f001a 0x1400080070046 0x1e00a80110032 0x360fa809b0ca1)) (q (w 0xa3a007c02f0745 0x8e0a18025004e 0x2c1a680f3001e 0x26b415480a7001a) (w 0x4254801f0252 0x92c0088015000a 0x32007c021000e 0xc2006c9ad0552)))) (q (q (q (w 0x25400c401f854e 0x640888032804b 0x3cc012834d0046 0x34154800b014e) (w 0x3ec225801f135a 0x92c00780710a12 0x640028001000e 0x1e01080150022)) (q (w 0x2bc0e289b70519 0x16dc22580190026 0x6dc15184db04c2 0x540028001000e) (w 0xc3c0c640078022 0x1efc3d383ed001b 0x1c3ea87651016 0x71448540078022))) (q (q (w 0x20fc1ea809517d6 0x1400088370056 0x1144d8400f8032 0x4e00c87ad103a) (w 0x6340a4807d0101 0x151419c401f8312 0x1254268853101ca 0x6400f849d0222)) (q (w 0x4a400980238952 0x425484b3001e 0x14a007c019000a 0x4443d481110ea6) (w 0x3c038811d0027 0x4400c8021002a 0xa8c10c400f800e 0x14000800f004b)))))) (q (q (q (q (q (w 0x3e00a80070022 0x91425481290045 0x4012802100fe 0x643d38007000a) (w 0x54007880f0022 0x10b403686d4800f 0x14000818d00fa 0x20fc04986d2801f)) (q (w 0xd2c02881c88023 0x3c07d849d0022 0x1c40184b31066 0x402580150042) (w 0x4bc029400f800a 0x7e2008c8330a46 0x3ec0088845052e 0x1c401800f00e2))) (q (q (w 0x14000804b002a 0x33bc2a287ea801f 0x20cc36a834b0c4e 0x5400380050952) (w 0x6c16f4023837a 0x30dc45885db0566 0x3ec00888450696 0x1c401802300e2)) (q (w 0x6f40028001002a 0x14000808d001e 0x3e0038813000e 0x1f243d881110019) (w 0x643ef87731042 0x2b12006c00f000e 0x47441b801f090a 0x75c3624011800a)))) (q (q (q (w 0x267c50081d30116 0x20843d8850d17d6 0x441ea8abf1076 0x425484b30962) (w 0x1c097800d000a 0x5400780190042 0x1c40098832801b 0x6400a8007001a)) (q (w 0x1f40d6400d801e 0x14088899f003e 0x464d984a9001f 0x1e00680071025) (w 0x2e00583eb1721 0x7a41a182c90641 0x344a006c007000a 0x1c002834d05f6))) (q (q (w 0x5614c80048027 0x88200dccd91585 0xfcc1ce83270c5e 0xb7412e401f800e) (w 0x141d484c105d2 0xb1c1764021800e 0x1a43244023854e 0x9600380a1064e)) (q (w 0x117a013c0b10a11 0xaa45dc402b8552 0x116c24181a50722 0xe0412b879509ba) (w 0xbe0028001000e 0xfbc05b843506d9 0x2e242dc81c1064e 0x542018c1bd000e))))) (q (q (q (q (w 0x41c1d8808f019e 0xd605d8033800e 0x1b440188539004a 0x340de89110552) (w 0x1401c802f0002 0xc61bb8032804b 0x9401882210069 0x3401c8007005e)) (q (w 0x26c2012c0050002 0x188c1168031953e 0x9417d8013069a 0x14b40208001001a) (w 0x2ca012c007000a 0xe9c0d1819901c2 0x29447f8ba301ba 0x1e54588839109ba))) (q (q (w 0x2c0c98bc3044a 0x4003838107fe 0x229a021c0050072 0x1160d9821b05aa) (w 0x55c0d78bfd1142 0x7a400380cd0552 0x22844a28044808f 0x318c1508bfd08aa)) (q (w 0x1c0f480470d2e 0xae288802a808b 0x1400080070b3e 0x41548309008f) (w 0x318c005404b800a 0xce2fc80328017 0x10c02280350096 0x9400280390002)))) (q (q (q (w 0x10e1a5822e806b 0x10c003804700e5 0x11e00280010542 0x11c3d880310081) (w 0xa8401a80490086 0xe400080250016 0x1b42012c007000a 0x77c15283dd0a1e)) (q (w 0x140008007036e 0x1401c80250063 0x60c489807a804b 0x1e5426f84d301ee) (w 0xe0412b802f0142 0x3cc0de8001000e 0x13ec1f9402f800a 0x10e45585c2806b))) (q (q (w 0x964025c4b300d5 0x1040218111133e 0x14000800d0087 0xb3c22e81b480a3) (w 0x31448882a9055e 0x3cc0de80510322 0x1c0028001004a 0x14400f84cc80a3)) (q (w 0x14000800d005e 0x137c2f8401f804a 0x64403b85fb030a 0x132416e82af004e) (w 0x7c09680130952 0x1c002802501e6 0x444457814c803f 0x4006801f0f4e)))))))) (q (q (q (q (q (w 0x204a006c041000a 0x3600f800d0026 0x138426a80f50c15 0x8941398ba30afe) (w 0xe041ff82370326 0x2c0028001000e 0x21dc4be87cc8027 0xacc1fa84e30292)) (q (w 0x2cbc00e809b170a 0x180c5fe84f90896 0xa8c48d85b7038e 0x64c0168041000e) (w 0x40f4823519b2 0x13ec00d401f800a 0x211200dc0050002 0x146058802f90ee))) (q (q (w 0x140008045003e 0x34009800b0082 0x1244020401f804a 0x91c133828b00fa) (w 0x13ec1cf87850c96 0x2a82029c0050002 0x139415785070896 0x6cc0ad80c880bf)) (q (w 0x1d4062894500be 0xa8c01280430322 0x14c26680050002 0x34009800b003e) (w 0x25c32b401f804a 0xa6c4d5816b02a6 0x7452d87511326 0x64c00d86f70a16)))) (q (q (q (w 0x1040028001008a 0x1f54408800b049a 0x205c3df880b0eca 0x7c012800d0026) (w 0x4e020801f00fe 0xfd428d806309c5 0x9d415782d5034e 0x1224089819305f2)) (q (w 0x1400080070696 0x18c02f84e28037 0x290c0f583fb0136 0x3041bd8bcf13ce) (w 0xa8c56f85b304be 0x1400080ab0a9e 0x83a00fc021000e 0x44400b82030656))) (q (q (w 0x13ac00280010706 0x5e00e80b10a0e 0x12c400b89a30de1 0x7c01387b10956) (w 0x4024824d0082 0x1c00d8021000a 0x4c006800b004a 0x141c01f8d6c802f)) (q (w 0x7e0c884e5055e 0x52403e892f0301 0x1ec400f89b1133e 0x64403a82a1008e) (w 0x40248041002e 0x94003801b000a 0x5e009800d0016 0x204c4d580470ded))))) (q (q (q (w 0x6c00b87a70222 0x3400580130092 0x1040028001000e 0x13ec322400b804a) (w 0xbc52d87be801b 0xf042d2800d003a 0xf9c148820b07be 0x9d4117850f0162)) (q (w 0xd1c4d38015191e 0x6dc0208007005a 0xc4002800103be 0x34021807e801b) (w 0x2c01880250082 0x12a44d987b0801b 0xe2456c8023079e 0x77c0068479091e))) (w 0x1400080070016 0xb8082 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,513466988207816726),(2,152),(3,115),(5,1892538),(7,9187451429042950692919),(8,9187320818050781462583),(10,132503433502889),(12,1491030),(14,2064508),(21,9335137998561346723954),(25,1117024661466955932),(26,139100368904306),(27,6899870508621059113074),(28,102265051619472),(29,435807790716356108556700885127),(32,1523798),(37,66526963752982),(38,124257096065138),(39,1966227),(40,1117024658647687255),(42,15052993577442018517068),(43,4888630223119926755719183608889441),(44,616550663192622989585234452502),(45,842266599142613106),(46,66524815892497),(53,53332220239894),(55,824258247879999602),(56,126449743486998),(63,136351656443991),(67,37783138171019262444625990),(78,8707696463841137360961),(79,1049437680969285774),(81,6715263417807977242678),(82,1058442131310518414),(83,12483526800),(84,100609676501021),(86,842269349196734606),(87,8892118868577462444070),(88,16107307089),(92,12550774806),(93,138550948626493),(95,8892154899028581384330),(97,8670807484237389152279),(103,4362559517),(106,36574212297355938035589142),(107,9187564043224904753297),(116,1121528809708986449),(117,37480390175749196260900892),(118,90552084668683745398804627072963817788902360465096710),(126,74961886858875548511518742),(131,10469916736),(147,1139543212648169641),(150,1121515066619011186),(151,15435751459),(153,1139543212648005808),(155,119303521886230),(174,8671005642625155195053),(179,100065222246415),(180,299612320694526914469523030050),(183,810742502202146832),(199,6494042076319836364822),(204,124258908258418),(205,75264118593023824991363161),(206,4868360197752149856639713704886411),(209,91819019944070),(210,94018043199622),(212,124804368777350),(215,70729023460508926341406892),(216,92918531571846),(217,95117554827398),(223,119311240405195),(232,828762948696744074),(252,9187577558970112614550),(253,842273745968218226),(254,15089837520495373991959),(255,1085496715094909101),(256,1058456975187476648),(271,1058457524204880006),(274,9003029023752843591794),(276,1842004685469474822),(300,136349106503695),(316,139103992946861),(317,1139547610090717298),(318,100617461899411),(347,129758144094347),(356,100617462112370),(361,102816619585650),(362,100617327632498),(366,136903761952921),(369,6510190606),(370,34457595853724774448676870),(377,76171477031510404481728626),(378,98968060395688),(379,1116992772810154000),(381,136905640812658),(392,102816284008587),(403,139104664068210),(416,136354877718608),(438,134154512908402),(452,1121523314097250473),(453,842271545871089778),(470,1139547610761724018),(482,98967590625448),(489,1058442131310518411),(494,96218610016391),(499,134705409581170),(502,6442901527),(505,1139531664151781490),(508,76473745650164369412382834),(514,824258249356419210),(518,9335137971074227364009),(531,1035927976699158551),(555,1035927975759634514),(557,14161174642),(566,1522279351851835410),(588,1121496924341788841),(605,1017928977057505394),(616,819754099772031030),(648,139104060350578),(649,76473450479735696176791666),(650,15705358563),(651,1121515066753458290),(653,828762947287474310),(657,8121000024),(675,1121520564580032626),(688,1080992019110232232),(692,544992186270933014),(695,68311208710241123220471862),(705,846779544618819698),(710,9150670557827942449320),(741,8338874179505261527154),(743,1121520564311597170),(744,1139547609419415666),(746,1139534962821079154),(754,842273747041992818),(758,124257364779122),(760,115461405974642),(781,100065222246422),(782,8744810635517526138919),(874,16644964441),(930,1058442681200550027),(935,9298240006262598221958),(938,819735405792378934),(970,129207784300683),(1038,1035926881885814886),(1064,37480390175748646505087004),(1076,828762948495417479),(1081,9150670557278186627245),(1083,66526963753040),(1109,136351656386614),(1111,136351656443961),(1112,1121496924475826326),(1138,842269899086766219),(1139,72846414644858892733243558),(1157,1085463728604979342),(1163,1139543212648112304),(1186,1040428282691068039),(1225,213009),(1234,1171478),(1235,100616656593031),(1237,180241),(1241,48384350666807),(1257,56630755123282),(1274,1139547061341741273),(1284,9335169526511208620205),(1305,11878801468),(1312,12684107824),(1347,842269349196734603),(1356,63475173277808086433841299),(1364,12415672380),(1380,1139539913106366621),(1385,990902974602207254),(1388,1121523315305160857),(1431,114912589840528),(1442,1135039063399309484),(1443,1085494517749383337),(1456,56630687957006),(1466,56630687907854),(1474,824256600088977543),(1478,102816283992218),(1489,1139539913509036205),(1492,1139543212648366256),(1585,124806650757288),(1608,842269899086971035),(1613,824254950418882710),(1623,98967590600800),(1652,8120967241),(1679,132506923409578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082154 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x134c1488a410c91 0x21a40d4836d0e8a 0x9f416485d5064e 0x1400080070686) (w 0x80426e8198801b 0x4e0038c6305ea 0x192c0e882690139 0x2640d484d505aa)) (q (w 0x166405283d30b02 0x3400982371746 0x40038039020e 0x2b24009400d800a) (w 0x1c00684fb07e6 0x1d140d28288801b 0x5e0028001054a 0x21dc00dc9ab0e09))) (q (q (w 0x6e259801a803f 0xc407402195a6 0x13ec01080238eca 0x45410f8017014e) (w 0x326c4d381db01f6 0x140008007001a 0x2fa006c00b0082 0x9643982a90e8a)) (q (w 0x42028a330e89 0x2aa40e84027800a 0xf4c04c82f305aa 0x2ec0138013014a) (w 0x140008039020e 0x1c2013c007001a 0x2c020801b8036 0x1403780fb0046)))) (q (q (q (w 0x8e003800b0082 0x21dc24e8259088d 0x204a00fc01f0a12 0x8c009887300a2) (w 0x2c02080050002 0x10440ce87448047 0xd0c20288690a36 0x2a62016c0050002)) (q (w 0x116c16a811502b6 0xa841e9803b05e6 0x644012802d0026 0x1400080270046) (w 0x8e003800d0016 0xadc4098b450041 0x4543a7821f002e 0x269c00a81db01f6))) (q (q (w 0x3401181b71936 0x3602080050002 0xa40b981770281 0x27c289809b09c6) (w 0x2ea409982b7165e 0x10342c88127122e 0x1400089f5054e 0x13ec1f98ac90026)) (q (w 0x30a00ac007014e 0x13c10f40178222 0x10400380170042 0x26941474023801a) (w 0x77426e85cb0af6 0x5c01180210012 0x3402080050002 0x13ec1f98ac90026))))) (q (q (q (q (w 0x2600a8007014e 0x2437b80171355 0x260068041000e 0x400385910055) (w 0x9e40ae4015800a 0xca010c0050002 0x8e0068009002a 0x840038013006a)) (q (w 0x51a012c00b001a 0xa34063820d037e 0x1c288818d00fa 0x64401e8001054a) (w 0x15d41124027800a 0x9a014c0070c7e 0x138c0148041002e 0x3c40c8817f08b6))) (q (q (w 0xa943a281b102b6 0x400483dd000e 0x940dc84fb000a 0x3f2004c023001a) (w 0x1c011c04b0ef6 0x5c013c041004b 0x340058041000e 0xd940e982288053)) (q (w 0x11b40c783150d6e 0x129c15d8291095a 0xf5418983af01aa 0x1e9c457837f002e) (w 0x1d943df880f102e 0x2400e80290faa 0x140008007001a 0xeb2004c00b0082)))) (q (q (q (w 0x174426482dd0b2e 0xa006c007000a 0x1c4d586fd0dce 0x1582014c00b0082) (w 0xb7412186231a3e 0x145c20282fb0992 0xd2c00080070372 0xb540e8402b800a)) (q (w 0x21a400383d30366 0xa9424c402d800a 0x4015802d0026 0x1e52016c0050696) (w 0x7fc0d181f907ce 0x22c4192801305aa 0xd2c43480071936 0xa2017c0050002))) (q (q (w 0xac016802f01f6 0x4a014c0090016 0x84006834f069a 0x66c038400d800a) (w 0x2c00480050027 0x1c0208029002e 0x203c00b80028013 0x1c01480090eca)) (q (w 0x72004c00b0082 0xf542598a09010e 0x1bf437c870502de 0x14000800708a6) (w 0x2c020801f0162 0x6c07d8c9b00de 0x1040028001000e 0x79c02b40178016)))))) (q (q (q (q (q (w 0xa84225883311ce 0x14000881d0682 0x240038515009a 0x1874057401b8016) (w 0x10415481af0b1a 0x1bc00d86d5003f 0x9c07d8c9b000e 0x40058009002e)) (q (w 0x2a40754021800a 0x1f7c3e4847b010e 0x274c2918ce9089a 0x8442285090a0a) (w 0x6c02083d5003e 0x3ec64d800700de 0x40058009004e 0x3b200bc017000a))) (q (q (w 0x554057841708a2 0x1744098b7516c2 0x413880851326 0x43c40b880b000a) (w 0x1d94003880f0006 0x7c409401b849a 0x1bc657801b0dee 0x203c00180fb1936)) (q (w 0x5c3ea87650f7e 0xc1c02080050002 0x5e003800b0012 0x21c674844d10a1) (w 0x33c284850508ae 0x1e7c45587b507aa 0x44421387a10f52 0x2c02080070046)))) (q (q (q (w 0x5c020807f002e 0x13402b8832802f 0x1c00580090a2a 0x400b834b10d2) (w 0x12a4043401b800a 0xfe42a2801d0c4e 0x14dc05785350a3a 0x22c419282f5038a)) (q (w 0xf5400180fb1936 0x104000812f0036 0x14542e780050696 0x5c0058009000e) (w 0x71405788128037 0x3ec64d8325195e 0x6c3b2880f0006 0x4003834b0b9e))) (q (q (w 0x2428a8041000a 0x21a00dc0170016 0x127c4d9801f8f52 0x119413d801d00e2) (w 0x1c002819b08ae 0x2400d85150082 0xa004c0170016 0x1d9440787a707da)) (q (w 0x1c00d80090007 0x1792004c00b0082 0x6a40d284bb09be 0x58c0fd400b800e) (w 0xc445c2800b022a 0x14000800705a6 0x71448588448017 0x22ac259870505ca))))) (q (q (q (q (w 0x1ac4d5807d0122 0x140008007031a 0x24005801906ae 0xdc2f883c4802f) (w 0x116c0b1805b0b06 0x16e42b787550a72 0xaa44728b47128a 0x5a4225845305ee)) (q (w 0x22ac3da87b10a12 0x5c08887a10ea6 0x14b40028001000e 0x1fc004800b0032) (w 0x5e004800b0032 0x64002800f0001 0x6e09b800f8016 0x2400580190c36))) (q (q (w 0xe2c5c64021802e 0x2b415080991922 0x40038233150e 0x2b642684023800a) (w 0x9e0038005025a 0x64011806b0952 0x64010801b0016 0x6e00b80090016)) (q (w 0xb8c28481fd00a9 0x1ea4376816708a6 0x1ec2010c1110ea6 0x8c01382dd01ae) (w 0x400d81110042 0x240058019000a 0xe2402c401b802e 0x4405c84a9079e)))) (q (q (q (w 0x6c3d383ed001e 0x140008007002e 0x3e004800b0032 0x4600585690031) (w 0x21c01080150039 0x1ea400c80070f62 0x1eb41ea80111156 0x4600580190f6a)) (q (w 0xa941ee88e50add 0x4428a85ed09a2 0x1c3d680a30046 0x2c00c80050002) (w 0x92000c00f0012 0x640008111001e 0x6403f80090016 0x72000c0090016))) (q (q (w 0x64003800d003e 0x3a4268400d8016 0x14542a385090f62 0x66c051800d0046) (w 0x1c00287ad07aa 0x24005800f0032 0x444009400d8002 0x640038005001a)) (w 0x4004800b001e 0x64003800f0006 0x90016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082154 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4119 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u18 Z974 18),(R u98 Z1839 98),Z3007⟩,⟨(R u39 Z307 39),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3506⟩,⟨(R u15 Z518 15),(R u82 Z1332 82),Z2446,(R Z3914 u56 56)⟩,⟨Z721,Z1507,(R (R Z2750 u119 119) u125 125),Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4145 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z352 u79 79) u103 103),Z1211,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3632⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1547 u96 96),Z2795,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1064,(R u39 Z1971 39),Z3222⟩,⟨Z401,Z1259,Z2240,Z3773⟩,⟨Z614,Z1418,(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),Z2922,Z4057⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1109 82),(R (R Z2061 u103 103) u112 112),Z3357⟩,⟨(R u65 Z446 65),Z1287,(R u111 (R u109 Z2317 109) 111),Z3868⟩,⟨(R u109 Z654 109),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2696,(R Z3995 u107 107)⟩,⟨Z951,(R u34 Z1800 34),Z2969,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u39 Z1855 39),Z3016⟩,⟨(R u15 Z314 15),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3525⟩,⟨(R u15 Z525 15),Z1343,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3918⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1513,Z2761,Z4020⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R u98 Z1937 98),(R Z3123 u128 128)⟩,⟨(R (R Z377 u16 16) u136 136),Z1218,Z2223,Z3639⟩,⟨Z595,Z1394,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1552 u96 96),Z2805,Z4042⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4165,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1072,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3226 u125 125) u128 128)⟩,⟨Z405,Z1265,Z2269,Z3799⟩,⟨Z618,Z1429,Z2656,Z3958⟩,⟨Z924,(R u98 Z1740 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4061 u56 56)⟩⟩,⟨⟨Z244,(R u82 Z1119 82),Z2080,Z3445⟩,⟨(R u65 Z452 65),(R u18 Z1302 18),Z2342,Z3899⟩,⟨Z671,Z1478,Z2706,Z4002⟩,⟨Z961,(R u34 Z1811 34),Z2981,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u109 Z1898 109),Z3087⟩,⟨(R u39 (R u15 Z318 15) 39),Z1182,(R u98 Z2158 98),Z3553⟩,⟨(R u15 Z531 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2512,Z3923⟩,⟨Z814,Z1525,Z2781,Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,(R u98 Z1944 98),Z3196⟩,⟨Z383,(R Z1234 u96 96),Z2228,Z3697⟩,⟨Z604,Z1401,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3943⟩,⟨(R u82 Z901 82),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2906 u119 119) u128 128),(R Z4046 u56 56)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1081 18),(R u39 Z2018 39),Z3318⟩,⟨(R u1 Z421 1),Z1273,(R (R Z2274 u107 107) u112 112),Z3813⟩,⟨Z624,(R Z1441 u96 96),Z2679,Z3982⟩,⟨Z936,(R u39 Z1751 39),Z2958,(R Z4065 u96 96)⟩⟩,⟨⟨Z282,Z1129,(R u109 Z2097 109),Z3491⟩,⟨Z486,(R Z1311 u154 154),(R Z2354 u45 45),(R Z3903 u96 96)⟩,⟨Z698,(R (R Z1496 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4006⟩,⟨Z965,(R Z1824 u164 164),Z2992,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4140 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z332,Z1196,Z2166,Z3585⟩,⟨(R (R Z560 u79 79) u107 107),Z1369,(R Z2539 u97 97),(R Z3929 u107 107)⟩,⟨Z830,Z1535,Z2788,Z4031⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4157,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1057,Z1955,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z394,Z1242,Z2232,Z3745⟩,⟨Z609,Z1407,Z2624,Z3947⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1094 18),Z2053,Z3325⟩,⟨(R u65 Z437 65),Z1282,(R u109 Z2307 109),Z3848⟩,⟨Z650,Z1452,Z2690,Z3986⟩,⟨Z941,(R u39 Z1765 39),(R (R Z2964 u123 123) u125 125),(R Z4072 u96 96)⟩⟩,⟨⟨Z293,(R (R Z1150 u31 31) u151 151),(R u34 Z2119 34),Z3498⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u109 Z2364 109),Z3910⟩,⟨Z713,Z1501,Z2736,Z4012⟩,⟨Z970,(R u98 Z1829 98),Z2998,(R (R Z4115 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4120 u56 56) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z981 18),(R u98 Z1841 98),Z3010⟩,⟨(R u15 Z308 15),Z1156,(R u34 Z2132 34),Z3517⟩,⟨(R u15 Z519 15),(R u82 Z1334 82),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3915⟩,⟨Z722,Z1509,(R Z2751 u125 125),Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4146 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u34 Z1923 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z353,Z1212,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3633⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1548 u96 96),Z2799,Z4036⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4162 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3223⟩,⟨Z402,Z1260,Z2241,Z3774⟩,⟨Z615,Z1423,(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4058⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1113 82),(R (R Z2062 u103 103) u112 112),Z3359⟩,⟨(R u65 Z447 65),Z1288,(R (R u109 Z2327 109) u125 125),Z3895⟩,⟨(R u109 Z663 109),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2697,(R Z3996 u107 107)⟩,⟨Z952,(R u34 Z1801 34),Z2971,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4133 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R u39 Z1868 39),Z3017⟩,⟨(R u39 (R u15 Z315 15) 39),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3545⟩,⟨Z528,Z1344,Z2488,Z3920⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1514,Z2762,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R u98 Z1938 98),Z3177⟩,⟨(R (R Z378 u16 16) u136 136),Z1224,Z2224,Z3641⟩,⟨Z597,Z1395,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨(R u18 Z891 18),Z1617,Z2897,Z4043⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4166,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z2011,(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,Z1267,(R (R Z2270 u107 107) u112 112),Z3800⟩,⟨(R u15 Z619 15),Z1430,(R Z2670 u56 56),Z3959⟩,⟨Z926,(R u98 Z1742 98),Z2946,Z4062⟩⟩,⟨⟨Z247,(R u82 Z1120 82),(R Z2086 u45 45),Z3449⟩,⟨Z455,(R u18 Z1303 18),Z2343,Z3900⟩,⟨Z681,Z1479,Z2707,Z4003⟩,⟨Z962,(R u34 Z1812 34),Z2989,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4137 u56 56) u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R (R Z1901 u97 97) u103 103),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z319 39),Z1184,(R u98 Z2160 98),Z3560⟩,⟨Z536,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2525,Z3924⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1532,Z2782,Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4154 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1948 98),Z3197⟩,⟨Z384,Z1235,Z2229,Z3703⟩,⟨Z605,Z1403,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3944⟩,⟨(R u82 Z902 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2907 u119 119) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1087 18),(R u39 Z2020 39),Z3319⟩,⟨(R u1 Z423 1),Z1274,(R u111 (R u109 Z2303 109) 111),Z3817⟩,⟨(R u15 Z630 15),(R Z1442 u96 96),Z2680,Z3983⟩,⟨Z937,(R u39 Z1752 39),(R (R Z2959 u123 123) u125 125),(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨Z283,Z1130,(R u109 Z2109 109),Z3493⟩,⟨Z497,(R u82 Z1316 82),(R u109 Z2361 109),Z3904⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4009 u56 56)⟩,⟨Z966,(R u98 Z1826 98),Z2994,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4141,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u34 Z1911 34),Z3111⟩,⟨(R (R Z348 u79 79) u103 103),Z1199,Z2174,Z3587⟩,⟨(R (R Z564 u79 79) u107 107),Z1370,Z2541,(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1536,Z2789,Z4032⟩⟩,⟨⟨⟨Z172,(R Z4158 u56 56),Z172,Z172⟩,Z1058,(R u39 Z1959 39),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z395,Z1247,Z2233,Z3747⟩,⟨Z610,Z1411,(R (R Z2641 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),Z4051⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1103 82),Z2056,Z3327⟩,⟨(R u65 Z440 65),Z1283,(R u109 Z2309 109),Z3849⟩,⟨(R u109 Z651 109),Z1453,Z2691,(R Z3987 u96 96)⟩,⟨Z948,Z1782,Z2965,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2122 34),Z3500⟩,⟨Z512,(R u82 Z1325 82),(R u109 Z2365 109),Z3911⟩,⟨Z718,Z1502,Z2745,Z4013⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z3001,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4121 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),Z1850,Z3013⟩,⟨(R u39 (R u15 Z309 15) 39),Z1167,(R u34 Z2134 34),Z3521⟩,⟨Z522,Z1337,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3916⟩,⟨Z723,Z1510,(R (R Z2752 u119 119) u125 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z374 u16 16) u136 136),Z1214,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3635⟩,⟨Z592,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3936 u56 56)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1549 u96 96),Z2802,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4163 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z3224 u125 125) u128 128)⟩,⟨Z403,Z1262,Z2242,Z3793⟩,⟨Z616,Z1424,Z2647,Z3956⟩,⟨Z917,(R u98 Z1737 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1114 82),Z2064,Z3417⟩,⟨(R u65 Z449 65),(R u18 Z1290 18),Z2329,Z3896⟩,⟨(R u109 Z664 109),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2699,(R Z3999 u112 112)⟩,⟨Z953,(R u34 Z1802 34),Z2972,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R Z1877 u45 45),Z3071⟩,⟨(R u39 Z316 39),(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3546⟩,⟨(R u15 Z529 15),Z1349,Z2499,Z3921⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1515,(R Z2776 u56 56),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1044,(R u98 Z1942 98),Z3194⟩,⟨(R (R Z379 u16 16) u136 136),Z1227,Z2226,Z3665⟩,⟨Z598,Z1399,Z2594,Z3941⟩,⟨(R u18 Z894 18),(R (R (R Z1627 u16 16) u31 31) u160 160),Z2898,Z4044⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,(R u39 Z2013 39),(R Z3229 u128 128)⟩,⟨(R u1 Z411 1),Z1268,(R (R Z2271 u107 107) u112 112),Z3810⟩,⟨(R u15 Z620 15),Z1436,(R Z2673 u56 56),Z3960⟩,⟨Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2947,Z4063⟩⟩,⟨⟨Z275,(R u82 Z1121 82),(R Z2089 u45 45),Z3488⟩,⟨Z469,(R u18 Z1305 18),Z2344,Z3901⟩,⟨(R (R Z694 u16 16) u142 142),Z1490,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4004⟩,⟨Z963,(R u34 Z1813 34),Z2990,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4138 u112 112),Z88,Z88⟩,(R u82 Z1009 82),Z1905,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1187,(R u98 Z2161 98),Z3561⟩,⟨Z541,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2537 u97 97),(R Z3925 u96 96)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1533,Z2783,Z4029⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1052,(R u98 Z1949 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z386,Z1236,Z2230,Z3704⟩,⟨Z606,Z1404,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3945⟩,⟨(R u82 Z903 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2908 u119 119),Z4048⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1088 18),Z2026,Z3321⟩,⟨(R u1 Z424 1),Z1277,(R u111 (R u109 Z2304 109) 111),Z3823⟩,⟨(R u15 Z632 15),(R Z1446 u96 96),Z2681,Z3984⟩,⟨Z938,(R u39 Z1763 39),(R (R Z2960 u123 123) u125 125),(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z287,Z1132,(R (R Z2114 u97 97) u107 107),Z3495⟩,⟨Z498,(R u82 Z1319 82),(R u109 Z2362 109),(R Z3907 u107 107)⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),Z2732,(R Z4010 u56 56)⟩,⟨Z967,(R u98 Z1827 98),Z2995,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u34 Z1916 34),Z3112⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1205 u56 56),Z2179,Z3602⟩,⟨Z565,Z1381,(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z1545,Z2793,Z4033⟩⟩,⟨⟨⟨Z184,Z4159,Z184,Z184⟩,Z1059,(R u39 Z1962 39),Z3220⟩,⟨Z399,Z1248,Z2235,Z3756⟩,⟨Z612,Z1412,(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1107 82),(R (R Z2058 u103 103) u112 112),Z3328⟩,⟨(R u65 Z441 65),Z1285,(R u111 (R u109 Z2313 109) 111),Z3854⟩,⟨Z652,Z1455,Z2692,(R Z3988 u96 96)⟩,⟨Z949,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2966,(R Z4074 u96 96)⟩⟩,⟨⟨Z300,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3503⟩,⟨(R u15 Z513 15),(R u82 Z1329 82),Z2374,Z3912⟩,⟨Z719,Z1503,(R (R Z2747 u119 119) u125 125),Z4014⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z3003,(R Z4117 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4122 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z1852,Z3015⟩,⟨(R u39 Z310 39),(R Z1176 u95 95),(R u98 Z2145 98),Z3524⟩,⟨(R u15 Z524 15),Z1341,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3917⟩,⟨(R u15 Z735 15),Z1512,Z2753,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z375 u16 16) u136 136),Z1215,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3637⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1550 u96 96),Z2804,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4164 u56 56),Z194,Z194⟩,Z1070,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3225 u125 125) u128 128)⟩,⟨Z404,Z1264,Z2265,Z3794⟩,⟨Z617,Z1428,Z2655,(R Z3957 u56 56)⟩,⟨Z922,(R u98 Z1739 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1115 82),Z2067,Z3428⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),Z2341,Z3898⟩,⟨(R Z665 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2700,(R Z4000 u112 112)⟩,⟨Z960,(R u34 Z1810 34),Z2978,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u109 Z1886 109),Z3086⟩,⟨(R u15 Z317 15),(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3547⟩,⟨(R u15 Z530 15),Z1355,Z2511,Z3922⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1516,(R Z2779 u56 56),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,(R u98 Z1943 98),Z3195⟩,⟨Z380,(R Z1229 u96 96),Z2227,Z3670⟩,⟨Z603,Z1400,Z2598,Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2904,Z4045⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1077 18),(R u39 Z2016 39),Z3317⟩,⟨(R u1 Z417 1),Z1271,(R (R Z2272 u107 107) u112 112),Z3811⟩,⟨(R u15 Z621 15),Z1440,Z2678,Z3981⟩,⟨Z935,Z1746,Z2948,Z4064⟩⟩,⟨⟨Z276,Z1126,(R u109 Z2096 109),Z3489⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),Z2345,Z3902⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1495 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4005⟩,⟨Z964,(R u34 Z1814 34),Z2991,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4139 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z329,Z1190,(R u98 Z2163 98),Z3582⟩,⟨Z546,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2538 u97 97),Z3926⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1534,Z2787,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4156,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1053,(R u98 Z1950 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z388,Z1241,Z2231,Z3706⟩,⟨Z607,Z1406,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3946 u96 96)⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1089 18),Z2029,Z3323⟩,⟨(R u1 Z426 1),Z1280,(R u111 (R u109 Z2306 109) 111),Z3842⟩,⟨(R Z643 u45 45),Z1447,Z2682,Z3985⟩,⟨Z940,(R u39 Z1764 39),(R (R Z2961 u123 123) u125 125),(R Z4071 u96 96)⟩⟩,⟨⟨Z288,Z1135,Z2117,Z3496⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R u109 Z2363 109),(R Z3909 u112 112)⟩,⟨Z703,Z1500,Z2733,Z4011⟩,⟨Z969,(R u98 Z1828 98),Z2997,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u34 Z1918 34),Z3113⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1208 u56 56),Z2185,Z3613⟩,⟨(R (R Z587 u16 16) u140 140),(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),Z1546,Z2794,Z4034⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,Z1063,(R u39 Z1965 39),Z3221⟩,⟨Z400,Z1251,Z2236,Z3765⟩,⟨Z613,Z1413,(R Z2643 u119 119),Z3953⟩,⟨(R u82 Z912 82),(R u34 (R Z1729 u2 2) 34),Z2921,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),Z3352⟩,⟨(R u65 Z443 65),Z1286,(R u111 (R u109 Z2315 109) 111),Z3866⟩,⟨(R u109 Z653 109),Z1464,Z2693,Z3991⟩,⟨Z950,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2968,(R (R Z4075 u56 56) u96 96)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3505⟩,⟨(R u15 Z517 15),(R u82 Z1331 82),Z2375,Z3913⟩,⟨Z720,Z1504,(R (R Z2748 u119 119) u125 125),Z4015⟩,⟨(R u18 Z973 18),(R u98 Z1838 98),Z3004,(R Z4118 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
