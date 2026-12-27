import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2485004 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417387) (lf 1540279456911376406) (lf 8658034801)) (node (node (lf 3154239495) (lf 136355548954736) (lf 3154239495) (lf 3154239495)) (lf 12282380438) (lf 53332555767837) (lf 3424567)) (node (lf 10330428896601853558792) (lf 118211393151111) (lf 66527500755017) (lf 3178857)) (node (lf 1876137) (lf 8781650092566125297862) (lf 70926084153425) (lf 16643981328))) (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 53332287348821) (lf 3547567)) (node (lf 5570224147) (lf 32439015923739) (lf 1585320401323098192) (lf 3547567)) (node (lf 221203) (lf 14564270279) (lf 9150634525732254580904) (lf 3457393)) (node (lf 100617059377319) (lf 62127843418129) (lf 203417436569682) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 3959840787) (lf 123709622509769) (lf 3375385)) (node (lf 46731190542357) (lf 581699) (lf 126459139874978) (lf 3490127)) (node (lf 10478164998020038606860) (lf 113813212455051) (lf 9224444023324234498218) (lf 3424633)) (node (lf 1384615) (lf 5839167571) (lf 66528305946681) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 128657893703776) (lf 15944059559947) (lf 15944059559947)) (lf 7852171285) (lf 9150593986187843141784) (lf 3309861)) (node (lf 5838921751) (lf 47834058006599) (lf 128108608643271) (lf 3318163)) (node (lf 319523) (lf 14832771277) (lf 8855504637150434525356) (lf 10200743952)) (node (lf 129204361732267) (lf 5973385237) (lf 2056379) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 113261912113206) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 119311441748119) (lf 3162371)) (node (lf 113811198697611) (lf 66524279136309) (lf 15101304989) (lf 3211577)) (node (lf 10268893333) (lf 1035945575462789254) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 1026919682631073954) (lf 8781650092566125265038) (lf 1657395039200706640) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 1974447) (lf 53332287348761) (lf 3457291)) (node (lf 82814444134824463330082835) (lf 1414162721943142426) (lf 123710025212121) (lf 3293509)) (node (lf 3959644179) (lf 15638077641) (lf 58830516477995) (lf 3359091)) (node (lf 127005875364007) (lf 62128917192721) (lf 2007157) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 136903762043033) (lf 3391773)) (node (lf 954862087519248530) (lf 630857) (lf 893029) (lf 3359063)) (node (lf 1812127759) (lf 1679437) (lf 1941613) (lf 3219847)) (node (lf 1400875) (lf 5839151123) (lf 13872528070710125199448) (lf 12482723875))) (node (node (node (lf 112711552966797) (lf 15436914790) (lf 112711552966797) (lf 112711552966797)) (lf 134152566751380) (lf 6241738779) (lf 3309863)) (node (lf 100615582834823) (lf 47834057990151) (lf 127008828350631) (lf 3490145)) (node (lf 1368227) (lf 8707854109071898132620) (lf 16175194287) (lf 11677319184)) (node (lf 129205167055019) (lf 14832804051) (lf 16846266589) (lf 16643981347)))) (node (node (node (node (lf 2617319431) (lf 15369420854) (lf 2617319431) (lf 2617319431)) (lf 166029410222094) (lf 118211661586583) (lf 3260675)) (node (lf 1224988445433233416) (lf 66524279119897) (lf 15101321431) (lf 3473723)) (node (lf 1269787) (lf 7047028807) (lf 132506789404873) (lf 3539307)) (node (lf 56628540153895) (lf 44535523155985) (lf 16175194345) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 53332287332377) (lf 3490065)) (node (lf 10403111059) (lf 137451504287914) (lf 123709890961617) (lf 3342663)) (node (lf 102265051635858) (lf 5302231115) (lf 1630361895557480490) (lf 3506547)) (node (lf 8486285992611741450374) (lf 123709085573321) (lf 16712114389) (lf 117658213859356))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 837769598262853778) (lf 136904298930377) (lf 3440927)) (node (lf 1677910023) (lf 1679561) (lf 1941733) (lf 3490135)) (node (lf 19193348110) (lf 5167996941) (lf 13429734148748914294828) (lf 3408255)) (node (lf 58827831877675) (lf 14228807826) (lf 13872528070709319761976) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 16108003440) (lf 25839664226315) (lf 25839664226315)) (lf 30239992635415) (lf 190221686226970) (lf 3359023)) (node (lf 118209782145159) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 3309923)) (node (lf 827433) (lf 43435743043599) (lf 16040911055) (lf 13825064976)) (node (lf 8633913991695816810658) (lf 14564368533) (lf 16779215068) (lf 11677491246)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 16040452267) (lf 972895731106496662) (lf 3416479)) (node (lf 1204243) (lf 11511308765289616048152) (lf 1843297) (lf 3244349)) (node (lf 237595) (lf 5436416009) (lf 136905372803273) (lf 3342701)) (node (lf 56628540137479) (lf 53331750412305) (lf 16175145169) (lf 15369175064))) (node (node (node (lf 9740205152083657170950) (lf 16107044931) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3557187603) (lf 66526963769369) (lf 3490067)) (node (lf 14161240211) (lf 33539064504349) (lf 1013431976714764496) (lf 3359055)) (node (lf 51131384569869) (lf 5302214667) (lf 130307900137643) (lf 3309941)) (node (lf 3825541159) (lf 132506252353737) (lf 2039929) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 9150593986187843240136) (lf 3178789)) (node (lf 3691175955) (lf 1876173) (lf 1612345848116297798) (lf 3440987)) (node (lf 1843357) (lf 14027432139) (lf 15906726061) (lf 3539327)) (node (lf 58827831861259) (lf 6241820755) (lf 16712106200) (lf 15033720928))) (node (node (node (lf 5301739535) (lf 131956831289446) (lf 5301739535) (lf 5301739535)) (lf 1396146124410372118) (lf 6510321741) (lf 3506479)) (node (lf 1253401) (lf 127007486189767) (lf 1908841) (lf 3424615)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 1974385) (lf 1875984)) (node (lf 4094009387) (lf 48934106587159) (lf 2056431) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 1540278906820018198) (lf 8658034785)) (node (lf 5301723143) (lf 12282282134) (lf 53332555702301) (lf 3473719)) (node (lf 10330573011789929414664) (lf 127008023044231) (lf 66527500754985) (lf 3211625)) (node (lf 1482925) (lf 8191291231262545068174) (lf 13577380161132188991568) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 12483076154) (lf 11208302727) (lf 11208302727)) (lf 16174669997) (lf 48934106603545) (lf 3383707)) (node (lf 3422773267) (lf 1414163272303001642) (lf 1585337444088905816) (lf 3178821)) (node (lf 3959644171) (lf 15638012103) (lf 9150666052578913616040) (lf 3482023)) (node (lf 100616656707719) (lf 62128917192777) (lf 203417436569650) (lf 10469269532))) (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 136904298930391) (lf 3424537)) (node (lf 10182981059645553156114) (lf 614467) (lf 128658163130530) (lf 3539279)) (node (lf 14832345243) (lf 129206509461643) (lf 9224444023324234301610) (lf 3449251)) (node (lf 15637749927) (lf 5839167571) (lf 70926621024345) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 12148170901) (lf 9150593986187708924056) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 56630151028807) (lf 128108608643239) (lf 3375457)) (node (lf 352291) (lf 15906513101) (lf 16175194347) (lf 10469212176)) (node (lf 102815948431499) (lf 7852499029) (lf 16846250171) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (lf 25841409253391) (lf 122610110881991) (lf 3187075)) (node (lf 113811198697607) (lf 31339772715033) (lf 14832803997) (lf 3277113)) (node (lf 14563877015) (lf 1646665) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 1368103) (lf 8781650092016033906830) (lf 1657395039200673872) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 1974445) (lf 66526426882121) (lf 3244301)) (node (lf 10134659219) (lf 102816351084699) (lf 15101321437) (lf 3342661)) (node (lf 3959644171) (lf 15638143177) (lf 1630362445917470794) (lf 3391859)) (node (lf 127005875298439) (lf 101553901350691461298487368) (lf 8121131093) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 136353267253326) (lf 5033517067) (lf 5033517067)) (lf 837769598330101922) (lf 136904298930389) (lf 3522845)) (node (lf 1237015) (lf 827465) (lf 958565) (lf 3408215)) (node (lf 157231907782670) (lf 5436448843) (lf 62129722712141) (lf 3416479)) (node (lf 32438747504683) (lf 679955) (lf 13872528070710125199416) (lf 12483584058))) (node (node (node (lf 112161729912970) (lf 15704342629) (lf 112161729912970) (lf 112161729912970)) (lf 1499191) (lf 5570650139) (lf 3162411)) (node (lf 118207768879239) (lf 56630151012359) (lf 131407143297191) (lf 3514795)) (node (lf 1400995) (lf 1695823) (lf 16040943847) (lf 12214255632)) (node (lf 129204361715851) (lf 16443416787) (lf 16443613405) (lf 16644333688)))) (node (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 1360112928808026126) (lf 999917878962176198) (lf 3293443)) (node (lf 1225023080250851340) (lf 66524279021593) (lf 15101321423) (lf 3506491)) (node (lf 1946378259) (lf 4899528713) (lf 132506789404841) (lf 3178861)) (node (lf 30239724199943) (lf 53331750412361) (lf 132507057856721) (lf 117657945423896))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (lf 32439284441139) (lf 66526426865689) (lf 3522833)) (node (lf 12013723795) (lf 137451504287898) (lf 15101305049) (lf 3424585)) (node (lf 102265051635850) (lf 58829174317131) (lf 131407546245291) (lf 3539315)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 16712114357) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 123709622395033) (lf 3473695)) (node (lf 3691192343) (lf 1745097) (lf 2007269) (lf 3539287)) (node (lf 19193315342) (lf 6241787981) (lf 16175177963) (lf 3441023)) (node (lf 32438747488267) (lf 14363025554) (lf 136905641238745) (lf 14362001443))) (node (node (node (lf 1140973575) (lf 16643981413) (lf 1140973575) (lf 1140973575)) (lf 1396146674501828646) (lf 190221015138330) (lf 3408175)) (node (lf 819738705199775878) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3342691)) (node (lf 434221) (lf 1504246261309063238) (lf 16040911023) (lf 14362001424)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 16779149532) (lf 113261375242286)))) (node (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 999917878962077846) (lf 3449251)) (node (lf 1812111379) (lf 1531963) (lf 53332555800657) (lf 3277117)) (node (lf 32437539397651) (lf 7047159881) (lf 136905372803241) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 62127843434513) (lf 1085498367919587536) (lf 126454038577176))) (node (node (node (lf 109962438189190) (lf 16643981379) (lf 109962438189190) (lf 109962438189190)) (lf 32439284424723) (lf 123709622509781) (lf 3178773)) (node (lf 14161436819) (lf 33539064438813) (lf 1859683) (lf 3408207)) (node (lf 10478020865789331144716) (lf 7181262859) (lf 138004481728683) (lf 3342709)) (node (lf 2751782921) (lf 1080978823360118984) (lf 70926621122665) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 8265118743802991411352) (lf 3195173)) (node (lf 5838659603) (lf 1876181) (lf 1612345848116297766) (lf 3473755)) (node (lf 1843353) (lf 14832738507) (lf 16175177933) (lf 3277185)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 16712007896) (lf 1335397))) (node (node (node (lf 43433863553039) (lf 136354877866086) (lf 43433863553039) (lf 43433863553039)) (lf 100617327796375) (lf 6510321693) (lf 3522863)) (node (lf 31337759301641) (lf 113812943986823) (lf 66528037642343) (lf 3457383)) (node (lf 1482915) (lf 114912858300615) (lf 70926084186217) (lf 15435874320)) (node (lf 3020251149) (lf 48934106488855) (lf 2056415) (lf 15369355310))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 1417357) (lf 122610110882003) (lf 8657969249)) (node (lf 5301985295) (lf 100617260679318) (lf 15101305045) (lf 3506487)) (node (lf 10330573028832560988180) (lf 963883583378350214) (lf 66528037642313) (lf 3228009)) (node (lf 1876141) (lf 8781587041621250719886) (lf 1657395039200706664) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 15369453626) (lf 13355786375) (lf 13355786375)) (lf 1433769) (lf 53332287348809) (lf 3211529)) (node (lf 5570256915) (lf 1414163272303001626) (lf 1585337444088905808) (lf 3195205)) (node (lf 221195) (lf 13490512009) (lf 1925227) (lf 3506545)) (node (lf 127005875314855) (lf 53331750363153) (lf 203417436438578) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 100617462112403) (lf 136903762043081) (lf 3490073)) (node (lf 954848893111279762) (lf 680003) (lf 827491) (lf 3211601)) (node (lf 14832345237) (lf 113263389532298) (lf 9224435015574619766954) (lf 3539321)) (node (lf 1384585) (lf 696403) (lf 70926621024313) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 136354475212896) (lf 42333143965709) (lf 42333143965709)) (lf 16443154611) (lf 6241804363) (lf 3162407)) (node (lf 100615582834835) (lf 56630687899719) (lf 131407277777063) (lf 3440993)) (node (lf 417827) (lf 15906611405) (lf 16175194343) (lf 286736)) (node (lf 129205167038635) (lf 7852433429) (lf 16846332141) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 166029410254886) (lf 122610110881943) (lf 3195139)) (node (lf 95667109314694) (lf 66524279136297) (lf 14832738461) (lf 3326265)) (node (lf 14563877013) (lf 5436416071) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 30239724216359) (lf 1712209) (lf 132507192107217) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 1974441) (lf 66526426882073) (lf 3244303)) (node (lf 12013707411) (lf 138001260044443) (lf 15101321433) (lf 3162439)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3424627)) (node (lf 6715398561535624495238) (lf 123709085573325) (lf 8121131061) (lf 10469531676))) (node (node (node (lf 80396297311661228071944203) (lf 123159664394326) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 819754100241744018) (lf 123709622493337) (lf 3359007)) (node (lf 1677910035) (lf 827469) (lf 1876195) (lf 3424599)) (node (lf 157231907782670) (lf 6241755211) (lf 62129722712109) (lf 3359103)) (node (lf 25841543503883) (lf 14363033811) (lf 13872528070710125068344) (lf 1335363))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 31339772796967) (lf 190221686292554) (lf 3309867)) (node (lf 118209782161559) (lf 56630687883271) (lf 1071984270166999238) (lf 3539297)) (node (lf 1466531) (lf 44535523139655) (lf 16040943823) (lf 12482723856)) (node (lf 129205167022219) (lf 14832836821) (lf 137455329968348) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 11745452199) (lf 8191327264458147414166) (lf 3326211)) (node (lf 1225023080250851336) (lf 11511025036863824265240) (lf 14967038159) (lf 3522875)) (node (lf 1946378251) (lf 5973352521) (lf 136904835915977) (lf 3244397)) (node (lf 56628540203047) (lf 44535523123217) (lf 16175177961) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 3691421747) (lf 66526963769417) (lf 3391763)) (node (lf 14161207443) (lf 137451504222362) (lf 15101305041) (lf 3162443)) (node (lf 1286173) (lf 7181279307) (lf 130307900334283) (lf 3178869)) (node (lf 8486322024707295297670) (lf 132506252353743) (lf 16443416757) (lf 10469810204))) (node (node (node (lf 11476787339) (lf 128657222615126) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 136904298930329) (lf 3490079)) (node (lf 5838675991) (lf 1876169) (lf 1892455) (lf 3359067)) (node (lf 157231907782670) (lf 7315529805) (lf 132507057873101) (lf 3473791)) (node (lf 58827831894059) (lf 1744981) (lf 136905574121688) (lf 14362632278))) (node (node (node (lf 43431850270727) (lf 16644874360) (lf 43431850270727) (lf 43431850270727)) (lf 1396146674501828630) (lf 1810525) (lf 3440943)) (node (lf 963853893275631750) (lf 98531217821735768159698950) (lf 1071984270166769830) (lf 3359079)) (node (lf 827437) (lf 1504246261309063182) (lf 16040714415) (lf 15033171984)) (node (lf 8633913990596238000266) (lf 16443416725) (lf 16376496348) (lf 117659421818926)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 999917328870719638) (lf 3482023)) (node (lf 1812127763) (lf 33539064487963) (lf 70925010313297) (lf 3309885)) (node (lf 3959660571) (lf 99135754527527676485877768) (lf 136904835670185) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 7852417075) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 3959873587) (lf 136903762043093) (lf 3277077)) (node (lf 15944596496403) (lf 1423171021246464044) (lf 7181492323) (lf 3440975)) (node (lf 10478164980977407000588) (lf 99740291179273090748661770) (lf 138004481532075) (lf 3252619)) (node (lf 7046766631) (lf 1080987069898653896) (lf 70926621122617) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 9150593986187843240088) (lf 3227941)) (node (lf 3691175943) (lf 125358554317000) (lf 1612345848116068390) (lf 3490139)) (node (lf 15033663640) (lf 15906480331) (lf 16175177901) (lf 3309953)) (node (lf 90068884478223274941366282) (lf 5704933397) (lf 136905574121688) (lf 15435874339))) (node (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 100617260679318) (lf 6241820701) (lf 3359031)) (node (lf 48929945346057) (lf 127008023060679) (lf 62129454243913) (lf 3506535)) (node (lf 1417385) (lf 114912858300559) (lf 62129722695761) (lf 15704342544)) (node (lf 7315234859) (lf 1540279456911474758) (lf 1958111) (lf 126455514972206))))) (node (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 1941677) (lf 119311441748167) (lf 1729453183464243296)) (node (lf 81605370723237347941498886) (lf 31339772813337) (lf 15101305037) (lf 3522871)) (node (lf 10330573028832560988168) (lf 1035941177416278150) (lf 66528037642281) (lf 3309929)) (node (lf 1876149) (lf 8781650092566125297806) (lf 1657386792527921232) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 16174669993) (lf 66526963769431) (lf 3391755)) (node (lf 5570453523) (lf 1414163272302936090) (lf 1585337444088873040) (lf 3260741)) (node (lf 483355) (lf 14564335817) (lf 59930565173323) (lf 3539313)) (node (lf 100617059360903) (lf 62127843385361) (lf 203416228479026) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 119311441666201) (lf 3522841)) (node (lf 954862087250813074) (lf 811075) (lf 860261) (lf 3293521)) (node (lf 990878240020267148) (lf 128656552321162) (lf 9224444022773874507946) (lf 3187075)) (node (lf 1908905) (lf 712787) (lf 66527500640313) (lf 12215148598))) (node (node (node (lf 9887797121271134789642) (lf 15435874405) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16443154581) (lf 6241804315) (lf 3211559)) (node (lf 118207768879251) (lf 56630687948871) (lf 128108608413863) (lf 3473761)) (node (lf 811043) (lf 15906480269) (lf 16175194319) (lf 1335312)) (node (lf 102816082649227) (lf 14564368595) (lf 16846332125) (lf 16107462768)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 166029410254862) (lf 119311441649815) (lf 3227907)) (node (lf 44531361882121) (lf 66524279136281) (lf 1008927826794610844) (lf 3391803)) (node (lf 972861642219094152) (lf 5973286983) (lf 136905372803303) (lf 3506539)) (node (lf 56628003282983) (lf 53331750412365) (lf 16175194349) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 131953073684648) (lf 66526963769429) (lf 3457297)) (node (lf 14161191059) (lf 102816283967642) (lf 15101321425) (lf 3211591)) (node (lf 85772310036618) (lf 1663051) (lf 1630362445917274154) (lf 3473779)) (node (lf 8486322024707362447522) (lf 132505178595533) (lf 13724918087123332661300) (lf 113260167282716))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 837768498751226002) (lf 136903762026649) (lf 3408159)) (node (lf 30238247673875) (lf 11953940565911115726914) (lf 1908965) (lf 3473751)) (node (lf 19193348118) (lf 7315497035) (lf 13429720636300764741676) (lf 3383707)) (node (lf 58827026571307) (lf 117661972979858) (lf 13872496542763149099064) (lf 13825064995))) (node (node (node (lf 1140973579) (lf 16107044965) (lf 1140973579) (lf 1140973579)) (lf 31339772698647) (lf 190221686292506) (lf 3326251)) (node (lf 118209782145171) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 3162467)) (node (lf 1859747) (lf 44535523139599) (lf 16040943791) (lf 548880)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 16779215084) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 11745452175) (lf 999917878962176150) (lf 3350935)) (node (lf 1225023080250834952) (lf 11511308765289750364200) (lf 123160269340878) (lf 3178813)) (node (lf 3959660571) (lf 7047094345) (lf 136904835915945) (lf 3309933)) (node (lf 56628003266567) (lf 62128917192783) (lf 16175177937) (lf 10201374744))) (node (node (node (lf 40133852274697) (lf 15704342595) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 53332287234073) (lf 3424531)) (node (lf 12013756563) (lf 1126002723126591642) (lf 15101272273) (lf 3342667)) (node (lf 51129237020685) (lf 7181295691) (lf 130307900334251) (lf 3277173)) (node (lf 1384489) (lf 132506252353741) (lf 1117027413064843444) (lf 15369207836))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 3557187605) (lf 136903761928345) (lf 3522847)) (node (lf 47832447000599) (lf 1745101) (lf 57731273252903) (lf 3391835)) (node (lf 1286297) (lf 7315628109) (lf 15906726093) (lf 3506559)) (node (lf 58827026554891) (lf 5973385299) (lf 16712106216) (lf 15033172003))) (node (node (node (lf 3154255887) (lf 128658296356966) (lf 3154255887) (lf 3154255887)) (lf 1396146674501730326) (lf 6510321749) (lf 3457327)) (node (lf 963870385950048390) (lf 118211393167559) (lf 1071983720075411622) (lf 3408231)) (node (lf 827445) (lf 1504246261309030414) (lf 8855513644349823500462) (lf 827408)) (node (lf 1417261) (lf 1761367) (lf 3129472) (lf 123156980039726)))) (node (node (node (node (lf 4765048839) (lf 117660227125306) (lf 4765048839) (lf 4765048839)) (lf 1071952929991475342) (lf 1777753) (lf 3514795)) (node (lf 3422740499) (lf 33539064422427) (lf 12987084341976316444752) (lf 3350935)) (node (lf 3959644179) (lf 14027399367) (lf 8855486620552901755048) (lf 3441009)) (node (lf 88859811120682653817520134) (lf 53331750395921) (lf 6644457523) (lf 131951596797976))) (node (node (node (lf 5033271307) (lf 123159127523406) (lf 5033271307) (lf 5033271307)) (lf 3691405331) (lf 119311441764505) (lf 3211543)) (node (lf 29139004497941) (lf 1423171020843745308) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 10478164998020038606868) (lf 129206509478091) (lf 9224444023324234498250) (lf 3375481)) (node (lf 7046897705) (lf 1728595) (lf 66528306077785) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852236853) (lf 9150562459341049888920) (lf 3260709)) (node (lf 5838659591) (lf 1630279) (lf 1612345298024710182) (lf 3539291)) (node (lf 1335331) (lf 13758980237) (lf 15906480301) (lf 3342721)) (node (lf 102816082665643) (lf 6241853525) (lf 2056427) (lf 15436374118))) (node (node (node (lf 5301723147) (lf 136355146301546) (lf 5301723147) (lf 5301723147)) (lf 12282380454) (lf 6241755165) (lf 3408183)) (node (lf 48932092846089) (lf 127008023109831) (lf 62129454243881) (lf 3539303)) (node (lf 1482921) (lf 131405666967751) (lf 70926084186193) (lf 16107044880)) (node (lf 7315365933) (lf 1540279456911474710) (lf 16779165918) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca2a7c4c90a9d 0xb1c26c4883872e 0x59c26d48858582 0xc9c16e488782c2) (w 0xe2c18f83869113 0x223603b820e9117 0x193237ac74f0de9 0x1d0c33a464d8e9e)) (q (w 0x2192448c6f9111f 0x1e6a449c85f09f6 0x10e43cf48958872 0x53a44bc88110c6) (w 0x225442f4899824e 0x444159489590f6 0x22763a187409137 0x227e3a087430e3d))) (q (q (w 0x49c41048a18b16 0x229622382dc9147 0x1b92338c74f0ce1 0x1d063a088a78e86) (w 0x1b8a454c4fb0b91 0x22b60a988ab8c9a 0x188e311874d0bed 0x1b8a457c74f0e7d)) (q (w 0x1d3c3a648b18e9e 0x22d62fb86e31167 0xea43bd48b7894e 0x187437d48b990f2) (w 0x1dea45ec4df1177 0x22cc39f48bf80ee 0x19f2460c5f71167 0x70c29148af915e)))) (q (q (q (w 0x231601383889187 0xe24463c3591111 0x232e3a7871c9193 0x17dc2c588cd8e9a) (w 0x23463108656919f 0x87a318c6eb0c61 0x65410648d383d2 0x3a40d3828291ab)) (q (w 0x2366338871c91af 0x17da46dc47b0f79 0x18843ac48dd8eae 0x194a32bc6570bee) (w 0x226246fc6770e46 0xb7c1c448e181c2 0x2396093815091c7 0x83a464c8c90715))) (q (q (w 0x171c2c548e783aa 0x1dcc17f877a8b8f 0x17e41a0838091d3 0x13ac20d48eb8bf6) (w 0x237c0a848ed8bfe 0x23c6069815291df 0x231a479c5530b35 0x11242ed48c787ce)) (q (w 0x23de2a9853e91eb 0xaca47cc3c70805 0x1f5400748fb8bc2 0x23fe37586e891fb) (w 0x1d54480c7230d7d 0x1b0637586c09207 0x186c34049058cf2 0x241e45584a48c37))))) (q (q (q (q (w 0x1b8c36ac74f0da9 0x242e3a5868e9213 0x1f64007490d8c9e 0x1f2e3e5800e8fb3) (w 0x198c16786170d55 0x244617f8380921f 0xb723a9c7530bed 0x24562438913890a)) (q (w 0x19da452c43f1149 0x2409849178c3a 0xeb416e41318266 0x24663a7867c8267) (w 0x195413b861f0d09 0x134426985ec9237 0x247e3a186cc923b 0x248e20089218ca2))) (q (q (w 0x1cfc364c74f0d91 0x249e30d8650924b 0x24a62c586210e4d 0x1d523e3c7c7001d) (w 0x17dc33b892b8e46 0x19ea497c211125b 0x24ce10889318c42 0x206235ec91f0d79)) (q (w 0x24d6406880b084e 0x176249bc61f0ca9 0x71c2eb49398892 0x1a243a4865a9277) (w 0x8840c4493d82f2 0x84430f8678927f 0x1f540c4461f8caa 0x1a8c16747d590a2)))) (q (q (q (w 0x134426985ee9283 0x5e430b86629287 0x186439585a48c2f 0x25162f085fe8cc7) (w 0x24fa4a3c4910bfd 0x804158493f844a 0xacc02c82b09293 0x25362f082b49297)) (q (w 0x8444a7c6710dc5 0x17fa4a9c4a512a3 0x8f415249558aea 0x256624985fe92af) (w 0x1b8c4adc74f0d71 0x257e3a586d692bb 0x249c0a549618d96 0xb741db84b88297))) (q (q (w 0x176c2d88519122a 0xbfc1c449638bb2 0x259e1e3846e92cb 0xed41dc88431229) (w 0x25ae480865292d3 0x1814432496d86ee 0x180c40c496f8c02 0x22ec3674971901a)) (q (w 0x1a06447868092e7 0x2124447c96d02a5 0x223e44787f292eb 0x19dc30e865302a5) (w 0xe0402b808c8cef 0x248c0a949778712 0x25ee0d4821e92f3 0x3a4bec4fb09b9)))))) (q (q (q (q (q (w 0x1f4400747c38f86 0x25fe25e88608fa3 0x1eca064c2630191 0x180c43d49818232) (w 0x19dc108498390be 0x261e2468146930b 0x1ee20d8c1690361 0x262e4138989822e)) (q (w 0x19543abc6eb0ead 0x263632b81528cab 0x25bc43186031101 0x264612182b0931f) (w 0x264e26784d30bad 0x265607282490501 0xe2c19383590779 0x187439049978712))) (q (q (w 0x1fd421388028c3b 0xb4c16b83bc8e43 0x266e15988209333 0xd1a396c7430e59) (w 0x1d3c394499d86b2 0x72411882b08e53 0x268639f85d0933f 0x84a4d1c38d0711)) (q (w 0x1d1c30449a58d02 0x5e40008659134f 0x26ae0e781d71353 0x24d6c74b0e55) (w 0xc22304c60b0c12 0x8040f9460b863e 0x26c648586f6935f 0x8324d9c02f0711)))) (q (q (q (w 0x22bc2e849b5922e 0x182c1c348af84ee 0x8040fa460b8716 0x26e63a58672936f) (w 0x6ba4ddc23d04e9 0x75440141af82d2 0xecc16e49bd905a 0x270611e82a8937f)) (q (w 0x1302310c6210d29 0x151a260c16f099a 0x151a34ac05900b6 0x162a4e1c05500ae) (w 0x154c2a049c58752 0x27262d485a2938f 0x87a35cc8cb0d71 0xfcc24748cb8392))) (q (q (w 0x1a3e34789c09397 0x27124e0c5a90be1 0x154c2f649c589f6 0x273e11e85a6939b) (w 0x9d24e8c3ef0b6d 0x52e14780d30296 0x1caa4e9c2650be1 0x1dc3ba472b9372)) (q (w 0x275e23a89c093ab 0x16da4ecc7230e19 0x75429749db84ca 0x277e3a5870a93bb) (w 0x17ca4f0c5970ac1 0x188415149e38a92 0x279e288859a93cb 0x13c246cc8d9041d))))) (q (q (q (q (w 0x26e438549e98316 0x186630c868e8e17 0x1ad2347c3f30be5 0xed425c46b58e8e) (w 0x27ae11882809373 0x27b62ba85710369 0x105c17b843b05b9 0xc8418349ef883a)) (q (w 0x106a4f8c41d082e 0x106a4f9c44105ee 0xf9c1f484b906f6 0x27be4f989ef05ba) (w 0xe2a37cc7430df1 0x24424fac57105fe 0xc420e49118ae2 0xfb416e49f7805a))) (q (q (w 0x27ee2ba838693f3 0x106a4fec0b1082d 0x71c29048c7918e 0x16c1a349ff8b36) (w 0x10ec22082dc9403 0x28162b385fe9407 0x832503c3010839 0x114416e4a098d02)) (q (w 0xa1611882849417 0x28362a2856b0981 0xf42507c4f90bb5 0x7ac10f4a1187d2) (w 0x4ce1d881329427 0x83a1d8c8d90b11 0x178c29f48d9922e 0x19ee494867a942b)))) (q (q (q (w 0x1a8a3c3c787001d 0x1a8e1678001134e 0x30405e80370066 0x26a2494c105020e) (w 0xb72119c2330476 0xf9c1e849a78772 0x28662fc82b4942f 0x136a487c90f02f1)) (q (w 0x8f44044a1b89fe 0x287e1f785ec943b 0x17e41db858d05ba 0x288e08e87b09443) (w 0xc12504ca0904f1 0xea42534a258642 0x1c963758724944f 0x1fb4514c0770ed5))) (q (q (w 0x28b606a814e9457 0x24fc517c2450501 0x28c63a5864e927f 0x1732519c90d02a1) (w 0x128a2e6c5f71166 0x257c3a848b3916a 0x28d62fb846d116b 0x28de01a8293020d)) (q (w 0x28e619883390d45 0x28ee13a892702a5 0xa8629882a10b4d 0x1b5a51ec5a90b91) (w 0x11c444c86d79462 0x17e42f94a31824e 0xf241e086a2947f 0xf262258a0a8783))))))) (q (q (q (q (q (q (w 0x11c21dbc3b7134d 0x1b6a4d3c3370232 0x14c4236870d0e46 0x994158470d866e) (w 0x54445584a69417 0x290e03c83991483 0x1072522c117029d 0x87a523c49505fe)) (q (w 0x25da524c5750382 0x128a525c3890052 0x542484c46f1212 0x21432ac5f70caa) (w 0x16843758730949b 0x1a7c35b4a4f8dba 0x2946000833d0c2a 0x1ba2529c5570a7d))) (q (q (w 0x25741b946e98e4a 0x249c13a4725894e 0x200252bc14f14ab 0x128a52cc6010aa6) (w 0x54a366c6cd114e 0x296e1ff88a79242 0x53a52ec3970b05 0xe4c25349239246)) (q (w 0x29860e081b094bf 0x1d5e2fb87570da1 0x1d442fb4a638802 0x29960d182828ea3) (w 0x1bea355c6ab059d 0x136437dc5f71256 0x19f2495c80109f6 0x22c424f467d9162)))) (q (q (q (w 0x1bac368449f8e9a 0x22c60708a628da3 0xaa4533c6210eb1 0x1a843434a698bee) (w 0x17dc13a87590d0f 0x104c017841694d7 0xe1c015838094db 0xc04013838a94df)) (q (w 0xc1c2094a71940e 0x29bc1844a7394da 0x22ac0a84a758702 0x125418483849157) (w 0x110c25c43098bfa 0x230646088a894ef 0x9fc140802d0361 0x29ee0938a6894f3))) (q (q (w 0x12e253ec0e1029d 0xb7453fc36506c6 0x2a0e1f585d89503 0x1362466c8cd0bed) (w 0x247c1ff4a8589f6 0x2a2605a8280950f 0x13ba545c5170bb5 0xc12546c517034a)) (q (w 0x2a3e27684ef0062 0x230e27688c309ed 0xaa2548c50f0ba9 0x1b8c2524a93824e) (w 0x1d362fb874d0e9e 0x1e223a7c1c30a3d 0x49c2384a9581aa 0x10740768462952f))))) (q (q (q (q (w 0x1aa41674a998826 0x1d063a085c88d53 0x136426f81bd0a19 0x127e24f85f68a1b) (w 0x1e41ba895d0949 0x1b7637586dc9537 0x2002533ca670bed 0x24ac3fe4a9d9182)) (q (w 0x2a7654e87fc9257 0xd1254fc56313fd 0x2a862a0853f00ba 0x2002533ca670549) (w 0x17b2551c7fd150a 0x22d42374aa588ea 0x124c4dc48b58bee 0x2a9e17f84129373))) (q (q (w 0x17da554c18b09b5 0x24941fe49039206 0x2aae03c8150924b 0x1afc556c2df06ed) (w 0x1d5406587230836 0x1afe03c85f7131a 0x2abe140802d04fd 0x2ac603c896d02a1)) (q (w 0x322559c0790ed1 0x5b412740c9815a 0x6b60b481ac849f 0x16da0dac1690369) (w 0x5bc26145b789a6 0x9360b6824c8987 0x7c20f7c16b03dd 0x5ac0fa41f182d6)))) (q (q (q (w 0x7ce0b581f283eb 0x9420d9c1690365 0x5b4125425182da 0x158626885608497) (w 0x148a28fc4cf0a3d 0x133c2904523899e 0x244624a89108a43 0x27424f6c16913d9)) (q (w 0x5ac4db49d189a6 0x276e26989da936f 0x77253bc49114ed 0x180445441dd82c6) (w 0x142626385089153 0xbd2179c2c105e5 0xb0c19e42f58582 0x142e263850a867b))) (q (q (w 0x66a2d7c4cb0b5d 0x13242a8419b82c2 0x76e0b181da8aa3 0x6720cfc161033d) (w 0xb04178419d82c2 0xbbe16082ee85e3 0x261a25fc167097d 0x1254503406980d2)) (q (w 0x27ce24889f2930f 0x29924f0c4d113c1 0x5ac4d74a0781d2 0x289e3028a26935f) (w 0x294249fc00d127d 0x58c4d54a518586 0x28e61618a389357 0xf02258c4b11441)))))) (q (q (q (q (q (w 0x264c4b143c1858a 0x184e309800092c7 0x230ac6150001 0x183c000460d8c1a) (w 0x630880008c1f 0x132308c6290099 0x18e4054404d8c4e 0x18a631a80a88c4f)) (q (w 0x5e2054c6370151 0x196c0bc46358cb2 0x18e632e81788c6f 0x5e232cc65f02f1) (w 0x1a9416741798cc2 0xb3e35382ce8cb7 0x17da18ec6b30639 0x1d542fb465d8eb2))) (q (q (w 0x197e3ad86068bef 0x181a330c75d0c0d 0x1d2c32446078ebe 0x1363a5804c8c93) (w 0x190a314c74b0c51 0x1d0c05446438e86 0xc763a1831c8153 0x1842317c7230c5d)) (q (w 0x1bac32246118e46 0x189e37586268c8b 0x191a319c6a10c65 0x1a8432546478d42) (w 0x1a863a386ee8c97 0x1992352c7470d59 0x1d1c33546658e8e 0x18363a4860c8cd7)))) (q (q (q (w 0x196a31bc7490c6d 0x1cf4382465b8e92 0x183e39e860e8d4f 0x231cc73d0c71) (w 0x1c6c32c40018e36 0xb3e38d82ce8cb3 0x184a356c6e10d8d 0x1b8435446138dc2)) (q (w 0x19be34f866e8d53 0x1852346c69f0d19 0x5a400746158d3e 0x5ee0bd800e82d3) (w 0x3a0b7c16f001d 0x5ac007415f82be 0x5b60b6800e82d7 0x3a34fc7cd001d))) (q (q (w 0x1f7c00746b38fb6 0x1b863f3800e8d8f 0x3a375c7a5001d 0x1f8c00746ef8fd6) (w 0x3e3b3800e8e0b 0x622003c0070311 0x340c4400b8016 0x131416384be801b)) (q (w 0x12fe26684c28313 0x2782261c3eb13b5 0xee4258471b86c6 0x12c624989ee8773) (w 0x32391c97309b1 0xd6c25c473d84d2 0x1d1e16f83808e87 0x1aea3a4c9251151))))) (q (q (q (q (w 0x234444c46bb92be 0x2c003816c8e97 0x1d660938a2c8eab 0x14062808503121d) (w 0x4ba3adc05903e5 0x1d7e159875d80b2 0x5423b3c8cd0b11 0x1af41bc47a58dae)) (q (w 0x1f3608c8a7c8d7b 0x5423edc55b13fd 0x1f8e1bc87df92d6 0x1da43d380790232) (w 0x15c42ff47e782b2 0x24962b285fe8fd7 0xe044b9c057068d 0x36c30a49db8712))) (q (q (w 0x1d424f0c15301be 0x2acc1ba49ef92be 0x18742c44a21871a 0xf3e05a83ce94cb) (w 0x1f0a519ca33054d 0x2ace005800d000e 0x1e43efc7df06e9 0x1e41cd87de956b)) (q (w 0x2ae60368150956f 0x28b255dc11108e5 0x1e243d38abd8232 0x2a1a55fc15b02b2) (w 0x1f0a543c651085a 0x28b2560c0ef01e2 0x24dc0a74ac38cae 0xbac1bb4ac591ba)))) (q (q (q (w 0xf2c51c4ac780ea 0x2b2e16f83729593 0x17fa566c0d31589 0x46445a4acf8ad6) (w 0x1762568c7f5078e 0x4645614ad387da 0x11b436e86fc9587 0x2b5619b82e709b2)) (q (w 0x46451686d708dd 0x244a56bc15b0f12 0x15b42ff49138ff6 0x2b6e1e388b495b3) (w 0xdc451c842b07f9 0x2b140a880db01be 0x11cc46e86d1126e 0x5321b8c75112be))) (q (q (w 0x4641b8442b9242 0x12e21b8c1590f4e 0x2b7648984910776 0x2b1252bc23d14ad) (w 0x2b2c2094adf8196 0x2afa570c3bf08ca 0x106a571c8dd126e 0x53c1bf8ae58196)) (q (w 0x5643d381190bfe 0x2b8c3fa8add0972 0xdfe46e89371226 0x1fd43f983c706e1) (w 0x1fe41bf84910926 0x1fec16e83d50f82 0x35454343719006 0x56c3c483c7157e)))))))) (q (q (q (q (q (q (q (w 0xf5606b83fe86ff 0x35446e86d107fd 0x2b763c4841f150f 0x10ec3fa83c7089a) (w 0xdc43fd82dd089b 0x2b9e06a83fe86e3 0x2ba621680d514b5 0x1952575c5531541)) (q (w 0x1e9c03c8aed8232 0x1fcc577c76902b2 0x1fd2578c9131372 0x2bc421d8af386fe) (w 0x200c3fd82dd06e2 0x2bc602b87c286e3 0x238e200806d11c5 0x288257ac4bd0ff9))) (q (q (w 0x288655586531202 0x1da257bc6571555 0x1afc3b44a219442 0x1fd42fd84b9071a) (w 0x244c401837106fe 0x2bd45514af98fe6 0x32c20d82df05fe 0x1ffc3a98ac50df2)) (q (w 0x5643d381190bbe 0x1fd457c89b90bf6 0xdc4489880306fe 0x244e08b8aaa86e3) (w 0x1fec16e844d06e1 0x11362d485d886e3 0x1fd2551c50f0bb5 0x124c56c4af5878e)))) (q (q (q (w 0x2be62d885d895b3 0x17c257dc0d51319 0x1ac41784afd8b62 0xefc20b4aff8c2a) (w 0x2c0e2258af89603 0xdc61b887fb05ba 0x1b62544c0bb1511 0x293c2364b058e5a)) (q (w 0x28d619b8a34949f 0x14c429581fd0aa1 0x2ace3fd8ab2960f 0xbca584c4750be5) (w 0xdd44418b0b8032 0xe5c24f4b0d872e 0x17240df8508893f 0x12f429545098b9a))) (q (q (w 0x154c3ff83370b9b 0x18543584b0f8a92 0x2c341e580410032 0x11b4238888306ea) (w 0x123416e4b0d872e 0xe643b4448b8916 0x2c4e30b87189623 0x11ca50fc3ed143d)) (q (w 0x1abc58542a18542 0x126c32d837506e6 0x12f41504b0b886a 0xcdc24d8b0b15c2) (w 0x2b861fb847708f2 0x1e2258ac12708e5 0x11ec21c87a702ae 0x104a58bc4a5094e))))) (q (q (q (q (w 0x2c6e16f8b19877e 0xe5c46e88ff162d 0x2d41e84b179006 0x129258ec41b0826) (w 0x2c7e46e88ff1622 0x6b2590c5e30bfd 0xcdc5854b2381da 0x1fe42a98b0f0ffe)) (q (w 0x109c23b84790fe2 0x1ffc57087ee9617 0x2c242fd85df0bc2 0x1b7439689df1616) (w 0x23743a987510d82 0x2c7c40187f10ff2 0x1c8420f8b171002 0x23fc58884a695c3))) (q (q (w 0x166a570cae111ba 0x2a52585c323063e 0x1c0c2844a9582ae 0x158c4794b0f8cb6) (w 0x2c46065814e91e7 0x14aa58bc4fb0b15 0x1c521abc357069a 0xc8c27746a78d4e)) (q (w 0xc0c20d471589ee 0x2c7e483814e8607 0x2c96193832b11e5 0x7b4593c12d0569) (w 0x3ac07387c29653 0x2c5619b8b1481d7 0xad2595c2e707f9 0xc7c58e4b2d83ca)))) (q (q (q (w 0xbf458e431f85a6 0x32c5804b2f85a6 0x2cc61df85a49603 0x2b865708aef0fed) (w 0x23cc55085110981 0x2bbe2ef85530ac6 0x25ac1ba4b338ffe 0x13b401881ac966b)) (q (w 0x111420d4b3789de 0x107c2ec42fd85fa 0x2cee2aa853e9673 0x2cf6222843d05b9) (w 0x2a3a59fc51509d9 0xb72547c4ed0642 0x2222227c457089e 0x17ca22bc3ed06c2))) (q (q (w 0x283c2c548898ab2 0x2d0e2ab82dc9683 0x107c5a2c397116d 0x2d262a985f2968f) (w 0x3f604a80fd02a5 0x2d2e1cb841f094d 0x19a25a6c5b30bad 0x16cc2f84b4f8c26)) (q (w 0xad405b824c96a3 0x14cc5aac2b116a7 0x18d433581da96af 0x1d4c39685a08cd7) (w 0x2d6e5518ae096b3 0x22225aeca8b1565 0x16cc5ae4b5f8bbe 0x2d7623a8b5f0bb2)))))) (q (q (q (q (q (w 0x1d325b0c5df159d 0x20045ae8b63872e 0x2d6e57087f716b6 0x2d762a48a0f0b05) (w 0x20025b2c51b0bb5 0xe5c2f98b6516ba 0x16cc5598b651002 0x1fdc23a8b5f0bb2)) (q (w 0x188c38e85df15c2 0x2d9e2d98ab296bb 0x15041ad89cd0402 0x158c5b2853f1542) (w 0x20025b2c5df0aa6 0xdac2608b6516c6 0x2b843fb8b5b16ba 0xdc2571cae316b7))) (q (q (w 0x1fba5aec2d305ae 0x155c2f94b63824e 0x2da62d985d896cb 0xe343b484910d7d) (w 0x1fec191891514ee 0x2d6c5ae8491163a 0x1afe5708ae30fea 0x2b82571c3b711e5)) (q (w 0x1afe35f8b5b8bb6 0x1852584c5e11611 0x11cc35580410252 0x2dae00c83c705c2) (w 0x17d42fd85b11639 0x1fbc5b587f50be6 0x1fe423a84771612 0x2dae16f87c10fe2)))) (q (q (q (w 0x127c1e3830f1619 0x15242a58b6b146a 0xe5c441858306ea 0x1fc426a850f1002) (w 0x1fdc19b8ae10f82 0x1b04311871d09f2 0x1afc3ff88dd0dba 0x7641e58614961b)) (q (w 0x2c2435587ef0542 0x1fc43fc847908ee 0x14ac2a485310f82 0x19b409381da96d7) (w 0x11c41e580470c26 0xb8c0fe8b6b146a 0x1364298852b05d6 0x277c58687fd097a))) (q (q (w 0x1d4436e86f90e5a 0x1f043f888dd0ea6 0x1fdc35f87ff066e 0xe345654b0d89f2) (w 0x15942cd84ed1597 0x2c365868b5a96db 0x2c725adcb6d1001 0xb9c3fa8b6d8922)) (q (w 0x283c26c4b6f85be 0x2dce5b48ab296e3 0x2c725bacabf1619 0x1fd42488a771596) (w 0x237449b86c116ea 0x1afc3ff833715c2 0x2c343fd891516ba 0x2b842ed8ae10a2a))))) (q (q (q (q (w 0x143435385509597 0xc5c1aa857d03fa 0xdcc26c852b0a62 0x1d4436086f913be) (w 0x12f45b788dd0ea6 0x2c345ae8acb0ffa 0x1fe435f87ff066e 0x2b222becae10b72)) (q (w 0x177c2ff46a7878a 0x13b416f87248d7f 0x13cc20782828e4b 0x17cc2af8ab3034a) (w 0x107c23a87250bf2 0x1c965a687fb167a 0x17d2564c47516bd 0x127c2c184750a92))) (q (q (w 0x188c400871d072e 0x107c27c85d30a1e 0x15f2565cae10afa 0x115c5a44b0d968e) (w 0x1fec586880111e6 0x2c362ef8acb0afa 0xe341cb88f31001 0x220c2af8b5a968f)) (q (w 0x13b454682df1566 0x1c9424f4883969a 0x220c2b28801072e 0x107c57087fb167a) (w 0x23743608acb0afa 0x15945a58800893f 0x2b2c2be836b151e 0x2d8431186e3097e)))) (q (q (q (w 0x13bc0e08b368e4b 0x2a361cb84a69107 0x127c44185651002 0x12fc31186e30e4a) (w 0x2b2c2be841f16c2 0xcdc5b087fe893f 0x102c276449f893e 0x17f458684bf151e)) (q (w 0x15f41b58acb093e 0x2a94251440b8fee 0x107c3fd8b3d0aae 0x174c31186e30fee) (w 0x127e570857d0bbe 0x128a392c3c71655 0x136417582e316d6 0x127c3ff8337097a))) (q (q (w 0x188c37187f709f2 0x1d4c39686f90dba 0x1c943fa875113be 0x102c3fe88dd0da2) (w 0x129a24fc57d083e 0x188c37187f7168e 0x127e24f857d083e 0x188c37184a30fed)) (q (w 0x2a962be8a8f883e 0xcdc17582e316d5 0x5c5b54acb897a 0xdcc1bc84df0726) (w 0xcdc25e8aa51596 0x1cb44ef849f0ffe 0x1d4436086dd0df2 0x102c3fe88dd0ea6))))))) (q (q (q (q (q (q (w 0x115456e440b8fee 0x102c22187f5078e 0x1d4a205c57d15c2 0xf1c543449f8e5a) (w 0x110c22a87f50f12 0x2a1e23a85f08afb 0x53a552c5490bdd 0x15742f74acb81a6)) (q (w 0x1d1e197874695bb 0x2b862b882ff09d9 0x29d61c0832114e9 0xb72586c56d0d7d) (w 0xb241784b2b867e 0x27430a8a510d62 0x11b4237801d0092 0x1362164c3ff07fa))) (q (q (w 0xb7c3fe8a51897a 0x2d2e1c08911168f 0x104a528c2df14a1 0x2d1e1df8aa7168e) (w 0xe1c5adc06d11c9 0x2dde093846e96eb 0x231420d4b79877e 0x2be416e48c58602)) (q (w 0x130429f855716f7 0x177c1c0891105ee 0xcbc5a3846c96fb 0x1ffc5078b479696) (w 0x1b7420587f30d7e 0x283e3a986f911ba 0x2be458e82df16e1 0x15c43ff87fd097a)))) (q (q (q (w 0x1d4c37c8a0f0ada 0x294a507c40b0fe6 0xc7c58e82dd06f6 0xe343a6431f8bbe) (w 0xdee3fb8a8f141e 0x1ad64a086b50679 0x6c2507c4c10a7d 0x2782529c51b0a1e)) (q (w 0x1f043f8838700da 0x13625b8c40b0fe6 0x175430484f905da 0x16842d385a90146) (w 0x9642d74b7f897a 0xb725c0c5a10b4e 0x2a441d98b838b62 0x149c2c48801075e))) (q (q (w 0xe345bf87fd1702 0x1aac167873716e2 0x1afc3ff83351282 0x1f043f887f90ff6) (w 0x10942dc840b0fe6 0x24dc311871d0842 0x22cc3a9872d0df2 0x11b42378049065e)) (q (w 0x2a461e388dd0dba 0x1ff419a8b7f1281 0x2a442b685710ffe 0x1cb4236846f0092) (w 0x109421086dd0df2 0x1fe445988dd0ea6 0x102c3f987c10fe2 0x15642f74a91878e))))) (q (q (q (q (w 0x1bc40c48b8096e3 0x2dfe16786a90e6e 0x1fdc1bd8a910fe9 0x10a41ea437b951e) (w 0x2314578838887ab 0xaca547c2ff1222 0x1ba42c44a918166 0xff400e82f095e3)) (q (w 0x2d420d4b8587fe 0x2a3e55382ff151e 0xb725c3c7211165 0xb225c4c5df16ca) (w 0x266458e42c9878e 0x2c343f94b8b85fe 0x177c4e64b8d8816 0x2e3e17b8b1c939b))) (q (q (w 0x13545074b9185a6 0x3ac3c44a0f865e 0x3ae20f84390836 0x2cee2b6833f1675) (w 0x2b0454c80bb0501 0xd1c3e181ad05ae 0xe2419580570052 0x70c1bd8a8f1222)) (q (w 0x2b842b882ff09ee 0x102c3f98b8d097e 0xbfc2cc88c29533 0x2a64194837b0ae2) (w 0x1fcc5c684bf15c2 0x2c8a54cc7fb0816 0x3ac20d87890006 0x2e1a075c41f0872)))) (q (q (q (w 0x2a661bd87f71532 0x17e41f483eb0be1 0xb7c5a38b1d0826 0x1fcc400892b09f6) (w 0x237436e84bd0816 0x107c3fe87530df2 0x2e4e58884169647 0x168429583bf08d6)) (q (w 0x2d1c4ff85bf0a92 0x107c5c88b230ace 0x102c3f987fb1166 0x237436e8937097a) (w 0x277c3a9872d0df2 0x2c8e40187fd0ea2 0x1b8c591838d0949 0x2c8e3ff8b870c46))) (q (q (w 0x2c8a5a3c65b0d5d 0xdec3fb8b8d1532 0x2a66169848e86f7 0x2c8e281819109b5) (w 0x54a5c3c11102a1 0x283c2364b8d81c2 0x1b2429283c70592 0xb7c26c42c98daa)) (q (w 0x2e5601481ac941f 0x2e5e2eb84f90b09 0x26fa5ccc35b13f1 0x287c16e49bf875e) (w 0xe2250fc553164a 0x25ce17f891112e6 0x116616882d708b1 0x11bc1a581250d69)))))) (q (q (q (q (q (w 0x1b8c25289ef08da 0x22cc21284210c46 0x102c3f887f90a4a 0x6420149ef878e) (w 0x1aac4f086150292 0x11bc1ce833b0242 0x1b4436e84a508da 0x109421086e3126e)) (q (w 0x1ffc459862311ba 0xf1c3e087f10ff2 0x27863fa89ef1002 0xb2625182c90dc5) (w 0x14642608b3b16f5 0x12941c688f30a1e 0x1fcc3fd86230dc6 0xb2420f87210816))) (q (q (w 0x102c3e087f10aa6 0x1aa439c42c98fea 0x11b45c0833513df 0x23743a886dd135a) (w 0x108455187fd097a 0x107c2138721084a 0x278416487ff1166 0x17ec3f887f9078e)) (q (w 0x1fcc24a87f50bfa 0xb261bd87f70816 0x3aa19ac50f15c1 0xbfc57084f70a26) (w 0x3ae2b383351006 0x129c2e48317161d 0xe2219ac6e30e7e 0x24dc253838d16b6)))) (q (q (q (w 0x1fbc31188dd0dc6 0xdee20587f30bc2 0xdec2b884950bfd 0x1fdc24a857105fe) (w 0x2a9a1bdc40b0fe6 0xbfc24a841b016a 0xdee1bd87f493c3 0x154c551c5df0be5)) (q (w 0x2d6e21e8af8961f 0x188c3718a270ed1 0x2e763fb8b9b9002 0x14fc2a0834303dd) (w 0x177c2a98ac91612 0x7c30a4b9f8ace 0x136c26c87190796 0x13e42a882a103b2))) (q (q (w 0x2c242cd81fd0fde 0xcbc2ad852b0a62 0x1f043f8838113b6 0x12f42b3857908f2) (w 0x2ae41c342a18ffe 0x1524295832f08d2 0xb7c26c84f90b36 0x1be4253838d0542)) (q (w 0x24dc36e89df135a 0x23743a887530dc6 0x2e7c3ff84bd0c46 0x1ff42608b9d0ace) (w 0x1fdc3fa849506f6 0xdee20587f30592 0x12545478b0f1715 0x2c5a38cc56d083e))))) (q (q (q (q (w 0xcfc5be4a8f8936 0x2d6c5c882dd063e 0x188c38e8a8f1006 0x1ff42608b9f1002) (w 0x12543fd856d0e32 0x1fcc16484750fee 0x230a18fc41f0816 0x3ac58e83eb0bb2)) (q (w 0x15c417f8aa7165e 0x3ae20f84950ff6 0x16841df84671725 0x200c27c85d50b52) (w 0x1254164892b09b2 0x12f420f840b0fe6 0x1d444d688dd126e 0x1c663fe87530df2))) (q (q (w 0x136c27d8b191701 0x1a9439c82ef003e 0xb7c18789410d52 0x1fc43fc88010e32) (w 0x1fdc164847708f2 0x102c3f987f5092a 0x1d444d684bd083e 0x1c663fe87530df2)) (q (w 0x11a40a9807316d5 0x10d420d80cb1622 0x1da416e8af91006 0x1fec15083af0766) (w 0x1ffc25e841f092a 0x16842328b068543 0x1c1c38b850d0b7e 0xb7c26c831b0d52)))) (q (q (q (w 0x1be438c85790542 0x24dc36e89df135a 0x12f446e87510ea6 0x1ffc25f80eb0ffa) (w 0x1fe43fa837b063e 0x11e420587f30fe2 0x3ae3fb82c908ee 0xa86276832b1185)) (q (w 0x250435287571709 0x14143a084a6863f 0x1a945c2437b8746 0x1b4439845bf9282) (w 0x1c665bf85bf0e0f 0x8c454385a90b49 0x3843f687418502 0x1b2439483ff0196))) (q (q (w 0x1c641d184a70dc6 0x11e43f887f90b72 0x177c29283c708ee 0x275c1bd471989aa) (w 0x1fe437186c90b7e 0x135423b84790fe2 0x129c1d1831e86f7 0x200438c880306f6)) (q (w 0x11e420587f10ff2 0xf1c3fb82c908ee 0x2d2426a85df01d6 0xc7e2ef82c908ea) (w 0xc7c2608b9f1735 0x1fdc164840b0fe6 0x129c1d185be863f 0x188c46e86e30da2))))))))) (q (q (q (q (q (q (q (q (w 0x102c3f887f91002 0x16fe5a68ab286f7 0xe342cd81c1040e 0xff448f86e5094e) (w 0x143c27684ef05be 0x2aec0a346e58ae2 0x16dc19a82670daa 0xcbc1af85f50b52)) (q (w 0x276c1c082d70ab6 0x15c426a87f10ff2 0x2dd21afc8030af2 0x257c0938473065e) (w 0xff436986cb11a2 0x17843f7835f05be 0x15c423d87a708ea 0x11dc26a837b0dca))) (q (q (w 0xc7c25f82c908f2 0x1fcc3fb80eb078e 0x156c2f9435f8816 0x1b244e083348d97) (w 0x1b2c4ed82df07fa 0x11d43f887f906be 0x1b9440185790ae2 0x11e423b84d506f6)) (q (w 0xf1c18f84bf0592 0x102c3f987f701d6 0x1b2454a83fe866b 0xd7e1c684a70dc6) (w 0x17cc2da855d1565 0x144c2888a8705ba 0x2aca364c4750ff6 0x81c16e8a870b6a)))) (q (q (q (w 0x166c27782f90382 0x17ec36586c909da 0x15c41bd835f066a 0x102c3f987fb09aa) (w 0x1e9c23b847908ea 0xf1c3fb82c908f6 0xcd618f84bf01d6 0x1aac5b5833b0c29)) (q (w 0x169c00e82e5013e 0x277c4d683ff07fa 0x23743a886d10dba 0x1ffc19a87fd097a) (w 0x1f043f887f9063e 0x1fdc164847708f2 0x2a1a172c0eb078e 0xc7e2ef8ac916ce))) (q (q (w 0x149c5848b6308e5 0x26b42c18b810a92 0x23743a8871d0dba 0xb2423b88010c46) (w 0x143c27c87ff0fee 0xb24545831f0bb6 0xcd638e8b40863f 0x1fcc5cf88010c46)) (q (w 0x2e021afc2c90816 0x1ffc25e8751135a 0xc7c3fe84c106be 0x1c8421286a90e72) (w 0xb9420f849b084e 0x11dc07583f7078e 0x1fdc3f887f908f2 0xbe459f40eb8592))))) (q (q (q (q (w 0x7040d642c98ae2 0xc7e4f78b8085cb 0x162a1afc2d70ac1 0xea4513837b8dd2) (w 0x1b961e383fe8d93 0xcbc17f8af508e5 0xff2374c3870712 0xf1c52d4719878e)) (q (w 0x2584201475781aa 0x13da4b0c3c708da 0xf1c56b49ef9496 0x107c2be80ea94b7) (w 0x2a1e48a8b888afb 0x114c3c4841f0ead 0xe2403684410fea 0x2d7409984930642))) (q (q (w 0x1fec20587f301d6 0x3ac3fd8b5d150e 0x1ff425e892a951f 0x124c1c486e905be) (w 0x1fcc0758b5d0266 0x54403687fb0816 0x3ac0ac87a70232 0x237436e865d11a2)) (q (w 0x276a374c57d1006 0x1ba43ff492b8642 0x24542f846e9951e 0x2a3e2fc80eb0ff6) (w 0x1fb454ac23104fd 0x1e241e3828f0b4e 0x2a3c22084530fea 0x16a426d85d10316)))) (q (q (q (w 0x1cb444e84bd09f6 0x1ffc3fe8a9d0df2 0x1ba42b685710ea6 0x1fcc400857d1006) (w 0x114e20f80eb0816 0x15f62cd85d30be9 0x11441e489150ab6 0x3ac3fd8b5d0266)) (q (w 0x1ba620587f30ace 0x124c4f7c2ff13dd 0x159c3fd8b5d0266 0x156c25f89ff15e6) (w 0x2d740998371150e 0x1fcc2b380eb0ff6 0xdc637488030816 0xb441908b2513b5))) (q (q (w 0x114c2b383710dd3 0x3ac5ae81330926 0xdc63fd840b0fe6 0x245423a8b9115a1) (w 0xdc425c84890f4e 0x124c3fd8b5d0266 0x3ae075840b0fe6 0x159c1688a1f1255)) (q (w 0x102e2ca85d686e3 0x1b5423844538bca 0x12843d386e3023a 0x11d41f682dd091a) (w 0x1fec20f857d0656 0x114c2cd85e10fde 0x181440086031006 0x2acc3b4839916d2)))))) (q (q (q (q (q (w 0x114c2cd81c70456 0x200c2ef87ff066e 0x24ae30288010c06 0x23cc2a985d30bdd) (w 0x2a762e985f0951f 0x15741168b511565 0x17ba54eca9d0b36 0xcac2e982dd06ca)) (q (w 0x175a55cc3ed0ff6 0x2a7455c859b0bd6 0x181440086031006 0x156c5c14ac99256) (w 0x1fec28c85f30be2 0x2acc2d985dc95a3 0x17762cd855d045a 0x2b5e2f7822b16cd))) (q (q (w 0x2b242ee851b0b2a 0x200430188031256 0x16cc2fa492b8c0a 0x115c116822b1566) (w 0x176a564c4530ff6 0xb7257acac90b32 0x2b441b085ef07e6 0x2c1e3fd83290b26)) (q (w 0x2b5a588c5b30bdd 0x2bd42cbc597045a 0x180c40187f31256 0x24ae3fb86051002) (w 0x16fe115822d0b7d 0x20044958ad78b22 0x1fdc30186051006 0x2c5e08c8ab695eb)))) (q (q (q (w 0x2c660ac87a70ed2 0x12cc2f6c5570bd9 0x2cfe2ef83c90ba6 0x1ffa5a4cb6f0ff9) (w 0x1fcc58c83370d7e 0x1d5a5adc0eb15ea 0x34c51d4b5d80f2 0x2d6e5ad880096c7)) (q (w 0xb9c39284bd0e45 0x143c59f87fd0ffe 0x156c3fa859b09f2 0x1fec20f83c90886) (w 0x166c2f585d48e47 0x1c8c25c89150a32 0x1c8e57a87f30ff6 0xbcc03180130121))) (q (q (w 0x1aac14986af0c2e 0x11f41ca85cf0cb6 0x11c41ba82530b52 0x24043f38ab30bea) (w 0x13544af889d0c5e 0x194c19b81c70456 0x1ffc4ff864f0ca2 0x2a1c1a4855b1556)) (q (w 0x10ec50180790232 0x1fd43c487a70ed2 0x24541bf815b02b2 0x1fe43fd84f90656) (w 0x107c40187c10fe2 0x156c5018af2967f 0x200c3fd8b3f0b36 0x257c4d38b32967f))))) (q (q (q (q (w 0x1da408c8aab0c9e 0x11d448a84870f4e 0x1c8c59f84b902b2 0x3ac57a87f30ff6) (w 0x164c2fa472396b6 0x1fec1db85b1090a 0x2cce360870e8b27 0xedc2d885930ba9)) (q (w 0x296455145938ff6 0x46451083370ffe 0x164c40181590f4e 0x1c8c1db8485096e) (w 0x2bd43f987fb16b6 0x2d743b4472381d6 0x110c22a87f50f12 0x1b2c5014a21883e))) (q (q (w 0x1fec3f382e70fea 0x3ac40186011002 0x2b542dd8a4e8fcf 0x1fd419b84bd078e) (w 0x1f9c23a89150882 0x158c3fe87ff066e 0x200c30088010aca 0x1c8c2fc87fb1442)) (q (w 0x1f9e3f980eb15ea 0x4643fe8b6f1561 0x1ffc3b4856b0736 0x1e9c2428b19066e) (w 0x1c8c3f384b90912 0x28863f980eb15ea 0x1f9c51089631001 0x269a4b1c0eb15ea)))) (q (q (q (w 0x1e43d2c1190f4a 0x20042b187690ffe 0x1e9c4b188030c02 0x1f9c25c84750912) (w 0x1c8c0758af50fe6 0x258e31082a68fcf 0x200c1e483630be5 0x115c1dc88010c02)) (q (w 0xee62fc80eb0ff6 0x1ffc2b58af91691 0xcdc3b481191562 0xe340ac8b190f4e) (w 0x1fcc1dc85931002 0x3ac57a87230fce 0x164e24285f28773 0x180440083b70b1a))) (q (q (w 0x17e43f383b91006 0x3ac3fd8af50e46 0x2a74229857c8773 0x16362ef8a8e8afb) (w 0x2ae416e83650b35 0x15f41f687fb06e2 0x1cdc2d743718ace 0xf141d285a3059e)) (q (w 0x1fb423784a1047a 0xa0c36e88ff135a 0x103c37e86f7023a 0x29d45a587a70362) (w 0xd6c2468a6f0702 0xb7412984bd0692 0x146455987690ffa 0x71c11584f90a1e))))))) (q (q (q (q (q (q (w 0x178422987ef0b36 0xfb42c687ff06e2 0x1fe43fd857d08ea 0x159c30188030fe2) (w 0xdc620f86051002 0xb7458385b10bad 0xdc41d783b31592 0x200430188030ff6)) (q (w 0x8ac5b943718c0a 0x2dea229c5dd0a36 0xdc422983af0766 0x181440188010ace) (w 0xee407587fb0c06 0x56452d87a686e3 0x194448f8ae68767 0x1fd43c483c7157e))) (q (q (w 0xdc43fb844308aa 0x27bc4ff451b883e 0x280c543855b097e 0x1fec1bf87f50876) (w 0x180440083b50ace 0x3ac28d88030772 0x1ba21bfc3710fee 0xed41bf857d8ace)) (q (w 0x146c40186011002 0xdc43fb83b901d6 0x2e441d987f486ff 0x245423a83b906fe) (w 0x12e41b887f70ff6 0xece1b887f706fe 0x4cc3008af91005 0x3ac1d983b51002)))) (q (q (q (w 0x1fdc1dc87fb06fe 0xeb41e4437186e2 0xece56b845286ff 0x1fcc06a82e7111d) (w 0x3ac256892a8773 0x2b42229c3710bfa 0x200c40085bf1572 0x124c3fb86030c0a)) (q (w 0xdc42fd80eb08a6 0x1ff428b8b7288a7 0x1e43ff83b91112 0x1e243b483370736) (w 0x114c2fd815b1632 0x12443fa84930fe6 0xdc407586050fee 0x17ba1dcc4530bb6))) (q (q (w 0x12ac1dc451b840e 0xdc407586050fee 0x20042cb83b28773 0xdc42fd84530772) (w 0x1fdc2488af28767 0x3ac1d988030c06 0x2bc451340eb86e2 0x47423743718752)) (q (w 0xb405a81688767 0x114e0f382b48773 0x24222c6c1c9041d 0x7a415b4597878e) (w 0x1ba6556841a8bbb 0xc0420d83e71191 0x2241c346fd930e 0x47c09186148e47))))) (q (q (q (q (w 0x48409286128fcf 0x223e1aa85508fdf 0x2044006800b0f8d 0xa410d82e49213) (w 0x2426003890885cb 0x178c495c1e90569 0x29240d9821e93df 0x26de4db821e8367)) (q (w 0x25e2510c5e10be5 0xf9c1e7497981aa 0xb9c35e8724879f 0x15041ae83448d7b) (w 0x25741ba47258a8e 0x117416984609493 0x1186408890888bb 0xac2484c6d10dc9))) (q (q (w 0x54252cc2b5016e 0x12fc27b4a5b8232 0x2a3e0c5821094eb 0x14b254ec6f909b5) (w 0x24c45474aa38a92 0x2ab6132824c951f 0x2ae620983b90835 0x84255fc931041d)) (q (w 0x2cc0b6467b8cf6 0x26764ce83889593 0x26a2463c8c70711 0x6a41414ad183f2) (w 0x5ac0b4821e95af 0x13dc0e181ac95cf 0x8f413941ad89da 0x20840ea886095e7)))) (q (q (q (w 0x2c1e1d4877295eb 0x6b258cc2ff09ed 0x93c14041ad85fe 0x2cfe14181b102fe) (w 0x26a25a4c8a910c9 0x123a5a5c197031e 0x2d6e2f885ef06ca 0x2c825b3c23d0b49)) (q (w 0x264c43a4b6b8ada 0xb045a382ee96df 0x2dce1b083bc968f 0x21a25bac9310419) (w 0x2dee26684cf15c2 0x291a5bec2650bdd 0x231e17f89f5118e 0x101e1f384071191))) (q (q (w 0x27d616384c51351 0x2dfe19583230835 0x13da226c44d0b49 0x105a015c0290056) (w 0x74c4d44b8988c6 0x62c54a4b8b8396 0x2e4e0ca885e952b 0x14b25cdc55f0be5)) (q (w 0xa125cec1d5097a 0x199c0cf42858316 0x18c4d4419f8c1a 0x177c56c4b9f80c2) (w 0x2e8e1cd8ab09743 0x147a5d2c81d0eda 0x1dc3b84ba789ee 0xb9c1bb4ba9810a)))))) (q (q (q (q (q (w 0x2eb61cd858a9757 0x20325d7c0851319 0x29242534b939726 0xffa524c605072e) (w 0x45c3d74bb181c2 0x45c3de4bb3903a 0x4643de4bb59056 0x2ee61cb8374976f)) (q (w 0x212443c82e706f1 0x29763028a5c9777 0x284a4f2c9e50cb9 0x184c3364a138ade) (w 0x152458441db83b6 0x89411080068cdb 0x89411087549613 0x2c00387ca977b))) (q (q (w 0x1aec1ba4bbf904a 0x2f0636a89668d77 0xdd25e1c00d177d 0xfcc2db46b98d72) (w 0x2f1e2f98bc58bde 0xc1253ac57314e9 0x2f1444443058e2a 0x13da444c5590bbe)) (q (w 0x1a3c2db4bc585be 0x7842ac85408d1f 0x12fa0f0c5df0ade 0x13ce27a84f30ad6) (w 0x2f261cc83a91091 0x14824b3c95f12cd 0x2ec127452196fe 0x208423d87aa9797)))) (q (q (q (w 0x2f3e19b86b8979b 0xdca5e8c033173d 0xcdc1ba4bd3866e 0x15bc2f1872497ab) (w 0x2f662b584f497af 0xb4416b83d11711 0x212c1cc87809713 0x2f762c785ee97b7)) (q (w 0x1b925efc5e303e5 0x12f440946cd8d9a 0xce419883c097c3 0x2f8e1b285608663) (w 0x234a5ebc1e917ad 0x7a42a348d38ade 0x2f8e5f185f097cb 0x10e41b84be78bde))) (q (q (w 0x105c53680f297d3 0xd8448a848e94db 0x1d3a5f5c3f30916 0x2fb62eb85d90656) (w 0x99450580590565 0xe5c2524bef8bf6 0x2fce27d858497e3 0x17ca4f3c56513cd)) (q (w 0x2c425f5c5ef17d6 0x1cb42d34b118bc2 0x2fde1db84b897eb 0x11c25fcc5530bdd) (w 0x141834bfb866e 0x14b25fec3d1163a 0x145416e4bff83aa 0xe0c2fe83849803))))) (q (q (q (q (w 0xe1624585f48707 0x147a601c9151371 0x17da602c5670ae2 0x1fda45ec4bd117a) (w 0x10b43c647218e42 0x10b43c54c07905a 0xf1c1d94c099032 0x303619485229817)) (q (w 0x303e213842d0f29 0x303c3d0842910c9 0x213421c87929823 0x30561328bca9827) (w 0x305e19485990a3d 0xb4e16982d70775 0x21621ddc3c708e5 0x20f2608cc111826))) (q (q (w 0x9fa60cc7910852 0x30541404c1b84ca 0x25ea60ec5d9082e 0x10a43ce497b8ae6) (w 0xfac1e84c1f90c2 0x9fc059824e9843 0x15842fa4c238506 0x309e16b8485184b)) (q (w 0x30a625c871b0be9 0x1aa615c56f0d7d 0xed45d44c2d86ce 0x1b9438385a6985f) (w 0xd1c4454707878e 0xc8c2ed4c3185a2 0x176c6084c338826 0x79c5644c35883e)))) (q (q (q (w 0x1ada61bc2b3056a 0x278c2c4466f8cde 0x8b411584608d6f 0x30e627d881293c7) (w 0x1e2a61dc0851011 0x1f430a4c3d81aa 0x81c38d4c3f8d56 0xf3e20483ce8e37)) (q (w 0x1d3a620c0b91421 0x178c596474f899e 0x2d462f08b509887 0x2a9a607cc0f1825) (w 0x178c5944aa7892a 0x1afe2b186be9653 0x2c623aac00d0ea9 0x12545384b198ae2))) (q (q (w 0x231624a88c494e3 0x15f25c8c4951721 0x59c4fa457d864e 0x2fc63028bf093eb) (w 0x30ca444c1831111 0x12544b94c13888a 0x287e2ef8a1e92e7 0x6ca35ac2c30d69)) (q (w 0x125446341b38aea 0x76e0b181da918f 0x2fb20d6c5710359 0x18044604bed9326) (w 0x2d5e2f28b569183 0x2d2a1b8c60506e1 0x131c2804b4b82c2 0x2fa63018be88a03)))))))) (q (q (q (q (q (q (q (w 0x25ca619c4451721 0x15c446349738ae2 0x10162028406918f 0x16fa203c2d115dd) (w 0x125437e45bf8452 0x2bbe10185608dfb 0x21e307862d010d 0xeca316c8251785)) (q (w 0x12f426d4bc388fa 0x152e2a5890e988b 0x311e3b183990f5d 0x1af2624c2e709b9) (w 0x134455046bd866e 0x31362668c4b85b2 0x313e12780050361 0x182a628c1a917d9))) (q (q (w 0x31441414c5380ba 0x14ee29d84be98ab 0x148e27787150a45 0x308a04bcb9f012d) (w 0x1740f74715834a 0x25262bc5410a7e 0x704611407580ea 0x20fa62dc17f18b3)) (q (w 0x26ca62ec7750736 0x12c24d9c5750116 0x177c2f844b18682 0x12dc25a84af1852) (w 0x2c0068ae6895f 0x2b9e11082251612 0x2c24005800d0d8d 0x1bba584c2250442)))) (q (q (q (w 0x21d4003800b001a 0xc1618284f69853 0x182e00183430c15 0x11ca62fc6e51099) (w 0xcdc2984c61866e 0x3196002812e98c7 0x2cd2633c0b1025d 0x176259ac14d066e)) (q (w 0x50c0ae4c69887a 0xabc5ef82b298d7 0xaca5efc0090162 0x31b60c189910eb6) (w 0x1405881b104f9 0x31c62a98a2098df 0x2c82639c0ed0501 0x17845e34c758922))) (q (q (w 0x31de2ae85f2978f 0x2b7263cc3c70b41 0xac256ec55d0d1e 0xbc07a4c7b8406) (w 0x2c006816e98fb 0x1d5263fc4cd000e 0x340b44c818486 0x2642642c00b1907)) (q (w 0x16c0974c87842a 0x172a02dca59056a 0x15d44ac4c8989f6 0x2f405f8b9e9917) (w 0x17fa646c141027e 0x44c30a4c8f8ae6 0x34430a4c91822a 0x32561d484a49927))))) (q (q (q (q (w 0x150a64bcc8118d9 0x32041404a0d941a 0x68e01681a31933 0x3d264dc5e10bdd) (w 0x1a3c64d4c9d881e 0x130c62085f0993f 0x107419089f88987 0x10b43724ca1882e)) (q (w 0x17845f18c9a9947 0x327c1af85b697c7 0x2b4a1afcbe30bc2 0x9c1414ad38b62) (w 0xc9c2ed40298052 0x115407a43278652 0x87a652c44308ab 0x2c41404ca7834e))) (q (q (w 0x151a157c249055e 0x81c64f4ca98ade 0xf1c56a4cab86be 0x32b6077828095ab) (w 0x25a657c1a904fd 0x17242e885ad01f6 0x1c9c38f8633113a 0x35c45740978b16)) (q (w 0x256207dc28f085a 0x343c348af8ae2 0x1e6400387990016 0x2c003870492b3) (w 0x2392658c86d001a 0x1c0b54cb38cae 0x1c3e84cb5801a 0x1f46421800d0016)))) (q (q (q (w 0x32de42281951011 0x136a65cc3db168d 0x8f40ca82a91362 0x12f408e81d50f8e) (w 0x1bac38286c71846 0x26c60bd87c3177e 0x1db41c3807b1039 0x83410881d500da)) (q (w 0x8f408e82a8977f 0x311441387b903aa 0x19cc33a890b0df2 0x224426d4cbb977e) (w 0x32ec40984bd177e 0x1c415d8b4a977f 0x24c432588e70282 0x5840c78197173e))) (q (q (w 0xcdc1d28b4680e3 0x128426c83c7078a 0x1bb437f83b308e2 0x12f40cb80710dbe) (w 0x203c3b58813023a 0x20343d48805100e 0x1ec1c3884480e3 0x1a4448b88e700da)) (q (w 0x26ac11e811d0552 0x1ee441a877b10ce 0x6540c9818d104e 0x9fa038cbbf00e2) (w 0xe9435a4141848a 0x12840e983c50732 0x23fc15483b308e2 0x19cc33c890b12be)))))) (q (q (q (q (q (w 0xe1c423464b823a 0x192c108806d00f6 0x2054430823d032a 0x1df443b886b1052) (w 0x312038c0710f76 0x1c062c269021a 0x6be0d789b104a2 0x264006825300e1)) (q (w 0x1c6075841f035e 0x140068a530281 0xa0c074815c835f 0x2efe30f88e48c97) (w 0x207c56ac4bd15a9 0x2efc4148827103a 0x192c0c589f71752 0x294c4d8464b94de))) (q (q (w 0x1c40d783d10c96 0x13e423a85df0bf6 0x122c5cc850f0b32 0x175c28c82dd0692) (w 0x8ac56985b916de 0x176425980eb045a 0x8a464d85f50bde 0x2cfc085815c80e3)) (q (w 0x6bc12880c4835f 0x1c400180090016 0x146428784b30916 0x2b4c5b785d70bb2) (w 0x8ac2dc8c9b0bea 0x30f2038c229045a 0x102c03840c581c2 0x6be2ef89c680e3)))) (q (q (q (w 0xac2128c27f13c5 0x143c59b440b8bc2 0x168c395820c8c97 0x1b1c25e81950e57) (w 0x944135823d0c96 0x2acc0ea816918fe 0x32c420587cb0456 0x2c003816b035e)) (q (w 0x16cc63f8755001a 0x8a403885a909a6 0x239a038c22b045a 0x12843e586ed1262) (w 0x1f6403d83990816 0x32c43e8816b001e 0x1d54006800b000e 0x11d425985b3083e))) (q (q (w 0x2dbc2eb85bf0bb6 0x16442b3858f0be6 0x8ac03885f90ac6 0x1942038c5b9045a) (w 0x1af440f42518e5a 0x20fa2c8c829104e 0x159459b45bf866e 0x1af62b181ae8c97)) (q (w 0x26c607080d30f25 0x271e40281d51029 0x1f624f1c6030e99 0x27de005800d000e) (w 0x2b2a529c603116d 0x249c5654ab3824e 0x1eaa493c12715e6 0x32ee0938c3d8232))))) (q (q (q (q (w 0x32f63c680d5103d 0x26c43c580d51015 0x20545ea8808997f 0x83c46f88e49983) (w 0x3316005800e9987 0x83a4fbc85d13ed 0x1c363494f929e 0x331e434800b001a)) (q (w 0x654106868115e5 0x2084430885f03aa 0x171426d4681901a 0x19d448b86f90bee) (w 0x654340820d1993 0x2194406885f097a 0x2cdc410886103aa 0x1a0607584bf0412))) (q (q (w 0x754665c15b0f19 0x6541478cc9041a 0x19cc4858a929993 0x20b44de823d041a) (w 0x33260ca84bd1992 0xa3c666c15b0f39 0x56c3cd4ccf90fe 0x333c664887b051e)) (q (w 0x7545158cc29993 0x333e1148805102a 0x1d843bd8195124d 0x2612493ccc300ee) (w 0x334e03b8cd1832a 0x1e343b6882701a6 0x33540ea892699ab 0x24141ba492782b6)))) (q (q (q (w 0x33244934905841e 0x177c2f0822901d6 0x1dc51d492780e2 0x8f40ad879d01a6) (w 0x332449388290efa 0x192c34080eb199e 0x12fc2f085f900e2 0x1a06114822d0bbe)) (q (w 0x33412083cb0c51 0x74c5a58927817a 0x330c5df864f0396 0x49c3dd807714b6) (w 0x94c0ad81590f3a 0x21ac41b88770efa 0xcbc2974cc99962 0x2ea42cd83870a92))) (q (q (w 0x2764473806d185e 0x49c1548691122e 0x17e42fd8cc903aa 0x8a4075822b0bbe) (w 0x63c4d54cc9845a 0x84410783cb032e 0x194c4d689170b4e 0x94c03b8a5b0c9e)) (q (w 0x209c31687ab097a 0x20a4411881b0eda 0x29e411881591992 0x8a4075822b0bbe) (w 0x296a0c7c5e1045a 0x5643d580770c3e 0x1c6442a461f8eda 0x242c48f82a903aa))))))) (q (q (q (q (q (q (w 0x1df2664c6730cea 0x335e0ea8ccf80ee 0x300c20f8cc9041a 0x166c17f82f909a2) (w 0x49c5df8c2f1752 0x62c30f84ed05be 0x17e42ef84bf09de 0x187e2f0822901d6)) (q (w 0x1cf25dfcc2f1309 0x103c22f80f507e2 0x17a42f284b90642 0x56c5df859b09a2) (w 0x187c11882810196 0x13bc276818b0356 0x17e42fd8071031e 0x3ac11585df097e))) (q (q (w 0x330a0c7c22d0452 0x187e0ea85e580ee 0x208443087750fee 0x1784340818f0e7b) (w 0x19720c7c2290bbe 0x65443d468196ea 0x1dc4724b759032 0x2374601c937177f)) (q (w 0x8f413f876a9993 0x834154818b0462 0x33243be81d5024e 0x1d4432e890b1262) (w 0x187c3c04cd98c06 0x336666c8cdb90fe 0x62c5a584ef104d 0x8440928121039e)))) (q (q (q (w 0x24dc4988151041e 0x94c03b88dd0cba 0x20b43b6862d0c06 0x336441488231036) (w 0x8ac114818f01d6 0x177c2f084bf045a 0xde20c7c0710bf2 0x10c5684cd9810a)) (q (w 0x2b2a568c211041a 0x7241064cdd822e 0x27411d827899bf 0x338e042898499c3) (w 0x1fdc672c9d51309 0xa04065827f0316 0x2140a94ce784ca 0x7240d7886099d3))) (q (q (w 0x168c10788e70976 0x194c4c789ad122e 0x8f40a9898d0c9e 0x1fdc2d485fd0b66) (w 0x214675cce7101a 0x49c4cd4ced8fee 0x16324cdc5fb0222 0x194c505858d922e)) (q (w 0x21467681531042 0x2082676c7f70bf6 0x83c0e482b119d6 0x213453e8653122e) (w 0x33b441f84951336 0x339c40682650bf6 0x266e3fb877500ee 0x7241588b8b1041))))) (q (q (q (q (w 0x245c108820f031a 0x55c3d98a5b0ca6 0x34c06c80dd0f2a 0x216c41980771336) (w 0x99412985fb0fae 0x1dd4673880d0fee 0x2d9e1e38b669337 0x2ce25c5c9bf11e5)) (q (w 0x133c2ea4b398b52 0xcdc43b4ce789a6 0x33ae1bb837505ce 0x239c40a819510ed) (w 0x2cc20b4ced8422 0x33c61f7845e99df 0x295e4058cbf14ad 0x542679c23d1015))) (q (q (w 0x10d452f4cf580ee 0xe740fe854e94bf 0x148a1cec58b0b0a 0x22aa277c4ef038e) (w 0x278a2a7c4a50222 0x276429648ab88f6 0x33e6015830499ef 0x1822179c6b105e5)) (q (w 0x258c32e4cfb8246 0x155419f854292c7 0x33f60938a668aab 0x17fa67fc9c50ee5) (w 0x8a442b4d018ad2 0x341611087d49a07 0x113a683c0dd0c11 0x1b5c4d34d0986ca)))) (q (q (q (w 0xa7614e8a6a9a17 0xeca686c1330971 0xf6c2d74d0f88f6 0x202c11e881e87b7) (w 0x2cc62d48b308b5f 0x29a2688c9371131 0x8f45334d138256 0x345e60888b29a2b)) (q (w 0xa3c513867d1375 0x55c3c98cbf1822 0x8a442b88591016 0x1ec233ec84d0ee6) (w 0xea442c867d1156 0x8a442b8773109a 0x55c65f88988cfb 0x222c5b983869157))) (q (q (w 0x34660ad8a5696e7 0x346e147815b0f25 0x5643d881171a31 0x202c42c867d1a36) (w 0x1804644467d903e 0xdc61b8884c9a33 0x185c35583c51785 0x255c2c382bb074e)) (q (w 0x194c485895f0c3a 0x295c66e828b0c9e 0x56409387930f62 0x13e41a4837102b6) (w 0x17642eb8561083e 0x17c42fa85df0a92 0x1dcc3ea82530b66 0x213c41882250442)))))) (q (q (q (q (q (w 0x1c442b880b0fa6 0x295e1d4874c86e3 0x19f25e1c47b0e99 0x2a5a1b8c81f06e2) (w 0x176268ec475065e 0x2dcc2fd85ef1a12 0x20f403685751a3a 0x57408b8aab02a2)) (q (w 0x234436a88ab0f62 0x16cc25286ed0dc6 0x8843b987d50752 0x181423a8851044a) (w 0x207c426807110ae 0x2da236ac3710cfa 0x3414428891508a2 0xdc433e86d5044a))) (q (q (w 0x19f627c85d686e3 0x299a36ac0dd02a5 0x1974343823b19c2 0x9be13781529157) (w 0x299e146818d04e5 0x2dce109814904f1 0x1dca670c11f19f5 0x34160a88cfb80ee)) (q (w 0x8ca683c0d91a0d 0x72c0e98193031a 0x34260ac87b08467 0x207a4f2c1d513c9) (w 0xf6c2d34a239446 0x1cec0c483db8b46 0x18d430b86a11a3b 0x184c0e98d128d43)))) (q (q (q (w 0x1d444d685a70142 0x4a609486129a27 0xa244d480150421 0x9cc13c81d30396) (w 0x213c41882a314ce 0x1a1c11e81950fa6 0x1974455890b1262 0x842455c1950ea2)) (q (w 0x26a611e82790292 0x5e40c485ad0b45 0x64c09486f18de2 0x299c0e981cb1352) (w 0x8f44ab89e50546 0x242c4d689310d0e 0x20c445587510cba 0x202c40f87d3109e))) (q (q (w 0x216430183710fea 0x181467e4129909a 0x215c405881f047a 0x4a6426812900e2) (w 0x84a151c1cb0419 0x19744988a690292 0x22ac0e98d069157 0x9e453382890c6a)) (q (w 0x24c434382a315e6 0x20c442c86030cba 0xa2611e87d3109e 0xe8c38986a505dd) (w 0x13742c5839d072e 0x33c14c49a98c0a 0x13fc32c8ad10d16 0x65410880151352))))) (q (q (q (q (w 0x9e445581d504b6 0x1be438e82a315e6 0x1d4c31189310d0e 0x1c442b86050cba) (w 0x65411e82890b72 0x207c3e9884f1062 0x21341b887f51016 0x13841c140cf8252)) (q (w 0x213202ac1ef00aa 0x202c1b887f50512 0x46c15f41ef903e 0x180c53d411b8d36) (w 0x16b430b4289847a 0x2840c485a50de6 0x1d444d686f11a26 0x82c378861302aa))) (q (q (w 0x7540e981cb053e 0x64c0c6823d0512 0x1d4449b89ad03de 0x20c442c860311ba) (w 0x202c40f87d3109e 0x4a442683710fea 0x1bcc68e41ef819e 0xe7468387128513)) (q (w 0x74c1448617037e 0x9e412d88ab03aa 0x213c41882a304e6 0x24c43a889ad0fa6) (w 0x188c38e865d0d0e 0x52410742898c0a 0x1f4c41887e6853f 0x161418b850a8547)))) (q (q (q (w 0x27d218bc1ff0b12 0x4ac18b86590236 0xa8c384873b07b6 0x29a414f829d04b6) (w 0x16e440587d3109e 0x24c44d6807110ae 0x33cc311871d0cba 0x2844dd411b8ea2)) (q (w 0x624379861504b6 0x1a8412f85a30b4a 0x46c0ea81d30396 0x33cc1448193031a) (w 0x1d4432e89ad0d0e 0x207c3e9884f1062 0x33c2dc81291016 0x215c30283710fea))) (w 0x33e42681ef00e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(20,12282093703),(21,1071983720074961031),(38,126033247002113479417102347),(42,38718451175941767950235793873742168235),(45,1126011519823593628),(52,923333041904107668),(56,2040049),(58,10035389107500035932167),(67,1582191371073917348503010435743750),(75,6428493989443879797591716527192528137184452770898135415398406),(84,127242468005662085500534803),(98,100065759387671),(100,116560246309013),(103,1008923976758902870),(117,1425454),(125,38690090808156164995727385),(126,86448231532086432966516750),(152,12483526811),(153,1026944424327389391),(160,100617462005907),(165,4464359791306752598030),(175,80273610948643),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(188,14905419600110310195234),(189,99515601338502),(196,194620672491619),(199,16846299368),(205,10846928735012546469894),(206,10847144907794660253702),(207,2068969203979630533421375311396870),(209,8412557571358731853959),(214,69823804979453883109982342),(215,1085498367852429482),(216,1035923583082487942),(217,69520872399639044158505094),(218,1035927981531652230),(237,163425616307353245215308726278),(238,10994736874783114616842),(240,129207784300717),(248,1053944579064430763),(249,1053937981860438154),(250,1053944578930204810),(281,2028404386284037923464322595741730),(293,102266796671155),(294,100067639189650),(295,102266662445202),(296,3039519),(311,1288060833200660494),(322,100615380688935),(336,614090803816416130059611087046),(343,102816619511955),(356,1121523315976560841),(359,14794739153262386675778),(361,131955691233486),(370,12215181455),(375,12027664488512367419398),(376,12027736546106405347334),(377,15053002578592818323462),(378,12027736550504854511622),(382,9187519002281500024982),(385,8523395679932774531207),(386,71939609680763667063554182),(388,569519823360496332880223518854),(398,127243279833567804797796360),(399,7504788689187307978678088982134850),(403,16711819465),(408,247614305056168015007240699910),(410,15201238631799732445264),(414,12175328513094859710474),(427,1630361895557636173),(431,9150666053125917802668),(440,963872587053916246),(445,1589841044790116432),(447,9187505493132019638479),(449,936862535504150670),(450,1099008066752938141),(472,38689795678261535324848142),(473,1558296054108479517),(475,1085492869623087313),(476,116009685147786),(477,190221350682650),(480,247614305056154502556540813318),(484,1121521666642092236),(487,14564352151),(490,12618009843415447429145),(493,13726043988679308247090),(514,71939498959767378251604110),(515,1085496716772884681),(517,12550815914),(533,188567989174286),(550,1666468765820928050),(551,1121521666105114777),(553,1126002722925133963),(554,75263934283242612441890950),(555,125359158403281),(556,1117015867454570701),(558,1117015867454570648),(560,819754099772031030),(581,125359158263965),(591,3039360),(599,134155519795372),(600,68917073721254765218939019),(607,1917155),(608,1884387),(609,1126036260445905051),(631,9150666055327894225062),(633,127558852591782),(640,2454431560583041301546289728946210),(644,7627077366491404415415201427030088),(646,7302553858654636807934968194465862),(653,16779215021),(655,1080992019110232232),(656,74961998034795331998515350),(657,74962256325246109491724454),(669,16846184619),(677,153825742750172195952898288667683769876514),(679,5719067176934753042446),(680,1639371844329504812),(682,75566756128543769246671018),(688,1080994218401956012),(702,1085489570551292105),(710,233657696903182),(712,579425459516229991292528443406),(713,137454793007317),(715,4722803382616941322266),(727,963872587053187123),(731,136355885252788),(735,1008919573410086987),(739,111225898316026437010325561),(742,1630362445917511754),(750,9224430485583491883162),(754,32438747480081),(758,1126034063033598157),(763,3473536),(771,1837539574521135200),(772,14351864145614343323654),(773,589330491578245561001303982219),(774,14499438098204019736582),(775,14647012050793696149510),(776,128451098641342737766514699),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,1878033483897847834),(781,3449143),(782,3481969),(783,58827831894033),(784,3547451),(785,3383424),(787,129660319644891343849947155),(788,126033542186047456325828627),(790,837768498281513018),(791,3481873),(792,3514641),(793,3547409),(794,14315123789751604543522),(795,14499591230488700059682),(796,14647165183078376472610),(801,3449113),(802,3514649),(803,3547417),(804,3416349),(805,72846340961487379959759016),(806,3383583),(810,8590147598),(811,2351232),(812,14794739135668052885538),(813,14499591248083033849922),(814,3539072),(815,1801510777502171232),(816,1819525176011653216),(817,229255959691314),(818,3186983),(821,2028384577127457100133599765872650),(822,12550250589),(823,2711851),(824,3383599),(827,20334166030),(829,38689795660247136815333390),(830,16712106089),(832,70371898638374),(835,3547447),(838,3350841),(839,1126036262728073396),(842,9224444022773874122891),(847,80273610948675),(848,61479228956678916948735770943967002658),(849,2028448957264014187361744988487686),(850,3187015),(851,30226208005707572233650182),(852,14942313105852063088706),(853,15052993570294320398402),(854,3318097),(857,80273610948709),(858,262473514573395310948597170186),(859,13577929659111942529104),(860,1661872248267030542),(861,1562793056464879630),(862,132506923581610),(863,16175161566),(864,3514703),(867,1035908187906162790),(868,4722875446808653004817),(869,137455128510669),(870,4722803382616941322262),(872,3514711),(874,157233853874183),(875,2842911),(878,3514715),(880,1080944184179867760),(882,188022394642454),(884,827011049595584431782963568654),(885,702641815480746012),(887,1116972981198831736),(888,67133518578305132504567109716080394274),(890,3383655),(892,3449191),(893,2941056),(894,71939498950755776856178823),(898,1053922586415644778),(899,441401147832811542),(901,2973999),(902,3948044635120364806186),(906,1040433780786364585),(908,188022394642502),(909,15906717905),(912,9150593984535890436142),(913,71939277558301698439897227),(914,75566645434563580237529226),(916,3383667),(917,4280086005355043438630),(918,3449203),(926,1053965470590681184),(928,13651716615067291852882),(929,8302034751047790600395),(931,8781650092566124257351),(932,299616552525258930575983132742),(933,29058621462),(934,70375254491216),(935,1080992019110232231),(936,3408000),(937,3440768),(938,1026919683100868776),(939,48384350298126),(940,157236001726489),(941,1053937981860438171),(942,94018714427538),(943,9224214307853105856658),(947,70376328364112),(963,684627416971264024),(978,481935742965358606),(993,783706608773414958),(995,819735405792378934),(997,837749804301860922),(998,157236001693725),(1000,927840490828922958),(1002,963869287847886934),(1004,1008886590141939808),(1005,614091106047866530116069335240),(1007,360331405865205774),(1009,355825057190330382),(1011,15089733922307694616582),(1013,137454457438415),(1015,1823994135250690054),(1089,8781695141208057626798),(1090,196819561537603),(1091,196819561537571),(1092,16644923565),(1093,8781650092016033931406),(1094,166029410254865),(1095,1639371844329545772),(1096,2941231),(1097,9150621011627119288416),(1098,9150621011629736509529),(1099,9150666047626010296409),(1100,19193618454),(1101,137451504287771),(1102,3449209),(1103,3088753),(1104,1697927435847008336),(1105,123157785346075),(1106,1026940026482163865),(1107,23018520590),(1108,13872496542763753201752),(1110,23689609230),(1111,137454457462991),(1112,576509136654090295),(1113,70375254491224),(1114,70374918864922),(1115,70375254458448),(1116,1080990361252012113),(1117,3481959),(1118,576519583088295974),(1119,126450682683407),(1120,544999334170386520),(1121,614090803816416130059610947782),(1122,8781623074816718921863),(1123,8523422700980246069390),(1124,589328375662890811123247399054),(1125,1071952929722843179),(1126,3022976),(1127,70376328331344),(1128,3547423),(1129,1058448728514674830),(1130,1360143716006092842),(1131,100617059246215),(1132,233649375363086),(1133,1080949679992873053),(1134,3506304),(1135,2482463),(1136,157236001726519),(1137,6937173411010628892440901508579343),(1138,19193618446),(1139,1360145915297783822),(1140,932354531118465040),(1141,9261202387537900388491),(1142,75566387121594256193806486),(1143,20334198798),(1144,157233853964302),(1145,132506923630800),(1146,136904768675993),(1147,9224457535222628237514),(1148,188022327394326),(1149,12550815898),(1150,963850593868234838),(1151,3514721),(1152,3481935),(1153,2744448),(1154,2951834876849175216142),(1155,1292603468309823568),(1156,235851150450710),(1157,3416379),(1158,2580767),(1159,2028448957264014187371642338213922),(1160,1040449725382910154),(1161,1288072928096919569),(1162,125359426871496),(1163,3481903),(1164,3383607),(1165,1292563883072208918),(1166,16779092188),(1167,3449175),(1168,2810143),(1169,396364600662245398),(1170,137455128600798),(1171,15384850285796444545043),(1172,3122240455364105195389349438561857214248787978),(1173,1126029112009679002),(1174,2482304),(1175,70371898605582),(1176,3547439),(1177,238047421841422),(1178,9150593984536427307062),(1179,3514655),(1180,136905573982361),(1181,16712106153),(1182,11548112178695171801122),(1183,1026921332099694739),(1184,14315123807345938333762),(1185,2048229),(1186,15973728443),(1187,137454927225047),(1188,137451504287917),(1189,137451504287883),(1190,12550750362),(1191,194066956763150),(1192,194066956730382),(1193,38689205310393582581235726),(1194,137453853335727),(1195,1414163272303042586),(1196,810742502202212376),(1197,3383631),(1198,2892111),(1199,3416411),(1200,414378999440523286),(1201,576493741612023834),(1202,71939609662749818444439694),(1203,229254349119514),(1204,1085491220087185486),(1205,2744607),(1206,1292577078822617102),(1207,136354475286641),(1208,1117015865105063990),(1209,8634116676221453066444),(1210,72543149739883262246043662),(1211,71939277558301698171453574),(1212,396364600662237198),(1213,1040432130981970062),(1214,13208413754460270542886),(1215,1053965465020031072),(1216,123155772080155),(1217,1117019166458519654),(1218,25841073569806),(1219,968389382498336903),(1220,1035913683047768091),(1221,1035930179346415643),(1222,8590114830),(1223,136355549806721),(1224,1126002723462226090),(1225,2040037),(1226,102816619372691),(1227,594283158208390865837534789774),(1228,131956429463761),(1229,9039913525041905909856),(1230,589330189051575192122328989834),(1231,137451503247403),(1232,15200693644016407478328),(1233,8781650092015765012561),(1234,1400645325454360590),(1235,1558304301116940317),(1237,2170465435547780508135207559380998),(1238,3416435),(1239,128654538793098),(1240,117657945169943),(1241,8191291231260732743815),(1242,233649375363110),(1243,71939720181062681064751242),(1244,1085491220020134095),(1245,1396148323836420118),(1246,9150422825756194070571),(1247,1085492868750647503),(1248,16779018357),(1249,9224444022773874024587),(1250,111225898316026437949988881),(1251,8633913996085943459883),(1252,203426093613106),(1253,1103505068840812700),(1254,134156593750236),(1255,1666385743700254775),(1256,136355885293748),(1257,137453718905011),(1258,123151745146895),(1259,16778174557),(1260,3481963),(1261,71939720343210412343918790),(1262,13355929156954310008879),(1263,3416427),(1264,1040450275608486035),(1265,66526963794000),(1267,1085497268072218825),(1268,8781695141208057757735),(1269,12282150963),(1270,1076474122610204806),(1271,129205167055002),(1272,69521425950599287017750662),(1273,1013428127551529110),(1274,29922832695026112912244742),(1275,1008905284121591904),(1276,1026942225639637192),(1277,8191291231262544879758),(1278,8191327264458147061907),(1279,614091106047893552814687387848),(1280,128656552321179),(1281,1026944424662982860),(1282,137455128527055),(1283,100616656593031),(1284,2029367053930761338902),(1285,1126034609567867050),(1286,1126029664986939562),(1287,1612398074985767010),(1288,14832787602),(1289,1058442130840731787),(1290,8781713157805590528187),(1291,14564352146),(1292,131404190269594),(1293,13208377720165357658150),(1294,927841584031424563),(1295,1085496718115152076),(1296,15839494331),(1297,963872585308356635),(1298,977398780709625990),(1299,1585329197751664657),(1300,100059182391311),(1301,100067235512335),(1302,157236001456153),(1303,100617461874835),(1304,50582501416982),(1305,270248416054034446),(1306,576519582350196815),(1307,84629271881429188815798289),(1308,247613398214211335395356065798),(1309,252231819058135054),(1310,13873054995715153789016),(1311,16040952028),(1312,4722803380417380696078),(1313,4722803380417313587217),(1314,157234122432534),(1315,1040449725517127830),(1316,4169401058206027431950),(1317,71939277558301698171453607),(1318,70374046162970),(1319,522471439019425866),(1320,1612398075187101799),(1321,66526963761232),(1322,1292563883072307222),(1323,576522881220706321),(1324,137451504222355),(1325,19193372686),(1326,13577312604388730871887),(1327,12987084355170791448649),(1328,126455515504774),(1329,576509136654090262),(1330,1914100217960824912),(1331,11437526291494759424041),(1332,576493191252230170),(1333,576491542320398358),(1334,67103352950441142543122578),(1335,8781650092566125297799),(1336,8781618568468245332103),(1337,69521425955105635693084872),(1338,1053969319686693030),(1339,1121520017039089872),(1340,1035928531555958952),(1342,157236001693722),(1343,1067476821644869837),(1344,71637267540896366603174088),(1345,136903694917843),(1346,13208413754460270772294),(1347,1058471271858864328),(1348,14161469587),(1349,136904701575337),(1350,12987084350772745011279),(1351,238055474978830),(1352,1126002721515823251),(1353,172627285393450),(1354,12281339943),(1355,190221686227003),(1356,1008927826257715356),(1357,38689205310393584729014289),(1358,1896072624640639014),(1359,614091105974102072920221810888),(1360,75566645439072129009696972),(1361,1630433364417462314),(1362,16779214957),(1363,1040450275608510671),(1364,1612380482799722594),(1365,157235464585233),(1366,134702389682322),(1367,12282380423),(1368,360331405596770321),(1369,157234122645529),(1370,360331405865205777),(1371,508950193568432145),(1372,8191327264457341853834),(1373,190225914150986),(1374,157236001480729),(1375,238047421874190),(1376,7932924206094562181166),(1377,70374582886425),(1378,8590147606),(1379,12322888955985366491143),(1380,98416425255046),(1381,157233853972505),(1382,70372435378201),(1383,137454725947614),(1385,16711917781),(1386,3948071662766114136143),(1387,127005875363990),(1388,137454725898447),(1389,70374918905882),(1390,1126036262459179181),(1391,10134487066),(1392,1044962122311327951),(1393,8892389116999087431892),(1394,999917878962077719),(1395,1071982067720773774),(1396,544983389170769934),(1397,75566756128543770521747660),(1398,8590172174),(1399,1080994218401956011),(1400,1589841044790149200),(1401,1396148323836420134),(1402,8634085135073625366571),(1403,70374045990929),(1404,16711876821),(1405,70374582853646),(1406,137455665381589),(1407,2068998919981883390543564107759622),(1408,999917878961135639),(1409,16711950549),(1410,3039579),(1411,963832449174519889),(1412,1035953270701809766),(1413,1085498367919333575),(1414,15772401871),(1415,16175161564),(1416,136905036882101),(1417,13466573562360965169186),(1418,1558304300445851707),(1419,508950193568456721),(1420,1040455773166624934),(1421,999917878961135687),(1422,999917878962192582),(1423,4722803382616403951638),(1424,130857656107195),(1425,13208413748962376736809),(1426,132506923507913),(1427,1126002722589614219),(1428,129205166907531),(1429,8670996651920655474888),(1430,1126029112009662618),(1431,1040453574210543817),(1432,203426094538802),(1433,2974031),(1434,3947963563176487993358),(1435,71939646596776408078729384),(1436,16711065689),(1437,9224457533572756660429),(1438,1121521666105204940),(1439,69520097640890996886749318),(1440,13577925153313291903056),(1441,1067482319605629128),(1442,576522881220673615),(1443,247614002861602096447494873094),(1444,931005871208085898440947269720),(1445,2089335797133173826439968242941962),(1446,16712007861),(1447,10883876259756947619846),(1448,136903963140277),(1449,9224214310052733280426),(1450,1126002723395109034),(1451,74055525062545586970345652),(1452,70376529608786),(1453,1126034062295335068),(1454,396364601266216977),(1455,15772385453),(1456,15772475614),(1457,252231819058159630),(1458,137454725857485),(1459,1666395639640449079),(1460,16711876789),(1461,129207516127419),(1462,1013428677844304070),(1463,1876088),(1464,137455329960109),(1465,767614100285683728870908674075),(1466,9150620988537844391975),(1467,190221686292539),(1468,190229672329275),(1469,125908511481958),(1470,137454792646835),(1471,1049460773398061206),(1472,13726043988679308509266),(1473,1121531012692148424),(1474,846849518089030855946956030024),(1475,19194404878),(1476,614085967522769790940818358418),(1477,8892389116999087325391),(1478,157236001693710),(1479,8191327264458281705673),(1480,118761685901513),(1481,8486511180284925698087),(1482,819750800968704143),(1483,13577925168706454691948),(1484,1026942225639629000),(1485,137453719101613),(1486,13355929156956256165935),(1487,16616688715103144019930474951534026758),(1488,15772426447),(1489,508950193299996689),(1490,7600896290026131243034),(1491,594283158540450264216363139238),(1492,13824811023),(1493,12322888959833724805134),(1494,13577380161131920351249),(1495,70374046162966),(1496,1540279456911474743),(1497,927843788289327131),(1498,1080966175620202523),(1499,131951865233435),(1500,12322934001327489499150),(1501,827016490278240978391219650574),(1502,1026919683100893330),(1503,157234122579985),(1504,227055325863962),(1505,70375254392861),(1506,1071983720075149383),(1507,136355281068212),(1508,1080977166776803345),(1509,116010960453811),(1510,1008908581582118970),(1511,1661887091741155342),(1512,136123913954124955811270482328714163101705),(1513,1504261104783188038),(1514,1504261104783187982),(1515,8670987641421523443850),(1516,1058473471284658342),(1517,1117005965339402321),(1518,137455330009327),(1519,6899884019970099830931),(1520,1035927977034801206),(1521,1099010266178740396),(1522,75566645434563579969233071),(1523,1126034063369257132),(1524,4464621031975742021649),(1525,1126029664517234888),(1526,1121530463741853863),(1527,1103504516803109003),(1528,1585329197751697487),(1529,13577380165530571079783),(1530,231453774987314),(1531,72846193360510996046348500),(1532,137455330009323),(1533,1558304301116940314),(1534,569519521424225368697598492872),(1535,13355929156955920621615),(1536,9187528014429429596364),(1537,235849203965969),(1538,1076488417939357864),(1539,9150422813659485626426),(1540,9150404799260976144438),(1541,1558296054444023837),(1542,1117024664621293736),(1543,1008923974476701785),(1544,1117015867252736089),(1545,1121518367436062921),(1546,134704335896755),(1547,128108541386920),(1548,7896134288640320413774),(1549,134702456807590),(1550,75263823598275122662138006),(1551,8634085116382599127127),(1552,16443400338),(1553,102266863780006),(1554,9003092100538456178860),(1555,9003092100538791796908),(1556,1116991675178483832),(1557,15772401839),(1558,130303671771274),(1559,1085491219280551951),(1560,71939720343209862184943754),(1561,136903627759817),(1562,1044958273214808153),(1563,9224214306202697523334),(1564,8486321995566612815926),(1565,927841582420713487),(1566,102265050841115),(1567,16617053857906804222925970537476907014),(1568,14832787611),(1569,129205167038618),(1570,1612347497450889254),(1571,927827291655512092),(1572,13208337187767973437478),(1573,9224444022774076031182),(1574,1126030764498788558),(1575,69520097627382948394500263),(1576,9187577558970112794791),(1577,4827783005190447963240506927964294),(1578,9187577558970112794774),(1579,619041959436878880846095171756),(1580,102266863780009),(1581,12483748009),(1582,1008919573812740177),(1583,12618581870388051640342),(1584,1558304300445851674),(1585,1630361895557521450),(1586,85772309971079),(1587,85772310077578),(1588,136905573982421),(1589,123160134639768),(1590,75566497644414567269679278),(1591,69519986937908557700620435),(1592,132506923532475),(1593,118209782366361),(1594,1071985919031697595),(1595,137455128510637),(1596,203417436569687),(1597,1126030211521331373),(1598,963879731866034322),(1599,124806650757288),(1600,8412557571359201657000),(1601,68915413320611904489603206),(1602,8412526040113757872262),(1603,9224214310602556170407),(1604,113643749955257346237980728),(1605,137454054662319),(1606,3166841946425577600608726120151796729356886022),(1607,137454457438383),(1608,15089733908563463725062),(1609,123615100178949695544115210),(1610,12987084350772745043985),(1611,5071181825766974788531145231663272),(1612,8412557571358731862166),(1613,16376496315),(1614,8006783227888810475654),(1615,1126036262123692212),(1616,68916963067816319242567830),(1617,1540297598852866070),(1618,9187491977930661314694),(1619,8781474434036232470663),(1620,9224430507025579237546),(1621,9224489061519464030388),(1622,118209782366355),(1623,127005875388591),(1624,1053941280395296874),(1625,8590417934),(1626,8412526040113959207050),(1627,8486430115490425069607),(1628,2373289537630070148210128476233734),(1629,12483526683),(1630,963872585039691799),(1631,117659959230487),(1632,100953939941889616323723278),(1633,32438747480078),(1634,68915413320611903080284176),(1635,1035926881885814886),(1636,70372703985681),(1637,123707540848664),(1638,128657960812568),(1639,128649974374415),(1640,463901001343221774),(1641,463901001343221777),(1642,8486340027003861131311),(1643,1053874751552184335),(1644,1504245711217672239),(1645,1117021358501879855),(1646,1288061932712206361),(1647,166037731794982),(1648,14351864159359312551942),(1649,43433863725078),(1650,1008859096243552278),(1651,16711983320),(1652,157235464757270),(1653,100953940049923780578500622),(1654,91282533493058972573622286),(1655,8191327264458147258515),(1656,9150688561780017922200),(1658,157233317101585),(1659,1914089222441812010),(1660,71939609680763667063554191),(1661,117653515919375),(1663,911188551168300745540479230038),(1664,137455128527023),(1665,117659489140822),(1666,1288147146943881242),(1667,14351864157160289263626),(1668,123709420126236),(1669,1292591923102081053),(1670,68917073752787110309036239),(1671,1558298802887548957),(1672,28790186006),(1674,576493741612130330),(1675,74961665921305922442633308),(1676,13872496542763753201720),(1677,8301998670015780823095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2485004,get4 s2485004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2485004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55208dc49f0b45 0x65437841298cae 0x72c53382730c26 0x37406c81d503a6) (w 0x29ac53489ad0d0e 0x32fa095c7510cba 0xa2613a81ef82b6 0x6bc2f784bb1391)) (q (w 0x21542ef85530ac6 0x26b415481c903aa 0x19fc14441af9216 0x4ac3008857035e) (w 0x1f4c4278831024e 0x4ae3fa88591016 0x16bc0958d1b10b1 0x33c1b8880b103e))) (q (q (w 0x56c65f814e8257 0x202c4ab8693126e 0x33ec0aa41af824e 0x1a82144c685126e) (w 0xaec4d6891711ce 0x1ec4327865300ee 0x213c0ac814f0ee6 0x96c14581950fa6)) (q (w 0x32fc14489bb04f2 0x49c0d7815b0f26 0x4ac405823d0b72 0x33c1b887f5103e) (w 0x6be06887e68257 0xa2610082070a85 0x169a14ec0cb1131 0x11d4459429f897a)))) (q (q (q (w 0xc5e3a5865c8547 0x16cc28f832b0bb1 0x2c4c2a84371969a 0xc9e1938bea873b) (w 0x233a24fc18b1845 0x277c298450b89f6 0x68461145af8ea2 0x1bc604288e48d17)) (q (w 0xa0a384c0370129 0x22ae44c874b8196 0x308a4d4c4f914a1 0xcdc4ee49c98306) (w 0x127e24f821093bb 0x84c0a9818b0e95 0x183e307862a93cb 0x51a011c023021d))) (q (q (w 0xf1c2d2462b985a 0x22b645684a694a3 0x29f2535c2df09e9 0x1b44c64a7b926e) (w 0x54c46f821295a3 0x2c4e03b898491bf 0x29f2616c0010c79 0x193a679c0e114aa)) (q (w 0x107c372496792ce 0x344e20f810e99fb 0x87a68dc0791319 0x1dc4c6408b8116) (w 0x347e59c85a49a3b 0x2e34690c0770ec5 0xe5c3bf4d238f9a 0xad25e4cbc90ee2))))) (q (q (q (q (w 0x2fbc0054d258402 0x34962fd8d249a4f 0x263436083fb06ed 0x2202694c8dd116e) (w 0x129425183a9084e 0xf1c331864e9a57 0x17ec4a54d2d94b6 0xfb4195845a9297)) (q (w 0x32d2697c5d90bae 0x26b45284cb58016 0x134464d4a518ea2 0x247c3724d3189a6) (w 0x107c62f4d338ca2 0x34de28e82dc9a6b 0xfe636e83f908dd 0x34e6006800b025d))) (q (q (w 0x259a595cb2b1429 0x34ee3e6847b0232 0x150a69ec0770efd 0x7960f2855900b6) (w 0x2caa69fc5fd0bf6 0x1b2c16e4b2b9686 0x6544974b438916 0x1f468389409a83)) (q (w 0x11c452d83d70696 0x257c18a88d108de 0x1d443a6865d1166 0x350e08c847b158a) (w 0xf5c1a58081187d 0x11bc2388a5b0796 0x22cc4af831511a2 0x11ec3a8874d0cba)))) (q (q (q (w 0x35163d88c3f8232 0x351e64d8265193d 0x1df25e0cbc10dc5 0x30fa6a4c77f0aa6) (w 0x1eec43588370fc2 0x31ee2fd8c7a9a97 0x22cc46e83f91589 0x1b4423383fe87f3)) (q (w 0x353646e88b3158a 0x17ec0c1820316a5 0xac44a581f296a7 0x32d42a04d4f8bf6) (w 0x35462fe85fb18fe 0x1292596c5fb1659 0xad423a81c9129e 0x31da6a9c5fb0be6))) (q (q (w 0x1f343df4c778bf6 0x282c1264d559032 0x35660b4827e9aaf 0x24726adc0070016) (w 0x17ec16c82db091e 0x357e0658bae9abb 0x17ec15a81ed06bd 0x358e2fd8b549ac3)) (q (w 0x2143f1c3370fc5 0x21046a187ae9acb 0x359e404882f0f9e 0xdee1cb837b17e1) (w 0x3226b4c1830499 0x14c09740c987ea 0x9be137821087eb 0x39c05c83070831)))))) (q (q (q (q (q (w 0x342a073c12f000a 0x21f4042815108f6 0x1e92183c7bd176e 0x21bc6a147a588f6) (w 0x1ef440b88390fca 0x32d469c82b69a17 0x12043554d398bf6 0x8c0d844818906)) (q (w 0x120e0c589528047 0x296a4a9ca8f0505 0x49c1fc4a8f91a2 0x208c61f87aa9ad7) (w 0x35be3e48d6d9036 0x35c65d78bb31589 0x35ce093847b07f1 0x263432e80cb12a5))) (q (q (w 0x1eac08c83f892a7 0x35de0ea8a689aeb 0x254a6bccba912a5 0x7544b14d7b80ee) (w 0x132c26385c892c7 0x35fe32b86f09afb 0x1d026c0c38d06e9 0x17ec0a783f90196)) (q (w 0x23443a9872d078e 0x8c468f47418cba 0x4440a482b30dca 0x247c1e385fb0e82) (w 0x32d23a0c7530e5a 0x31ee2fd82b118f6 0x34c463d8b530ea9 0x107c24d8b4096a7)))) (q (q (q (w 0x257c1a584709683 0x31ee23c87510e9a 0x20c442787d31a89 0x31960018c649a3f) (w 0x1a7c0af86b3187d 0x320447d415f8dd6 0x1ace3aa8d388d3f 0x3316003800d1989)) (q (w 0x201269cc2650ea9 0x70c6114d45824e 0x356a6c2c5db1b07 0x5b46ac4d5b8eaa) (w 0x26f64de887e9b0f 0x84a071c63f01c5 0x9e231fc16302c2 0x266c34749a5934a))) (q (q (w 0x275c2374d898bde 0x275e2fd83c70b4a 0x362e1ba85bf10c1 0x363623886a708dd) (w 0x1c9267cc5fd19f1 0x351a392c5fd0bf6 0x6546244d478bf6 0x1c00686ea9893)) (q (w 0x3437046eb8016 0x169a6c7c00b000e 0x243a6c8c23d078e 0x364e3f2886f1072) (w 0x2a8429f835b0be5 0x36262fd8d888a7f 0x14fe2fe85fb0a7d 0xa6205cc0b90565))))) (q (q (q (q (w 0x8c413c4299927a 0x62c5e2493d8562 0x2a4e0ea8a929b2b 0x2a4a4d3c47b134d) (w 0x18b46588d97847a 0x123c2f94d9988c2 0x3664168820702ae 0x242c2fd81c70a3e)) (q (w 0x112457c8b690ea2 0x366624b88f500e2 0x71c6cdc2011969 0x23d45b48d991ac6) (w 0x36664c984970892 0x84467681611ad9 0x197449881571752 0x7245c3894c9adb))) (q (q (w 0x24c46b68ba9041e 0x36226b6c65d11a2 0x16fc25e852b0a92 0x36646b6886110be) (w 0x35b6075875113be 0x2f240a88d291765 0x197446881571752 0x36660ca8c449a53)) (q (w 0xc1a6cec2011ac5 0x1814038884902ae 0x19cc4af89a69b3f 0x55c3df8ba90422) (w 0x367c5ba884b10fe 0x35b66b680eb0c06 0x19e449b898102a1 0x6540ab8ba90422)))) (q (q (q (w 0x3ac6b6885f101a 0x17ec5a98c9e9adb 0x367e0ab87b896a7 0x5426d0c1570f75) (w 0x269c6234da3822e 0x24046a5833706ea 0x2ea43a885f712be 0x3ac6b380eb02ae)) (q (w 0x21452d49a782ae 0x23440ab87b31acf 0x3ac4d3883f0cba 0x21f4038887e934f) (w 0x1c418388489b4b 0x212c3d287be860f 0x180c6d28ba9060e 0x55c4d380eb0c0a))) (q (q (w 0x2c5e19b8b16860f 0x1ecc41f807110c6 0x165459b4da782ae 0x369c4c78d89045a) (w 0x218425f85fd0eea 0xc1e6b689a7060e 0x269e4148bbf0ef9 0x211c3dd80851b45)) (q (w 0x241c52d4d6d9052 0x60c5f34da788f6 0x8ac3aa8d4e9b53 0x239c4234dab845a) (w 0x75443e4dad903a 0xe646d34daf9056 0x21fc3be87bb0c06 0x346ad4db1908e))))))) (q (q (q (q (q (q (w 0x36ce4a980ea9ab7 0x239c6dac11711dd 0x36cc301882d0f7e 0x2ea40ab80711b62) (w 0x2fc26d9c0eb060e 0x290c30e86e31682 0x181408b86530c9a 0x1df43dd8d6d1b62)) (q (w 0x2ea4414884710fa 0x5fc0c1822e9487 0x2d0462c822e9683 0x11d42418c2297e3) (w 0x17ec5f882070be6 0x36cc5e48b4101d6 0x120e07583071752 0x20ac5da88ef11cd))) (q (q (w 0x36cc52184830c0a 0x120e07581571752 0x2072521c0ed092d 0x2145d94bf1810a) (w 0x32046368d5a9adb 0x349449b8b869b63 0x7041088c810cf2 0x290c14082830316)) (q (w 0xc1c0758d311752 0x245c47344838906 0x244c3d94a438ca6 0x1ec5218db382ae) (w 0x325c4fb4a438eea 0x290c410822b045a 0x218442e80eb0bf6 0x1ecc58b87749487)))) (q (q (q (w 0x2184521886302ae 0xc1e1838483107e 0x2ea42528a5b188d 0x20b45df87808907) (w 0x24dc47f84830c06 0x150c0e4820f0cf2 0x11d42da848f06b6 0x8ac2f985ef18fe)) (q (w 0x1c42a9853f045a 0x3ac5d485fd0bf6 0x2f32241c157060e 0x23743a6893711ca) (w 0x239452d87aa8a7f 0x2ea40ab853e9487 0x236a29fcbc901d6 0x1b8c25284750d6e))) (q (q (w 0x17ec329864d0c3a 0xa9415c8636988f 0xc4c01c82330c4a 0x83c0fd80110376) (w 0x245c04980950422 0x193c329890b0c5e 0x1dfc5da8ab102a2 0x1f9443788390f7a)) (q (w 0x18144158849102e 0x2ea40ab80f90a7e 0xe62418bc901d6 0x7ee03885531b11) (w 0x15245ec84f90b0d 0x65416f854310be 0x2ac419781c90316 0x317455b820f0422))))) (q (q (q (q (w 0x187448b81fb10c6 0x1dd46d981170ca6 0x20fc40688210f66 0x17ec0ab8ba90072) (w 0xe607583070bfa 0x272a0fdc11715ed 0xaca241c5ef06b6 0x2fbc287851901ce)) (q (w 0x24e447a844904ca 0x55c2fd84970d66 0x39e116822b1326 0x128c250860317b5) (w 0x43c20f8abf0dda 0x4bc1688bdf0076 0x7241598c65091e 0x2fbc2da826704ca))) (q (q (w 0x354423a899b1416 0x154c2f985ef1a62 0x8b41158ba90bf6 0x3ac01c80e702ae) (w 0x312c65a40e7860e 0x31fc2fe85fb0e4a 0x55c0f2822e8a7f 0xe418385fd0bf6)) (q (w 0x15241d841e581ce 0x2edc4a68d530392 0x2f2462381510222 0x2eb21d8c98f1752) (w 0xb7c30e84f51126 0x317452d8ab10ca6 0x218c3d987751302 0x23d44c783b1107e)))) (q (q (q (w 0x2ea40ab85fd092e 0x39c0f281c70382 0x17ba01cc0eb0072 0x17ec2a98d5d1a72) (w 0x17ca0f2c22b01cf 0x8bc10382890906 0x17ec24b8c7303ca 0xe40ab83070bfa)) (q (w 0x3b40e0828283cb 0xe601c81e5092e 0x2f3423d8b9d0f71 0x165425f864b134e) (w 0x22cc23a85f30a92 0x24dc4ec8d55084e 0x3ac2fd88dd0bee 0x20b20f2c495019e))) (q (q (w 0x794301830799b6 0xe403880eb02ae 0xec619d861083cb 0x2184410861f0ee9) (w 0x79607581e50907 0x1dbc3bb87651a85 0x1d341d487630ed6 0x8bc10385f308ea)) (q (w 0x161e0758d0b0bf6 0x20ac6d785e50efd 0x3ac0ab85870c0a 0x242c6cb41e583ca) (w 0x203441088e10c9e 0x33c07581e510c2 0x1552067c039092a 0x123c260833f00aa)))))) (q (q (q (q (q (w 0x23cc1158c5702ae 0x17bc1f984d3137e 0x17ec2fe85530be6 0x272a02ac0cf0072) (w 0xa242f985ef067e 0x17f42fd822f040e 0xe4067815703cb 0x109c151405580aa)) (q (w 0x353c1328d550be2 0x237449b822b1b56 0x55c0388d310bf6 0xacc08883f8819f) (w 0x31c469f80e708ea 0x1540ab85fb019e 0x25c469d87be819f 0x55c03880cf0c06))) (q (q (w 0x21643018d1e819f 0x1c407580cf01cf 0x33e0ab8039092a 0x353c144c23113ad) (w 0x260424a884d0306 0x257c5a9803902ae 0x260453e864f135a 0x55c067884d101a)) (q (w 0xe402a849500e2 0x326c4cd89f687f3 0x33c1fc85531a7e 0x3672067c05502ae) (w 0x33c02a822f1682 0x1dcc03b8aec80ab 0x1dc6d340cf8f62 0x1dcc3d888570752)))) (q (q (q (w 0x24dc691876a87f3 0x155645b88dd0752 0x34cc69145879a16 0x161c302881701c2) (w 0x215c3028c3e8b0f 0x1ec43e98831109e 0x176c20f85870c23 0x35522c3c157092a)) (q (w 0x23742aa8937084e 0xfe4075898f1a16 0x8b40e38587131e 0x1540ab80eb092a) (w 0x34d454543f98072 0x263c46e4555892a 0x26140ca885f0aaa 0x194448f893701c2))) (q (q (w 0x8b424a884d14fa 0x20343ba898100ee 0x3ac01c815707f2 0x35cc3b6405580aa) (w 0x3ac4a980770ec6 0x57a1fcc05502ae 0x326464080e91296 0x8ac07583f9132a)) (q (w 0xfe602a81571aba 0x11ec03b896702a1 0x180c3df87810232 0x55c075807107f2) (w 0x55c075807101ce 0x1db2073c039092a 0x254c03b87411ad6 0x15566b58d7487f3))))) (q (q (q (q (w 0x17bc23a83f90d1d 0x102a1fcc5fb0be6 0x34b441585878462 0x1ef443e80770c3e) (w 0x16a41fc86050efe 0x3ac2fd81570bde 0x81c0f282011682 0xe40ab80e7045e)) (q (w 0x18443fa41e580aa 0x125407381e507f3 0x1d8a073c03902ae 0x24dc5e6847b177e) (w 0x39a0f2c8dd0aaa 0x42c1414555845a 0x18460e381c10bb6 0xa0c312c11115bd))) (q (q (w 0x26540af81c11ac2 0x5f40bf861103ca 0x1540738157140e 0x259c52d40e78aaa) (w 0x1dfc3de8bb700ee 0x55c073860511b6 0x15541fc80eb0aaa 0x39e0ab8039092a)) (q (w 0x9fa0afcd7b0ee9 0x245c108818b0512 0x193c329895f135a 0x26043ba807714b6) (w 0x1fdc42681570f66 0x15401c849501ce 0x15669785f08073 0x39e21480d51a99)))) (q (q (q (w 0x39c0f2cd1d0ee5 0x35ec3b94289892a 0xa2624a828901aa 0xa241fccd7b0ec1) (w 0xa2624c82090072 0x363a2aac0770ead 0x10e4425461190e2 0xe40ae468f8f22)) (q (w 0x141c0b0819e8d67 0x20b20cfc58b0422 0x23443784507824e 0x1c9621c882c8ddb) (w 0x3f6468863301f9 0x102a144c2891af1 0x34c46408741996a 0x1de63bc8cc48edf))) (q (q (w 0x1e32418c0770ed9 0x2ea44c647258e4a 0x259e03b815292a7 0x1dc3b0499581aa) (w 0x281e0a88a2d13af 0x2d4e0a886d717f5 0x238a5cecb6f0ea9 0x238e3a9898d123e)) (q (w 0xe344714bdb81aa 0x2f2445648e3916e 0x60c56e48ad9752 0x158c2a98c5695bb) (w 0x249456e84c117df 0x182e4e1860a987f 0x2c824e1c5df187d 0x31ac5874c3f8ad6)))))))) (q (q (q (q (q (q (q (w 0x102c1598cb518da 0x17840388add1902 0xc44f84c479a62 0x1072625c283083a) (w 0x53a64bc28309d6 0x147a64cc1531ada 0x33162ec85d7088a 0x336e0ae8205028d)) (q (w 0x106a685cba91309 0x49c3b64d1f8542 0x348e0a9814f00ee 0x348a697c2d708c5) (w 0x34ee0658d358cae 0x1a0269fcba9125d 0x207c42a8d4383aa 0x106c1f389be9a9b))) (q (q (w 0x291c17f8b7b1496 0x21452443e789aa 0xbfc5bd8d1e937f 0xa8459788c29493) (w 0x292e26a82ff16f6 0x1c52524c4d51491 0x90c636471582fe 0x31b606588ac965f)) (q (w 0x2ea45e48951094d 0x13b268fc2830316 0x2d143e84d4f899e 0xfac58e4d518c22) (w 0x106a6a9c2ff154e 0x17943c04d5585fe 0x17d26aec82d137a 0x1b8c2518475147a)))) (q (q (q (w 0x348c328864d113a 0x28f60c784f90b2a 0x320e00580071905 0x24940388a3d060d) (w 0x188c4d043078512 0x1afc06583069343 0x16541c243078512 0xa043aa826502ba)) (q (w 0x63c28884cf0456 0xf9c58c4385924a 0xc1c1c243e78aca 0xc1e1448499045a) (w 0x17c42fa8595031d 0x8b40d8438584ca 0xa0c1c2824f000a 0x22cc23a8d3b0502))) (q (q (w 0xc1e07c8209060e 0xc1c1c2c22d188d 0xc1e07c84990412 0x359251ec12715bd) (w 0xf9c20d868f05be 0x107c1048127147a 0x1c443f84991822 0x311e14486bf097e)) (q (w 0x1cdc2868b1b1701 0xd3c32d82cf0e06 0x26b437c85310a5a 0x12f43a8875313be) (w 0x1c944de8c47112a 0x304420f85790412 0x21fc439883b0932 0xe1403882890d7e))))) (q (q (q (q (w 0xc1c21884370872 0xc1e07c84990412 0x215441e8337137d 0x49c5f8438590ae) (w 0x129a286c153029e 0x7540428397129e 0x215c40f8855107a 0x146e28d8be68e07)) (q (w 0x105c20e832108c5 0x253e27d89a08e6f 0x26fe13f81c114f1 0x32c286c6570a19) (w 0x215430f87729637 0x2be269dc81f188f 0x23221e7c3d1079e 0x26126b0c2ff0ae2))) (q (q (w 0x2a9c21e8d6100da 0x3bc58c818b079e 0x12fc06589931a76 0xf3e14487eb0bbe) (w 0x32c1e78a4b03c9 0x1fac2ef84bf0ae2 0xc1c0738b1b0512 0x305463483d083cb)) (q (w 0x1a40ae43cf8176 0x93c3aa80b7015a 0x107459e84e7169a 0xa0438a83cf082e) (w 0x1c0c034c9930506 0x3e4144849916c2 0x2c6e0f2830701ce 0x31a642b8b451079)))) (q (q (q (w 0x60c2b083e90be9 0x30541278b8907a2 0x60c6124b898176 0x1d5405b8cda984b) (w 0xfc41f68c25049e 0x1cdc16d82d707de 0xa0438a8b61082e 0x12641408b1b1712)) (q (w 0x2d8438181e501f2 0x1c0e07383070512 0x1a4239bc6571485 0x215454981d5136a) (w 0x8c45b08069103e 0x1a6141818b0502 0x62c0348a491a99 0x15c45b084bf0506))) (q (q (w 0x3e424c81e50e06 0x796183828901ce 0x139c58e8ce31831 0x1a461180cb0316) (w 0x176c2ec85b30b62 0x542034c41f0932 0x24dc3558153035e 0x239c48286790666)) (q (w 0x26f443f8085072e 0x1a3c41d87e910e6 0x126403488970e4a 0x10c41048b6101f2) (w 0x34ea034c439086e 0x6be5b085d91aa6 0x12fc0d78a4b1821 0x1a42b8841f16c2)))))) (q (q (q (q (q (w 0x3e4144849903ca 0x312a034c30701ce 0x22b40658281079e 0x274c12741af8512) (w 0xa046258a890546 0x79614485df18da 0x32c1408b891895 0x12640d781e50a1a)) (q (w 0x93a0d7cc690512 0x70c0d88a79000a 0x176c2ec85b31846 0x32c36086e8879f) (w 0x2145d7839711ba 0x126444b8c110d1e 0x6bc20f83cf083e 0x39c07c82890412))) (q (q (w 0x22da0d7c069060e 0x93a286c857160e 0x316c53c8cc50b66 0x261c53046e981de) (w 0xa0c5f68c150e07 0x82428686e90502 0xa0c5c487028dd3 0x143469a80cb0502)) (q (w 0x8241448499161a 0x1f9a374c0f90dd2 0x32c562898d0102 0x1ce45c083bf082e) (w 0x14c41a786a90d56 0x12f44ef89ad17fe 0x21cc4de887f0ea2 0x1c9444a883b0fd2)))) (q (q (q (w 0x10e41e78b0d1822 0x1ba420f8431086e 0x82407c82890932 0xc1c0738069035e) (w 0xa2461f838480d3 0x325c12483d0835f 0x16c40d78c6d0502 0x251461f85e10a36)) (q (w 0x30fc5978cab0512 0x6be10485e10512 0xad41c2c1431441 0x32040ae8201040e) (w 0x176c272827f079f 0x32ac69885e11516 0x251459781af083e 0xa2424c8209187e))) (q (q (w 0x31b468f41af8bc2 0x2d7c0a18c428dd3 0x71c53c8c8102ba 0x3202381cd310bb6) (w 0x34c414082830382 0x1a3c4448d5f0e4b 0x107c4a285770e06 0x126410481af0dd2)) (q (w 0xc1c07380f90512 0xf3c53c41af80d2 0x122a1e7cd310bc2 0x2b441c1468f9a62) (w 0x28842b0871b06ba 0x176c222840f0d1e 0xf3c0be81c702ba 0x2dac3f584990196))))) (q (q (q (q (w 0x122c51043cf8bc2 0x1c94103815d1866 0x34c424c850d079e 0x17845b58b2f1956) (w 0x3f21e7c2090512 0x1dcc32e80770752 0x71c28f8c3310ae 0x107c2f087eb0bb6)) (q (w 0x39c07c8307079e 0x32ac0d7828900d2 0x17840d78b6b165e 0xa24104830700d2) (w 0x360068d5880d3 0x3f6017840f1449 0x6be03b8951144d 0x3412183c207045d))) (q (q (w 0x62c6a143cf9446 0x45c03b86548a1b 0x3960728a2e8cab 0x67a347c07713c9) (w 0x8440e9809d0036 0xea43478151131a 0x1c7426a826b00ee 0x24c446e89370c46)) (q (w 0x295c3c0401b8cba 0x1e346648760813b 0x2ec59f419f80d2 0x106c20b82830062) (w 0x6c2347c0ed18e6 0x313c61140318062 0x22343b046e994f2 0x1e740ea865d1262)))) (q (q (q (w 0xa24104878d1386 0x2712381c07100d2 0x6c311879b0e3a 0x19c419a401b8f1e) (w 0x62c0d78211083e 0x6be1d480771846 0x2d040d7801b0f41 0x1e7c3c682090ec2)) (q (w 0x6e03481570e06 0x20b43df86550f01 0x7546a541af80e2 0x524140823114d2) (w 0x6c47288990196 0xa245b088dd126e 0xf3a19ac01b1ade 0xf3e46e89371a52))) (q (q (w 0x19560cf801b035e 0x796347841f03c9 0xa241048b0d0caa 0xcd400d819f035e) (w 0x32c4f582a8835f 0x239444c81d50292 0x237449b8d4b1ade 0x52600d865d0c42)) (q (w 0x7940cf41af835e 0x6bc2dc89c3066a 0x7961448b0d0412 0x270c0cf801b079d) (w 0x2c3410481af0b72 0x6e0a481e50512 0x83a034c06907f1 0x1edc375414991de))))))) (q (q (q (q (q (q (w 0x253423a854e833f 0x2f245d482011442 0x24943f5822f060e 0x6c2f082890412) (w 0xacc637875c835f 0x8ac64081e58816 0xa0a19acd310bc2 0x2b1420f80cb0046)) (q (w 0x253423a81111166 0x8045108c9b0192 0xcd411783071292 0x55c2f08209035e) (w 0x236a011c01b00d2 0x2c7c0a8865314ca 0x25345e48ba90222 0x32ac2a4853316d6))) (q (q (w 0x32c08585db193e 0x55c2f089450e4a 0x1a40e3817d02fe 0x6c011822d0512) (w 0x8e02d85468037 0x1a62ed810b0e49 0x3263cf842910ad 0x6be3b183a90f79)) (q (w 0x207a1e7cc1f10a9 0x2c821fcc78d0852 0xd6c500454f8ac6 0x31613580c48cab) (w 0x2c22347c5df16e1 0x134c69346eb90d2 0x22e2ba808a8e07 0x2f7a3aec07115b9)))) (q (q (q (w 0x18045f948ad8166 0x25462ef8bee91b7 0x19aa4c3c4951ac1 0x594119466b82c6) (w 0xe76264839c8467 0x2e2a257c183095d 0x181436449b589a6 0x27162f08caa8d93)) (q (w 0x297a4f2c4951495 0x18141bd49eb8c06 0x28060bf8d8486f7 0x25a512c15b1b65) (w 0xe641ba40978c02 0xac42688754945f 0x28624c8c9910a82 0x2fa43704a498402))) (q (q (w 0x3e3c3800f0dde 0x22cc45b847b035d 0x1e1e3aa8740835f 0x292e2f08add0e49) (w 0x1486290817f1b05 0x295e1408bcb1895 0xa0452fc58f16f9 0x63c2ff8a0514ae)) (q (w 0x5e2290ca4b0a42 0x1aa44308a4b8a9a 0xa4414985ab161a 0x172441f83a1074e) (w 0x16145d6858b1342 0x227442d87d71066 0x295e2fb861d0ea6 0x1d8c3c1807715f5))))) (q (q (q (q (w 0x19744688a070232 0x1e042168760940f 0x2a262b68c5694cb 0x1db24c0c1571301) (w 0x6c0af4afb9a3a 0x2c1e06a8a4482bf 0x57c0ad8159140d 0x33e0af8159019e)) (q (w 0xd120afc8cd11b5 0x233650685410ada 0x296a503cc07103d 0x2c0064b0980ee) (w 0x2eaa006cb9d000e 0x224c4d04b1b8736 0x10b43ce4b1f981e 0x227c4544b3f90aa))) (q (q (w 0x464215489f91b6 0x2dc6124816c8857 0x2df60d485730a45 0x15bc2f181e91321) (w 0x4bc058827c9323 0x1e7c5da8a2c9713 0x15d44714a2d90ae 0x27dc4ac8d5101aa)) (q (w 0x12f41fd8a849717 0x2f2e2168783148a 0x3aa5efc22901d5 0x15bc2ff4be9819e) (w 0x1e6c58387b897df 0x1efa5f9c853104e 0x21643d0882d160e 0x2ffe1d386a8960f)))) (q (q (q (w 0x301e4108a270ed9 0x2d1a554caa904fd 0x1722607c4db003e 0x227404a85cb01fe) (w 0x2eb4393871f0c66 0x44c5cf40ff8736 0x256c0a68093158e 0x1c742d688d10c66)) (q (w 0xe6c2c580ff0e4e 0x46459a40ff80f2 0x9241218bbc829b 0x2b9238fc27f0c67) (w 0x15bc590472785be 0x308c0e086e892b7 0xe861d08bfe95cb 0xea43b04b2182f2))) (q (q (w 0x2d045724b358872 0x2ed4555877e95cb 0x1a2e0bf868a973f 0x24ca4f2c57113c9) (w 0x25945d44933810a 0x25962b2806d185e 0x1cda5ffc9371485 0x2c243b6473792ca)) (q (w 0x2cbc4e249658f56 0x1f6260ac5e11613 0x3e0ae8b29001e 0x1e9c3b484fb01fd) (w 0x1fc43fe87890fe6 0x200440187f90f82 0x8bc0ac81b712a6 0x2d045e38549001e)))))) (q (q (q (q (q (w 0x32c07680f101de 0x30542b688890e4a 0xcd2007cbe9128a 0x23ec5978c710286) (w 0x178456e876f1902 0x3e007822d1a62 0x1784643862504f9 0x88464089c511f6)) (q (w 0xcd6698800f044a 0xcd444482251321 0x3c114800f0982 0x245219acae5001f) (w 0x224c62246259722 0x1dbe431885f10c2 0x17e410e8c1b17cd 0x8c445d8aa88f4f))) (q (q (w 0x12f465187070d9e 0x1b3e41584fb1052 0x1f523e0cc071055 0x2f6c3b047f39716) (w 0x289c1c68bc90ee6 0x1fe646e88ff116e 0x16ac4a9c54d1641 0x230446d82930b16)) (q (w 0x1e5458f87751126 0x216c41987d710c2 0x18743fc885f10ca 0x2f223fccc110bee) (w 0x1e7c45b80d511c6 0x1e9c3fc885710c6 0x1a2c60887f304a6 0x1fce00783350442)))) (q (q (q (w 0xa541d1868d0901 0x16b444284db0372 0x13ec4a788b70946 0x27dc25e8d7d1152) (w 0x32c43088c29198e 0x227446e88ff033e 0x243a14ac7530df2 0x6e44a9468d874e)) (q (w 0x253c46d858b0b56 0x17dc30e88931182 0x20cc42d886510be 0x1dbc3ba88630fae) (w 0xa5412981af10c2 0x1a2c3a986f904d6 0xa5600783350442 0x1fe62138cff10a5))) (q (q (w 0x1204471c06f0c29 0x34ac0a880df01b6 0x1e042128117148a 0x20ec439882d0f7e) (w 0x215a240c8590fd2 0x120624084270ff2 0x12f452283fb09b1 0x217c43087b31126)) (q (w 0x1204410884d10c6 0x1fcc07c8157052a 0x1be446e88ff126e 0x3c2fb861d0ea6) (w 0xfee65e86ce852b 0x2fcc1fd80d51a21 0x153434643fb926e 0xfec42a87730b56))))) (q (q (q (q (w 0x13ec44388850526 0x97449b8bf3145a 0x302c3c643fb86aa 0x11d41fd87930f06) (w 0x236c2c585490bea 0x28b45f984fb0dba 0x16a40ad893702b2 0x1be444e88a9129e)) (q (w 0x28b446d84c90ea6 0x5645f985f70c3a 0xfee46e893702b6 0x10cc54280d1168d) (w 0x1e4c25e8a45175a 0xc545e587b10ee6 0xd541fd8a07167e 0x13ec46d858b0992))) (q (q (w 0x56c5168b0717e6 0x237449b829502b2 0x17dc30e87530df2 0xa5619a8c2b001e) (w 0x220442b842710c5 0x10ae2158ca287f7 0x23fc4328a270f01 0x62c3b7448191ba)) (q (w 0x136400e8b468d1b 0x13ec25e84771132 0xe5c1d188b90efa 0x22cc45b8a2706a6) (w 0x1be446e88ff126e 0x763a9889d1afa 0x1e543ba889314ad 0x237447f87c1003a)))) (q (q (q (w 0xa541fb800f0902 0xa0c00e868c8747 0xfdc3e083a301da 0x1be446e88ff001e) (w 0x7614a84810ea6 0x1aac06880cd11c5 0x1e7c23b889911ca 0x1dfc0d783a502ae)) (q (w 0x22dc46e8353126e 0x21bc41588631166 0x3c00e87e51072 0x25f200ec3351856) (w 0x106c14182df0316 0x346c5a341af81da 0x278c20d83570196 0x2cd43b082df003e))) (q (q (w 0x1e5c25e84d909b6 0xfdc27d81af0f3a 0x10d42178439083e 0x1d4c37c875113be) (w 0x22e45e187b8835f 0x740d7889502ae 0x6be19a82951856 0x136416f829d0835)) (q (w 0x23743a989370df2 0x217c4308893097a 0x7420f81af1042 0x3c19a82951856) (w 0x169c14284de835f 0x105c20d83bf05be 0x26b437c829d050b 0x23743a88753126e))))))))) (q (q (q (q (q (q (q (q (w 0x21ec43f882d097a 0xa54615800f035e 0x6be00e841f066a 0xa0c16f818b1179) (w 0x21f444b80ed0836 0x740d7841f10f2 0x7619a82951856 0x66c05e803d169d)) (q (w 0x3bc51b81050f96 0xa1400f80cb01e2 0x1bd43948a8509b6 0x17443a2873f0c8e) (w 0x1f2440d84fb04d6 0x12bc2da8132835f 0xd5e5c889150972 0x3fc06680d1012d))) (q (q (w 0x18b41ab881d0736 0x8240d782930442 0x208c41284fb0d16 0x20a425e87c91036) (w 0x157c2fa40979856 0x361a07fc62d13a2 0x3c4077840f11d6 0x1e45e78bac835f)) (q (w 0x62c54e42938736 0x20740d782830ea6 0x60c3d385ff0526 0x12dc2598a0301fe) (w 0x1eac3b684bd012e 0x56441288290f1a 0x13ec615868b02b6 0x25f40c588aa812f)))) (q (q (q (w 0xb7c2598b1c81ff 0x236c2a480ff0bea 0x18742d48221184e 0x17dc46089370df2) (w 0x30ac04b88dd0ea6 0xfac61286ea812f 0x12e420b83ad0266 0x21a44f989151856)) (q (w 0xe9c01b831c835f 0x11cc1e289410a0a 0x280c1c38349065e 0x1abc17a81af096e) (w 0x1b4037860d0c12 0x24dc36e857502a2 0x32c06680d1108a 0x2b1457b88dd0ea6))) (q (q (w 0x21a43cd898b0ef6 0x25c3ee883510ce 0x740ad815907ee 0x25e0078335052a) (w 0xd0426f818b136d 0x280c464838705be 0x1b4149c4b70876 0x32c2ba8151050a)) (q (w 0x212c49b89ad0df2 0x23743a88753158a 0x1e0425e811715ee 0x21ec43f882d0f7e) (w 0x30ac007809710ea 0x740ac8335052a 0x1a2c110862c812f 0x207217ac82506ae))))) (q (q (q (q (w 0x1db417a831d962e 0x740ac88290f56 0xa546158097083e 0x3fa17ac00f066a) (w 0x2264065841b05be 0x1d4c37c88dd126e 0xa5404b841f05ea 0x32c0d7884481ff)) (q (w 0x262c3bd8ac515ee 0x1be40658284835f 0x1d443a98ac5135a 0x20b43df84bd022e) (w 0x3c0d780ff10fe 0x56419a82951856 0x25e04b841f003a 0x1b42ba82930509))) (q (q (w 0x29140a888490196 0x5643de8bb5173e 0x21f425e882b10e2 0x5645cf40ff9856) (w 0x26b437c80fe835f 0x23743a88753126e 0xa5400e809710f2 0x148200ec00f066a)) (q (w 0x208446e8937053a 0x3ac00d801d019e 0x26a44d34097801e 0x28141da818f12ee) (w 0x326435f80eb0ace 0x1ee207fc15901d6 0x2bec07f8285948a 0x32c07889370df2)))) (q (q (q (w 0x33c29088dd0ea6 0x3c00e815901d6 0x3e00e8229012e 0x3c2f08b611611) (w 0x27946bf883e803b 0x3ac00d8821097e 0x2d8400e80eb019e 0xc743b64097801e)) (q (w 0x3fe41588290f56 0x2ea40ea8abf0cb9 0x7ec3be429381d6 0x3fc14988470f76) (w 0x3c5b084bf13ca 0x3ac067809702b2 0x1a2c5be401d803a 0x742b98945097e))) (q (q (w 0x20fa00ec00f16c2 0x234414e83e70de2 0x2d8425f88210cba 0x251407580cf0036) (w 0x25e007801d0aca 0x33c04b81590e6d 0x742b2894501d6 0x3e00e8229001e)) (q (w 0x30da00ec0d11921 0xac204bc0f50162 0x3204067c27f042a 0xe5c5e941fb844a) (w 0x25340f1869e8527 0xa5618b881c83c7 0x32b214ec5750715 0x177c65442f58176)))))) (q (q (q (q (q (w 0xcd602283ba863b 0x169a1abc0a108e5 0xa7a1d1c16502ce 0x1f6c16e429f878e) (w 0x177c56e8950874f 0xb641ae89fe87cf 0x12064ed838105a2 0xe9a17ac2f513e1)) (q (w 0x17d21d7c2d7075e 0x43a282c24f04ca 0x1202192c321064a 0x11045c844818ace) (w 0x10ec22083a68a43 0xe9e2b383b50886 0x1a3626784d10b35 0x2c62150cd4f0541))) (q (q (w 0xbfc4f08ab902de 0x1b3e0e48a0c8d3f 0x32d2375c33f1405 0x159c34646f58456) (w 0x1cde59181788e53 0x1d162ef82b307cd 0x2c7205fc0bf0209 0x1b5c5bb476f85be)) (q (w 0x1e447847a79132 0xd841b28a9e8f83 0xa340c8827686c3 0x6042678b36851b) (w 0x246c0a747db899a 0x1fe61688a988fe7 0xaa2442c1d50551 0x18044244887921a)))) (q (q (q (w 0x180443e48939096 0x180c425489590fe 0x180c6144897907e 0x180c43048a993ee) (w 0xa6c07581d5137a 0x21ec30088789157 0x17142e189289173 0x18041cd878091c7)) (q (w 0x243609382a491d7 0x2b2a487c4411229 0x1efc40c891b8232 0x296c3d7494f8f42) (w 0x1dec0ca876a92a7 0x262e1cc8a9a92fb 0x33a24c8ccef14d9 0xfb453949a981a6))) (q (q (w 0x2ea410749e187d2 0x21e40ca881694af 0x2a666b387b894db 0x1daa3afc75f0815) (w 0x1bd254dc8171746 0x2fac54f46f5845a 0x2ff254ec9430aa6 0x329a4f0ca7313c2)) (q (w 0x3544914a9f804e 0x2afe36884009553 0x2692572ccd51009 0x24842014afb832a) (w 0x29e413286e89243 0x2c261e485da960f 0x215258fc4ad0bb1 0x2c861ba833719d6))))) (q (q (q (q (w 0x2c8e1e3892102a5 0x2cd60a788991879 0x214a541ca8307a1 0x83a59fc80b19a2) (w 0x1e40a946778cee 0x8845ce8740968f 0x12cc5a84741844a 0x16e44c987410bb2)) (q (w 0x16e44c987410b66 0x2e2e0c58984969f 0x2d525cfc8d1168d 0x1c9c1bb4bad8bc2) (w 0x2f0e2f08c8e8e4f 0x10c621884370d55 0x2f2e19b81d51209 0x32b25e7cc1b0bb1))) (q (q (w 0x2141bb4bdb848a 0xe3c23c84a497d3 0x2fce639815c871f 0x18525bfcb7f0a3d) (w 0x1dc33b4c07819a 0xc00480f49817 0xf6405286a2982b 0xbd600282f4814b)) (q (w 0x355260cc5e11249 0x26c0a74c1b892a 0x3a04dc0cd020a 0x8cc1084c1f8bb6) (w 0x98c08680c6984b 0xacc027814707e2 0x4360968009056a 0x28321f8c60501cd)))) (q (q (q (w 0x2240b64c3780b6 0x2c415b4c3d8116 0x2a7c07a42b78492 0x26764ce829c953f) (w 0x29fa2eec5e30bb9 0x15b432a4c4388be 0x12d4625c3890706 0x2a8424385f2989f)) (q (w 0x2a8624985fd0bf6 0x100a490c92102a9 0x186c48f82791b2a 0x12f45514c698bfa) (w 0x31b64808bd29547 0x31be11e811719e5 0x11ca5f4c2df17d1 0xd6c1a24c738dae))) (q (q (w 0x325e10880ea868b 0x2392226c9ad0899 0x25b45a34c9991a2 0x173443d496d80f2) (w 0x16c42ea45cd90fe 0xc0448c52993f 0x24820f8c1f103ea 0xf1c42b41f5878e)) (q (w 0x2d9c58283b29243 0x46463987cc98a7 0x329e11882a898e7 0x2cd2655c5550f29) (w 0x1caa656c6d311a2 0x318a395c195047a 0x7f41534cc593be 0xcc41ba4cc783fe))))))) (q (q (q (q (q (q (w 0xb8448f890107fe 0x25b4328865305d2 0x2ac2664c07902a6 0x2c145b3476f8ede) (w 0x335606a896c99a3 0xf3266dc47517f5 0x2c1423743cd97fa 0xad411881110b4a)) (q (w 0x12d42034bfd8562 0x2140754ceb922a 0x33561738cd499df 0x33fe26788f310d9) (w 0x11d44808d810971 0xcdc0a88b530ca6 0x347e2a98bea9a3b 0x1e42693c3c71709))) (q (q (w 0x328a694c49302b6 0x34a406a88dd0da2 0x224c248884b107a 0x33e410f4d298926) (w 0x169c0c581c90976 0x1a4c39882790552 0xf1c11e8d110d0a 0x20f407081270bfa)) (q (w 0x772695c4930922 0x12c1a6833d0cde 0xa945bb847303f2 0x1cc431086dd0552) (w 0x77609385a70e66 0x7741188caf1439 0xf1c25d84bf0a4a 0x20220eec209107a)))) (q (q (q (w 0xc1401782831a56 0x20742fe81dd09ee 0x1ad20eec4930922 0xf7c187834d0a52) (w 0x11cc1548d910086 0x5545d8840316ee 0x1b4436e890b135a 0x9e4342867f126e)) (q (w 0x6a440480e1047a 0x49c42081dd0316 0x124441e83c7103a 0x12f435a41dd8926) (w 0x10c1ef830f069a 0x2ddc23982a91b22 0x26b40aa8bb10806 0x24dc36886dd1216))) (q (q (w 0x8f413c86850cfe 0x10e1e3812701c2 0x176a19ec5a9163d 0x2da4573434d895a) (w 0x210c2fe84ad0436 0x147a256cd290926 0x2f3c337c5d708a2 0x9fc3458c2304ca)) (q (w 0x19be33785d88d6b 0x20745b38d110e61 0x28762498491107a 0x16a42eb81c70cdd) (w 0x20240708d29143a 0x34a4248883d0d6a 0x77624981dd095a 0x21044048cb70085))))) (q (q (q (q (w 0x2c1c3374043908a 0x2074694804318b6 0x7740758491107a 0xc1c2f940438926) (w 0x77438a85fb0956 0xcf450e40438086 0x20f4021880901c2 0x10e2498d290922)) (q (w 0x34a20eec5fd15cd 0x1b44201433d869a 0x12ac1838a20895b 0x210c2d981c70e82) (w 0xcf40218d290b72 0x12a42f840438926 0x34a42fd80430bb2 0x12a42f683c88087))) (q (q (w 0xaca19ec5fb0bb2 0x81c2f944a98bf6 0x1d422f6c5fb0956 0x17ec0fd46638cc6) (w 0x2d1a0fdc1870442 0x56c3b1878301aa 0x1e4c48d8d088cdf 0x1b3c10746b582b6)) (q (w 0x1d0619b898a8d9f 0xe248dc03908b5 0x1634205498b82b6 0x2d8c0a982310ca6) (w 0x202c3c98cbf051e 0x16363fa812b10b2 0x21340568d13144d 0xacc0ad88ff049a)))) (q (q (q (w 0x4440658cbf0cf2 0x52433b888d038a 0x2d045aa81c91b36 0x21443b98cfb0bc2) (w 0x71609587f50af2 0x12e205dc0bb0499 0x16c40994a1d8086 0x1622583c4b90be2)) (q (w 0x19b61d48c950cda 0x32fc0ad884d0ee6 0x186c405812b04ee 0x23fc2fb861d0ea6) (w 0x171c42c4bb191ba 0x1dcc2d983a9144e 0x17845f382250faa 0x202a2e3c2210af2))) (q (q (w 0x2ec42e3884d0d6a 0x237430e893711fe 0x171e09581c50bee 0x18044268b4f10b1) (w 0x1ad609581c50c0a 0x26641c145c78b8e 0x2fbc255849716b6 0x24ac0a188d309d2)) (q (w 0x32a464d85350bc6 0x29642bc83f500b6 0x7a42f1892b0286 0xfd4260802287eb) (w 0x2d5413289d30286 0x7a42b7892b0562 0x4ac0e285c70bc6 0x171e2a48c9a87eb)))))) (q (q (q (q (q (w 0x1ad40458af71079 0x1dcc088805311fa 0x7a4469892b14b2 0x62c09581c50bc6) (w 0x11ec64a405387ea 0x1ec40ad884d0ee6 0x2b143718cbf02ae 0xfd608886b50c46)) (q (w 0x2f9c13282251969 0xacc15a86b583be 0x7142bc885107ea 0x4ac2f080530256) (w 0x60c2d98be680a7 0xfd664a8772838b 0x23f62f08a0b1935 0x17dc4ec83370a5d))) (q (q (w 0x2ec60298d029257 0x21445f584b50ff1 0x2d82681c5530bc6 0x340c4f389150d66) (w 0x2f1c13288fb0286 0x154c0388a211936 0x12fc5d888510256 0x1ace260805310ae)) (q (w 0x1b3e1ba832f0d9d 0x2faa4f4c9e910a5 0x1ec3b94beb8e36 0x24c4684c20f1a07) (w 0x2ec43fa81c90cba 0x35044f44d11907a 0x340c1bc82df0422 0x151c2a0832f0b2a)))) (q (q (q (w 0x237449886c11a22 0x202c09585e30cba 0x20f4359805310ae 0x336a2a3cbb10fea) (w 0x282c4a685f10222 0x8b468487d50392 0x215c09585e10eba 0x1974498885500a6)) (q (w 0x20f42a388dd0dba 0x32fa2a3cbb10fea 0x192c67d8b3f0072 0x1fd402988570926) (w 0xe22325c6b31762 0x2cfe27889e985ca 0x4ac116864b1289 0x151e2a3805310ae))) (q (q (w 0x23442e58cfb04dd 0x188c32e873f1262 0x16a464d426f90b2 0x202c095859504de) (w 0x143c27c8bb10fea 0x9be02988570a8e 0x143e42a86fb1b31 0x24c42ca8cdf0a81)) (q (w 0x65428785e30cba 0x151c27c826f10a6 0x14c42b880b0256 0x4ae3598bb10fea) (w 0x159c41e8d031a81 0x202c3fa856510a6 0x4ac5d8805310ae 0x56c67d858c8257))))) (q (q (q (q (w 0x180c4268bb10fea 0x14c42b807110b2 0x1d6c15840538256 0xf1c630412b8566) (w 0x2452137c809102a 0x31943a2450f9616 0x1ea22a3c9770982 0x16360ac876b1226)) (q (w 0x2841eb80450d45 0x1b7463d83b3152e 0x237449b8151002a 0x22cc18a8117158a) (w 0x109435543b38e9a 0x11d464643d78842 0x2454259832c8843 0xe944a0432d896a))) (q (q (w 0x2edc554439f873e 0x215c2ed8881085a 0x1e7c0ac832305ee 0x245425982df02b6) (w 0x331c44745cb90e2 0x1bdc31089df0a56 0x62c38984df0dfe 0x20ac4db8609097a)) (q (w 0x21f437089450132 0x1bac18088790682 0x2aa442b82ff1406 0x172c25c841f176e) (w 0xe1c1c4832f05be 0x1cc40088490086 0x1e7c03b806f00f2 0x20e40ac815b0efe)))) (q (q (q (w 0x1b41c688710fca 0x20042ba88488133 0xd063bf807700f2 0x2edc23840998132) (w 0x12f443c45cb88ea 0x17cc0ff84208c97 0x14b41a58549073a 0x7a443e84bd0a62)) (q (w 0x4440cc81951002 0xacc13b828d0392 0x277c30d85e10816 0x193c328882b0c92) (w 0x54c1188235047a 0x20e414780d316c6 0xec2146c86f0fca 0x23c6c9892903a2))) (q (q (w 0x41c1a480c10632 0x107c5018a37020a 0x21c443787e51072 0x24545c788488633) (w 0x21c425c8d1d090a 0x107c05f83188763 0x168c54a84da817f 0xec405f85bd0b8a)) (q (w 0x21f421584bd10ae 0x17842ef882b176a 0x26b432186f90bfe 0x54c32786510ca6) (w 0x22041468817071a 0x136a05fc0990f7a 0x8c40c585a30b76 0x26b437c82810506)))))))) (q (q (q (q (q (q (w 0x239425e864f0ca2 0x25142ef882b10fa 0x205c05f80cb0bfe 0x22043cf87bd051a) (w 0x2640ac815b0efe 0x212416f87e2817f 0x12fc1d889e50542 0x25145b08bb510fa)) (q (w 0xa8606a842a851b 0x21e4146831990ae 0x1ef404c838d017e 0x22040ad879f02b2) (w 0x1ef42488318817f 0x1b1451c83aa851b 0x20e418a84330cb6 0x1e7c440886f0fca))) (q (q (w 0xc661a5886302b6 0x21242b6833b10f9 0x544327804d0672 0x2fc3de811500c2) (w 0x56c3cf8881051a 0x218c04c81590efe 0x212419b887c8673 0x20042ba856f0677)) (q (w 0xec60ac8bb70292 0x87430889d304fd 0x200423a8221044a 0xa3c0a4813d102e) (w 0x3340818105011e 0x193c32485f9017a 0x10860a8864d0c82 0x15d46c983951091)))) (q (q (q (w 0x524048880100c6 0x10ae0a886530c5e 0x220414683b1017d 0x2640ac815b0f3e) (w 0x19421543b190c6 0x40c14880c10122 0x3440198a37020e 0x194c31786510c86)) (q (w 0x15b444a429182a2 0xd541c8852f1092 0x304031813a8857 0x14bc4a0855103fe) (w 0x15bc424887d072a 0x7fe43788390aea 0x10ac0ff81491001 0xa4430986090e2e))) (q (q (w 0x172c25c841f0842 0x193c324895f13be 0xe343f2883902a2 0x220414680bf0f7a) (w 0x5643bf815b0f3e 0x2edc19c83b10132 0x27420ffc86302b2 0x280c42b42919416)) (q (w 0x15ac2b685571776 0x15cc325433990e2 0x21f46d7852b1002 0x17cc2a482910672) (w 0x193c4ef85f90be2 0x7240a886531202 0xe34148c5cb0972 0x2edc0a8864f12be))))) (q (q (q (q (w 0x280c25c433982b2 0x31946c680f508ea 0x155c0cb824f129a 0x15bc2a288011682) (w 0x14a414188950166 0x137426c818b0976 0x17e4438886f0fca 0x65e43c832f0392)) (q (w 0x62c10e82111001 0xec6132851a849f 0x17e4438856f177a 0x20044e28dae8843) (w 0xe541b681968857 0x2d04215856d1092 0x32c05988e30842 0x1f9441c827f0506))) (q (q (w 0x1ef43bf838d10de 0xd2c5db88810f3e 0x102c11d882a832f 0x24a411881990632) (w 0xa3c069814b0fe6 0x1ef443787e51072 0x2edc0a886510c86 0x7fc19c834b0392)) (q (w 0x1e7c440828d017e 0x2640ac877f02b6 0x93c0cb414b90c6 0x257c43c814b102e) (w 0x7fc19c8653122e 0x193c32886430df2 0xa3405f8bb702a2 0x56c3cf88810132)))) (q (q (q (w 0xcea0a5c86302b2 0xce40a5856b0ae2 0x1e7c440828d017e 0x218c04c815902b6) (w 0x12c148414b83fe 0x193c4af81ff0296 0xa3405f8bb702a2 0x56404c838d1102)) (q (w 0x12e431815b0f3e 0x2fe06083d90279 0x4f618a830d12f1 0xd241c883c91439) (w 0x2fa0a5c38d10e2 0x108c08183ff011e 0x4f40a586a90182 0x172c53b885701aa))) (q (q (w 0xe3443788390cc2 0x1e7c0ac87bd0efe 0x192402585b902b6 0x247c321864f12be) (w 0x218c04c81510ca2 0x23e4318159176e 0x2fe4318159176d 0x11bc1e282cf0cbd)) (q (w 0xd2c2dc886f1072 0x544327895f011e 0x11d41858099017e 0x12c228838d0972) (w 0x3540fa40c190c6 0x10c42b836d0207 0x56c3cf80c10922 0x218c04c80bf011e)))))) (q (q (q (q (q (w 0x29dc22189e08183 0x40c42b414b8922 0xdac1b6814b0207 0x12c0ad879f071a) (w 0x218c04c80bf011e 0x1ab4330414b8182 0x29da09ec13d0756 0x4f442b8197922a)) (q (w 0x1e7c1c688710296 0xd2c02585b902b6 0x3044318099011e 0x244409e88568297) (w 0x56c3cf838d1092 0xd2c197804b0b72 0x52c4318099011e 0xdb40cb8102827b))) (q (q (w 0xe3443880c1027a 0x23c025815b0f3e 0x23e4318099017e 0x21c415882211901) (w 0x26610a85e10342 0xa0a05fc215055d 0x21c45de40998132 0xadc15882430562)) (q (w 0x1c7a04cc5e10132 0x2fc37040c190e2 0x2640f380c1034e 0x3bc07886e08133) (w 0x280c1a488e2817f 0xefc05f8413007a 0x16843cf87bd10ae 0x16ec0ad81590dca)))) (q (q (q (w 0x2d34440898f0b86 0x136c26f84f905be 0x26b4321891f0df2 0x53c3bf864f0ca2) (w 0x20e406582210c22 0x17ec438886f0fca 0x20ac09381a10316 0x335442440c18132)) (q (w 0x17ec20e838910ae 0x12c451641038bf2 0x1bfc42488d1070e 0x40c16f84df1562) (w 0x309c257877f07a2 0x994370821b0f3e 0x1844122815b02b2 0x17ec43882810442))) (q (q (w 0x69c0d0818b0bf2 0x264060882b024e 0x263c43c887d097a 0x40e4408603011e) (w 0xa0411082650c21 0x12f4060810318a2 0x30643e81a110f2 0x314411085b30c21)) (q (w 0x6842fd80c1001e 0x40e3ae898e8183 0x1e0209ec23d14d1 0x20da0a5c761051e) (w 0x65e16182c70a56 0x6661a181eb1951 0xad20f5c6b90b11 0x2c454841f5935e))))) (q (q (q (q (w 0x8ee069831683ff 0x522127c1c91209 0x282c6b1428d80ee 0x23f45e342918be2) (w 0xade57884a4855f 0x2f92167c56d1655 0x115448d430b8ade 0x90c0ee4315881a)) (q (w 0xc664c98b710052 0xce600d89d51319 0x1dd419dc3f10efd 0xd0e03b8cfb0ec2) (w 0x317c30289210b49 0x193c32889ad123e 0xce4038834302a6 0x16a420f834381d6))) (q (q (w 0x5721b6c32b0bae 0x1c46928307070a 0xdb21d5c007070b 0xc6407880cb0462) (w 0xeaa1b6cb7101d2 0x264c1b685db0a3a 0x90c5b880e90632 0x14742f6800686db)) (q (w 0xb441b683c90bb6 0xdb64c98b710486 0x1d541a6c1c70699 0xeae4c982430bda) (w 0xc1a1e8c97f10bd 0xd0c5108c35038e 0x146c09785a90286 0x924118807103ea)))) (w 0x2dc407880e90196 0xc661d583190bf6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,8412539555310954938488),(7,136354341511296),(13,100613904670767),(14,123615100178951894835863575),(17,75566645434563578962460828),(20,12282093703),(21,1071983720074961031),(24,1035937327380496551),(28,123160269013145),(33,131956496654414),(37,9150665995396523491409),(38,126033247002113479417102347),(41,14362787926),(42,9224493567317443788952),(45,1126011519823593628),(52,9187523486637526188185),(56,2040049),(58,10035389107500035932167),(67,1582191371073917348503010435743750),(69,932341341542989959),(71,1080934836585889873),(75,75565759774647218894725254),(76,1080966727188471920),(77,10552798666439797186579),(78,9150161587290522787932),(82,16617236416925606785221221818539524102),(84,127242468005662085500534803),(92,1126015917870170259),(93,116010692018355),(95,8855405529915917942896),(96,621518443904549930777267462256),(98,83568722632727),(100,8855401009271242760281),(103,1126002723462201519),(113,118477903405421912725274630),(114,100617461899411),(115,70375254450201),(117,1425454),(125,38690090808156164995727385),(126,119310837670039),(127,8855491110955570659386),(129,1126036261318271105),(134,9224362948082359574667),(141,70376529608754),(148,70370489188366),(149,9224425981983864504492),(152,12483526811),(153,1026944424327389391),(158,576493191587774490),(160,100617462005907),(164,25841342038030),(165,1116976274297249808),(166,3947963563176689319950),(175,576527280341090407),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(188,14905419600110310195234),(189,99515601338502),(196,194620672491619),(199,16846299368),(203,199027308986435),(204,9224430507025914781835),(205,10846928735012546469894),(206,10847144907794660253702),(207,810742502202245148),(209,8412557571358731853959),(214,69823804979453883109982342),(215,10552618597779973734479),(216,1035923583082487942),(217,69520872399639044158505094),(218,1035927981531652230),(226,1126036812148326581),(237,163425616307353245215308726278),(238,1026943322667999374),(240,129207784300717),(241,8412557571358463312011),(242,619039539777224518794502013084),(245,38689795678261537472593934),(247,123709420912663),(248,4827792911128909064962135377150123),(249,1053937981860438154),(250,9224425981983595905162),(253,1004405533523222703),(255,137451504066707),(281,247607957310063223079140941863),(285,70372704051225),(293,102266796671155),(294,100067639189650),(295,6309146804614532030478),(296,3039519),(311,104580717400733504317603866),(322,10552573523844911292438),(324,1004403330808291375),(326,25841342038033),(328,9224376460530509332650),(329,12322934006826255638598),(330,927843786410278934),(332,297135834677144667480610062360),(334,8191286724913870004366),(335,1666390692912095282),(336,544983385614000142),(337,121504625598552),(343,136355281068202),(347,4722875449007676293200),(356,1121523315976560841),(359,71032804635587153480974523),(361,131955691233486),(370,12215181455),(375,12027664488512367419398),(376,12027736546106405347334),(377,15053002578592818323462),(378,69521425950597086450991251),(382,9187519002281500024982),(385,8523395679932774531207),(386,71939609680763667063554182),(387,131957301559464),(388,569519823360496332880223518854),(389,9224430507025579335855),(394,5050872178158835249561949277667462),(395,8590417942),(396,616564869952656963328590143626),(398,1058470170803429546),(399,7504788689187307978678088982134850),(402,905332936777318548),(403,1126036811879842001),(406,8560316194626163228808),(408,247614305056168015007240699910),(410,1558293301570953227),(412,1008906930435252246),(413,1080917242721542160),(414,9187577556224354033887),(416,131957435269135),(418,121509860958346),(422,136904298979497),(427,1558286154745438227),(431,9150666053125917802668),(432,614091105937186065674684440776),(438,616561544594996283855139430538),(440,1121528264047108264),(445,508963939007823951),(447,9187505493132019638479),(449,936862535504150670),(450,616561847638107921807448539288),(455,1585337444088799309),(462,33853944681719847509622818),(463,117269494288329120636485649),(464,122407908650548009959440401),(465,24830951459),(467,72846267160999738832773327),(469,9187491981231612420275),(471,614091106047866530116002226376),(472,1126031863942914227),(473,316942876781630433856757973021),(475,1085492869623087313),(476,116009685147786),(477,190221350682650),(480,247614305056154502556540813318),(484,1121521666642092236),(486,69521425955103986492752072),(487,8634085150470546735193),(488,1053968771675086944),(490,12618009843415447429145),(491,123314123386405015691821122),(493,13726043988679308247090),(499,9150670557277918281902),(506,106393367909073796282941526),(508,7896044216647773003834),(509,9150666047630171045977),(514,71939498959767378251604110),(515,1085496716772884681),(517,12550815914),(536,123314123386405014953541657),(550,1878137948307341362),(551,1121521666105114777),(553,1126002722925133963),(555,125359158403281),(556,1117015867454570701),(558,1117015867454570648),(560,819754099772031030),(576,614091105900292574227858055366),(577,1053965470590042159),(581,125359158263965),(591,11142671190668654010382),(596,122608097312922),(598,1932092074401251350),(599,134155519795381),(607,1917155),(608,1884387),(609,1126036260445905051),(631,9150666055327894225062),(633,127558852591782),(640,2454431560583041301546289728946210),(642,1062970470822207634),(643,136351925075995),(644,7627077366491404415415201427030088),(645,576527280341049424),(646,752171513696182319),(647,72846562344935365008924871),(653,137455330001130),(655,1080992019110232232),(656,123709488226505),(657,74962256325246109491724454),(669,16846184619),(671,71032620078056829302931594),(675,2765620476368808864606834249409275721120333980),(677,153825742750172195952898288667683769876514),(679,132506923548859),(682,396364599118733329),(688,1080994218401956012),(702,1085489570551292105),(707,12550750259),(710,10552551020138882097206),(712,579425459516229991292528443406),(713,137454793007317),(715,4722803382616941322266),(727,576519582752784426),(731,136355885252788),(735,1008919573410086987),(739,16376094829),(742,109416937314153264944349258),(750,1058448728716075162),(754,32438747480081),(758,15101321389),(763,3473536),(771,1837539574521135200),(772,14351864145614343323654),(773,5071191731404495869566611151773835),(774,14499438098204019736582),(775,9924645567924050935814),(776,1080962878159519856),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,1878033483897847834),(781,3449143),(782,3481969),(783,58827831894033),(784,3547451),(785,3383424),(786,8412728729038246043855),(787,129660319644891343849947155),(788,126033542186047456325828627),(789,71636972154264668710535306),(790,837768498281513018),(791,3481873),(792,3514641),(793,1026923531660058799),(794,14315123789751604543522),(795,14499591230488700059682),(796,14647165183078376472610),(799,166029410197518),(801,3449113),(802,3514649),(803,3547417),(804,3416349),(806,3383583),(810,128657693171867),(811,2351232),(812,14794739135668052885538),(814,3539072),(815,1801510777502171232),(816,1819525176011653216),(817,70376529477682),(818,3186983),(821,247605539200129040543652315146),(822,111234162754617282243862545),(823,10552551005845767970844),(824,3383599),(827,25841342005262),(829,38689795660247136815333390),(830,16712106089),(832,70371898638374),(835,3547447),(837,102266863739049),(838,132507124932816),(839,16376488109),(842,9224444022773874122891),(847,69823657410009292784877702),(848,61479228956678916948735770943967002658),(849,2028448957264014187361744988487686),(850,3187015),(851,30226208005707572233650182),(852,14942313105852063088706),(853,15052993570294320398402),(858,619042563825970165227506229419),(859,13577929659111942529104),(861,1562793056464879630),(862,132506923581610),(863,16175161566),(864,3514703),(867,1035908187906162790),(868,508963939007791121),(869,137455128510669),(870,4722803382616941322262),(871,6775072598969957938791433527222286),(872,3514711),(874,157233853874183),(875,2842911),(878,3514715),(880,1080944184179867760),(882,188022394642454),(884,8486340044054479618216),(886,238049569497135),(887,1116972981198831736),(888,157235464855599),(890,132506453442731),(892,3449191),(894,71939498950755776856178823),(897,9039909001650465210507),(898,1053922586415644778),(899,441401147832811542),(900,10035389104202037993486),(901,2973999),(902,3948044635120364806186),(906,127006076756137),(908,188022394642502),(909,15906717905),(912,9150593984535890436142),(913,71939277558301698439897227),(914,102816619528342),(915,827011049595584393299989028878),(916,132506520781007),(917,35062649239488633000812586),(918,3449203),(923,67133275189388981916361330632406958114),(926,1053965470590681184),(928,4722848421362262466577),(929,8302034751047790600395),(931,8781650092566124257351),(932,299616552525258930575983132742),(933,12282282007),(934,70375254491216),(935,1080992019110232231),(936,3408000),(937,3440768),(938,1026919683100868776),(939,48384350298126),(940,157236001726489),(942,16779190445),(943,1126002723126476946),(947,70376328364112),(951,549710667370022790832521953297),(956,98967590600720),(963,1026923531458674856),(978,481938491744428046),(979,50583038287894),(992,1288072927828451345),(993,783706608773414958),(995,819735405792378934),(997,837749804301860922),(998,157236001693725),(1000,927840490828922958),(1002,963869287847886934),(1004,1008886590141939808),(1005,1071983720276607150),(1007,360331405865205774),(1011,15089733922307694616582),(1013,137454457438415),(1015,1823994135250690054),(1017,252231818252861462),(1020,123160135016604),(1048,102258474082319),(1089,8781695141208057626798),(1090,11585037195888675905562),(1091,1292565532004139034),(1092,16644923565),(1093,8781650092016033931406),(1094,166029410254865),(1096,2941231),(1097,1117024662808698958),(1098,1117024664687747178),(1099,1117015866715676750),(1100,19193618454),(1101,137451504287771),(1102,3449209),(1103,4464634545524142039128),(1104,1697927435847008336),(1105,123157785346075),(1106,1026940026482163865),(1107,23018520590),(1108,9150593965844059193473),(1109,74962034901235487602073643),(1110,842268799373861011),(1111,137454457462991),(1112,576509136654090295),(1113,70375254491224),(1114,70374918864922),(1115,70375254458448),(1116,1117024664419311718),(1117,3481959),(1118,576519583088295974),(1119,126450682683407),(1120,544999334170386520),(1121,614090803816416130059610947782),(1122,8781623074816718921863),(1123,8523422700980246069390),(1124,589328375662890811123247399054),(1125,1071952929722843179),(1126,75566571647587285265105034),(1127,70376328331344),(1128,3547423),(1129,1058448728514674830),(1130,1360143716006092842),(1131,100617059246215),(1132,233649375363086),(1133,1657391190910009447),(1134,3506304),(1135,211692274780913678),(1136,157236001726519),(1138,19193618446),(1139,1360145915297783822),(1140,932354531118465040),(1141,1116963633671839823),(1142,75566387121594256193806486),(1143,20334198798),(1144,157233853964302),(1145,132506923630800),(1146,136904768675993),(1147,9224457535222628237514),(1148,188022327394326),(1149,12550815898),(1150,129754922918058),(1151,3514721),(1152,3481935),(1153,2744448),(1154,2951834876849175216142),(1155,1292603468309823568),(1156,235851150450710),(1157,3416379),(1158,172627352576050),(1159,1026944424931434711),(1160,1040449725382910154),(1162,125359426871496),(1163,3481903),(1164,3383607),(1166,16779092188),(1167,3449175),(1169,396364600662245398),(1170,137455128600798),(1171,15384850285796444545043),(1173,576520133112619050),(1174,2482304),(1175,70371898605582),(1176,3547439),(1177,238049569398822),(1178,9150593984536427307062),(1179,3514655),(1180,136905573982361),(1181,16712106153),(1182,93700975234437208313479190),(1183,1026921332099694739),(1184,14315123807345938333762),(1185,2048229),(1186,15973728443),(1187,137454927225047),(1188,137451504287917),(1189,122608097312907),(1190,12550750362),(1191,10552654602935479763064),(1192,8892389113697733558444),(1193,1288142753595244558),(1194,137453853335727),(1195,1414163272303042586),(1196,810742502202212376),(1197,129207515963567),(1198,2892111),(1199,3416411),(1200,414378999440523286),(1201,4722848401019082498074),(1202,1288131758478802991),(1203,157233317068817),(1204,1085491220087185486),(1205,2744607),(1206,360331405596737553),(1207,136354475286641),(1208,1117015865105063990),(1209,8634116676221453066444),(1210,72543149739883262246043662),(1211,71939277558301698171453574),(1212,396364600662237198),(1213,1040432130981970062),(1214,1035927973007777808),(1216,123155570753563),(1217,1117019166458519654),(1218,25841073569806),(1219,69823878775441777262977166),(1220,1035913683047768091),(1221,14966702233),(1222,8590114830),(1223,136355549806721),(1224,67103352950441142543343768),(1225,2040037),(1226,1288077325338091537),(1227,594283158208390865837534789774),(1228,131956429463761),(1229,9039913525041905909856),(1230,589330189051575189372006416522),(1231,137451503247403),(1232,576527279736946744),(1233,8781650092015765012561),(1234,16624574905800796888285198),(1235,1288158148771528751),(1236,1288072927828631577),(1237,2170465435547780508135207559380998),(1238,3416435),(1239,128654538793098),(1240,117657945169943),(1241,8191291231260732743815),(1242,9039990092836063838415),(1243,71939720181062681064751242),(1244,1085491220020134095),(1245,1396148323836420118),(1246,9150639005139001606187),(1247,126456119574702),(1248,16779018357),(1249,9150670557277649846446),(1250,1117024664688222388),(1251,8633913996085943459883),(1252,102266863722662),(1253,1103505068840812700),(1254,134156593750236),(1255,1666385743700254775),(1256,136355885293748),(1257,137453718905011),(1259,83566038024207),(1260,3481963),(1261,71939720343210412343918790),(1262,13355929156954645553199),(1263,3416427),(1265,66526963794000),(1266,9150666051479267893455),(1267,1085497268072218825),(1268,71939277558301698171519143),(1269,1585333595798102089),(1270,1076474122610204806),(1271,129205167055002),(1272,69521425950599287017750662),(1273,1013428127551529110),(1274,29922832695026112912244742),(1275,1008905284121591904),(1276,1026942225639637192),(1277,8191291231262544879758),(1278,8191327264458147061907),(1279,614091106047893552814687387848),(1280,1121515066954801321),(1281,1026944424662982860),(1282,137455128527055),(1283,9150548933144977547322),(1284,2029367053930761338902),(1285,1126034609567867050),(1286,1126029664986939562),(1287,1612398074985767010),(1288,14832787602),(1289,1058442130840731787),(1290,8781713157805590528187),(1291,14564352146),(1292,131404190269594),(1293,13208377720165357658150),(1295,1085496718115152076),(1296,15839494331),(1297,963872585308356635),(1298,10552226713686711427089),(1299,1585329197751664657),(1300,100059182391311),(1301,100067235512335),(1302,86447051503473951885164656),(1303,12322861933837510909966),(1304,50582501416982),(1305,270248416054034446),(1306,576519582350196815),(1307,84629271881429188815798289),(1308,247613398214211335395356065798),(1309,252231819058135054),(1310,10134487099),(1311,16040952028),(1312,4722803380417380696078),(1313,157242646298638),(1314,157234122432534),(1315,1040449725517127830),(1316,131404190294170),(1317,1000289707918863523600560095266),(1318,70374046162970),(1319,522471439019425866),(1320,70376529518642),(1321,66526963761232),(1322,1292563883072307222),(1323,166040080605226),(1324,137451504222355),(1325,19193372686),(1326,13577312604388730871887),(1327,1126032414034272435),(1328,126455515504774),(1329,576509136654090262),(1330,1116976276444995600),(1331,11437526291494759424041),(1333,1071984270166507591),(1334,8855473083357954695207),(1335,8781650092566125297799),(1336,8781618568468245332103),(1337,69521425955105635693084872),(1338,1053969319686693030),(1340,1035928531555958952),(1341,235851083079706),(1342,157236001693722),(1343,1067476821644869837),(1344,71637267540896366603174088),(1345,136903694901394),(1346,13208413754460270772294),(1347,1058471271858864328),(1348,619041354937035042542081917100),(1349,136904701575337),(1350,12987084350772745011279),(1351,29058375694),(1353,1414189110826254383),(1355,190221686227003),(1356,10552573523844911456303),(1357,8855256853948173565978),(1358,9224489062069287305416),(1359,589324142983486947894005784722),(1360,1062978719844147423),(1361,1630433364417503274),(1362,16779214957),(1363,1040450275608510671),(1365,157235464585233),(1366,134702389682322),(1367,12282380423),(1368,360331405596770321),(1369,157234122645529),(1370,360331405865205777),(1371,508950193568432145),(1372,8191327264457341853834),(1373,190225914150986),(1374,157236001480729),(1375,1932092624492609558),(1376,7932924206094562181166),(1377,70374582886425),(1378,8590147606),(1379,12322888955985366491143),(1380,98416425255046),(1381,157233853972505),(1382,70372435378201),(1383,137454725947614),(1384,9597616150),(1385,16711917781),(1386,3948071662766114136143),(1387,127005875363990),(1388,137454725898447),(1389,70374918905882),(1390,137455598444717),(1391,10134487066),(1392,1044962122311327951),(1393,8892389116999087431892),(1394,8486340043502843805743),(1395,1071982067720773774),(1396,544983389170769934),(1397,75566756128543770521747660),(1398,8590172174),(1399,1080994218401956011),(1401,1396148323836420134),(1402,8634085135073625366571),(1403,70374045990929),(1404,16711876821),(1405,31131869222130632009891854),(1406,137455665381589),(1407,2068998919981883390543564107759622),(1408,999917878961135639),(1409,16711950549),(1410,3039579),(1411,619045283687689877703957872847),(1412,1121523865866739916),(1413,1085498367919333575),(1414,15772401871),(1415,16175161564),(1416,136905036882101),(1417,25841073569809),(1418,1558304300445851707),(1419,508965587066789905),(1420,1040455773166624934),(1421,100949475365900790123339790),(1422,999917878962192582),(1423,136905574064351),(1424,100953940049993599566864398),(1425,47833453608974),(1426,132506923507913),(1427,1126002722589614219),(1428,129205166907531),(1430,1058468520529338522),(1431,9224425981984200106158),(1432,203426094538802),(1433,2974031),(1434,157242646298646),(1435,71939646596776408078729384),(1436,16711065689),(1437,9224457533572756660429),(1438,1121521666105204940),(1439,4827787959671130988326630935019702),(1440,16107610286),(1441,9224457529723526381725),(1442,576522881220673615),(1443,157235464552465),(1444,931005871208085898440947269720),(1445,2089335797133173826439968242941962),(1446,16712007861),(1447,136904298684591),(1448,136903963140277),(1449,481935742965334030),(1450,1126002723395109034),(1451,74055525062545586970345652),(1452,70376529608786),(1453,1126034062295335068),(1454,396364601266216977),(1455,15772385453),(1456,15772475614),(1457,252231819058159630),(1458,137454725857485),(1459,1666395639640449079),(1460,16711876789),(1461,129207516127419),(1462,1013428677844304070),(1463,1876088),(1464,842273747645841542),(1465,767614100285683728870908674075),(1466,9150620988537844391975),(1467,190221686292539),(1468,190229672329275),(1469,125908511481958),(1470,74962256293718160435437736),(1471,72544146395566073649102998),(1472,13726043988679308509266),(1473,1121531012692148424),(1474,846849518089030855946956030024),(1475,19194404878),(1476,6752310062981303197834),(1477,91812375216142),(1478,157236001693710),(1480,118761685901513),(1481,8486511180284925698087),(1482,819750800968704143),(1483,13577925168706454691948),(1484,1026942225639629000),(1485,137453719101613),(1486,810746350761476216),(1487,238049569194001),(1488,15772426447),(1489,508950193299996689),(1490,7600896290026131243034),(1491,594283158540450264216363139238),(1492,13824811023),(1493,12322888959833724805134),(1494,102816552485034),(1495,70374046162966),(1497,927843788289327131),(1498,1080966175620202523),(1499,131951865233435),(1500,12322934001327489499150),(1502,1026919683100893330),(1503,157234122579985),(1504,194069977030682),(1505,127008492708015),(1506,1071983720075149383),(1507,136355281068212),(1508,131955220553809),(1509,3947963563178702790670),(1510,1008908581582118970),(1511,1121515066753458342),(1512,136123913954124955811270482328714163101705),(1513,1504261104783188038),(1514,1504261104783187982),(1515,8670987641421523443850),(1516,1058473471284658342),(1517,118209782390931),(1518,137455330009327),(1519,1974318),(1520,1035927977034801206),(1521,1099010266178740396),(1523,1126034063369257132),(1524,1504311682318065711),(1525,1126028565005607112),(1526,1121530463741853863),(1527,137454725873839),(1528,927843781712404495),(1529,1008924526313357468),(1530,231453774987314),(1531,72846193360510996046348500),(1532,137455330009323),(1533,1558304301116940314),(1534,9224214303451367833682),(1535,235857727684622),(1536,9187528014429429596364),(1537,235849203965969),(1538,1076488417939357864),(1539,123615100178949695544049670),(1540,9150404799260976144438),(1541,25841342005265),(1542,1117024664621293736),(1543,487301631484064890391735115939970007236679),(1544,1117015867252736089),(1545,1121518367436062921),(1546,117657945956491),(1547,128108541386920),(1548,132506655113403),(1549,1040450275608486038),(1550,75263823598275122662138006),(1551,1044957173837652096),(1552,16443400338),(1553,102266863780006),(1554,6125535308260114531255149029318670),(1556,1116991675178483832),(1557,15772401839),(1558,10219793473103403761670),(1559,1085491219280551951),(1560,71939720343209862184943754),(1561,136903627759817),(1562,1044958273214808153),(1563,9224435015572002259100),(1564,8486321995566612815926),(1565,927841582420713487),(1566,62568515887658852229988495),(1567,129208120230075),(1568,14832787611),(1569,5030624433294504206967720870740120),(1570,1612347497450889254),(1571,1053959966320713775),(1572,108202698242195238399959087),(1573,67103537386355034053369998),(1574,1126030764498788558),(1575,68010268703100948509319310),(1576,9187577558970112794791),(1577,35062243361592060141821981),(1578,9187577558970112794774),(1579,619041959436878880846095171756),(1580,102266863780009),(1581,12483748009),(1582,1008919573812740177),(1585,1630361895557521450),(1586,10470252679),(1587,85772310077578),(1588,8539466439748039542110470267093014),(1589,123160134639768),(1590,1914088670873903174),(1591,391845606932799517),(1592,132506923532475),(1593,391858252524478493),(1594,1071985919031697595),(1595,132506118226093),(1596,203417436569687),(1597,70375254368282),(1598,963879731866034322),(1599,124806650757288),(1600,8412557571359201657000),(1601,1026919682631073959),(1602,8412526040113757872262),(1603,9224214310602556170407),(1604,113643749955257346237980728),(1605,137454054662319),(1607,137454457438383),(1608,15089733908563463725062),(1609,123615100178949695544115210),(1610,12987084350772745043985),(1611,166037933047822),(1612,29058621454),(1613,16376496315),(1614,8006783227888810475654),(1615,136904768684245),(1616,68916963067816319242567830),(1617,1540297598852866070),(1618,9187491977930661314694),(1619,1414228693244788762),(1620,9224430507025579237546),(1621,67705454141011590065283089),(1622,188578727690262),(1623,127005875388591),(1624,1053941280395296874),(1625,8590417934),(1626,1026919682631098536),(1627,8486430115490425069607),(1628,2373289537630070148210128476233734),(1629,12483526683),(1630,963872585039691799),(1631,117659959230487),(1632,100953939941889616323723278),(1633,32438747480078),(1634,1878059875062898730),(1635,1414190210337841178),(1636,247614607435201377050311180305),(1637,123707540848664),(1638,128657960812568),(1639,128649974374415),(1640,1562812848210927671),(1641,463901001343221777),(1642,3800421136337515782161),(1643,1053874751552184335),(1644,1504245711217672239),(1646,1288061932712206361),(1648,14351864159359312551942),(1649,43433863725078),(1650,1008859096243552278),(1651,16711983320),(1652,157235464757270),(1653,8892389114799862816974),(1654,91282533493058972573622286),(1655,11677589519),(1656,9150688561780017922200),(1657,391843957598208026),(1658,157233317101585),(1659,1914089222441812010),(1660,69823805015486530030190735),(1661,117653515919375),(1662,188031051685910),(1663,132506520780906),(1664,137455128527023),(1666,1288147146943881242),(1667,14351864157160289263626),(1669,113252852088854),(1670,68917073752787110309036239),(1671,1558298802887548957),(1674,576493741612130330),(1675,74961665921305922442633308),(1676,13872496542763753201720),(1677,70374045958161),(1678,68010268680527966804066318),(1679,9224457533572890894536),(1680,85765061312527),(1681,157242645405718),(1683,103375185313602399407554632),(1686,522465388886466574),(1687,9150593986187239162008),(1688,1876155),(1689,157785824878614),(1691,9187528012779088347305),(1692,1103507265045233832),(1694,131948911910927),(1695,113258287980582),(1696,576517380843626510),(1698,102266795638811),(1699,1117022464926769331),(1700,130299644952592),(1707,75566903472783638989717650),(1709,1026921332435419304),(1710,9150639005139001606191),(1716,100067572031634),(1717,576514084792098875),(1720,7600896313669523464214),(1723,4722848400468722704410),(1726,1693423836756484184),(1731,100615112966278),(1733,827014676668150618766380228622),(1734,856684733725530249477381898246),(1737,594245071879327059109264850984),(1739,1414189110826295343),(1740,13208350699117684908079),(1741,125356406562984),(1743,126454105686044),(1744,128653128974364),(1745,157234122432526),(1746,128650914431082),(1748,1126034063369257141),(1750,91282533384974781815054350),(1751,8855491099955487432747),(1752,619040750215695164615148535976),(1754,166579971268622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2485004 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec1678ad315f9 0xdb424b84c11326 0xeac5b880f10632 0x2cb4245812e859f) (w 0x1c1c426431996be 0x12fc18c8c7e8687 0xb3c27b84f30a2e 0x9242fe899306da)) (q (w 0x2dc4017827b0486 0x193c20f844c859f 0xf1c03b81530eae 0xc6642687950eea) (w 0x215c06485550efd 0xc6400d86050f3e 0x1c4065823101d6 0x264c5de80e901e2))) (q (q (w 0xc66124824316e2 0x366c2f981c70659 0x25144a681f50a66 0x1dc69641f58bc2) (w 0x56409781f4865b 0x841218249177a 0x264c1678b71005e 0xdfc57c40218632)) (q (w 0x17845cd412f8266 0x113c07a41f5890e 0x12dc4cb42cf967a 0x32443143198712) (w 0x3ac4c986328193 0x51c01c80c686db 0x14742bb848b0bfe 0x31e4c985db1516)))) (q (q (q (w 0xb3c086c48d0219 0x13c5f185b1018e 0x4b40f182b502fa 0x17844c980031652) (w 0x15dc0f68a0c809f 0xd945ad85d309e6 0x31e16b85e106b6 0x174c2ab84f30aed)) (q (w 0x17fc06385f11442 0x3f416882d7062a 0x31e2f08003059e 0x90c2af81c70ea9) (w 0x1582096c5db1326 0x13c063812d040e 0x264c1b682090486 0x92413d802100e2))) (q (q (w 0x155c69b8754825b 0x176c510812d16be 0x13c06385d90b62 0x264c1b682090486) (w 0x92413d802100e2 0x7b60f68c36825b 0x218218acb5310f9 0x21418a837b16a6)) (q (w 0xd96302801a862b 0x44418a8849107e 0x11d42ed84f9056a 0x31c2ec85eb03da) (w 0x13c096827b1326 0x90c038836d0412 0x4b601085e10492 0x4b415581c703c5))))) (q (q (q (q (w 0x92402780c70bb6 0x264c010827b0486 0x13e038836d0412 0x110c2488c131501) (w 0x16c4610815b01ea 0xc12485f11442 0x178402789930042 0x1d542f685fe818f)) (q (w 0x145428e81ed0aee 0x11442ec85db0bd6 0x17840638489122a 0x1c40108243009e) (w 0x13e1b682091326 0x3362063ca171505 0x218a096cce912d6 0x25120f1cbc918ba))) (q (q (w 0x262c3fc85db180a 0xc1c0ae8a210216 0x17844c98d9b164e 0xb3c086815c862b) (w 0x5f40e385db00d2 0x17844c98003062a 0x3d4619891480d3 0x124c652815b160e)) (q (w 0x9245de85e100d2 0x1c401080030486 0x1dea010c993009e 0x84141404f9816) (w 0x43656d884c80d3 0x90c1038385178d 0xb3e110803902fa 0x1ff218acaf7107d)))) (q (q (q (w 0xce44018801113e 0x3c40178c3509e6 0x32c01c85a91592 0x1c84366436d931e) (w 0xce43fb8ac10fea 0x2ca41b685f108ea 0x351c1af898f0a92 0x71c065802102ba)) (q (w 0x8b401c87250382 0x17ec6988755044a 0x356a167c2cf0486 0x1f0a19cc1fb0342) (w 0x22b437087d906ca 0x2abc19c80711296 0x9fc5b789490502 0xdb616785fb0b72))) (q (q (w 0x1f0c37786030035 0xdb44a588ad0fb2 0x2abc14085fb1292 0x17ec4a48339059e) (w 0x1fea19cc2cf04fe 0x2174301801b019e 0xb3c2fd833910ea 0xfd442b42cf86da)) (q (w 0x2f2421386e3092a 0x8a44f188b30c46 0x17ec2f984750c06 0x3a40788d168673) (w 0x274c23a82830c06 0xada074c5fb04fe 0x284c04482b79792 0x152430180e91b0e)))))) (q (q (q (q (q (w 0x8a41328da90282 0x9fc4e984750672 0x241c0a940e98bf6 0x284c044806d1792) (w 0xfec366885686db 0x180c074836d017e 0x9946d482830196 0x9fc4e984750452)) (q (w 0x17ac31540e98bf6 0x57405880ab04d2 0x361c12280e50502 0xc245e487668157) (w 0x180c168836306ba 0x3a410d81a9034e 0x15241128d5b0452 0x2fca058c33909a2))) (q (q (w 0x66424b8051028e 0x99c260831d0d2a 0x1462fe85fb0be2 0x9a40a2810902b9) (w 0x14614080510bd6 0x130423a8199056d 0x2c42b0805113a6 0x2ac0d486030bf6)) (q (w 0x3a40d38229042a 0x13442a482251ab6 0x2f243a640b18672 0x274c26084750332) (w 0x2122028c5fb00a2 0xc2432e80cb173e 0x994168835d0502 0x1446d4871b0ac2)))) (q (q (q (w 0x86c05580b10efe 0x3a40d381a9042a 0x180c2fd8d5b0452 0x88419c822509a2) (w 0x263c04e888080a3 0xa0204ec0510452 0x27423a89d315be 0x30a4114898f0bf6)) (q (w 0x49c0288221044a 0x14602882cf105a 0x17ec081409d81d6 0x3a619b87de8163) (w 0xa02081c4951099 0x16cc132896f147a 0x8a443185fb0bde 0x2084110822513ee))) (q (q (w 0xc543ba4109859e 0x28045b48d5a828b 0x10341148145131e 0x49c42e8221092e) (w 0x2df20a2c2cf1042 0x6a45e78a13097e 0x236c5b488648333 0x1f64044819910be)) (q (w 0x152446b80e50216 0x88411289f70212 0x32c44c86530c3a 0x39643182cf1042) (w 0x329a055cc150155 0x69c0458aaf0392 0x42407280aa8117 0x49c0a2808b092a))))) (q (q (q (q (w 0x32c44c864f1216 0x2084110822513ee 0x57a045c229059e 0x218c62a886512de) (w 0x2b5c114826510be 0x8944fb808b0502 0x22e11081090a92 0x8a41328c5500a1)) (q (w 0x22a055c08b0502 0x42c02a40e580a2 0x17ec5b485b3081a 0x356a02ac0ab01ca) (w 0x2742dc8b6f044a 0x15404582210412 0xb3c62c8d5a80ab 0x40a045c5b916de))) (q (q (w 0x1bc444c883f01aa 0x194c48b849e813b 0xe43ca809d0157 0x154075882100ee) (w 0x22a072c775059e 0x300c33c408b8456 0x308c03b818b0422 0xd94045882b0efe)) (q (w 0xb3c02a80eb01ca 0x1e5432b809c8117 0xe44c7801b1042 0xb3c02a80eb0116) (w 0x40e11689f6813b 0x21d4058822d1ab5 0x274072801b0c06 0x27602a80eb0116)))) (q (q (q (w 0x3ac00d86031ab9 0x2c607580710906 0x342a072c055059e 0x62c27180cb136a) (w 0x16d4260827f0502 0x3ac4a88bf904ca 0x17ec02a809d0306 0x2082072c0e5059e)) (q (w 0x4264de88ab0c06 0x2d020a2c071112d 0x3940afc09d00aa 0x9161cd83768333) (w 0x99e18683110b05 0x9a60858c9d0631 0x15d464580550bfd 0x1c6c32a8a20856f))) (q (q (w 0xacc01789b3053a 0x36a40f3826502f6 0x7fc2ba88d3043e 0x5ee2ba8ae70bc2) (w 0x25344e9814300b5 0xe1a02dc5e10816 0x2bba0f3c88b17d6 0x79c32a8a2106ba)) (q (w 0x2f9c57382650566 0x17842ba822103d2 0x148c61c86c883cf 0x1dac25f8819126a) (w 0x20440ee8225038a 0x322c02a41dd901a 0xc262ba85e1128a 0xa0411081a11901))))))) (q (q (q (q (q (q (w 0xa462743158506 0xad453080311442 0x2e7219cc17d0fd6 0x31540d082650442) (w 0x3c2dc82830502 0xdb4065829486db 0xc640178268852b 0x2c6463e402f8aea)) (q (w 0x42c195851f09ee 0x308c0598bcf169a 0x12fc2ba800f04fe 0x2b9a134c2b70bbe) (w 0x9a4628821b0b66 0x8942ba800f1326 0xe22134c36d052a 0xc6214ac38b06b2))) (q (q (w 0x3c2ec85d709ce 0x298c67d898486b3 0xfbc18c898705be 0xc6606580eb083e) (w 0x1c7449b858b1459 0x56c553862311ba 0xb741de83eb02b2 0x139c1c48295071a)) (q (w 0xc6460f84f90a2a 0x3c4c989bf06b2 0x20aa13dc27b0316 0x298218cc7bd148a) (w 0x26121acc02d0ae2 0x1b41b6c18b0196 0x9ee1ac827b01d6 0x9ee13d8b411845)))) (q (q (q (w 0xd661068cd70421 0xdee00784431839 0xe163b68cbd1625 0x1d8c3c189950f61) (w 0x3ac49683588757 0xe1413d82830316 0x56c141818b01d6 0xdee5d0827b06f6)) (q (w 0xdec3ba8077125d 0x6c13d82830316 0x2ac6d1427b81d6 0x20740ac87af1752) (w 0x3ac13d801b107e 0x2ae1348b4104d2 0x9a630886011851 0x36bc0ac8bb50291))) (q (q (w 0x1dfc4c78077161a 0x18046ae427b81d6 0x9ee58680eb04f6 0x24c26d81bb17a1) (w 0x9042bf857b012a 0xa9c154852d04aa 0xf841d041bb897a 0xa5c04a81070202)) (q (w 0x182434480d10066 0x40631a81790c6e 0xb7c1c0832f0b99 0x25426c838d0afe) (w 0x956300803509fe 0x94c12a89270201 0x76411081d11852 0x190c37c862f0376))))) (q (q (q (q (w 0x1944329890b13be 0x21cc13588e50c9e 0x12f4093883b0fd2 0x1cc2080c5750c02) (w 0x33405e85a70c4e 0x6ee09382410796 0x242c1ed82b91219 0x283c1c54255935a)) (q (w 0x14c4296832f0af6 0x194437c864f13be 0x18d40c58a1a84d7 0x9ac0e481d1043e) (w 0x194437c8255046e 0x12f430085750c9e 0xd7402f426b8e6a 0x14140b4856106ce))) (q (q (w 0xa041418215127e 0x27cc37e89150442 0x226455e80cb10b2 0x1cc0dd860904d6) (w 0x1efc080806d00de 0x1e040ad84bd0f42 0x21d443987e91076 0x22e444a8601105a)) (q (w 0x4c458684bf16fa 0x9ec2ba898f02b2 0x15841ae872280bf 0xa0c28280bf0e36) (w 0x8843088bdb04fe 0x328c42b8521122a 0x1d2c5228651123e 0x2204060815b0f3e)))) (q (q (q (w 0x17c3de88711056 0xadc25f8b7d02b2 0x2c344c7827b0aea 0x2fe1e387a680bf) (w 0x316c055805f1125 0x88430f80ea80bf 0x2c6410b8a9e8183 0x42c0a0851f005e)) (q (w 0x2da462a8c510656 0x12fc5a085b3169a 0x304308402f961a 0x20ac586887d005e) (w 0x2d0437440c18efe 0x212406085750ae2 0x1ba2060c05f18b6 0x115c1c041018ae2))) (q (q (w 0x42e2e985f51732 0x179c2d88d0d0e79 0x264c273810b0bb2 0xb245a08c230bfe) (w 0xff2085cb0d097e 0x45c1548d050b3e 0x269c1d581d50a62 0x242c4ef891f126e)) (q (w 0x19cc33a8679065e 0xdfc1c2835906d2 0x107c4c9815b02b2 0x16c416f82dd0906) (w 0x176c57084ed0bce 0xc1c102810b0bae 0x62c0d582c9190a 0x17fc61186e9097e)))))) (q (q (q (q (q (w 0x3ac4c98b0d0202 0x2d8437441019682 0x2ea40a481d5108e 0x207441f81591766) (w 0x316c0758b410202 0x2ac060860500be 0x3f425f8ba68157 0x3154628832b0bf2)) (q (w 0x16cc5a68b691b52 0x308a060c2210fa2 0xbe2ba81a9005e 0x1e0038c851845) (w 0x884060802f06e2 0x264c62d80ab1856 0x103c4bb402f80be 0x368c1d5405f81ea))) (q (q (w 0x1dc5328cfa8157 0x54c0558cbc8203 0x42e35f80b08157 0x4c63ba86030f01) (w 0xba0a0c1170519 0x3c402f410b8216 0x99422f828117b6 0x16542fa83ef13a2)) (q (w 0x1c42b38a05031e 0x1a340ad89151372 0x11ba02fc567076a 0xf1c64c81270dbe) (w 0x281c3ab40f1988e 0x3ac078878d103e 0x269a0b4c06d01e3 0x1b7c4688621110a)))) (q (q (q (w 0x207a0d5c12708e2 0xcbc0d58cbd12c2 0x9f41188169070e 0xed42b380eb01ea) (w 0x240468c3081eb 0xbec17b8a6101ea 0x11d44ed82df05f2 0x17c168857d1372)) (q (w 0x2c3408583b502b6 0x17e017856700e2 0x368c32989171b59 0x2ea440e81590f5e) (w 0x270a07ac05f01d6 0xbc07a810b80e2 0x20fc0a2801a81eb 0xbc075805f01ea))) (q (q (w 0x2c3a017c02f0452 0x211c02fc0e50956 0x8a407587710c3e 0xbc0728493103a) (w 0x3d4021819881eb 0x30fc4df402f805e 0x90c2f082cf165e 0x3c11280c081eb)) (q (w 0x2fbc184883f0c0a 0xbc2f082cf0132 0x16a41e8811a8183 0x15b44df851b0462) (w 0x17fc00d883f0fd6 0x3ac01785e1059e 0xc9c625411b8182 0x81c52480291442))))) (q (q (q (q (w 0x1c940e080310362 0x1fac4df80210506 0x17fc698883f0053 0xc601785e1059e) (w 0xc430280291091 0x17fc060811b131e 0xbc16785e11a62 0x69c2d98c848053)) (q (w 0x8413f81a118a2 0xc64c98221062a 0x321c10b817b04f9 0x8946408c290816) (w 0x264300822110ea 0x3c449800f0bc2 0xa4021802f0062 0x1efc19688588183))) (q (q (w 0xcb442b411b8f02 0x46c300877f0f7a 0x12d4537816c8237 0x92408d85a90be2) (w 0x31d430580eb0462 0x13042b680230a72 0x1fac5e389c502b2 0x3045a088930bc2)) (q (w 0xbc0148043001e 0x8c5c482b28047 0x31d430583070382 0x27145e384c10ada) (w 0x17845a087eb02b2 0x10c017800f1126 0xba011c0c10052 0x46e0148043128a)))) (q (q (q (w 0x9fa0b4c4e70e9d 0x328441e406980d2 0x342c3c880d51882 0x80452485f30672) (w 0x8439281f5040e 0x264c06080eb0086 0x17e40c5802902b6 0xbc01180690236)) (q (w 0x342c5b5812a82db 0x5b44a482810196 0x3ac021811b0bf2 0x1a40c580290182) (w 0x1c4011c02f0046 0x2fe40a189ca8053 0x8a44d78c711676 0x320420582b300b2))) (q (q (w 0x1d741168d310982 0xbc0a285e11832 0xa6014800f0046 0x1a32060c22d03c9) (w 0x90c64087d1076a 0x5642b1822d0182 0x2494017822b0052 0x34c46d840298046)) (q (w 0xbc1158029045a 0x8a401785e10046 0x17c59740298046 0x1d7411687d103f6) (w 0xb3c24985fb0046 0x932011c029005e 0x60c5d6402993a6 0x3065778561005f)))))))) (q (q (q (q (q (q (q (w 0x17c208dcd6903e5 0x177c5fc416d8bc2 0x69e2f1830a82f7 0x2a320d5c6051929) (w 0x112c64f41b18c0a 0x79634689fe8377 0x1d7a0fdc4950d3d 0xb441b042058bc2)) (q (w 0x9262ef8aea8487 0x142a135c5751339 0x159c1d7427b8c02 0xa5e2f0851a851b) (w 0x2cfa052c2c50149 0x2ca40f642a78ae2 0xade0f486b483db 0x90a0eec1dd102d))) (q (q (w 0x158c124424385b2 0xb263028b448493 0xbd216cc5df1539 0x177c68f40ef81de) (w 0xa462f0829085eb 0x3ea15bc5e1056d 0x261c55c40fb89f6 0x2c6401582ff0006)) (q (w 0x1c2c10942fb835a 0x4ac05843098a5e 0x8b44fb89d30452 0x1304365875d0492) (w 0x394492802306d6 0x17c400d899a8617 0x3c04e805501d6 0x263c301830a813b)))) (q (q (q (w 0x2514058409d813a 0x17e400785df131e 0x263c114809d0bf6 0x27604e85fb001e) (w 0x3c185c229131d 0x17e44a280b10bf6 0x17ec007898f0bbe 0xc5637686c28163)) (q (w 0xdd424e812716a5 0xc5618a8085066e 0xc9e07280b11a01 0x200c085831510fd) (w 0x3c432882d064e 0x1fe218ac02301ca 0x23ec58782d90286 0x2b746148c81165e))) (q (q (w 0x24941938315045a 0xb6643a80b101ca 0xd9400780511005 0x219416c8881131e) (w 0x263c0af800e80a3 0x19cc25e8cc482bf 0x42c0848861041e 0x2c4492885f0536)) (q (w 0x3ac011877500f6 0x3c0288603064e 0x922085c15f01ca 0x208459782430982) (w 0x274011836b0216 0x180c19380b1124a 0x57c02880e5001e 0x2c456e8102813b))))) (q (q (q (q (w 0x57c072800f0c06 0x12a028c09d00a2 0x45c416409d91d6 0x2c65da86010f7e) (w 0x3963c086010efd 0x12440ac866f0f61 0x1dcc56187628207 0x296c081410b8ec2)) (q (w 0x42c03c81038cae 0x12440ac815b0046 0x1aa2085c051001e 0x33220afc47f08fa) (w 0x21bc3f2842d01aa 0x90e30080e50f3e 0x8c121805f0d7d 0x17ca02fc05102b6))) (q (q (w 0x27467f855319d6 0x1264011836b071a 0x90e2ef852500a2 0x3a443e405f80be) (w 0x20aa025cbb70096 0x18a41188241040a 0x11f451c80cd017a 0x3bc17186a71b1a)) (q (w 0x257c48088b9158e 0x193c329849116c2 0x2aac3ef8ab110ae 0x1ef443787e500be) (w 0xdac0728bb70f3e 0x1440ac815b0046 0x2c3a02fc2430c02 0x158c62680e999d6)))) (q (q (q (w 0x8c1b585df00be 0xa844ac405f80a2 0x3aa121c7d5033e 0x8a4140827f06da) (w 0x8b412142a193a6 0x1244255875d0542 0x1440ac815b0bf6 0x1ba452f8a788543)) (q (w 0x24946808051128e 0xb64640820485b3 0x8c1b580ef1286 0x24943ae805102b2) (w 0x16443728c4681df 0x12e413e841f0196 0xe34078847513a6 0x24041088b210316))) (q (q (w 0x1944329891f122e 0x8a40758b2f0156 0x249411680ef0486 0x5640ad80230eba) (w 0x3be150805f00a2 0x17d419585b508bd 0x3c607884750972 0x90e140836d04fd)) (q (w 0x12cc242850f1639 0x3c45ed82430a0a 0xa8402f805102b6 0x3ac26785e10bf2) (w 0x3bc0c785950b32 0x133c2f0822b000e 0x8a411680ef031e 0x8c300805f0096)))))) (q (q (q (q (q (w 0x1e02881590932 0x12e065898501d5 0x5e406682390c51 0x11f409b815f1472) (w 0xd403186a71b1a 0x2540498013006e 0x220404e8ab71746 0x1fa441d84990046)) (q (w 0x1e040ad87a110e6 0x18bc327895f0232 0x5643df8a5b0ca6 0x3a202fc00700a2) (w 0x14443a802306d6 0x2ad41ca815e81d3 0x3be08c833716a6 0x198407780e910fd))) (q (q (w 0x1efc3c0805f0af2 0x8c003883b10e6 0x1e02881590932 0x1440038103001d) (w 0x8a407240078046 0x21403c87690216 0x1de2003c023000e 0x1aec238400f80f2)) (q (w 0x17e698878680a3 0x17f429f8c4d0015 0x18043de400b8bf6 0x180441640e98f7e) (w 0x62c03440ef9056 0x88407582110dd2 0x3c60be8183000e 0x62c081c0691845)))) (q (q (q (w 0x1bfc5d5858109ba 0x8c1738a8f0d86 0x1de2085c0070306 0x107c5b485db038e) (w 0x8c1cd876112f2 0x8ba09bc00702b6 0x1c940d181c1012e 0x16e45b780690bc2)) (q (w 0x33543bc4097800e 0x1c011837112b2 0x68464b415f89aa 0x8e6611818b0343) (w 0x24c404b815f02fe 0x56c09b8bab0d86 0x4de01182e707ee 0x25140e0821d045d))) (q (q (w 0x27da0afc00700d2 0x57c11c424386e2 0x31745d586c31262 0x5fc0cc802306d6) (w 0x1c30284d50486 0x42e0858137826e 0x308c0c581a11905 0x54c04b8653122e)) (q (w 0xfdc00385b916de 0x217c0af87148343 0x1e6c06a81a082bf 0x6861fb80970e2a) (w 0x1c2dc8b6f0019 0x56c0cc815e801b 0x57e00686050342 0x12fc1a1833d16c1))))) (q (q (q (q (w 0x3f411884f70976 0x31442b98caf0196 0xdc420f8b4118aa 0x57c0bf85b316d2) (w 0x16e45b7802306d6 0x57e1fb8605000e 0x3194530410b8216 0x1a411cc94d0343)) (q (w 0x84213ec0070dd2 0x25340c5811111de 0x362a13fc00700d2 0xdac0cc8c5d16c2) (w 0x2aa140c6050046 0x24dc360828102b6 0x308c0c582110cf2 0x3ac100827d04fe))) (q (q (w 0x60c1fb81350442 0x106a055c10b02fa 0x124422180310096 0xc600380690316) (w 0x25342ed85150341 0x2c0c10083c905ba 0x2dbc04b822103ea 0x12e00380690b72)) (q (w 0xc4085c32302d1 0x57402584430bb6 0x2dfa018c00700d2 0x23d422481c111da) (w 0x66442685e101da 0xc4003806902b6 0x316c12140318c0a 0x24e40ae404b800e)))) (q (q (q (w 0x12c38a800d0b66 0x239c430404b800e 0x88407880eb16c2 0x368c32989170096) (w 0x18140cc8821109a 0x12e09a80ab0062 0x2da4611810b1639 0x2c0c24884430bb6)) (q (w 0x127c07540ed800e 0xbca078c1830442 0x94c1b8861709aa 0x18c0788c5b0faa) (w 0x24c0098313006a 0x194c3178917012a 0x288c6d1839b1746 0x213c3e987930ee6))) (q (q (w 0xc401180ed103e 0x1c0ad81350156 0x884677404b8096 0x14ec27b40ab8046) (w 0x12cc4e980fd0217 0x32bc56b897b0ae6 0x16cc5b4837118a2 0x316c5d4800f01d6)) (q (w 0x1b4003802306d6 0x686345800c82d3 0x5a401180790ee9 0x3d2121c6050156) (w 0x7fc0678b69194a 0x1c9464081a300be 0x1a42f080ab0382 0x16e45b7804b0486))))))) (q (q (q (q (q (q (w 0x17844a3404b800e 0x56c0b48341012e 0x1dfa04bc8630156 0x8c04c80eb00f6) (w 0x25ec2b9810a8157 0x7146288c5501fa 0x18442d98b6906e2 0x3ac1108c2b0d16)) (q (w 0x1c011836b00f6 0x6643bf80ab00da 0x68204bc0970932 0x316c00640ab8442) (w 0x2d845e58da4819f 0x33c0be8bc90dd2 0x8c1b580ab01d6 0x20ac04b80070b72))) (q (q (w 0x2ae0cc804b10c6 0xdc45b087a51b49 0x218c0cc80ab02fe 0x25c00385b90046) (w 0x18c32c40ab8096 0x2540498253006a 0x245c62d80f1001a 0x1e7c3bf86530c5e)) (q (w 0x56c0d7865f011e 0x16e401180ab0932 0x25c3f2886f000e 0x740a840358096) (w 0x181c0ad879f02a6 0x1f9441c85b910c6 0x3ac1088679126e 0x25c034818b0132)))) (q (q (q (w 0x7600380350096 0x17fc02f8b871491 0x7424c819901ea 0x7041088679126e) (w 0x2642f0818b01d6 0x1c04b803500d2 0x88464b401d8096 0x16cc6288b40806b)) (q (w 0x110c3d8404b800e 0x70c3dc85db026e 0x1e4003800d034a 0x56402580230ec6) (w 0xc4076408f803a 0x3ac67180d50f62 0x1d8c03c808f0442 0x8c0ad81590f06))) (q (q (w 0x19a018c18b003a 0xdd41a8803f0c1e 0x33431886c10126 0x3ac4c2867901a2) (w 0x340fb8221006a 0x1e5403c80358382 0x12c0ab877518ba 0xc441987d70f66)) (q (w 0x74011836b0c0a 0x12c01a40318316 0x1dfc431839900f2 0x1f940ab81590f3e) (w 0x62c01887bd1072 0x2722018c01d0046 0x1a01ac00700d2 0xc45a0803f8206))))) (q (q (q (q (w 0xdc407e8a748097 0x8c1b5817f16d2 0x308c033c0070506 0x1a40cc804b1856) (w 0x57a025c0070062 0x3b44b687b105ce 0x1ef43b181690736 0x740118159006a)) (q (w 0xc414180cb00d2 0x1ba200ec04b000e 0x316c1b8800d0442 0x88411c4031800e) (w 0x7042d9800d1b36 0x2dbc018806917da 0x12e00381590b72 0x12cc4a284e50bb5))) (q (q (w 0x6a418385f30956 0x1c03485e10382 0xdac69f408f8096 0x62c01180eb003a) (w 0x25c01a822e812f 0x2d8201ac08f18b6 0x342d98067163e 0x316c01a82210352)) (q (w 0xd60258007011e 0x15461580670019 0x316c01a82210352 0x177c552404b8062) (w 0x75430e8861172e 0x1bc40428cc30ca6 0x218c01180070b66 0x12c075801b1042)))) (q (q (q (w 0x218202ac035003a 0x22c5b0803f0a1a 0x3ac00d882100aa 0x7400380310096) (w 0x6c0864031806a 0x288423a8111003a 0x366c4a6800d040e 0x17842ff821d01ea)) (q (w 0x16e45b78035059e 0xc400380690382 0x1da43a087fe8037 0x74011801b0fee) (w 0x13ac20e8b6108ea 0x341038a211882 0x366c2058021129a 0x17842ff821d01ea))) (q (q (w 0x16e45b78035059e 0xc400380690382 0x28340f683448037 0x81c510801b0aee) (w 0x87407a8d9b001a 0x178416781c10bfe 0x8c1b5803100d2 0xd400385b916de)) (q (w 0x1d52003c00700e2 0xec087400d93a6 0x86093881c8037 0x205a011c1271465) (w 0xeca018c79f159a 0x317455a403588f6 0xcdc41f88630eea 0x317201fc83f10c2)))))) (q (q (q (q (q (w 0xdd2025c3751772 0x23c202ac52b1666 0x2d1c3ba406780da 0x23e61e821e8117) (w 0x25e5c286a50e01 0x26634282df157d 0x247c23987470e31 0xf1c327865112be)) (q (w 0x33e07088128157 0x20aa076c00700a5 0x17a42cd40f1872e 0x1b5c55e40f58bf2) (w 0x1dc430f884681fb 0x2ea464c86c306ee 0x56411080eb01fe 0x205207fc4b9071a))) (q (q (w 0x205c3d4876b162e 0x13dc65f8b8a8207 0xb7c60b8ba9163a 0x88407f85db01d6) (w 0xeb42db800702b6 0x17d40be818305ae 0x177c25f85f91442 0x81c2f985fb0972)) (q (w 0xca45c18c0c81ff 0x2cda085c18502fa 0x12fc2fc817d0442 0x17d407f810b0bbe) (w 0x81c2f985fb0972 0x253c13d8284821b 0x1dc07241378632 0x245c46e8ced02bf)))) (q (q (q (w 0x32fa0b4c653126e 0x5a409b80cb082e 0x3ac0ac815b15ca 0x177c510810d0442) (w 0x42c0dd83eb071a 0x17ec25c85f501fe 0x16da086c2070be6 0x6140c1810d1612)) (q (w 0x17ec25c80ff0216 0x3fe10385f50be6 0x1fa441d854b10fd 0x131c27d84ff09fa) (w 0x3fa085c58b0b12 0x300207fc22b000e 0x3fc2438485030a 0x17e44ed8bb2821b))) (q (q (w 0x2d642d48c9b0bde 0x2b9209bc3c715b6 0x3ac65f802f0f4e 0x4dc00e815b0442) (w 0xf1c1fb8201040e 0x75402741378086 0x2ff40ad80cf15ca 0x209a027c3c7003a)) (q (w 0x2b6c0888989056a 0x17bc07585a9009e 0x21144ed85f90aea 0x81c0218137097a) (w 0x121c24484750402 0x2a64075404f81fe 0x11b436f88d10442 0x1224027833715aa))))) (q (q (q (q (w 0xc8c28c8c1709f2 0x5f423a810d122a 0x13e1e3818501fe 0x44408e894d1051) (w 0x234401789a6819f 0x7436f822101d6 0x1eec0678adb08de 0x122410083c7009e)) (q (w 0x3fc23a89150a32 0x2db4076401d830a 0x61448a8323003a 0x314a00ec0ff090a) (w 0x20743d78809078e 0x1b7c468858c809f 0x20141e3811d08de 0x24cc37f40cf8f52))) (q (q (w 0x11b2086c1951892 0x4341e3882719a2 0x3b4075804f019e 0x15b458e81ed0dd2) (w 0x7842a08aa1119a 0x245428a83230982 0x28342f7832f0b52 0x60c27c801d0bbe)) (q (w 0x11d4100818502fa 0x81c24384850912 0x245200ec5db01fe 0x142027c4890f6e) (w 0xcdc0708129013a 0x2aac3b540518206 0x237407089371012 0x27401840cf958a)))) (q (q (q (w 0xc603c8b1b1756 0x1db207fc8b911b9 0x2a6c07287610476 0xc607f82e70062) (w 0x1c4637828f1095 0x10c40e88090f22 0x124407684930f5e 0x2fa45ec40ff800e)) (q (w 0xc60188895013a 0x7540188cfd0bb5 0x247c49b80ed0932 0x55432989010ca2) (w 0x2142488007197e 0x29ac5d240318086 0x19dc018882b15ca 0x124c2fe8cbf1ae2))) (q (q (w 0x2142488cbb000e 0x71c075815b0086 0xc6112822d0382 0xf1c14f8b051629) (w 0x56c07f849101da 0x1b5c58a410d847a 0x4a63cd83c71596 0x7540aa86190c9d)) (q (w 0xc4db80eb010a 0x4340948cf9060a 0x32ec07684930bfa 0x3fc2488007197e) (w 0x21da086c4bf02b6 0x247c634840305ce 0x2b2c11e83c70ca2 0x3b465d810d0f3a))))))))) (q (q (q (q (q (q (q (q (w 0x3fc2488007197e 0x9ba086c4bf02b6 0x4343c587a901fa 0x1c24880ed0926) (w 0x2a07ec15b1976 0x107c6048b5f16d2 0xf1c328891f07fe 0x4363c587a9157a)) (q (w 0x4a64d689c116cd 0x3f408685fb0c9e 0xc407684ab0926 0x12440038cbf166a) (w 0x2d7c41440fd82b6 0x31cc5b483370c5a 0x1b941e3882d083e 0x1e343d588051946))) (q (q (w 0x2cd4328891f01fa 0x32fc01880ed0956 0x56c07f8491000e 0x2d7c2d98c8281fb) (w 0xcdc4168829067a 0xf1c3f98c73051e 0x24743c687ab100a 0x3b465d85fb0956)) (q (w 0x12440038cbf0062 0x3f40c5815b01fe 0x4a433f827881ff 0x3b42fd84ab047a) (w 0x56c2488007197e 0x3f607f80fd0316 0x43452286d704dd 0x32fc07f80fd0f52)))) (q (q (q (w 0x1c65d803102b6 0x124407684ab0926 0x2d41e9403182b2 0x3465a82b081fb) (w 0xd3407fc5fb123a 0x43601884ab16a2 0xc425580070521 0x32fc5d48676826f)) (q (w 0x1c075815b02d3 0x3fc11281370392 0x124401884ab0926 0xac40f4822e81ff) (w 0x12ac07f817f13a6 0x53207fc0310bf6 0x3a404ec09d00f2 0x44456280e5112a))) (q (q (w 0x56c0ac88fb197e 0x3fc003835f13a6 0x17ec25584990086 0x10e248810d0062) (w 0x12ac48e822d0019 0x8a409540ff8bf6 0x17ec021803101fe 0xc4255804318e2)) (q (w 0x31dc0fa80c08087 0x17ec25585f316be 0xc600380310086 0x19640ce81cd041d) (w 0x18ec31e86650c12 0x9dc1ee82570186 0xba40538105146e 0x190c30d891705ce))))) (q (q (q (q (w 0x194c4bc8b6315d2 0x1eb433780790ca2 0x34c3b187a30f6a 0x1c3d4828f085a) (w 0xbc4352863a8087 0xf7412b80370186 0x29c3218105020e 0x10b40a98ae90ca2)) (q (w 0xed40f3821e814f 0x1b403b838901d6 0x1edc0c5801f014e 0x1ea414780d30ec6) (w 0x15c416f8493000e 0x3fe02187af0f72 0xcc0378c2d0185 0x2e341ff83dd04ae))) (q (q (w 0x24dc3688105020e 0x1fcc34280a30c8a 0x1e8c3d680ff04ee 0xa3c21680d30ec6) (w 0x2bfa07fc0070f52 0x24dc083809b006e 0x1a14039806f0c8a 0x1eb407f82751476)) (q (w 0x10b406987630f46 0x10c00387a9051e 0x3a41308c8881ff 0x18f41da80c30f7a) (w 0x15d41ee80010712 0x3ac082809b07fe 0x191449b86d10e7e 0x2464036807700de)))) (q (q (q (w 0x1eb413a8a3b0d0a 0x10b42dc80d30f46 0x43624987a9051e 0x3a427d88a10ba1) (w 0xe241c683b50f7a 0x1b403b80eb0aea 0xa3c21685b90ec6 0x1ebc24980070f52)) (q (w 0x16742e741378086 0x227430d827709ae 0x4dc0a98ae90ca2 0x34c3b182ed021a) (w 0x1c3d4828f085a 0x43616f80430f5e 0x19440098643020d 0x34c5b18153014e))) (q (q (w 0x1ea2009c28f085a 0x29e3d58007047a 0x1ac4083803705e1 0x33cc34287e70c8a) (w 0x4c03980a704ea 0x1eb408680ff0f56 0x10b406987630f46 0x10c00387a9051e)) (q (w 0xf943a487bc8087 0x674061822907ba 0x184c00086690c7a 0x26c13a827704ae) (w 0x1a1c0758105146e 0x1dc03788d10c8e 0x10044bc86d300e6 0x1eb4216828f0086)))))) (q (q (q (q (q (w 0x1ea406987630f46 0x1a6415f4001800e 0x96c0e881b90c72 0x243415489bb04f2) (w 0x193c328890b0c36 0x32ec3d187b5166a 0x1eac11e85df0f76 0xe2402b81fa8087)) (q (w 0x136202bc8c51222 0x49c055409b981e 0x14aa053c0d51132 0x136a055c34b06aa) (w 0x209a061c1bf0372 0x205206ac829097a 0xbac35140ff97c2 0xf2c1e28c63008e))) (q (q (w 0x2fec1bc80ab061a 0xcdc5ea8a35097a 0x1b742fb89d91202 0xbd4479410591ba) (w 0x22dc5a4885e820f 0x213a086c6230e7e 0x4de26584c518f2 0x1dcc3b080e70ee9)) (q (w 0x53449b8966829b 0x32ac426419991ba 0x180c6d241a18eea 0x178405c82048347) (w 0x1ea406280428173 0x27a2021c5e1000e 0xbfc5708b190b32 0xb437e40c58aca)))) (q (q (q (w 0x69658c81ad172a 0xbea0d4c29505b9 0x6a20d7cb7b0ae2 0x1d20d4c2ff16f6) (w 0x1cc67040338066 0x302a03ac153029e 0xa3c52a41bb81a6 0xe720dfc0d31596)) (q (w 0xaec4ee8213031a 0x277c48b847f0572 0x193c3298b530046 0x4740ea86f1010a) (w 0x245c61281408047 0x1aaa0f0cda30ca6 0x22cc45b84770726 0x237447f838f0862))) (q (q (w 0x4841ab8ac483db 0x2d520fac8dd0dba 0x1c0f481a700b6 0x7de2f18b54834f) (w 0x7ee0f485e31415 0x7fe14e805d04d5 0x2f62103cc070861 0x69a10ec1c70382)) (q (w 0x156c0f241a78bbe 0x1e6454341e585a2 0x28fa11cc43b0882 0xb7c13383810a92) (w 0x22ec04d8a85122a 0x188c2fb85ab0e3a 0x1e5c30084fb1182 0x110420f849107ee))))) (q (q (q (q (w 0x1e440998a030692 0x110c3d0843b0f32 0x95e3cc828c8487 0x14ac0fe830d0215) (w 0x276404d85af150a 0x16ac197871d1176 0x90c31185f70b5a 0x1e7c30084fb1182)) (q (w 0x1e5c3cd84bd04ae 0x1e84220841f07ee 0x1e4450183490886 0xb92085c79d0f32) (w 0x261c25f8b19000e 0x1e643c8843b0216 0xcdc0f5410b8472 0x15243b0839b00f6))) (q (q (w 0x1e743cc89151442 0x1e843cf86010f12 0x12442ff8c8f0aca 0x8e408584430882) (w 0xe6c5e541eb8bc2 0x1e2403d89250f3e 0x8e43ce810b191e 0x12443b081eb0f1a)) (q (w 0x17dc16f8c6c8487 0x15e4300839b1186 0x1e0c011878884af 0x95c3cf81590452) (w 0x1d8412185f9097e 0x1e843c280070f16 0x1e34085879d0886 0x11043cc823903d6)))) (q (q (q (w 0x16a448a816c8047 0x1e64220841f1182 0x1e6c22187a10f3e 0x74429641eb8046) (w 0x1aac30b82438a9a 0x16ac4ec8a8505c6 0x17dc37c825d0186 0x1e343a989a11182)) (q (w 0x180427d84bd03d6 0x1e5c3c787850f3e 0x1e645018349083e 0x1e6c08582390f3a) (w 0x42e22187a10046 0x24540f285f90d95 0x110c0118a030882 0x1e6421d810b076e))) (q (q (w 0xed417f80568047 0x2f4a02bc5650922 0xcdc096410b9206 0x32c2ff85690f12) (w 0xc8c07a879105be 0x2e44203879d163a 0x12445fb83b7122a 0x140207ac7990046)) (q (w 0x2ac0fe82590b56 0x136429585a70f42 0x276439685d517a6 0x1b642d489011176) (w 0x11b4527870d0db6 0xcdc07a8417077e 0x1e44203879d097a 0x2c745c882df0646))))))) (q (q (q (q (q (q (w 0xedc3cd878f0f0a 0x12445fb891508ea 0x1e32055c7990046 0x15409385491442) (w 0x1e7425e83371a3a 0xe3416b84c10492 0x12e43b080790f36 0x12144dc87910922)) (q (w 0x1e7202ac0230156 0x32ec03c8d1d16c2 0x1e442b28159128a 0x124402a876100ae) (w 0xe6c33d40558046 0x1e240ca84fb00f2 0x2b644ad879b0f22 0x1e2c24885e3159e))) (q (q (w 0x1543cf8601000e 0x56452d878280af 0x1dc3d086010cae 0x1e0a055c0550f3e) (w 0x322c3c88159162e 0x1543cf80ab01d6 0x17843d080570f3a 0x2d5c06040578ec2)) (q (w 0x28840b68b5114fe 0xb7c5d140ab800e 0x4645c88b1d0f22 0x2ac48a84850ec2) (w 0x1e644a281590f06 0x1543cf80230922 0x1c9c5a3405780ae 0x45c3b740ab80f2)))) (q (q (q (w 0x5643c1876105a6 0x1543c880230922 0x30602b878d071a 0xb7c4af8b790825) (w 0x45c6d18ab10c9e 0x1e0c3b0839b00f2 0x30425c815908ea 0x1e7c01184910f22)) (q (w 0x30602b878d00aa 0x1e6401184b90c4a 0x1e64060812f0922 0x8c51e8c1a8183) (w 0x1e7c30080570f1a 0x3d606087a100aa 0x234436080ab0ec1 0x8c248865d11ba))) (q (q (w 0xe3406087a10c02 0x1543cf80f50f22 0x3d4285879a81eb 0x1543cf8601071a) (w 0xe2207ac0c10f42 0x1b407582f70aea 0x23446d18cf5122a 0x1e8430087990cba)) (q (w 0x45c3b084b90182 0x15c3c681590f06 0x1e7c248802301ea 0x2bdc3c8402380aa) (w 0x1e0c3b081170046 0x3043d0860102b2 0x1543cf80570f1a 0x1560038cbe8047))))) (q (q (q (q (w 0x30623b84791281 0x18143d080710f3d 0x1b8c33640f58c06 0x4be311812d8e3a) (w 0x1e7c3008b4f0f41 0x79607a87950452 0x15c3ca812f0f3d 0x4be114876103ca)) (q (w 0x4443b08bc10355 0x1e5401885fe83d7 0x7ec0b6847503d6 0x1e7c2f0856f13de) (w 0x8a4110822500be 0x33a0f5c12f0f26 0x7943cc803103ce 0x85c0978793000e))) (q (q (w 0x99415981111416 0x17c11481eb0a36 0x7962f08221044a 0x1e5460883a914a5) (w 0x7ac0e287a103ca 0x1e7c02f8761025e 0x178411482250442 0x15841688c42825f)) (q (w 0x1dac03c880883cb 0x1e0403c884a83d7 0x2b643fc83bc8473 0x23c10d84e90706) (w 0x23e26081e90ade 0x23c4ad8031092d 0xac452c81a70a6a 0x155c4f781e90286)))) (q (q (q (w 0x178464d816d17ce 0x263c067408f8452 0x4442d9800700a6 0x8a42f082650566) (w 0x33e112805f011e 0x21fc425823900a1 0x224a028c053085a 0x14456280e516ba)) (q (w 0x4bc65f8a2108ea 0xc40ac815b03ca 0x1c02980cf0932 0x16cc2da81fb0452) (w 0x23c13282b30222 0x1462f0822500be 0x772067cd3103cd 0xc44c788dd14f6))) (q (q (w 0x8540888051019e 0x16cc1598219042e 0x23c13281fb1416 0x1784114822500be) (w 0xba028c00700a6 0x146003805103be 0x3ac3028b9319c9 0x205c53689a4811f)) (q (w 0x23e075808f1a7a 0x4be40b86051019 0xba0eec0f50f29 0x22ca0efc0070402) (w 0x23ec0d08231011e 0x5741908143043a 0x176c20f84b308b6 0x3ac65f847500e2)))))) (q (q (q (q (q (w 0x7240e383f300a2 0x17845aa81df00be 0x932047c5b3000e 0x23c09581f30012) (w 0x178400385b316aa 0x17a047c1df00a2 0x7960ef808f1276 0x1440f2817f060d)) (q (w 0x23e038808f1936 0x1d820bfcc0b0ee9 0x5220f2cc0b0676 0xc44a241e79752) (w 0x2d540e481e502fe 0x1c07585e116a2 0x4ac2998cbf00e2 0x2d54510805100a6))) (q (q (w 0x23c5a880070bc2 0x34340b4417f83be 0x57401880eb0792 0x7cc2ab806b028e) (w 0x2ab41558009015a 0x16c45aa81c902fe 0x23c0b68a2116a2 0x14469885e1000e)) (q (w 0x2d040fb406b83be 0x267c51d408f800e 0x3ec3bd40ad8cee 0x1d843c080e512fa) (w 0x1e6a07dcd3d00ee 0x2b45ba8195051e 0x2b600380fb130a 0x17242c285a90b8d)))) (q (q (q (w 0x1944329889d0c3a 0x204c0a984fb0c02 0x30245158819102e 0x14c0758cbf015a) (w 0x1c03580510bc2 0xb9c5028808815b 0x28ac3c5881312f2 0x1ac2f080531812)) (q (w 0x1c02880ad0062 0x72430d893c81f7 0x6540a988df0ca2 0xe2404c8276828f) (w 0x2ea403b85670296 0x51c0368101185e 0x153c0954099832a 0x1dc1478b630462))) (q (q (w 0x26443d877b0f36 0x77c2f0805301f6 0x3ac056803100d6 0x2660038cbf00a2) (w 0x4444a681c911a9 0x9dc34189170fe6 0x217c4068795051e 0x1ac07588651726)) (q (w 0x15402880070132 0x2b4301814c815b 0x3ee03587810132 0x53603b85e1028d) (w 0x21ec03b801312f1 0x3ec0ae8135029a 0x2640358c1101d6 0x154028800700a6))))) (q (q (q (q (w 0x3ac4c18bae8027 0x1b4c46889a881f7 0x4c07d82e70802 0x2640358c1101d6) (w 0x154028800700a6 0x1e6c4eb81468027 0x14407585e10026 0x39c3c5401380aa)) (q (w 0x2b4029809912e2 0x4e009800700d6 0x31c4116800d0255 0x289c251881708ea) (w 0x28ac0a9864d0dc6 0x14469885e10ed6 0x180c0298c0903be 0x15603580071032))) (q (q (w 0x4ac1af826517c5 0x22bc40640998bc2 0x202400985e100aa 0x1560038cbf000e) (w 0xb8440787c50661 0x7340bc40ad85d2 0x1aa408a8061009a 0x17c1e183c104a6)) (q (w 0x5640008817045a 0xdd440683910736 0x240451b80ad145e 0x194c17082e90c86) (w 0x25e4574864f0ca2 0x1f140ef8cbf168e 0x14c604880f100e 0x1ec3c5806b1032)))) (q (q (q (w 0x15402880070fda 0x32000c0070ed6 0x15543c0404d8546 0x1b9403b88a680ab) (w 0x180c02a40ad8ec2 0x3ac0d080ad01ce 0x3044003805100a6 0x134095405580d6)) (q (w 0x165a026cd310bc2 0x11d413282b30222 0x17c0268c7102f6 0x35c3ca80f5045a) (w 0x17840298c1100aa 0x1c03581df00a2 0xc4492404d8002 0x1362f0804d0026))) (q (q (w 0x13403581df0131 0xb7c591405580a2 0x71c5e3853709e2 0x15ac5a0822f0382) (w 0x6fa07ac08f0133 0x3ee3b187810232 0x3d40808077015a 0x77c029823100aa)) (q (w 0x564026801300d6 0x32fc02880eb0002 0x4043724055800e 0x3ac026806b0132) (w 0x77c09582b1197e 0x194448f801300a2 0x154159811114fa 0x400380530bc2)))))))) (q (q (q (q (w 0x32fc4c781988003 0x1c035804d01d6 0x2512000c00100a2 0x4e00080511316) (w 0x1445a080071759 0x26bc2b681e6809b 0x3ac02681c900b2 0x136009811100a2)) (q (w 0x17c09582ab11f9 0x178411685630b1e 0x77c009804d00ab 0x19c4096401380a2) (w 0x2822026c605111a 0x19dc5d4857112fa 0x203202cc76b01c2 0x302c0708817009a))) (q (q (w 0x3ac4a2800700b2 0x23ec118894d0392 0x3dc1f6801a809b 0x26bc001848f0ff2) (w 0x98c64d817b0ab6 0x1bd40068265048e 0x253447d804d045a 0x55c0ad898b0026)) (q (w 0x34c402881df0002 0x600380530bc2 0x205440281d50281 0x4e07587a90ed6) (w 0x2b144c681171061 0x2bd2026c98d1a42 0x4240388daf0c0a 0x1c43bf405981d6)))) (q (w 0x1dd430186050f02 0x1ae07580591816 0x26b40ca85b90d41 0x338410581550c9e) (w 0x58c0e5818d0c6a 0x20dc43582330326 0x3ac14d89c703aa 0x99800e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753275),(3,183),(5,8670974130622171545768),(6,9224398978528109232296),(7,810742502201614351),(9,8633913996093997416502),(13,65289373713508319360090246),(14,136904298922157),(16,113262180548635),(17,123709487775768),(20,1126020865336959122),(21,1071983720074961031),(23,102816552427690),(24,1843423),(25,10035389107500572876807),(26,38689316013368327199277085),(28,123160269013145),(31,8855491120852516995098),(33,1130489278578221084),(37,100953571006970208914587662),(38,837755301188198422),(39,123709890822172),(40,14362828975),(41,14362787926),(42,8892407106654960976027),(43,1013428126208950296),(44,8634085135078860529707),(45,111612981059754),(47,102816418201768),(51,157239759790105),(52,136901748514982),(53,8634085135078860529686),(56,2040049),(58,117578587792402862385053713),(67,1582191371073917348503010435743750),(69,1288152645173370902),(71,1080993115735965866),(75,893896075285153764909821575240),(76,616564868144299511325611319318),(77,59485062437019639940397353020015870024),(78,5030631831916276965863431510081553),(82,2028471242300489109506482273075206),(83,589326561757607450941569064985),(84,127242468005662085500534803),(85,827030392630063734068028760081),(88,9150666026735557943323),(92,116011027546268),(93,116010692018355),(95,50583373832214),(96,14315123814493904764994),(97,1612345298024603689),(98,72846304045479037595410614),(99,16711835794),(100,8855446079355061403737),(103,72543740463594416471629966),(106,1053968769124950074),(113,118477903405421912725274630),(114,136355549028368),(115,70375254450201),(116,1117024659453255708),(117,1425454),(118,1753174),(119,1117024661466521658),(120,8855274878243026100282),(125,9150287652341732810768),(126,14363025559),(127,1053968768856514614),(129,8855491097759417229366),(130,2596413379569350503910120593047566),(131,1085496718383677640),(133,576519581544865862),(134,614087780984894327080952201296),(141,70728875868538639284846730),(148,15385710578332726681655),(149,9224425981983864504492),(151,1080987068086100022),(152,136354475286544),(153,1026944424327389391),(155,24832032869),(158,576493191587774490),(162,1085490669324083278),(163,75564763272098892134662158),(164,25841342038030),(165,1116976274297249808),(175,1117024657640644623),(181,94018043199622),(182,16376365243),(183,124804368777350),(188,14905419600110310195234),(189,16376537323),(196,194620672491619),(199,16846299368),(203,199027308986435),(205,10846928735012546469894),(206,10847144907794660253702),(207,810742502202245148),(209,1053913238821748833),(210,4827785482884358021329360430416040),(211,129207784399023),(212,4827785481070563450026997383807078),(213,1585329197751697425),(214,69823804979453883109982342),(215,4685796234444608903256616425865318),(216,1585329197751664719),(217,69520872399639044158505094),(218,1035927981531652230),(221,247723820847407121),(223,544965794837250073),(226,1126036812148326581),(237,163425616307353245215308726278),(238,123155503915032),(240,2028404386284037923464321656037390),(241,131956429406289),(245,113261911916559),(246,123315156417588339818381337),(247,123709420912663),(248,4827792911128909064962135377150123),(250,8590540819),(253,1103511113872875695),(255,70730351734178520023523470),(258,102816283852946),(259,16617317561419301641822431885672923142),(285,70372704051225),(289,13355951674954057474093),(290,12322933991431280402446),(293,102266796671155),(294,100067639189650),(295,6309146804614532030478),(296,3039519),(298,126044241612901766683574301),(308,9150666023438097121409),(309,70730351734178520023285898),(324,1004403330808291375),(326,74962293182703809349656776),(328,1004423675733524650),(329,12322934006826255638598),(330,8781650092016235233422),(331,134156526633147),(332,297135834677144667480610062360),(339,574474002033427427185128947894),(343,136355281068202),(347,8855464078911976366251),(356,62128917250127),(375,12027664488512367419398),(381,39549218675788661169020582969810010286),(382,9187519002281500024982),(385,8523395679932774531207),(387,131957301559464),(388,32644945066118975328665614),(389,136354475663489),(395,8590417942),(398,1058470170803429546),(399,7504788689187307978678088982134850),(402,905332936777318548),(410,1558293301570953227),(418,121509860958346),(431,9150666053125917802668),(449,936862535504150670),(455,1585337444088799309),(463,117269494288329120636485649),(464,122407908650548009959440401),(465,24830951459),(467,72846267160999738832773327),(472,1126031863942914227),(475,1085492869623087313),(476,116009685147786),(477,190221350682650),(486,69521425955103986492752072),(487,8634085150470546735193),(488,1053968771675086944),(490,12618009843415447429145),(491,123314123386405015691821122),(493,13726043988679308247090),(499,9150670557277918281902),(508,7896044216647773003834),(514,71939498959767378251604110),(515,1085496716772884681),(517,12550815914),(551,1121521666105114777),(553,1126002722925133963),(556,1117015867454570701),(558,1117015867454570648),(560,819754099772031030),(576,614091105900292574227858055366),(581,125359158263965),(596,122608097312922),(598,1932092074401251350),(599,134155519795381),(607,1917155),(608,1884387),(609,1126036260445905051),(631,9150666055327894225062),(643,136351925075995),(644,7627077366491404415415201427030088),(653,137455330001130),(655,1080992019110232232),(657,74962256325246109491724454),(675,2765620476368808864606834249409275721120333980),(679,132506923548859),(688,1080994218401956012),(707,12550750259),(710,10552551020138882097206),(713,137454793007317),(727,576519582752784426),(735,1008919573410086987),(750,1058448728716075162),(754,32438747480081),(763,3473536),(772,14351864145614343323654),(774,14499438098204019736582),(776,1080962878159519856),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(781,3449143),(782,3481969),(784,3547451),(785,3383424),(790,837768498281513018),(791,3481873),(792,3514641),(794,14315123789751604543522),(799,166029410197518),(804,3416349),(810,128657693171867),(811,2351232),(812,14794739135668052885538),(814,3539072),(815,1801510777502171232),(817,70376529477682),(818,3186983),(821,247605539200129040543652315146),(827,25841342005262),(830,16712106089),(832,70371898638374),(835,3547447),(839,16376488109),(842,9224444022773874122891),(850,3187015),(851,30226208005707572233650182),(852,14942313105852063088706),(853,15052993570294320398402),(859,13577929659111942529104),(862,132506923581610),(864,3514703),(867,1035908187906162790),(869,137455128510669),(871,6775072598969957938791433527222286),(872,3514711),(874,157233853874183),(878,3514715),(882,188022394642454),(888,157235464855599),(892,3449191),(897,9039909001650465210507),(898,1053922586415644778),(900,10035389104202037993486),(901,2973999),(908,188022394642502),(909,15906717905),(916,132506520781007),(917,35062649239488633000812586),(918,3449203),(923,67133275189388981916361330632406958114),(929,8302034751047790600395),(934,70375254491216),(936,3408000),(937,3440768),(940,157236001726489),(942,16779190445),(956,98967590600720),(979,50583038287894),(992,1288072927828451345),(995,819735405792378934),(997,837749804301860922),(998,157236001693725),(1002,963869287847886934),(1005,1071983720276607150),(1015,1823994135250690054),(1048,102258474082319),(1089,8781695141208057626798),(1091,1292565532004139034),(1092,16644923565),(1096,2941231),(1097,1117024662808698958),(1098,1117024664687747178),(1100,19193618454),(1101,137451504287771),(1102,3449209),(1105,123157785346075),(1106,1026940026482163865),(1108,9150593965844059193473),(1112,576509136654090295),(1113,70375254491224),(1114,70374918864922),(1115,70375254458448),(1116,1117024664419311718),(1118,576519583088295974),(1119,126450682683407),(1123,8523422700980246069390),(1124,589328375662890811123247399054),(1125,1071952929722843179),(1127,70376328331344),(1128,3547423),(1130,1360143716006092842),(1132,233649375363086),(1134,3506304),(1135,211692274780913678),(1136,157236001726519),(1138,19193618446),(1140,932354531118465040),(1144,157233853964302),(1146,136904768675993),(1147,9224457535222628237514),(1148,188022327394326),(1149,12550815898),(1150,129754922918058),(1151,3514721),(1152,3481935),(1154,2951834876849175216142),(1156,235851150450710),(1157,3416379),(1159,1026944424931434711),(1160,1040449725382910154),(1162,125359426871496),(1163,3481903),(1166,16779092188),(1167,3449175),(1169,396364600662245398),(1173,576520133112619050),(1176,3547439),(1179,3514655),(1180,136905573982361),(1184,14315123807345938333762),(1185,2048229),(1186,15973728443),(1187,137454927225047),(1188,137451504287917),(1190,12550750362),(1192,8892389113697733558444),(1193,1288142753595244558),(1194,137453853335727),(1195,1414163272303042586),(1196,810742502202212376),(1198,2892111),(1199,3416411),(1201,4722848401019082498074),(1202,1288131758478802991),(1204,1085491220087185486),(1208,1117015865105063990),(1209,8634116676221453066444),(1210,72543149739883262246043662),(1212,396364600662237198),(1216,123155570753563),(1217,1117019166458519654),(1218,25841073569806),(1222,8590114830),(1223,136355549806721),(1224,67103352950441142543343768),(1225,2040037),(1228,131956429463761),(1229,9039913525041905909856),(1233,8781650092015765012561),(1236,1288072927828631577),(1237,2170465435547780508135207559380998),(1238,3416435),(1239,128654538793098),(1240,117657945169943),(1242,9039990092836063838415),(1243,71939720181062681064751242),(1244,1085491220020134095),(1245,1396148323836420118),(1246,9150639005139001606187),(1248,16779018357),(1251,8633913996085943459883),(1254,134156593750236),(1255,1666385743700254775),(1256,136355885293748),(1260,3481963),(1261,71939720343210412343918790),(1263,3416427),(1266,9150666051479267893455),(1267,1085497268072218825),(1269,1585333595798102089),(1270,1076474122610204806),(1272,69521425950599287017750662),(1274,29922832695026112912244742),(1275,1008905284121591904),(1276,1026942225639637192),(1277,8191291231262544879758),(1278,8191327264458147061907),(1280,1121515066954801321),(1281,1026944424662982860),(1284,2029367053930761338902),(1285,1126034609567867050),(1286,1126029664986939562),(1288,14832787602),(1290,8781713157805590528187),(1292,131404190269594),(1295,1085496718115152076),(1296,15839494331),(1298,10552226713686711427089),(1299,1585329197751664657),(1300,100059182391311),(1301,100067235512335),(1303,12322861933837510909966),(1304,50582501416982),(1312,4722803380417380696078),(1313,157242646298638),(1314,157234122432534),(1315,1040449725517127830),(1317,1000289707918863523600560095266),(1318,70374046162970),(1320,70376529518642),(1323,166040080605226),(1324,137451504222355),(1326,13577312604388730871887),(1329,576509136654090262),(1331,11437526291494759424041),(1336,8781618568468245332103),(1337,69521425955105635693084872),(1342,157236001693722),(1346,13208413754460270772294),(1348,619041354937035042542081917100),(1349,136904701575337),(1353,1414189110826254383),(1355,190221686227003),(1361,1630433364417503274),(1363,1040450275608510671),(1365,157235464585233),(1366,134702389682322),(1369,157234122645529),(1372,8191327264457341853834),(1373,190225914150986),(1378,8590147606),(1384,9597616150),(1389,70374918905882),(1392,1044962122311327951),(1393,8892389116999087431892),(1394,8486340043502843805743),(1395,1071982067720773774),(1398,8590172174),(1401,1396148323836420134),(1403,70374045990929),(1404,16711876821),(1405,31131869222130632009891854),(1407,2068998919981883390543564107759622),(1408,999917878961135639),(1412,1121523865866739916),(1413,1085498367919333575),(1414,15772401871),(1415,16175161564),(1416,136905036882101),(1417,25841073569809),(1420,1040455773166624934),(1422,999917878962192582),(1426,132506923507913),(1432,203426094538802),(1434,157242646298646),(1435,71939646596776408078729384),(1436,16711065689),(1438,1121521666105204940),(1440,16107610286),(1441,9224457529723526381725),(1443,157235464552465),(1445,2089335797133173826439968242941962),(1448,136903963140277),(1450,1126002723395109034),(1452,70376529608786),(1456,15772475614),(1457,252231819058159630),(1458,137454725857485),(1460,16711876789),(1461,129207516127419),(1465,767614100285683728870908674075),(1467,190221686292539),(1469,125908511481958),(1472,13726043988679308509266),(1481,8486511180284925698087),(1484,1026942225639629000),(1492,13824811023),(1495,70374046162966),(1503,157234122579985),(1505,127008492708015),(1506,1071983720075149383),(1507,136355281068212),(1510,1008908581582118970),(1514,1504261104783187982),(1515,8670987641421523443850),(1518,137455330009327),(1519,1974318),(1521,1099010266178740396),(1527,137454725873839),(1528,927843781712404495),(1530,231453774987314),(1533,1558304301116940314),(1535,235857727684622),(1541,25841342005265),(1544,1117015867252736089),(1545,1121518367436062921),(1548,132506655113403),(1549,1040450275608486038),(1552,16443400338),(1557,15772401839),(1561,136903627759817),(1565,927841582420713487),(1570,1612347497450889254),(1579,619041959436878880846095171756),(1587,85772310077578),(1589,123160134639768),(1597,70375254368282),(1599,124806650757288),(1607,137454457438383),(1608,15089733908563463725062),(1609,123615100178949695544115210),(1613,16376496315),(1620,9224430507025579237546),(1622,188578727690262),(1624,1053941280395296874),(1625,8590417934),(1627,8486430115490425069607),(1628,2373289537630070148210128476233734),(1629,12483526683),(1631,117659959230487),(1632,100953939941889616323723278),(1635,1414190210337841178),(1637,123707540848664),(1638,128657960812568),(1639,128649974374415),(1641,463901001343221777),(1644,1504245711217672239),(1646,1288061932712206361),(1651,16711983320),(1656,9150688561780017922200),(1658,157233317101585),(1659,1914089222441812010),(1667,14351864157160289263626),(1671,1558298802887548957),(1674,576493741612130330),(1676,13872496542763753201720),(1677,70374045958161),(1681,157242645405718),(1683,103375185313602399407554632),(1687,9150593986187239162008),(1688,1876155),(1689,157785824878614),(1692,1103507265045233832),(1694,131948911910927),(1696,576517380843626510),(1698,102266795638811),(1700,130299644952592),(1707,75566903472783638989717650),(1717,576514084792098875),(1723,4722848400468722704410),(1726,1693423836756484184),(1734,856684733725530249477381898246),(1737,594245071879327059109264850984),(1739,1414189110826295343),(1740,13208350699117684908079),(1743,126454105686044),(1744,128653128974364),(1745,157234122432526),(1746,128650914431082),(1751,8855491099955487432747),(1754,166579971268622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2485004 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f2056c6050345 0x49c0df40f580e2 0x205411e8007102a 0x3d44de8ccd000e) (w 0x2b443082091052 0x56c0df879c81eb 0x25346d282310222 0x218400388150816)) (q (w 0x3d60e480f5015a 0x1c2f081c516a9 0x2d8c143809881ef 0x333c06981e1130a) (w 0x5643ce87bb0efa 0x1c40a820902b6 0x3dc414883710d6 0x218407a8579112a))) (q (q (w 0x16204cc1c9015a 0x8d44d540598412 0x9d40c68193047e 0x194430d80f584ee) (w 0x34c02b40f782a6 0x180440c4101997e 0x355a084c007102e 0xa5c2f0840b14b2)) (q (w 0x1aa2096c1c9000e 0x1941ec83a10e12 0x2a415e813b027e 0x26ac34d80bd0226) (w 0x2d8c14381790cb2 0x19440e781d502c6 0x19244c28193031a 0x54c329862f0c9e)))) (q (q (q (w 0x3d2032c07701a6 0x194430d806504da 0x34c03b8153130a 0x5643c687ab0eda) (w 0x206c02c8daf02b6 0x1c09689c71046 0x3da032c09903aa 0x1db44de8077051e)) (q (w 0x1640ad80710f1a 0x75410488231036 0x26207bc0650132 0x54c328861b01ea) (w 0xf2c05440f580ee 0x1264635800c8153 0x102c4a6865f045a 0x15e40e488750bc2))) (q (q (w 0x3dc115828f01f2 0x73c143865900ca 0x3d414581630132 0xaba07ac06500e2) (w 0x7240cb854900e2 0x3e632789df00ca 0x44e147858716c5 0x3d4089807110e5)) (q (w 0x54c07c80650392 0x19207ac0f700ee 0x56c02b40f980e2 0x15c59b898280af) (w 0x17c47e84bf0b2a 0x51c115822d00aa 0x3e42f08001129a 0x824003807701ea))))) (q (q (q (q (w 0x3d607b80650392 0x1e040ad86030ee9 0x194430d82750296 0x1c41188111029e) (w 0x3dc07a840b129a 0x15207ac0650392 0x44a689470456 0x1c44b840558bc2)) (q (w 0x156003880500aa 0x43c19280250075 0x57401c88a5082a 0x23f413181430ab6) (w 0x8b402f800d0986 0x1c44a6840b0456 0x32c02b8d310bc2 0x3d4070805301a6))) (q (q (w 0x2640ea806500aa 0x3600382090392 0x34c0068ccb00b1 0x754032805501ea) (w 0x3610481c90132 0x3662012c0ad10c1 0x19f401dc8d51122 0x15e5ee85fe80ab)) (q (w 0x17844b28cbb0551 0x19e449b86731216 0xe40ab805780ae 0x25c410480d303ba) (w 0x83402cc00700e2 0x2c6402c8a5680cb 0x62c0ca8983097e 0x1c44b8823100ca)))) (q (q (q (w 0x1661328007001a 0x14c00380e112e1 0x1c4454800700b2 0x1aa02cc22d0456) (w 0x12fc59b85951936 0x1c44548265000e 0x260c2b2822d0456 0x25c402c8a09032a)) (q (w 0x34104800700e2 0x15c10740598462 0xe2202bc1590062 0x1960368ba90ace) (w 0x28ac03b80fb0ec1 0x1c4104800700ae 0x15e118815902b6 0x15a04cc4d31a71))) (q (q (w 0x8ac04c8059001a 0x34c0114057845a 0x2b65a0824a80b3 0x3d602b8209000e) (w 0x56c0808c0b01c9 0x264207bc0070212 0x56c22180f98176 0x428d826501ee)) (q (w 0x3400380f50bc2 0x26ba07ac03100ae 0x7145aa8aad0012 0x2b400385e10a36) (w 0x82400380f5131e 0x221c521405780ae 0x180c41640ad9976 0x2dcc15440f59042)))))) (q (q (q (q (q (w 0x3de49886870c42 0x17fa07dc0d30f19 0x159c4ed8b0b0bd2 0x4060188487122a) (w 0x20245d480d30ced 0x43e0ad8791000e 0x4064b4800d0202 0x25a408087291085)) (q (w 0x133c0c7891c8203 0xc8403286768227 0x17c45018cf1197e 0xed44dc859b0ab6) (w 0x34003856702b6 0x63c089803100e2 0x194006810e80cb 0x251440e40658202))) (q (q (w 0x237c65b823d0aca 0x2ea414780d316c6 0x212c404815b0f22 0xc4038800d000e) (w 0x144c25f81a4821f 0x159c0898007074e 0x2344691412d9372 0x276c16f88f90da6)) (q (w 0x32fc22f82d70ace 0xcac09680530002 0x43c0ad83b51372 0x1c018810100ca) (w 0x17c2032c0710412 0x156c45482dd0b6a 0x40608980710aba 0x144417c84bf054d)))) (q (q (q (w 0x1c11685f30202 0x277c55185f2821f 0x260c0ca82130ce6 0x25c4012800d021e) (w 0x1940a2800700e2 0x43c38d85f2821f 0x194038813100ee 0x774069806a821f)) (q (w 0x3d411e80ad02ae 0x1c400389710bc2 0x144408085f280d7 0xb7c4c184f50a26) (w 0x237c4bc818b032a 0x7740298cbf1822 0x1ac0878039092a 0x34104813100ee))) (q (q (w 0x5142b3800712e2 0x4aa056c06500e2 0x252409541018bc2 0x4c2089c5e1021f) (w 0x25c411e8afb00ee 0x1b745bb412d800e 0x2a4c0298693078e 0x8f410487db034a)) (q (w 0x11d42b3800712e2 0xd3c65c413b80e2 0x168c2d384c70622 0x366426f852d0a62) (w 0x37437f87110e66 0x12f409680f701c2 0x8f409d8983032a 0x514003807112e2))))) (q (q (q (q (w 0x17843ae812a81ef 0x12fc07b80f5025b 0x9402b800d0412 0x8b40328071015a) (w 0x84c385852c80cb 0x344c18195097a 0x1c40038971004a 0x1b045e28378815b)) (q (w 0x14bc184870f0316 0x3425f8565066e 0x2b6056802500ca 0x1ecc08e894501e9) (w 0x11d4245899b17f6 0x15940c385f30bde 0xcdc517806b00e2 0x22a4098802513ce))) (q (q (w 0x3d2035c0710456 0x17bc2d4812b0e56 0xec25e84f9031e 0x15c104806b1306) (w 0x257c0038971004a 0x83c33c86c10ce6 0x2b42a4822b001a 0x1c41168065010a)) (q (w 0x8f409580f48077 0x149c2f785a90b46 0xe342cc8905031e 0x83c33989ad0076) (w 0x15c00682090456 0x15240038971004a 0x1c40328085015a 0x83c5ff86788077)))) (q (q (q (w 0xdac00681591752 0x15c096803b00ca 0x2e44fe403b8412 0x17f400088fb040a) (w 0x4c08888fa80cb 0x3410480070292 0x17e4087401380ae 0x20ac302882080d7)) (q (w 0x1ef430287b2815b 0x4bc6cb80ac8173 0x242c01d8007004a 0x1ac006820f0ce6) (w 0x1e0a07bc20900ae 0x1c3d4815b11e2 0x20140ad80fa821f 0x36d410740fb800e))) (q (q (w 0x43c0a980fb001a 0x341078679126e 0x564104805700d6 0x18144fb406b81ee) (w 0xec0af40f78c22 0x49c49140fb80d6 0x15841ae838305be 0x2b940298cbf0be6)) (q (w 0x107c22184b70966 0x71c5d485db0ae2 0x824003815b0256 0x1b42fc803b00ae) (w 0x1de208ec0fb00d6 0x17e401d81c500ee 0x47608e80fb00d6 0xc1c00e84b30be5))))))) (q (q (q (q (q (q (w 0xec104811d02fa 0x34f207dc0fb0bf2 0x47603b87750c0a 0x1ae01d80fb00d6) (w 0x12f439585a900a9 0x217c302887880ab 0x44c09380ac81f7 0x4ae01d820900ae)) (q (w 0x1a4448b811d041d 0x2b411e812b0552 0x15c089803b001a 0x12cc2fa411d8412) (w 0xc1c117801d0ba6 0x7600388830a2e 0x1c5728055117d 0x56c02b8113001a))) (q (q (w 0x1ac25f811d003a 0x43a02ac2090076 0x24dc0ac8ae51b46 0x7402a820f0cf2) (w 0x12fc035800d000e 0x82402b81130076 0x1df200ec11d02b6 0x56c3ce800d0376)) (q (w 0x4a00ec01d004a 0x8240038a2b026a 0x4c0ac87a88027 0x74003803b025e) (w 0x24dc67a80e48027 0x3405882a90d26 0x4c08480ef047a 0x263c0ac81130076)))) (q (q (q (w 0xec02b82090026 0x168c1288cdc801b 0x8f426584c50027 0x4a423a87a6803b) (w 0xee5b0800c804b 0x251c5a080f900c9 0x82400380010886 0x342ef807102b2)) (q (w 0x15e0038ae480ab 0x342b68c1314e5 0x2c22032c4430076 0xf3458e82d10646) (w 0x1942218af90ada 0xec00685df1286 0x8bc0e38b0880cb 0x8242f985590aae))) (q (q (w 0x1ae00685df1286 0x32fc0358475017d 0x15c003806500a6 0x17fc038803b00aa) (w 0x2a201dc00d0bbe 0x45c0668241017a 0xae411b82a480ab 0xee018803a80af)) (q (w 0x1e7a032c0d31625 0x2c2c2a3406b8c02 0xedc57184070a22 0x164c24489150132) (w 0x158c2a98b0f02f6 0x60c018803b0412 0x2d0400685df030e 0xcbc12740a98412))))) (q (q (q (q (w 0x2c62f18a150a82 0xec054888904d1 0x17c4a840bd801a 0x8ac006820918fe) (w 0x2d82054c0a9017a 0x1e8205ec00d0062 0x194072406b80d6 0xec08488b9032a)) (q (w 0x2a4116806b017a 0x27e201dc15b0076 0x17bc2f8832b0aae 0x3da032c5b30bae) (w 0x2a65b485db038e 0x13442ac8557167a 0x2f601d8071001a 0x1684051823513e9))) (q (q (w 0x18c3538d8d0b4a 0x24c025803700c2 0x1dd4019807b012a 0x216c3eb8863107e) (w 0x18c436088ff0942 0x19cc33c895f135a 0x151405c81c9041a 0x17cc23a8b99091a)) (q (w 0x71c0f185d70b52 0x111407b81dd036e 0x107c59e80650892 0x342ef89930152) (w 0xec038812f032a 0x304a019c0bd000e 0xd6c00482dd1842 0x17cc2d88a0d068a)))) (q (q (q (w 0xcc0c2868f0402 0x2d8407d80bd0982 0xec00685df161a 0x2a5c056403380e2) (w 0x2834047895f065e 0x19dc0a981c90c9e 0x8242f984751752 0x4bc069800d0bbe)) (q (w 0xec0ee800700e2 0xec1048039017a 0x92019c033092a 0x238432780e1078e) (w 0xde02985df004b 0xcc00080ad001a 0x1c01d8071025e 0x7242f280f48067))) (q (q (w 0x2e6401c85430a9e 0xfcc1048b2508c6 0x158c09885f302f6 0x263c2a985df1286) (w 0x18601d8033001a 0x38401c841b00a5 0x6ec60581dd0196 0x4c400389710412)) (q (w 0x41c47b84e100c2 0xb741ad85430392 0x17cc4a1817b07e6 0x177c4c785530ac6) (w 0x18e006803b0066 0x1cbc49889010d9d 0x2144f3838d0e66 0x18c28889b5028a)))))) (q (q (q (q (q (w 0x154c2ef85f307e6 0xcc4c7800d02f6 0x50c63340658076 0x2d8447d87030832) (w 0x8f41df80f50002 0x1c4b885a30b42 0x5ec04c85a90be6 0x18411685df0456)) (q (w 0x158c2a980631616 0xec019898f001a 0x2c41f3406180ca 0x51404280610976) (w 0x14444f389b5071a 0x17cc0bd83f300c6 0x154c2ef85630412 0xec019898f001a))) (q (q (w 0x257c088847080c3 0x26462b867311f6 0x11d4115822d11aa 0x25c410485f302f6) (w 0x1844c18553000e 0x23dc19786bd0392 0xcc2ef898f0ac6 0x184260800d0076)) (q (w 0x3418580ea801b 0x33c04e88928067 0x146c44a8a0b042e 0x39424c84c1034e) (w 0x3a42f08031191e 0x1ac08480d302b2 0x884112826902b6 0x3407582290066)))) (q (q (q (w 0x8f425e80128077 0x146c44a80e90b52 0x15cc2b788b902b2 0x56c03581090bf2) (w 0x8a401d80ef0066 0x17fc009c00d01d6 0x952030c0330062 0x22e4074873b097a)) (q (w 0x21cc29181590c2e 0x7440dc828f0316 0xaa44dd827902c6 0x193c328890b0c36) (w 0x8f406981271132 0x1842ef8895097e 0x1ac01d80ef0026 0x424134825302b6))) (q (q (w 0xcc11482250442 0x1dc2009c00d01d6 0x244221841311d2 0x4e402983bf06f2) (w 0x11cc00b8011003e 0x14a44fa8a310776 0x185c39d8255097a 0x16e4003801d00aa)) (q (w 0x194c480862f12be 0x58c4ab82bb00ae 0x193c48582a903b2 0x9e44dd81b90232) (w 0xa6c59a86510c36 0xa62008c23d026a 0x58c0dc80110f2e 0x15c4dd82790576))))) (q (q (q (q (w 0x242c30d89570552 0x16e459a864f0ca2 0x8f414d81350232 0x7602c89b08023) (w 0x107c22186e500a5 0x2da402f862c803f 0x44328891f003e 0x8940038119029e)) (q (w 0x56c00e80310442 0x4600680eb0026 0x8945b48159033d 0xce00680eb0026) (w 0x10a01dc8990c59 0x234401d81c502b2 0x7c02980010da6 0x7400880330886))) (q (q (w 0x1c41108225000e 0x34075801302b6 0x40c05388088023 0x110c0ac880500a6) (w 0x17e42f084af083e 0x11840e285b316d2 0x88411280070f16 0x4c0ad803100e2)) (q (w 0x32b2019c00d01d6 0x2da42f0801f02b2 0x740088cb1038a 0x894003815b0066) (w 0x1c400680eb0442 0x18144ba40118026 0x1b416f803f03c6 0x14c10f84f71222)))) (q (q (q (w 0x9e437281c90316 0x1c6c2b0835d0552 0x17d4485861b123e 0x2acc245864f0ca2) (w 0x12fc0ee815d01a6 0x147c20f85f9030e 0x2da42d985d70656 0x1784056823d024e)) (q (w 0x88411280f7038a 0x44097800d01d6 0x7e003801300e2 0x2e40708d330f99) (w 0x7c224815700a6 0x3dc0978b69083e 0x89400382210022 0x4c038800d01d6))) (q (q (w 0x18b401280528023 0x3dc02f8461128e 0x3ac2ef856f044a 0x440098071001a) (w 0xc4615401f800e 0x96008800d01d6 0x1c09780370021 0x2da2019c01300e2)) (q (w 0xcc0564037967a 0x155c01280370002 0x1c400f85b30bde 0x442ef89430026) (w 0x3600680eb0442 0x2b42008ca7d0cae 0x345264013801a 0x960068bae803f)))))))) (q (q (q (q (q (q (q (w 0x233a019c00d11b9 0x344c6403b801a 0x1560068af68087 0x2c440008557006d) (w 0xde0c385e1038a 0x128a02cc00d094d 0x342c44061801a 0x19600684a480c7)) (q (w 0x22c2035c00d1165 0x343114071801a 0x23e0068508810b 0x1d4a048c00d0cb9) (w 0x343a84093801a 0x26600685f6812b 0x22da04ec00d1589 0x3445e40a3801a))) (q (q (w 0x2a60068b58814f 0x1a02056c00d0e99 0x346b540b1801a 0x2f60068d7c8173) (w 0x31ea05fc00d1a81 0x3468d40cf801a 0x39e00680e681cb 0x3452074c00d0511)) (q (w 0x3465940ef801a 0x3de006831681eb 0xe3a07cc00d1169 0x3456d40fb801a) (w 0x41e006813c8207 0x2bb2084c00d0475 0x342d7410f801a 0x476006892a8227)))) (q (q (q (w 0x298a01ac00d0069 0x34331412b801a 0x4c60068a40825f 0x1ada09cc00d1aed) (w 0x344b1413b801a 0x4160068104827b 0x7b209fc00d14a1 0x340864141801a)) (q (w 0x50e00681f4821b 0x132085c00d0215 0x186c049400d801a 0x15cc277404d84f2) (w 0x47608e8808828b 0x51e04c84bd19ed 0x209a08ec11d1029 0x720a4c829014e))) (q (q (w 0x13ec622414b82b6 0x53e03689a2829b 0x20a44138d991009 0x55623a806a82a7) (w 0x57640b82c91011 0x55209cc23d0271 0x2044487880d083e 0x8540a2881282bf)) (q (w 0x205425f8229028e 0x152450581fb0392 0x17840b68a2113a2 0x11ec035414582be) (w 0x5a63d4841f02bf 0x5160a28443101a 0x43a0b6c3a90ed5 0x5160a287a91456))))) (q (q (q (q (w 0x205407f81c90225 0xc04197833f0366 0x231c2ba8295070e 0x368c065806d1456) (w 0x12dc2c68809148a 0x12445018033126e 0x51440287a91022 0x5e61688d2e828b)) (q (w 0x107c0a2815f1019 0x7bc37241458f52 0x14c20f80330da2 0x5160b4880d028a) (w 0x1c64029415f82ae 0x5ee0ac814482d3 0x2620bec9090065 0x306c65f417f9202))) (q (q (w 0x9b42d141938196 0x666213817c832f 0x4e203bc077017d 0x49c00840bf824e) (w 0x67e05f80ea8023 0x2c2008c01100a5 0x3d440241a1832a 0x18b405f8cb08347)) (q (w 0x6961c680a2817f 0x69e0bd880d083e 0x1e2c59e80e700a5 0x5ec4068811089e) (w 0x25cc6938052836f 0xbea0dcc4d51012 0x125458c81a90436 0x20242b88d2700a6)))) (q (q (q (w 0xb5c16884d51022 0x6ec1cc876a8377 0x201c40780c10d4a 0x28c049891f097e) (w 0x107c0bd880d00d6 0xf6404b808e8377 0x1a940dc408f87c6 0x25cc029808f1282)) (q (w 0x69c44e891f06a6 0x287c03580930146 0x201c40784d5083e 0x20240bd880d1022) (w 0x28a047c8190af2 0x5ec406841f02da 0x25cc0b44097902e 0x247c0478a1f061a))) (q (q (w 0x28c0d381b7012e 0x204420f88090126 0x66a047c17b101a 0x140c0538bbf002e) (w 0x26c16f88050346 0x3fc40a8481128a 0x287c2b384951026 0x205c404808f0cca)) (q (w 0xea41cc83a5073e 0x1e2c22e876b01ce 0x2044403880f02ae 0x11dc0d380a3028a) (w 0x24c37c806b08f2 0x6dc40c8033126e 0x23e20f817b101a 0xb5c168815f08b5)))))) (q (q (q (q (q (w 0x6ea04bc17b011e 0x2024365828d0bbe 0xea41cc83a5102e 0x204420f80a30ed6) (w 0x1234168817b101a 0xc7a04dc08f028a 0xe9423b872d08ca 0x28c03580930226)) (q (w 0x2054403880f01fe 0x1644ae8cc081cf 0x6bc404839900f6 0x12fc4e380e709aa) (w 0x177c5b2407b8fda 0x49c09840e7891a 0x12544048c3b0732 0xd2416b80e700f6))) (q (q (w 0x1dac2dc88050fda 0x51404b809b083e 0x1ee0bd880d011e 0x6c4373861d0275) (w 0x14aa04dc5e1072e 0x2544ef80a908ca 0x20542a485a900d6 0x26c404891101fe)) (q (w 0xb5c5a188170be2 0x5ec406881105a2 0xd8c1ae8097083e 0x1ec2f085f30aae) (w 0x1ee0478145091a 0x15242ab81c90239 0x12542468a210522 0x51a04dc08f028a)))) (q (q (q (w 0x20542a488130392 0x30ac5108bc316aa 0x26c24685e116a2 0x5ec0a2817908b6) (w 0x1ec04782d705a2 0x1daa04dc14502ae 0x21a054c0f500de 0x18543048141073e)) (q (w 0x11dc06880cd0152 0x1ac05180f501ee 0x107c40387c5101e 0x1ec104817b101a) (w 0x11243c5809b100a 0x27ec0f54097812e 0x1b4051838d00f6 0x203404d880501ea))) (q (q (w 0x57203dc41f02f6 0x39e2fd84950d96 0xcbc1cf81430c11 0x54073807b0ed6) (w 0x3d407b80a908ee 0x116403580a308ea 0x107c04d8805012e 0x203440387c5101e)) (q (w 0x24a03dc08f02f6 0x4a43d4408f8e5a 0x40c23a8bcd08f6 0x12b40194097812a) (w 0x2a619b8cd88137 0x343c3cc81570f6d 0xf1c48f895f07aa 0x20443ea8093012a))))) (q (q (q (q (w 0x1c0c2805f104a 0xa4a073c181030e 0x2dec276884305be 0x47626784cd10d2) (w 0x339c16f8a8510e9 0x17d2094c2db163a 0x107c26884d302aa 0x240408e84bd0252)) (q (w 0x17e42ef886d0132 0x63c43880930df2 0x250c07385fb099e 0x30ac2ef8a8881cf) (w 0x17c24984d1099a 0x21740c08187030a 0x15d4538411d81ce 0x21440368ae10366))) (q (q (w 0x40c087832f077e 0x11d40278a9716ee 0x41c07581c90bea 0x47404a895f017e) (w 0x61c02f8825024e 0x134c0c082d5099a 0x204426884cf030a 0x13e073885d000e)) (q (w 0x10a02fc2df0151 0x1c408815b003a 0x3a00ec0e710ba 0x210c0c28181030e) (w 0xaca007c01d009e 0x21da00ec2b50236 0x13e40a877d19a6 0xe0c1c584931331)))) (q (q (q (w 0x266400983888153 0x30842b680cb139a 0x104458e83e9016a 0x2fe07e84950812) (w 0x31625f84950189 0x6d404481ff0365 0x266424a8ab9018a 0x1c01689ed13b6)) (q (w 0x104458e82d7017e 0xb607e84950812 0x15d404481ff043d 0xcc49b8d228113) (w 0x1044065808901d6 0x2fc07e802d092a 0x24c11e8bf48113 0x1c1436387cb097a))) (q (q (w 0x39e2fc85f0818b 0x1254013810f8716 0x46c06287c68237 0x30841df8089068e) (w 0x2c741f482d7016a 0x2c6424a84090822 0x2fc25f80fd005a 0x28641c5402d800e)) (q (w 0x274021811100da 0x44400e408982d6 0x9ac1c585f9013a 0x2d40658089004e) (w 0xb5c1a3802d000e 0x12542048411163a 0x253200ec0bf01fa 0x43c04e811100ba))))))) (q (q (q (q (q (q (w 0xb400e804300da 0x32c58e8c2107d2 0x10442048495016a 0x32c009401d81fa) (w 0x3f4208849504d6 0xe0c3a183468027 0xd1c07380a8805b 0xed41d683eb07d2)) (q (w 0x3c24a802d0266 0xb4013808c805b 0x3f420884090026 0x284425c4013803a) (w 0x7407e8409092a 0xc74046402d816a 0x5ac0b7802d06fa 0x9e00980b5004e))) (q (q (w 0x2fba016c56d043d 0xe2c24a802d0a7a 0x32016c56d092a 0xb4075815916d6) (w 0x32c1dc8013004e 0x7407e8411092a 0xc0ad80f2801b 0x7405a8007001a)) (q (w 0x4e0ca80a6801b 0x232200ec00f1149 0x3c4634027801e 0x1760078404805b) (w 0xa32044c00f15cd 0x3c15b408d801e 0x3e00782fa8153 0xf440a681971a31)))) (q (q (q (w 0xdc5f188650b52 0x24c44e86f90e5a 0x2034110822513ee 0x217c430822910c6) (w 0x34c0214037800e 0x1dd403c804a816b 0x16fc360804b907e 0x1445e184950066)) (q (w 0x21841148863006e 0x1254093803e806f 0x2084003880d0022 0x87c26a81f08023) (w 0xa2c0c5819d0442 0x82411e89bb04f2 0x1b4049861b0022 0x55c3ca808b107e))) (q (q (w 0x18343338033126e 0x45c3d9877500e6 0x47c41987d70086 0x14c070809d0246) (w 0x20841148007101a 0x12f41214011806e 0xa2c143819d0c6a 0x199c11e89bb04f2)) (q (w 0x1dd403a80730c1a 0x47c3d981570f2a 0x2740218a450246 0x203442d88330fae) (w 0xcc49b8821000e 0x2544ef80930c36 0xf6a01fc86110c6 0x3bc1e882bb0e6e))))) (q (q (q (q (w 0x216c3eb823d00ae 0x184c39a885f1042 0x1b4037802d1a0e 0x1ecc3ba81171b46) (w 0x364069879502ae 0x188401f80cb01ba 0x24449b86f90e5a 0x20cc3eb80330126)) (q (w 0x8244108007101a 0x460088229006e 0x34c3ca8a250ee9 0x2034019803f126e) (w 0x4441f8821000e 0x461148209006e 0x1c40680b50f29 0x15d441f877500f2))) (q (q (w 0x16ac43240378022 0x107c22486ab021a 0x914055833305c6 0x1b0406e8c910096) (w 0xcc0728055126e 0x1e401b81570f66 0x20cc3eb877503c6 0x8a4431880d10b6)) (q (w 0x15d441f85fd10c2 0x1c008857310be 0x3840728774806f 0x15d441f803700a6) (w 0x46003880d0022 0x36553800d1835 0x273a005c2270015 0x336201bc2c5058e)))) (q (q (q (w 0x23c01b403f82fe 0xb0c160803e806f 0x206a025c82f007f 0x4c41b4037806e) (w 0x20bc2b8856d106a 0x2512009c2c1007e 0x1fc40098001092a 0x4e01b87f10096)) (q (w 0xb141618abb0bb9 0x44c0e4840a807f 0xb1c161803f106e 0x4e00980330dba) (w 0x4c118808f0b4d 0x4e01b82c5058e 0x4e0098007100d 0xbfc006843b004d))) (q (q (w 0x66a013c4930ae2 0x4940a84037837a 0x334649403f80fe 0x2ce40be404b8026) (w 0x34c04e4051825e 0x32c01640578f2a 0x48400c8afe80e7 0x27404d84250082)) (q (w 0x4c1e3817d0086 0x374061827480eb 0x14ac0fe81db0cd6 0x12f42ce846b0226) (w 0x1be430d809513be 0x4c09081250126 0x166214805880f3 0xe4c01f8d070181)))))) (q (q (q (q (q (w 0xcc051806b126e 0xc3c085408f8026 0x26e009849b0182 0x1a62ed81c300d1) (w 0x2ae006844913c9 0x184a05ac0131355 0x4c30a40bf8026 0x31600989408187)) (q (w 0x1832072c0130c11 0x4c3f740e78026 0x3f600981da81e7 0x341a086c0131695) (w 0x4c1eb410f8026 0xd60098034822f 0x412043c013010d 0x4c0a041058026))) (q (q (w 0x30600980c08237 0x1632009c013040d 0x1254007411d800e 0x47e2b881a8801f) (w 0x28ac3be81390ed9 0xcc49b815119ea 0x394062412381d6 0xc341a980a48253)) (q (w 0x16403580410032 0x21437188f114fa 0x1b4406b83ff126e 0x43c31a40418066) (w 0x296249826a80b3 0x1141e284350251 0x343c03080650696 0x1b7447f8151152e)))) (q (q (q (w 0x2a030c47b126e 0x88c0f4855311fa 0x19608884a88017 0x4c6069889b0139) (w 0x4243d781570f21 0x1f3c420881d006a 0x11c402280868267 0x1ebc23d80458356)) (q (w 0x8243e7815102ae 0x1b7449b86e31092 0x4cc09887910066 0x8a4248883f010a) (w 0x202406c80dd0bf6 0x1eba09cc495000e 0x50608c813b82ae 0x1e440a081390139))) (q (q (w 0x202409985fb0262 0x1254248883f000e 0x11ec08c80448263 0x55c3e787af12a6) (w 0x3640698791008b 0x4c4118827901ba 0x824248883f0316 0x24dc04286e31092)) (q (w 0x24434380330dba 0x125400388090452 0x37406c80448263 0x21241048491107e) (w 0x1b7449b80850dc6 0x1c40482290066 0x50404e4045892a 0xaca022c495008a))))) (q (q (q (q (w 0x1b4088821f0152 0x1e4406988f1013a 0x24dc2fe85fb008a 0x1c40482290066) (w 0x232a022c131092a 0x84472810700da 0x20240988045103a 0x17f40198937000e)) (q (w 0x3a441f4021892a 0x1254248802101d6 0x34c5d48042808b 0xe43c880451012) (w 0x124424a802101d6 0x116061811a8043 0x34406687c5101e 0x24dc01f80251352))) (q (q (w 0x48406140a98066 0x12c021809d0106 0xfc3e2880f0236 0x112068c033126e) (w 0x20c09087770eca 0x34c3e088f1013a 0xcc49b803f01a2 0x20c09080e4808b)) (q (w 0xfc0258043013a 0x112025c033126e 0x2802022c021000e 0xe643b0406980d2) (w 0x3a65b4808881a3 0x1b406289eb0f42 0x7c0a8810f01d6 0x1e143cb85fd013a)))) (q (q (q (w 0xfc04286e301f6 0x107c1ef8033126e 0xc3c07280c08263 0x11a41b983750032) (w 0x28c09881338242 0x1b0401f80d1015a 0x1e5c3c28033126e 0xfc09940d18f16)) (q (w 0x28c05680210263 0x4ce01986c1126e 0x41c6a48c9b0ed9 0xec09781c90b52) (w 0x13740c58271043e 0xdcc2328b810312 0x26c4f5830f0636 0x394379873b0182))) (q (q (w 0x364036807f0186 0x2740a88aab01ba 0x34401c85fd0266 0x12440108045000e) (w 0x1b0449b80850dc6 0x24c39686f90066 0xee05180ad07be 0x4ba03fc0e701c5)) (q (w 0x1fc04f83cb1382 0x4c404e81510106 0x1142fd803b007e 0x24dc05183f70042) (w 0x2b423a80330d82 0x16a449c87e88077 0x1f1413985a30b82 0x1fe0b2816102ce))))))))) (q (q (q (q (q (q (q (w 0x14ac411800b10d5 0x2974232823d1b26 0xb2c40785a10b46 0xb340ba817102ee) (w 0x132c26384c50992 0x27641ef807f0076 0x28c38e86870e5a 0x2440498099015a)) (q (w 0x1c0688039010a 0x124424a8021008a 0x314217806a8017 0x23c21780c48077) (w 0xcc49b803f021e 0x344114803880ff 0x12440108045000e 0x124424a800b03c6))) (q (q (w 0x8455587748017 0x12440058033126e 0xe6248800b1302 0xe43ca80d30115) (w 0x1c4068033126e 0x2e24880210016 0x18d2010c0230f29 0x74c2d180e50996)) (q (w 0x27d40b1823d0396 0xe65c9804c8047 0x42022c0e70d5d 0x17420e404d9856) (w 0x3e202ec00b0836 0x11ec005809d1602 0x22e0ab87bb0232 0x23c01240c58892)))) (q (q (q (w 0x8a4075800f108e 0x205443587e10aca 0x10fc20f84bf000e 0xb24423400f8116) (w 0x3c25f887d0156 0x1df2007c08b083e 0x23442380a30732 0x111c00e841f018a)) (q (w 0x1df2007c00f0116 0x3c43e80a30752 0x4007c08b083e 0x1e9c23d8da0803b) (w 0x3841e3801d1052 0x1c40a800f10aa 0x760208070801f 0x1df41d4822910f9))) (q (q (w 0x19c40a40258146 0x106007879d000e 0x46c056804b0181 0x21ac3f08847072e) (w 0x1e74114887d086e 0x3a2025c025001e 0x15d401989370082 0x107c21c887f0096)) (q (w 0x96007879d004a 0x1e744a281091051 0x1c40a800b001e 0x21ac3f0801c8083) (w 0x1c42a879d102a 0x12640078041079e 0x2054069804e803b 0x3ac007879d000e))))) (q (q (q (q (w 0x7600e8571004a 0x1c00e80a9108d 0x94075800f0f3a 0x76090809c801f) (w 0x5e00b8019014d 0x6602380490225 0x40c1fc823100c9 0x126c00580b9027e)) (q (w 0x963ca800b0f26 0x9423a80ad0f29 0x1c7403140418b52 0x17ec2f98549010a) (w 0x9602085a9004a 0x2c012822b0191 0x1e4c11e813e804b 0x41fc40418016))) (q (q (w 0x1a43c587950082 0x2564005841f1822 0x30442d485b3004a 0x107c60885d90016) (w 0x2c07640258016 0x92020c0250852 0x213401989370eb2 0x15a023c00b0082)) (q (w 0x144410823100ca 0x35c6088047078e 0x21340128007101a 0x2cd2012c00b0082) (w 0xc4012404182b2 0x9601986d10dca 0xc3469386a50181 0x1ac05186d10e32)))) (q (q (q (w 0x9402940318066 0x960058007197e 0x45c06d80df0185 0xc60188075019e) (w 0x3514018833501e9 0xcc36e880d100a 0xf1c04a89ad0746 0x29f403a88a28063)) (q (w 0x4dc1d1803101c2 0xcc04a8937135a 0x2032018c053078e 0x17ec04e80e1012e) (w 0x32ec005800700a6 0x2023c02502ae 0x940ad80470016 0x9605e88728017))) (q (q (w 0x1f1440280350f51 0xdbc2384047901e 0x11c4064049815a 0x20144f5807e808f) (w 0x23fc07d8823105a 0x1ca025c8210066 0x2c5b0404f80da 0x13e02780f480a3)) (q (w 0x54202bc00b0bfd 0x11ec024406380de 0x2072024c0330dba 0x20c36a406581e2) (w 0x1a60058c2a80cf 0xbac0a1803f01c9 0x2b419b89370136 0x20a401980a30216)))))) (q (q (q (q (q (w 0x1f24413881d00ca 0x8044a840659046 0x52c59a40718d7a 0x1ce019893702b2) (w 0x1cc404811d1009 0x1ce0038033126e 0x1a5c0448253057d 0x15cc026810f0092)) (q (w 0x1b4075816303f2 0xfc378810701de 0xcc49b812701ea 0xd409d40498016) (w 0x210441f87cf0f22 0x1cc07b80d30092 0x24dc5a3876c8093 0x2bc063404d8066))) (q (q (w 0x2a2c20b83030036 0x3b43c6841f05fa 0x32c07080d3011e 0x1f24410881d009a) (w 0x2c03980491046 0x394060803a8037 0x19c01f804b003a 0x208440e89eb01f6)) (q (w 0x12441187c9105a 0xcc37189370036 0x6e0398007010a 0xee40281eb01e9) (w 0x105a00dc01b000e 0x1e4422489391662 0x32c07080d301da 0xfe005881d047a)))) (q (q (q (w 0x49423b83a50251 0x37406c804f0eda 0xefc049872d0746 0x28c0358353148e) (w 0x54452181591146 0xb40368033126e 0x3b4006841f0196 0x1cfc012801b01c2)) (q (w 0x3b4006841f010a 0x228a012c01b01c2 0x9c20f8389034a 0x2c2b8800d05fe) (w 0x1260ac8cba804f 0x3b404e81991145 0x1b428380270092 0x9400d8043013a))) (q (q (w 0x10c0a780a2804b 0x23943c640498016 0x34016844900da 0x32c07080d301da) (w 0x9c0ac8030805b 0x10c04e8b3500da 0xdac26a8007005a 0x9401989370036)) (q (w 0x3421e811e804b 0xc2013c00b09aa 0x13540c9800702b6 0x6c03d800d06d6) (w 0x122016c025000e 0x1e2c214812b05be 0x1ea40ac880d02ae 0xcc49b802d148a))))) (q (q (q (q (w 0x201403d800d01da 0x6c2b88007004a 0x3e0078860801b 0x8dc15f80bf0d39) (w 0x331c040807d013e 0x4d407b8a93027a 0x11c6a281a3028e 0x18840ea88130f8a)) (q (w 0x365c00680070122 0x3ac00780910c42 0x4c0ab878a8037 0x543b58a2700de) (w 0x68c07b80cf0dc6 0x6c0088085008e 0x351440b87c5101e 0xd46cf4013800e))) (q (q (w 0x9643387dd0f36 0x1cd41ed8061057d 0x43c265825f0d2e 0x7e40b181d90b46) (w 0x3bc11e8107097a 0x36401980930e5a 0x34c012809d01ba 0x340098127013a)) (q (w 0x4600d8011001e 0x2c3401f401380d2 0xafa008c00b0022 0x8a00dc873006a) (w 0x96c008801b14ce 0x82c0728af30d2e 0x37403e81630396 0x544077810701b2)))) (q (q (q (w 0x8f4093801f013a 0x186c019893701d6 0x6e00980930e5a 0x4431a8a6710c9) (w 0x1f412d81cb021e 0x7c0a880ef020e 0x8f45798039024e 0x1cb430d8033126e)) (q (w 0x2e4c3eb885b0126 0x3400980eb0036 0x33d43b54011800e 0xcc49b8d450037) (w 0x4c008800701d6 0x4e0038d448023 0x48a011c2290021 0x8c003819f0026))) (q (q (w 0x1304038400f801e 0x3400780230022 0x460328820801f 0x524622831105dd) (w 0x44a009c829104e 0x1e4235817301fa 0x4c13885a30b4e 0x39c357801106d6)) (q (w 0x208c07080dd01b2 0x1be440288270f92 0x35400c80930e5a 0x3c00840139052) (w 0x10d45c04011801a 0x6ac23384770182 0x1ce404380e5144e 0x441b580f3003a))))))) (q (q (q (q (q (q (w 0x640098043002e 0x209c3e4882301aa 0x21437188291042 0x3400380930e5a) (w 0x46104800f1056 0x4440e80550ed9 0xb7c02e4013801e 0x2fc52540178292)) (q (w 0x72401e8253028e 0x64410f89b70112 0x4c2ba80170316 0x20a441387c91046) (w 0x36406e80cb1056 0x201453e80ed013a 0x24dc008815100da 0x34003800f0066))) (q (q (w 0x36402282ee8023 0x2d2009c0e101ba 0x9e4040823f046a 0x5e049861b0086) (w 0x34c07688f50f19 0x20b4058801701c2 0x54c0a684f909fe 0x24c37c88291046)) (q (w 0x209c0038805032a 0x20ac00880eb001a 0x4940914011801e 0x20143e4836b0026) (w 0x126c5ea4013800e 0x20745f8808f020a 0x20843e488230026 0x82401986c11052)))) (q (q (q (w 0x20140ca81490622 0x24c37c8153104e 0x2f7c007800d000e 0x20c45ef40138022) (w 0x4400780130086 0x209c03b876c8023 0x3c0038805001a 0x3c03480ea801f)) (q (w 0x454031400f8022 0x4e0a5800e8023 0x3c0208007100a 0x2c3200bc033126e) (w 0x47440440198016 0x1c01989370026 0x3dc00c8017001e 0xc0d94017802e))) (q (q (w 0x2c00380a503fe 0x760ac800e8007 0x1362009c0130139 0x19a407f80a7006e) (w 0x33400180bf05be 0x4403680151456 0x1ea43b5878b19ea 0x204c3e288150346)) (q (w 0x27400989370df2 0x5c00680330126 0x3c0ad8cbb000e 0x4c01d4003803a) (w 0x1c00e8cbb0006 0x3661980268007 0xe1a007c00b0835 0x2c20b40118016))))) (q (q (q (q (w 0x5600589448027 0x153a00bc00b13e1 0x2c60c401d8016 0x960058bc28047) (w 0x3aa005c00b12a9 0x15bc07540279952 0xc62ba80ea805b 0x3aa01ac21901d5)) (q (w 0x8240d6403788a6 0xee5eb80ea8073 0x3aa01ec2091681 0x2c0754025804a) (w 0xfe10489ae8017 0x402020c2090259 0x13142d140458412 0xd400a40478996))) (q (q (w 0x2ab45f140358006 0xd4017840b14b2 0x178c001402f8006 0x1261558002806b) (w 0xa025c2ad0005 0x54001404d8bc2 0xde01b8002802b 0xa027c94d0005)) (q (w 0x2f1c001403b8076 0x1761af800280ab 0xa030c8fb0005 0x8c001401d803a) (w 0x18e5aa80028047 0xa012c0250005 0x16c001406591fa 0x6000800280b7)))) (q (q (q (w 0xa020c0410005 0x3fc2d34003808a 0x11606c809f0142 0xba018c0310029) (w 0x13401b80310076 0x12c00540318982 0x16c031400b8062 0x9e01a84c1004e)) (q (w 0x9c017c04d005d 0x1a5401d400b8016 0x13040178035005a 0x1c5ef80310016) (w 0x15b401f400b804a 0x140048057002e 0x412680bb0166 0x13c005804d00c2))) (q (q (w 0x154101805c800b 0x2c01e80048013 0x1341d88002802f 0x236404c40038306) (w 0x5e00e8016804b 0x73c0eb818d00b1 0x245c01282110086 0x94c00588bf0132)) (q (w 0x21dc00288670fba 0x724027401d802e 0x76005801d0342 0x75c0e780450219) (w 0x245c01282110086 0x28a4049872d0132 0x2054409880f04a6 0x140058017003a)))))) (q (q (q (q (w 0x7c00c8770800b 0x444019893719ea 0x2ea200bc00b000a 0x195438d858f0022) (w 0x124126802900ca 0x1b40268041016e 0x18c0e480b08023 0x65402680110006)) (q (w 0x44467a81510ef6 0x14005809111a2 0x244468801b002e 0x1600580050222) (w 0x2ea2006c00d13c9 0x1400580150ae2 0x3401580388023 0x82006c00b0ae2))) (q (q (w 0x107c2248791011e 0x8c405d80470026 0xc02780610012 0x5440298111001a) (w 0x32c06980e10c7e 0x10c49888d10e5a 0x12fc00580910126 0xe00280110046)) (q (w 0x4005805f001d 0xcc02186c10196 0x640a807b1012 0x4004c5710029) (w 0x30ea000c003000a 0x2c00180010012 0x1c0028051000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h96 h97 h109 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1182 88)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2485004 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 (R u82 Z1103 82) 88),(R (R Z2195 u47 47) u59 59),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z317 15),Z4163,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2342,Z3575⟩,⟨(R Z586 u16 16),Z1790,Z2655,Z3793⟩,⟨(R u82 Z909 82),Z2005,Z2876,(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u88 Z1210 88) 96),Z2224,Z3339⟩,⟨(R u1 Z421 1),Z1464,(R (R Z2457 u16 16) u47 47),Z3620⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1827 98),Z2697,Z3829⟩,⟨Z948,Z2027,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u57 Z1254 57),Z2254,Z3432⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u121 121),Z3686⟩,⟨(R Z695 u16 16),Z1882,Z2748,Z3860⟩,⟨(R u88 (R u82 Z997 82) 88),(R u45 Z2065 45),Z3087,Z3981⟩⟩,⟨⟨⟨Z249,Z4136,Z249,Z249⟩,(R u18 Z1308 18),Z2274,Z3495⟩,⟨(R u15 Z531 15),Z1751,Z2623,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z2802,(R Z3895 u72 72)⟩,⟨Z1053,(R u34 Z2132 34),(R u127 (R u126 Z3154 126) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2200,Z3317⟩,⟨Z342,Z1398,(R u126 Z2371 126),Z3582⟩,⟨(R u80 Z592 80),(R Z1796 u97 97),Z2670,Z3800⟩,⟨(R u82 (R Z916 u66 66) 82),Z2009,(R (R Z2883 u24 24) u55 55),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 (R u88 Z1217 88) 96),Z2230,Z3366⟩,⟨Z429,(R (R Z1473 u31 31) u61 61),Z2462,Z3639⟩,⟨(R u45 Z637 45),(R u98 Z1837 98),Z2719,Z3833⟩,⟨Z961,Z2031,Z2965,Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,Z2259,Z3452⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨(R u15 Z735 15),Z1905,Z2753,Z3868⟩,⟨Z1023,(R u45 Z2077 45),(R Z3092 u59 59),Z3985⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R (R Z1337 u92 92) u94 94),(R u45 Z2285 45),Z3505⟩,⟨Z546,Z1764,Z2636,Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R u127 Z2841 127),(R Z3900 u72 72)⟩,⟨Z1064,(R u98 Z2148 98),(R u126 Z3211 126),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2211,Z3323⟩,⟨(R (R Z374 u16 16) u24 24),Z1410,(R u127 Z2414 127),Z3594⟩,⟨Z618,(R u34 Z1802 34),Z2679,Z3809⟩,⟨Z926,Z2015,(R u88 Z2892 88),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2236,Z3397⟩,⟨(R u65 Z443 65),(R (R Z1495 u94 94) u95 95),Z2472,Z3651⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1854 45),(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨Z966,Z2042,(R u126 Z3003 126),Z3950⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1287 u121 121),Z2266,Z3463⟩,⟨(R u15 Z517 15),(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1912 34),(R Z2779 u62 62),Z3882⟩,⟨Z1032,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3096 u59 59),Z3994⟩⟩,⟨⟨⟨Z303,Z4146,Z303,Z303⟩,Z1355,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3536⟩,⟨Z558,Z1769,Z2643,Z3773⟩,⟨(R u18 Z893 18),Z1971,(R u127 Z2849 127),(R Z3906 u72 72)⟩,⟨Z1071,(R u98 Z2158 98),(R (R u126 (R Z3226 u94 94) 126) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 Z1159 88),(R Z2220 u123 123),Z3331⟩,⟨Z406,(R Z1420 u32 32),Z2435,Z3601⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1812 34),Z2690,Z3817⟩,⟨Z937,Z2020,(R u88 Z2904 88),Z3933⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4095,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u57 Z1245 57),Z2242,Z3408⟩,⟨(R u65 Z450 65),Z1506,(R Z2482 u128 128),Z3680⟩,⟨Z691,(R u45 Z1867 45),Z2736,Z3848⟩,⟨(R u18 Z972 18),Z2054,Z3071,Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),Z2270,Z3488⟩,⟨(R u15 Z524 15),(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1932 98),(R u126 Z2788 126),Z3886⟩,⟨Z1043,(R u34 Z2122 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4154,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1367 u31 31) u59 59),(R u45 Z2331 45),Z3542⟩,⟨Z565,Z1778,Z2647,Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z2859,(R Z3911 u72 72)⟩,⟨(R u18 Z1081 18),Z2174,(R u127 Z3254 127),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),(R u63 Z3270 63)⟩,⟨(R u15 Z318 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2344,Z3577⟩,⟨(R Z587 u16 16),Z1792,Z2656,Z3794⟩,⟨(R u82 Z910 82),Z2006,(R Z2880 u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 Z1212 88),Z2227,Z3341⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),(R (R Z2458 u16 16) u47 47),Z3632⟩,⟨(R u15 Z632 15),(R u98 Z1828 98),Z2699,Z3830⟩,⟨Z951,Z2028,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,Z2255,Z3434⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u97 97) u121 121),Z3688⟩,⟨(R u80 Z701 80),Z1894,Z2750,Z3861⟩,⟨(R u82 Z1000 82),(R u57 Z2067 57),Z3088,Z3982⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,(R u82 Z1322 82),Z2275,Z3496⟩,⟨Z536,Z1752,Z2624,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u127 Z2834 127),(R Z3896 u72 72)⟩,⟨Z1057,(R u34 Z2134 34),(R u127 Z3165 127),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4039,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1141,Z2201,Z3318⟩,⟨Z345,Z1402,(R u126 Z2374 126),Z3585⟩,⟨(R u80 Z598 80),Z1799,Z2671,Z3803⟩,⟨Z917,Z2010,(R (R Z2884 u24 24) u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 (R u88 Z1223 88) 96),Z2231,Z3375⟩,⟨(R u65 Z434 65),Z1490,(R u80 Z2465 80),Z3641⟩,⟨(R u45 Z638 45),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨Z963,Z2032,(R u57 Z2968 57),Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4112,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1283 u121 121),Z2261,Z3458⟩,⟨Z512,(R u34 Z1721 34),(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1906 34),Z2756,Z3875⟩,⟨Z1025,(R u57 (R u45 Z2083 45) 57),(R Z3093 u59 59),Z3986⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4143,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1341,(R u45 Z2294 45),Z3517⟩,⟨Z547,Z1765,Z2639,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R u127 Z2843 127),(R Z3901 u72 72)⟩,⟨Z1065,(R u98 Z2151 98),(R u126 Z3220 126),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),Z3325⟩,⟨(R (R Z377 u16 16) u24 24),Z1414,(R u127 Z2416 127),Z3595⟩,⟨(R u15 Z619 15),(R u34 Z1803 34),Z2680,Z3810⟩,⟨Z934,Z2016,Z2897,Z3929⟩⟩,⟨⟨⟨Z146,Z4085,Z146,Z146⟩,Z1236,Z2239,Z3399⟩,⟨(R u65 Z446 65),(R (R Z1496 u94 94) u95 95),(R u80 Z2474 80),Z3654⟩,⟨(R (R Z668 u79 79) u109 109),Z1855,Z2730,Z3841⟩,⟨Z967,Z2043,(R u126 Z3004 126),Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,Z2267,Z3464⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),(R u126 Z2781 126),Z3883⟩,⟨Z1037,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3111,Z3995⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4149,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3538⟩,⟨(R Z559 u79 79),Z1770,(R Z2644 u123 123),Z3774⟩,⟨(R u18 Z894 18),(R (R Z1979 u47 47) u55 55),(R u127 Z2850 127),(R Z3907 u72 72)⟩,⟨Z1072,(R u98 Z2160 98),(R (R u126 (R Z3227 u94 94) 126) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1161 88),(R Z2221 u123 123),Z3333⟩,⟨(R u1 Z411 1),Z1447,Z2446,Z3602⟩,⟨Z624,(R u34 Z1813 34),Z2691,Z3823⟩,⟨Z938,Z2021,(R Z2906 u128 128),Z3934⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4099,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1247,Z2250,Z3412⟩,⟨(R u65 Z452 65),Z1508,Z2488,Z3682⟩,⟨(R Z692 u16 16),(R u45 Z1872 45),Z2744,Z3849⟩,⟨(R u18 Z973 18),(R Z2060 u72 72),Z3082,Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2271,Z3489⟩,⟨(R u15 Z525 15),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1936 98),(R u126 Z2793 126),Z3890⟩,⟨Z1044,(R u34 Z2125 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨Z310,Z4156,Z310,Z310⟩,Z1381,(R u45 Z2333 45),Z3543⟩,⟨Z573,Z1779,Z2652,Z3789⟩,⟨(R u82 Z903 82),Z1985,Z2870,(R Z3912 u72 72)⟩,⟨(R u18 Z1082 18),Z2179,(R u127 Z3255 127),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2197,(R u63 Z3272 63)⟩,⟨(R u15 Z320 15),(R (R Z1393 u95 95) u123 123),(R u126 Z2367 126),Z3578⟩,⟨(R Z588 u16 16),(R Z1794 u97 97),Z2664,Z3795⟩,⟨(R u82 Z912 82),Z2007,(R (R Z2881 u24 24) u55 55),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 (R u88 Z1213 88) 96),Z2228,Z3352⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),(R (R Z2459 u16 16) u47 47),Z3633⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1829 98),Z2700,Z3831⟩,⟨Z952,Z2029,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1264,Z2257,Z3437⟩,⟨(R Z507 u66 66),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3690⟩,⟨(R u80 Z710 80),(R (R Z1900 u97 97) u109 109),Z2751,Z3864⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u57 (R u45 Z2070 45) 57),Z3089,Z3983⟩⟩,⟨⟨⟨Z262,Z4139,Z262,Z262⟩,(R u82 Z1323 82),(R u45 Z2281 45),Z3498⟩,⟨Z541,Z1754,Z2627,Z3760⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R u127 Z2837 127),(R Z3898 u72 72)⟩,⟨Z1058,(R u34 Z2137 34),(R u126 Z3208 126),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2203,Z3319⟩,⟨(R (R Z347 u72 72) u79 79),Z1403,(R u126 Z2375 126),Z3587⟩,⟨(R u80 Z604 80),(R u34 Z1800 34),Z2673,Z3806⟩,⟨Z922,Z2011,Z2888,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 (R u88 Z1226 88) 96),Z2233,Z3385⟩,⟨(R u65 Z440 65),Z1493,(R u80 Z2468 80),Z3642⟩,⟨Z652,Z1850,(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨Z964,Z2039,(R u57 Z2969 57),Z3947⟩⟩,⟨⟨⟨Z218,Z4115,Z218,Z218⟩,(R Z1285 u121 121),Z2262,Z3460⟩,⟨(R u15 Z513 15),(R u34 Z1724 34),(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1910 34),Z2757,Z3880⟩,⟨Z1026,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3094 u59 59),Z3991⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,Z1343,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3524⟩,⟨Z548,Z1766,(R Z2641 u123 123),Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,(R u127 Z2846 127),(R Z3902 u72 72)⟩,⟨Z1069,(R u98 Z2154 98),(R (R u126 Z3224 126) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1156 88),Z2218,Z3327⟩,⟨(R (R Z378 u16 16) u24 24),(R Z1415 u32 32),(R u127 Z2425 127),Z3596⟩,⟨(R u15 Z620 15),(R u34 Z1810 34),Z2681,Z3813⟩,⟨Z935,Z2018,(R u88 Z2898 88),Z3931⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u57 Z1239 57),Z2240,Z3403⟩,⟨(R u65 Z447 65),(R (R Z1497 u94 94) u95 95),(R u80 Z2476 80),Z3661⟩,⟨Z671,(R u45 Z1860 45),Z2732,Z3842⟩,⟨Z969,Z2045,(R u126 Z3010 126),Z3953⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4119,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),Z2268,Z3465⟩,⟨(R u15 Z519 15),(R u98 Z1737 98),Z2594,Z3733⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1917 34),Z2782,Z3884⟩,⟨Z1038,Z2117,(R (R Z3118 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨Z307,Z4150,Z307,Z307⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3539⟩,⟨(R Z560 u79 79),Z1772,(R Z2645 u123 123),Z3784⟩,⟨(R u18 Z896 18),(R (R Z1982 u47 47) u55 55),(R u127 Z2852 127),(R Z3909 u72 72)⟩,⟨Z1074,(R u98 Z2163 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1162 88),(R Z2222 u123 123),Z3335⟩,⟨(R u1 Z417 1),Z1453,Z2449,Z3603⟩,⟨(R u45 Z628 45),Z1824,Z2693,Z3826⟩,⟨Z940,Z2025,(R u57 Z2922 57),Z3935⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,(R u57 Z1248 57),Z2252,Z3417⟩,⟨Z460,(R (R Z1522 u32 32) u62 62),(R u57 Z2499 57),Z3683⟩,⟨(R Z693 u16 16),Z1875,Z2746,Z3854⟩,⟨(R u18 Z974 18),(R Z2063 u72 72),Z3084,Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2272,Z3491⟩,⟨(R u15 Z529 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u80 (R (R Z825 u72 72) u79 79) 80),(R u98 Z1937 98),(R u126 Z2794 126),Z3891⟩,⟨Z1046,(R u34 Z2126 34),(R (R Z3123 u92 92) u128 128),Z4005⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4158,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1388 u92 92) u95 95),(R u45 Z2336 45),Z3572⟩,⟨Z574,Z1780,Z2653,Z3791⟩,⟨(R u82 Z906 82),Z1988,Z2871,(R Z3913 u72 72)⟩,⟨(R u18 Z1083 18),(R (R Z2191 u47 47) u59 59),(R u127 Z3260 127),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2198,(R (R Z3290 u32 32) u62 62)⟩,⟨Z323,Z1397,(R u126 Z2369 126),Z3579⟩,⟨(R Z590 u16 16),(R Z1795 u97 97),Z2665,Z3799⟩,⟨(R u82 Z914 82),Z2008,(R (R Z2882 u24 24) u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1215 88),Z2229,Z3363⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R (R Z2460 u16 16) u47 47),Z3637⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1836 98),Z2706,Z3832⟩,⟨Z960,Z2030,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,Z2258,Z3439⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3694⟩,⟨(R Z722 u94 94),(R (R Z1903 u97 97) u109 109),Z2752,Z3866⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u57 (R u45 Z2076 45) 57),Z3091,Z3984⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4141,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1334 82),(R u45 Z2283 45),Z3500⟩,⟨Z542,Z1763,Z2630,Z3761⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R u127 Z2840 127),(R Z3899 u72 72)⟩,⟨Z1063,(R u98 Z2145 98),(R u126 Z3209 126),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2205,Z3321⟩,⟨Z366,Z1404,(R Z2377 u109 109),Z3591⟩,⟨(R Z615 u92 92),(R u34 Z1801 34),Z2678,Z3808⟩,⟨Z924,Z2013,(R u88 Z2889 88),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 (R Z1231 u72 72) 88),Z2235,Z3395⟩,⟨(R u65 Z441 65),(R (R Z1494 u94 94) u95 95),(R u80 Z2470 80),Z3644⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨Z965,Z2040,(R Z2991 u62 62),Z3949⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1286 u121 121),Z2265,Z3462⟩,⟨Z515,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3721⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1911 34),(R Z2778 u62 62),Z3881⟩,⟨Z1027,(R (R Z2112 u97 97) u109 109),(R Z3095 u59 59),Z3993⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4145,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1349,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3525⟩,⟨Z554,Z1768,(R Z2642 u123 123),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),Z1962,(R u127 Z2847 127),(R Z3904 u72 72)⟩,⟨Z1070,(R u98 Z2157 98),(R (R u126 (R Z3225 u94 94) 126) u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 Z1158 88),(R Z2219 u123 123),Z3328⟩,⟨(R (R Z379 u16 16) u24 24),(R Z1416 u32 32),(R (R Z2430 u79 79) u109 109),Z3598⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),Z2682,Z3816⟩,⟨Z936,Z2019,(R u88 Z2901 88),Z3932⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u57 Z1242 57),Z2241,Z3405⟩,⟨(R u65 Z449 65),(R Z1499 u95 95),(R u80 Z2479 80),Z3670⟩,⟨Z689,(R u45 Z1866 45),Z2733,Z3847⟩,⟨Z970,Z2051,(R Z3015 u121 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1296 18),Z2269,Z3467⟩,⟨Z522,(R u98 Z1739 98),Z2604,Z3735⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1922 34),(R u126 Z2787 126),Z3885⟩,⟨Z1039,(R u34 Z2119 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4153,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1366 u31 31) u59 59),(R u45 Z2330 45),Z3540⟩,⟨(R Z564 u79 79),Z1777,(R Z2646 u123 123),Z3786⟩,⟨(R u18 Z898 18),(R (R Z1983 u47 47) u55 55),Z2855,(R Z3910 u72 72)⟩,⟨Z1076,Z2170,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1181 u95 95),Z2223,Z3337⟩,⟨(R u1 Z420 1),Z1455,(R Z2456 u47 47),Z3613⟩,⟨(R u15 Z630 15),(R u98 Z1826 98),Z2696,Z3828⟩,⟨Z941,Z2026,(R u57 Z2932 57),Z3936⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4105,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u57 Z1251 57),Z2253,Z3424⟩,⟨Z471,(R (R Z1526 u32 32) u62 62),Z2511,Z3684⟩,⟨(R Z694 u16 16),Z1881,Z2747,Z3858⟩,⟨(R u18 Z985 18),Z2064,Z3085,Z3959⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,(R u18 Z1306 18),Z2273,Z3493⟩,⟨(R u15 Z530 15),Z1746,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z830,(R u98 Z1938 98),(R u126 Z2799 126),Z3892⟩,⟨Z1051,(R u34 Z2128 34),(R u127 (R u126 Z3152 126) 127),Z4006⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4160,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u45 Z2338 45),Z3574⟩,⟨Z585,Z1789,Z2654,Z3792⟩,⟨(R u82 Z907 82),Z1990,Z2873,(R Z3914 u72 72)⟩,⟨(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
