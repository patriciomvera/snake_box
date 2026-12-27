import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113259361976336) (lf 90119) (lf 90119)) (lf 6862972516324592599178) (lf 14832771277) (lf 1974385)) (node (node (lf 5301739535) (lf 16912449571) (lf 5301739535) (lf 5301739535)) (lf 3825639475) (lf 14295916691) (lf 70926889492541)) (node (node (lf 83573018345606) (lf 15369764960) (lf 83573018345606) (lf 83573018345606)) (lf 1414163272303001626) (lf 12839492372788570325020) (lf 3195173)) (node (lf 1008894837687255184) (lf 1745097) (lf 128108608643239) (lf 3318163))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 999913480378728646) (lf 63228563054643)) (node (node (lf 1225023080250851336) (lf 105565330604086) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 9002857885867424759956) (lf 16443449557) (lf 139104060407996)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 68723839311931) (lf 139103053652125) (lf 3473719)) (node (lf 1482921) (lf 127007486189767) (lf 15638257865) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 113260167282716) (lf 110512261243017) (lf 110512261243017)) (lf 16174653585) (lf 62127843418129) (lf 68727329415221)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 1107986675685179542) (lf 6510288969) (lf 3293443)) (node (lf 33537050976269) (lf 103916399665309) (lf 123709890896033) (lf 3440961)) (node (lf 127005875364007) (lf 15638012103) (lf 129207851638955) (lf 3506545))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (lf 92487031319405306755432466) (lf 123709085556881) (lf 16577880247)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 12416639145) (lf 14967005387) (lf 3424537)) (node (lf 1812127759) (lf 1441222253865304120) (lf 1876069) (lf 3440975)) (node (lf 15637749897) (lf 15772246155) (lf 110016382146554406048989228) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 15906480269) (lf 1657395039200706664)) (node (node (lf 96216999387275) (lf 12886327360) (lf 96216999387275) (lf 96216999387275)) (lf 7852204085) (lf 5973385299) (lf 14020102025498824900700)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 15101304989) (lf 3162407)) (node (lf 352291) (lf 1876181) (lf 1108013067185963206) (lf 3473761))) (node (node (node (lf 10134560903) (lf 15369175064) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 999912930287337614) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 12214640694) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 9003002018649834406036) (lf 2015454)) (node (node (lf 3959644179) (lf 131957099724906) (lf 3959644179) (lf 3959644179)) (lf 68723570860077) (lf 1827023) (lf 3211577)) (node (lf 1876149) (lf 113263121064070) (lf 15638012073) (lf 3391851))) (node (node (node (lf 1006739467) (lf 126454307012636) (lf 1006739467) (lf 1006739467)) (lf 16174817425) (lf 62128917192721) (lf 16443662549)) (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 123709622493337) (lf 3482023)) (node (lf 10478164998020038557708) (lf 139100906021021) (lf 1013431976714698912) (lf 3178821)) (node (lf 8486322021408760414342) (lf 14564270217) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 15944059559947) (lf 15033172003) (lf 15944059559947) (lf 15944059559947)) (lf 102816485367955) (lf 132505178546321) (lf 16577798361)) (node (node (lf 1677910035) (lf 16107044931) (lf 1677910035) (lf 1677910035)) (lf 12416622745) (lf 122060556353738) (lf 3277083)) (node (lf 157231907782670) (lf 12953559225) (lf 958565) (lf 3211601)) (node (lf 10994520700901422022666) (lf 6241755211) (lf 132507057873069) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 11068532865973856059404) (lf 44535523139599) (lf 13577380161132188991568)) (node (node (lf 113811198713999) (lf 1425509) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 7852466261) (lf 14020088509751603462204)) (node (node (lf 101715631349911) (lf 15704342629) (lf 101715631349911) (lf 101715631349911)) (lf 103366643826858) (lf 14832738461) (lf 3162411)) (node (lf 1400995) (lf 56630151028807) (lf 1108012517094375590) (lf 3162467))) (node (node (node (lf 11208351879) (lf 133051108442136) (lf 11208351879) (lf 11208351879)) (lf 16174669997) (lf 44535523155985) (lf 133605898215603)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 5570617367) (lf 8657969249)) (node (node (lf 10537361555) (lf 138554572243056) (lf 10537361555) (lf 10537361555)) (lf 68723839311917) (lf 1585320401323098192) (lf 3359035)) (node (lf 56628540137479) (lf 5436416071) (lf 59930564976683) (lf 3539307))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 114912858316945) (lf 16980549845)) (node (node (lf 1220629) (lf 12885729344) (lf 1220629) (lf 1220629)) (lf 35737953443865) (lf 15101272217) (lf 3211529)) (node (lf 121506572181645) (lf 139101174472877) (lf 63229100089443) (lf 3293509)) (node (lf 7046897705) (lf 58829174317131) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 133603213631667) (lf 8855446076609906966672) (lf 135256306548920)) (node (node (lf 3691192343) (lf 13825253454) (lf 3691192343) (lf 3691192343)) (lf 12416524441) (lf 120960373571738) (lf 3522845)) (node (lf 106113677893777) (lf 106115490054304) (lf 2007269) (lf 3359063)) (node (lf 129204361732267) (lf 5436448781) (lf 139104396091597) (lf 83572547584016)))) (node (node (node (node (lf 2617319431) (lf 11678187544) (lf 2617319431) (lf 2617319431)) (lf 1548461) (lf 1504246261309063182) (lf 16175145169)) (node (node (lf 927820697673220230) (lf 16107552880) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443187381) (lf 14832804051) (lf 139104127525053)) (node (node (lf 7969822190145161576596) (lf 16241279077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1548349) (lf 139103322218701) (lf 3326259)) (node (lf 1384611) (lf 5302181895) (lf 13282128667113555558440) (lf 3408231))) (node (node (node (lf 13356032135) (lf 11678220316) (lf 13356032135) (lf 13356032135)) (lf 12953444497) (lf 53331750412305) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (lf 135801968418967) (lf 188021991850006) (lf 3187075)) (node (lf 12550627467) (lf 106115557187765) (lf 123710025179345) (lf 3522875)) (node (lf 127005338443943) (lf 7047094345) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (lf 63225878470707) (lf 132506252353743) (lf 2023667)) (node (node (lf 10182981059645553156114) (lf 131954281152576) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416639157) (lf 14967087307) (lf 3522833)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 133606435250403) (lf 3244363)) (node (lf 1515689) (lf 13893214411) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1140973579) (lf 16107044899) (lf 1140973579) (lf 1140973579)) (lf 8929061901273753084066) (lf 7718215763) (lf 2072701)) (node (node (lf 188423) (lf 131955220676686) (lf 188423) (lf 188423)) (lf 33539064487963) (lf 53332555767837) (lf 3473695)) (node (lf 123705863905425) (lf 811075) (lf 1612345848116297798) (lf 3490135)) (node (lf 102816082649227) (lf 14027432139) (lf 9298240007368016167116) (lf 11678122000))))) (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 8633913991695816810658) (lf 15906513101) (lf 70926084186217)) (node (node (lf 5301723147) (lf 16912769148) (lf 5301723147) (lf 5301723147)) (lf 7852171315) (lf 16309182611) (lf 68727329366109)) (node (node (lf 100065759912082) (lf 126458870415456) (lf 100065759912082) (lf 100065759912082)) (lf 1414163272302936090) (lf 15101305045) (lf 3260709)) (node (lf 1008911880453062800) (lf 1876169) (lf 135805190037671) (lf 3375457))) (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 10805715087) (lf 12214362166) (lf 10805715087) (lf 10805715087)) (lf 1499191) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 1946378259) (lf 131956831289446) (lf 1946378259) (lf 1946378259)) (lf 33539064504349) (lf 9298167940976408625308) (lf 3506487)) (node (lf 1876137) (lf 113812943986823) (lf 15638257833) (lf 3211625))) (node (node (node (lf 756688309946753158) (lf 123155772080156) (lf 756688309946753158) (lf 756688309946753158)) (lf 12953395345) (lf 62128917192777) (lf 13724904574675183108148)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 1107986125593821334) (lf 6510288921) (lf 3326211)) (node (lf 10478164980977407000588) (lf 139100906021045) (lf 123709622460577) (lf 3473729)) (node (lf 127005338427527) (lf 14564335817) (lf 129758144512202) (lf 3391859))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 102816619602099) (lf 132505178579089) (lf 16577781943)) (node (node (lf 954862087250813074) (lf 1876035) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639129) (lf 14967005339) (lf 3490073)) (node (lf 19193348118) (lf 1441222253865304120) (lf 827491) (lf 3457359)) (node (lf 1400875) (lf 1053955576194228362) (lf 110016824881924623227781164) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 128652524994576) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 8707854109071898132620) (lf 1657386792527921232)) (node (node (lf 113809185431691) (lf 1425475) (lf 113809185431691) (lf 113809185431691)) (lf 7852236853) (lf 6241820755) (lf 14020102025498824900668)) (node (node (lf 10330573011789929414664) (lf 138553498501216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103916399583387) (lf 16980353237) (lf 3211559)) (node (lf 417827) (lf 125358554317000) (lf 1108013067185963174) (lf 3490145))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 1712209) (lf 135806129692883)) (node (node (lf 1543675923) (lf 15369420854) (lf 1543675923) (lf 1543675923)) (lf 1396146674501828646) (lf 5973368903) (lf 8658067569)) (node (node (lf 3959644171) (lf 133056611369066) (lf 3959644171) (lf 3959644171)) (lf 68723570860061) (lf 1843297) (lf 3277113)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 8855486620552901755048) (lf 3441003))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 864786797510852752) (lf 101553901283135817486237712) (lf 16443662517)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 35737953558553) (lf 14564368537) (lf 3514795)) (node (lf 103914654638235) (lf 106115557138589) (lf 1013431976446263456) (lf 3195205)) (node (lf 1384489) (lf 15638012041) (lf 129207784521898) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 15033720928) (lf 24740957921293) (lf 24740957921293)) (lf 133603213615283) (lf 132506252353681) (lf 16443580633)) (node (node (lf 1677910035) (lf 16241279043) (lf 1677910035) (lf 1677910035)) (lf 106115288604825) (lf 999920077649821850) (lf 3391773)) (node (lf 88521223381137) (lf 106115557171361) (lf 1876195) (lf 3162451)) (node (lf 10994736873683535806474) (lf 7315497035) (lf 139104127639757) (lf 3473791)))) (node (node (node (node (lf 89070240874630) (lf 85772107743256) (lf 89070240874630) (lf 89070240874630)) (lf 1417387) (lf 44535523106831) (lf 132507057856721)) (node (node (lf 113811198697611) (lf 1876142) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 7852499029) (lf 139104664527069)) (node (node (lf 119307817394327) (lf 15705350250) (lf 119307817394327) (lf 119307817394327)) (lf 103366643826842) (lf 16980353181) (lf 3309867)) (node (lf 1466531) (lf 43435608825863) (lf 1908841) (lf 3309923))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 12953444521) (lf 53331750412361) (lf 1108019665061036242)) (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 101717107957927) (lf 188022394601542) (lf 8657969217)) (node (node (lf 10537361547) (lf 138554706460786) (lf 10537361547) (lf 10537361547)) (lf 68723839311901) (lf 1585337444088905816) (lf 3391803)) (node (lf 10846928731713944436742) (lf 5973286983) (lf 1630362445917470794) (lf 3178861))) (node (node (node (lf 5033385995) (lf 1425443) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 123709085573321) (lf 16980549813)) (node (node (lf 15944596496403) (lf 15369502784) (lf 15944596496403) (lf 15944596496403)) (lf 11511056563710483300376) (lf 14564270233) (lf 3244303)) (node (lf 121508719730837) (lf 139101174472861) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 1384615) (lf 58829174300683) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945163411) (lf 8855446076609906933904) (lf 1108019664322756792)) (node (node (lf 3691175955) (lf 15369617486) (lf 3691175955) (lf 3691175955)) (lf 7084382990303170461848) (lf 122059885199514) (lf 3359007)) (node (lf 123705863938193) (lf 581699) (lf 1892455) (lf 3408215)) (node (lf 102815948431499) (lf 7315628109) (lf 139104396091565) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 100065759117336) (lf 1543626759) (lf 1543626759)) (lf 1417357) (lf 1504246261309030414) (lf 132506990739664)) (node (node (lf 1187857) (lf 16241770610) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 16443416787) (lf 139104597410012)) (node (node (lf 7969822186296669536392) (lf 16242221170) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026805) (lf 123709890863261) (lf 3359031)) (node (lf 1417379) (lf 56630151012359) (lf 13282160193960214593576) (lf 3424615))) (node (node (node (lf 9740205152083120300038) (lf 100066027552796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16174817455) (lf 62127843434513) (lf 1108019114164240562)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 1777753) (lf 3195139)) (node (lf 837755303000948874) (lf 106115557187757) (lf 123710025179297) (lf 3350935)) (node (lf 100616656707719) (lf 7047159881) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 123709085573265) (lf 2023655)) (node (node (lf 86321931657363) (lf 133053792796736) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719529) (lf 14967087259) (lf 3178773)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 1053968771944571042) (lf 3260747)) (node (lf 1384585) (lf 15772262603) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 43431850270731) (lf 16107462768) (lf 43431850270731) (lf 43431850270731)) (lf 8929043885775664726162) (lf 7718199315) (lf 70926889558109)) (node (node (lf 450583) (lf 133054732320846) (lf 450583) (lf 450583)) (lf 33539064422427) (lf 68725987057741) (lf 3490079)) (node (lf 123708011454617) (lf 696397) (lf 1612345848116297766) (lf 3539287)) (node (lf 129205167055019) (lf 14832738507) (lf 8855504637150434525356) (lf 100065222246416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664503824) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633859947400709554314) (lf 14027432077) (lf 62129722695761)) (node (node (lf 5301723143) (lf 12215238710) (lf 5301723143) (lf 5301723143)) (lf 4094107701) (lf 133055135768722) (lf 68727329366077)) (node (node (lf 100065759912070) (lf 128657893703776) (lf 100065759912070) (lf 100065759912070)) (lf 1414162721943142426) (lf 15101305037) (lf 3309861)) (node (lf 1008911880453030032) (lf 1745101) (lf 127008828350631) (lf 3408225))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 11745452199) (lf 999913480378728590) (lf 1666395641519816754)) (node (node (lf 114909770817679) (lf 113261912113206) (lf 114909770817679) (lf 114909770817679)) (lf 31339772796967) (lf 16443482325) (lf 3129472)) (node (node (lf 1946378251) (lf 133056342933606) (lf 1946378251) (lf 1946378251)) (lf 68723570860085) (lf 1843423) (lf 3522871)) (node (lf 1482925) (lf 127007083520135) (lf 16175145161) (lf 3309929))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 16174817449) (lf 53331750363153) (lf 13724936101521842143284)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 5973286937) (lf 3350935)) (node (lf 10478164998020038606868) (lf 103916399599773) (lf 1013431976714764496) (lf 3522881)) (node (lf 127005875298439) (lf 15638077641) (lf 129758144512170) (lf 3424627))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617462112403) (lf 132506252353737) (lf 16577896681)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288703129) (lf 14966939803) (lf 3522841)) (node (lf 19193348110) (lf 175930450911292) (lf 860261) (lf 3490127)) (node (lf 58827831877675) (lf 1679437) (lf 139104396091627) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 1695823) (lf 1657395039200706640)) (node (node (lf 96216999387271) (lf 13825851470) (lf 96216999387271) (lf 96216999387271)) (lf 12416622771) (lf 7852433491) (lf 14020102025498824769596)) (node (node (lf 10330573028832560988180) (lf 15435874405) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 102816351084699) (lf 14832803997) (lf 3309863)) (node (lf 811043) (lf 1630279) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 12953444525) (lf 53331750412365) (lf 134706483716275)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 1396146674501828630) (lf 5973368855) (lf 8658067553)) (node (node (lf 10404224881745549475850) (lf 138554169589866) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 68723839311925) (lf 53332555800657) (lf 3309881)) (node (lf 1368103) (lf 126457663250566) (lf 1925227) (lf 3457387))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 1080969475229286544) (lf 123709085573325) (lf 139104664576213)) (node (node (lf 14161436819) (lf 113262583201856) (lf 14161436819) (lf 14161436819)) (lf 31339772715033) (lf 15101272265) (lf 3547567)) (node (lf 121506840682651) (lf 139101174472885) (lf 1013430876934635680) (lf 3227973)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 1941613) (lf 3195253))) (node (node (node (lf 95118293082253) (lf 1876003) (lf 95118293082253) (lf 95118293082253)) (lf 133602810945683) (lf 8265082710607389065360) (lf 135256306680024)) (node (node (lf 3691192343) (lf 16912449603) (lf 3691192343) (lf 3691192343)) (lf 12953526441) (lf 122060556353690) (lf 3440925)) (node (lf 106113677893785) (lf 12953559201) (lf 1908965) (lf 3277139)) (node (lf 102816082665643) (lf 6241787981) (lf 139104127639725) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 1504246261309063238) (lf 16175177961)) (node (node (lf 113811198697607) (lf 15436464230) (lf 113811198697607) (lf 113811198697607)) (lf 12685090997) (lf 7852433429) (lf 139104664527037)) (node (node (lf 6789122479188201341064) (lf 16107044965) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643761306) (lf 139103322218709) (lf 3522861)) (node (lf 1859747) (lf 6912811079) (lf 62129454243913) (lf 3342691))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 11745435793) (lf 62127843434569) (lf 1108019665061036210)) (node (node (lf 3422773267) (lf 138550679928886) (lf 3422773267) (lf 3422773267)) (lf 101717107957911) (lf 188022394601494) (lf 8657838145)) (node (lf 12550643867) (lf 68723570810909) (lf 1585337444088905808) (lf 3473723)) (node (lf 10847144904496058220550) (lf 7047028807) (lf 1630362445917470762) (lf 3195245))) (node (node (node (lf 5033517067) (lf 1425571) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 132505178595529) (lf 16443416757)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 1008925627771322520) (lf 3375377)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 106994141352965631956762658) (lf 3162439)) (node (lf 12416524455) (lf 12175202411205714526218) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 15704342563) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213598867) (lf 8855446076609772716176) (lf 135255501242552)) (node (node (lf 188435) (lf 126457662455886) (lf 188435) (lf 188435)) (lf 1531963) (lf 1810525) (lf 3408159)) (node (lf 123708011454621) (lf 614467) (lf 57731273482311) (lf 3424599)) (node (lf 129205167038635) (lf 6241755149) (lf 132507057627309) (lf 9663963152)))) (node (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 1941677) (lf 1504245711217672206) (lf 1990771)) (node (node (lf 1224988445433233416) (lf 16912859260) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 16443220149) (lf 14295916693) (lf 139104597409980)) (node (node (lf 7969822190145161576584) (lf 16912449637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026797) (lf 139103322218653) (lf 3408183)) (node (lf 1482915) (lf 6912794631) (lf 16175145191) (lf 3457383))) (node (node (node (lf 92919001391241) (lf 102265050841116) (lf 92919001391241) (lf 92919001391241)) (lf 16174669969) (lf 62128917192781) (lf 2007157)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 1107986675685277862) (lf 6510288981) (lf 3227907)) (node (lf 1286173) (lf 106115557187741) (lf 123709890961617) (lf 3375425)) (node (lf 127005875314855) (lf 14027399367) (lf 130307900334251) (lf 3457393))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (lf 63225878437907) (lf 132505178595473) (lf 2023607)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 12953526455) (lf 14832787659) (lf 3277077)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 1089997568963535010) (lf 3342667)) (node (lf 1908905) (lf 15772278987) (lf 62129722466349) (lf 3375485))) (node (node (node (lf 1140973575) (lf 16241279011) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 12470512450370236071954) (lf 70926889558077)) (node (node (lf 100615582834835) (lf 138552290541646) (lf 100615582834835) (lf 100615582834835)) (lf 32439015923739) (lf 53332555702301) (lf 3522847)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3244381)) (node (lf 129204361715851) (lf 15906480331) (lf 9298226494919463764140) (lf 102264245534736))))) (node (node (node (node (node (lf 1138823) (lf 15369109520) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 15906611405) (lf 13577380161132188991568)) (node (node (lf 9961593089371192508422) (lf 12483674170) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825639445) (lf 1744981) (lf 68726792364093)) (node (node (lf 100065692762246) (lf 131956428636256) (lf 100065692762246) (lf 100065692762246)) (lf 103916399648939) (lf 16980386013) (lf 3326245)) (node (lf 319523) (lf 1876173) (lf 135805189808295) (lf 3440993))) (node (node (node (lf 9597689991) (lf 10201374744) (lf 9597689991) (lf 9597689991)) (lf 11745452175) (lf 999913480378695822) (lf 1666395641519685682)) (node (node (lf 114908697043081) (lf 123157516910646) (lf 114908697043081) (lf 114908697043081)) (lf 31339772796951) (lf 14832803989) (lf 2023647)) (node (node (lf 3959660571) (lf 138553901154406) (lf 3959660571) (lf 3959660571)) (lf 33539064438813) (lf 15101321423) (lf 3178809)) (node (lf 1876141) (lf 127007486173319) (lf 16175145129) (lf 3342697))) (node (node (node (lf 1138699) (lf 15369207836) (lf 1138699) (lf 1138699)) (lf 16174620817) (lf 62127843385361) (lf 16980549875)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 35737953558581) (lf 15101272277) (lf 3449251)) (node (lf 10478164998020038606860) (lf 139100906021037) (lf 1013431976714764448) (lf 3547567)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 129758144315562) (lf 3473779))) (node (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (lf 133602945179827) (lf 123709085524113) (lf 16577896665)) (node (node (lf 1237015) (lf 15704342595) (lf 1237015) (lf 1237015)) (lf 12953526453) (lf 14161633435) (lf 3244315)) (node (lf 19193315342) (lf 175930450911288) (lf 893029) (lf 3539279)) (node (lf 58827831861259) (lf 5436448843) (lf 132507057873101) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 133050571571216) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 44535523139655) (lf 1657395039200673872)) (node (node (lf 113809185431687) (lf 15033811040) (lf 113809185431687) (lf 113809185431687)) (lf 12685058227) (lf 6241853525) (lf 14020102025498287898684)) (node (node (lf 10330573028832560988168) (lf 15436914790) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 846779546229620890) (lf 16980353229) (lf 3326247)) (node (lf 1368227) (lf 5302198343) (lf 1108013067185733798) (lf 3539297))) (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 11745468561) (lf 62127843434573) (lf 134706483585203)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 5973270551) (lf 8658067521)) (node (node (lf 102814874558611) (lf 133057014022256) (lf 102814874558611) (lf 102814874558611)) (lf 35738221912093) (lf 12987084341976316444752) (lf 3326265)) (node (lf 56628540153895) (lf 1646665) (lf 59930565173323) (lf 3506539))) (node (node (node (lf 5033287691) (lf 133051376877596) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 132505178595533) (lf 139104664576181)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542169) (lf 123709622395033) (lf 3383707)) (node (lf 121508719763613) (lf 106115557073053) (lf 1859683) (lf 3260741)) (node (lf 7046766631) (lf 1663051) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 112710479126669) (lf 1876131) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 8855378520966094717072) (lf 135256306679992)) (node (node (lf 204823) (lf 123159127523406) (lf 204823) (lf 204823)) (lf 12953526425) (lf 122060556288154) (lf 3490077)) (node (lf 123705863938201) (lf 12953526433) (lf 1941733) (lf 3342675)) (node (lf 96218878664843) (lf 7315529805) (lf 130307900154029) (lf 3539327)))) (node (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 12322785372643846045710) (lf 16175177937)) (node (node (lf 783705509597364358) (lf 15704899690) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622741) (lf 14564368595) (lf 139104664395965)) (node (node (lf 7969714099905612644488) (lf 16108003440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816283967642) (lf 123709890928797) (lf 3309875)) (node (lf 10773348927599370633250) (lf 6912860231) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 16174669993) (lf 62128917192783) (lf 1108019665060905138)) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 188022394503190) (lf 3162371)) (node (lf 12550627475) (lf 68723570745373) (lf 1585337444088873040) (lf 3506491)) (node (lf 100617059377319) (lf 5973352521) (lf 1630362445917274154) (lf 3342701))) (node (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 10182981059645284720658) (lf 128655746220096) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107974297) (lf 14967087315) (lf 3457297)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 106994141370980030466244642) (lf 3162443)) (node (lf 15637749927) (lf 12175328511995280900106) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 1171471) (lf 15704809578) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 1728595) (lf 134155989614776)) (node (node (lf 3691175943) (lf 128656685744206) (lf 3691175943) (lf 3691175943)) (lf 33539064487979) (lf 68725987057749) (lf 3440927)) (node (lf 106113677861009) (lf 680003) (lf 57731273482279) (lf 3473751)) (node (lf 129204227498123) (lf 7315496973) (lf 139104127393965) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 113813078204559) (lf 64329148555347)) (node (node (lf 1225023080250851340) (lf 102266795671606) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 16443154581) (lf 14832836821) (lf 139104597278908)) (node (node (lf 7969822190145161560200) (lf 16913309820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026781) (lf 139103053717661) (lf 3424567)) (node (lf 1417385) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 16174817453) (lf 53331750395921) (lf 68727329415253)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 1107986675685277846) (lf 5973385241) (lf 3260675)) (node (lf 51131384569883) (lf 139101174472891) (lf 123709890961569) (lf 3408193)) (node (lf 100617059360903) (lf 14564270279) (lf 130307900137643) (lf 3482023))) (node (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (lf 92487031301390908245950482) (lf 132506252353741) (lf 16577880295)) (node (node (lf 99516339658901) (lf 13825065027) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 14832722075) (lf 3326229)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1089999767986790562) (lf 3359055)) (node (lf 15637881001) (lf 13893197963) (lf 68726792233005) (lf 3391869))) (node (node (node (lf 43431850270727) (lf 16241680498) (lf 43431850270727) (lf 43431850270727)) (lf 1482805) (lf 16309199059) (lf 70926889492573)) (node (node (lf 100615582834823) (lf 15033213024) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001642) (lf 68725987057693) (lf 3178789)) (node (lf 864779649611399312) (lf 1679561) (lf 1612345298024710182) (lf 3342685)) (node (lf 129205167022219) (lf 13758980237) (lf 9298240007367613317292) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a49ac4370829 0xef421249378786 0x1f9437949398852 0x1cf249dc73d0de7) (w 0x24ec1b2493d8fca 0x2442288424927f 0x1d1636687449283 0x16224a1c1210625)) (q (w 0x1bcc3c149458ab2 0x1b3c3f186a4928f 0x1e0c3f287e28d9f 0x14dc4a5c6a51293) (w 0x1cc63f28730929b 0x253e49184491011 0x65c3a887810e09 0x1b243ce495186fa))) (q (q (w 0x13a24aac57f12a7 0xfe449b495787ba 0x1eea4adc42712b3 0x183c3f1895d8fca) (w 0x115c1c5495f8d4a 0x1b3437e445188a2 0x25860fd822a88af 0x258e07f81bf0581)) (q (w 0x1fba4b2c7ed0d49 0x1bf44b3c6a50d9a 0x25a618f884c8dfb 0xb0a4b5c0e7057d) (w 0x10a24b6c57f035a 0x9d4009495b92b6 0xc841b0496f8326 0x181c4ae879692e3)))) (q (q (q (w 0x250e18c89428f2f 0x9da4b9c0ed02cd 0x85c34e4975851a 0x141c46e4977842a) (w 0x179430d4979919e 0x152424b895892f7 0x149427784ed0a8e 0x25fe323863692fb)) (q (w 0x59a4c0c5e50b85 0x152a4c1c3651276 0x1694336498588b2 0x26263c6878a930f) (w 0x152a4c5c7bf0ec5 0x1ad4412498d88ca 0x1e343b2498f903e 0x1b1e363871e8ecb))) (q (q (w 0x1cfa38fc9470a69 0x1cca39fc7df0fc2 0x264637a87338fc2 0x264e45b86b51175) (w 0x4a4cac6af1215 0x218400949979106 0x21ae435801290c3 0x1d4a42ec85d0025)) (q (w 0x114c1c549998d8a 0x152c28c85151337 0x14144cd499d8a8e 0x267e3f486a49337) (w 0xe2a4b3c9670e49 0x1a824d0c5190a2a 0xf6427749a3843a 0x11341c549a58a1e))))) (q (q (q (q (w 0x26a646988cd134f 0x21be1c5886f0025 0x1cf438dc7e50e35 0x26b636587229357) (w 0x1a6a4d7c6fb055e 0x1dd24d8c56f0ae2 0x26d637b89b38fae 0x1f943b849b7896e)) (q (w 0x26ee36386f69373 0x96437d89ad0561 0x216642c8012937b 0xb0a4dfc9b30ec1) (w 0x143c1c549c18382 0x27164dc87829387 0x1f843ef49c7896e 0x1b2e36586fa9393))) (q (q (w 0x1c0237dc1d70355 0x1ca60cb87290fb6 0xdf24e5c22d0355 0x15c434e49cd8e92) (w 0x220c0d549cf8ade 0x1b143834883923e 0x198435446c5832e 0x274602c822a8e0f)) (q (w 0xc4406482b30026 0x19c24e9c1ed062a 0x8cc4e549d58c8e 0xcec10983109397) (w 0x15c432586fa93af 0x1bee0c786710cea 0xc4a4ecc5710c69 0x17c18849db867e)))) (q (q (q (w 0x277e0fd85c693bb 0xac418087330e39 0x278e323863493c3 0x1aa24f2c5590b89) (w 0x1f943af49e78a4e 0x249c2ce893093d3 0x227411d893093d7 0x1964323866c93db)) (q (w 0x27c64c586f893df 0x254c3bb49f38836 0x20cc355882e93eb 0x63c0c982bc93ef) (w 0x129c0a980e493f3 0x27cc0b341538536 0xa3c15e44a7911a 0x27f64db816693f7))) (q (q (w 0x1d820a9c0bb02a5 0x27ec4e549ff8fae 0x163a4e5c9f90382 0x70411549f98382) (w 0xc8418f885093f7 0xd9449e87e29403 0x280e199893d8d4a 0x2816427831f118d)) (q (w 0x281e41c83331139 0x282642583331259 0x27460fc89d10629 0x4a505c8550025) (w 0x1544482486790ce 0x283e2888156941b 0x284646081271091 0x59a3f6c78d0fd9)))))) (q (q (q (q (q (w 0x15c43374a138dfa 0x9bc15f4a158ada 0xfe423a4a1781fa 0x286621384290786) (w 0x157a50dc6c90f79 0x171a50ec0610b8e 0x17fa50fc2150442 0x11d2510c56f0806)) (q (w 0x109a511c381070a 0x11dc2794a25874e 0x1f5c3e24a27879e 0x13cc1fd83e29453) (w 0x10ac2134a2b89da 0x28be2b785fc945b 0x28c614682950625 0x1ada519c73d06c5))) (q (q (w 0x1437f8a358fb2 0x1f843e14a37832e 0x28e61e480448f87 0x1251dc3cf0b65) (w 0xeaa35bc6b90d6e 0xdc21346b9877a 0x10a435c8424947b 0x8ac10982068d73)) (q (w 0x63c0c8822a947f 0x11541c54a3f947e 0x1b3636687389483 0x290e2bc854f0b85) (w 0x29160ca856b0ab9 0x291e02f80610b95 0x172a524c3dd0851 0x1712525c05b00ba)))) (q (q (q (w 0x25743af4a4d8bca 0x1b243a1475f8c1e 0x1d0e31e869a8d93 0x1ef24aec1e30455) (w 0x179434d46c98d92 0x196c32c855c949f 0x270e28589c28abb 0x17343a14a5189d2)) (q (w 0x4dc27647438c46 0x1eb63df87ac94a7 0xa7434d47358e6a 0x17c1154a558d42) (w 0x296612c830094af 0x12123d4c7e10f51 0x11542134a5b8936 0x297e30b85fa94bb))) (q (q (w 0x1eaa530c5cd0d41 0x1f162dc87c50fae 0x16ca531c6cd05fd 0x173430d4a658b9a) (w 0x1dae3ec876a94cf 0x164c2bc4a698e92 0x29b63ec875694d7 0x29be1be83d50e92)) (q (w 0x152c4cdc5031335 0x1512538c6a70a8e 0x15042774a7388b2 0x1a7a53ac6a7084a) (w 0x173c3474a77867e 0x29ee2e7860c94f3 0x26a253ec7d70f35 0xe2a4d4c8cd08a6))))) (q (q (q (q (w 0xcac41f4a7f8a0a 0x2a0e24f838a9503 0xd62542c50509d1 0x13341c54a878432) (w 0x2a2e1df838a9513 0x19b433a82990cad 0x29fe2818a7e951b 0x2a3e46a855111ad)) (q (w 0x19b23a1c7430b65 0x164c33a4a918c7a 0x2a5614682f29527 0x19b433881df0b55) (w 0x2a660ee8674952f 0x269a54dc1fd0455 0x116421049a788a6 0x205e40b8012953b))) (q (q (w 0xdf40028a350e91 0x94412b8a36946b 0x6660cc801284af 0x2a3254fc4650715) (w 0xc5a550c66d0ae2 0xf0c2a34aa384e2 0xc643504aa58a92 0x2aa6250869a954f)) (q (w 0x156a555c49709d1 0x1ad446e455b8ad6 0xefc1d44aad8d5a 0x2ac62248536955f) (w 0xb0a559c78d0f81 0x18ca55ac2710cc2 0x2ade23f84ed094a 0x10824eac65913a9)))) (q (q (q (w 0x141c34f4ab987ba 0x19b40ef86709577 0x13cc1fd84ec957b 0x2b060778162957f) (w 0x2912561c2710c75 0x99415f45858b0a 0x5f42308548958b 0x2b264a58532958f)) (q (w 0x2b2e1e283bd0b1d 0x49c56089910605 0x13a403083e2959b 0x26ec0b34acf89da) (w 0x8840d54ad1855a 0x19c455e869b052a 0x1abc199836295a7 0x151c0b9846e95ab))) (q (q (w 0x2b5e1c283810a8a 0x18a22fec4070bf9 0x16ca56cc5b905fa 0x149c54e4adb8b9e) (w 0x12dc4e28536953b 0x2b7e0b6837095bb 0x15fc2bc85970365 0x2b8e3f586a495c3)) (q (w 0x196c3374ae58f7e 0x133c264838a95cf 0x2a262638a8895d3 0x17f254fc45f153d) (w 0xc422fec61b043a 0x14da575c293053a 0x2bb60b28947928e 0x26da577c12702c5))))))) (q (q (q (q (q (q (w 0x2bc656080ef0986 0x1092579c1d30455 0x170a57ac06100b2 0x2acc3c54af78bd6) (w 0x165422186069567 0x2bee1f085ca95f3 0x1de24b3c9670559 0x2b943b149ad935a)) (q (w 0x58a57fc41d15fb 0x26ec1564b018dfa 0x20450949bb82c6 0xa342f481aa9607) (w 0x1a9c3388abd152e 0x2c1e18b8886960b 0x181a4a3c94702c5 0x26dc0b14b09886e))) (q (q (w 0x2c2e292888e936f 0x1a92586c0ef128d 0x1f7c3f08b0f8fce 0x20e2589c68b1623) (w 0x1dc5094b1582ba 0x1a943f68778962f 0xe5c58cc4b70fdb 0x2c7627f8ac89637)) (q (w 0x16ec58fc6490c65 0x13c40908af09643 0x14a44468397111e 0x2a24265849f1032) (w 0x21543248637160a 0x225435383851126 0x2c465888688960b 0x1f9a591c33d15bd)))) (q (q (q (w 0xdf23efc7df0fc2 0x3ec58c47538ea6 0x1a9c5908b048fcf 0x2c142ac8b1e960b) (w 0x1a3a582c6a90d4e 0xc841b1873f8e7e 0x1e5e3cb85789643 0x19b2592c6590d51)) (q (w 0x2b943de4b278c26 0x2b72572c6070f7b 0x1e343bc4b2981e2 0x1a943ef868e9657) (w 0x7fe0ff896e8fbf 0x802596c1790a95 0x1052597c277001a 0x3ec2534b318856))) (q (q (w 0x5e421587f90102 0x2cce44685470a8a 0xc1459ac6cd0fdd 0x196431b4b378d4a) (w 0x1e3c3a28ad49673 0x1c963a387249677 0x1082582c6591609 0x14ba59ec4250066)) (q (w 0xb8c3384b3f9296 0x12dc3df87769683 0x181c559852e9687 0x109c1c687e6968b) (w 0x2d260bd8370968f 0x221a5a5c30d0401 0x1bdc0b14b4d8622 0x223a3bac7750fae))))) (q (q (q (q (w 0x226454b86b11512 0x2cf41d54b4f9126 0xb8433a4b518842 0x20640778b1896a7) (w 0x1e725aac4bb09a2 0x39c2bf84bb1686 0xaf415f81ad0df6 0x1e7632581ab05c2)) (q (w 0x18ec2e5805f1695 0x1fa453e85789687 0x19bc5a5c6a50b26 0x13543f3888505c6) (w 0x224c3168a970976 0x153c44a88990d56 0x1e5e2c9879696af 0x130c40c82f10cea))) (q (q (w 0x6ac44287e70976 0x2d5c31b864b0f3a 0xe5c21b8b430a9e 0x1494294888f111a) (w 0x173442a84e909e2 0x1aac2f7840707fa 0x22542f5889d1132 0x224c582838b0bce)) (q (w 0x2d0c35384e89687 0x2c141c5840707fa 0x7fc5974b439126 0x16242c58039037a) (w 0x172c14981ab0b46 0x156432f86330c76 0xe2c1fe85ef1686 0x7fe4498855160a)))) (q (q (q (w 0x2c1618c83211699 0x1832597c2e31031 0x12cc3b887e50f76 0x155c3cb4771886e) (w 0x1e0417887930cea 0xdf432587510356 0x130c25e8a971032 0x3ec0b147978982)) (q (w 0x101c20185449687 0x2d6629486a8969b 0xe5c3b884bb0f2d 0x17bc5ac888d086e) (w 0x2154429888b07ca 0x16b430e88931122 0x22540ff84770b9a 0xe2a3cbc8990d62))) (q (q (w 0x224c3cb8b5b88fe 0x764160479783fe 0x1aa43cb8b0a96bb 0x2d7e3f684b28f2f) (w 0x1e5c5b0c5e716b5 0xafa3cbc1ff1126 0x75433a4b63818e 0x6aa5b2c5a30b16)) (q (w 0x126c325838b0bde 0x15645b2867116cf 0x2dae0de858a96d3 0x2db632582670c69) (w 0x125c24c8ad30d3d 0x2b4e2f586470716 0xdf2597cb2f1109 0x3ec156474d8e9a)))))) (q (q (q (q (q (w 0xa441478b1496df 0x2d9c0d584ff0c6a 0x16242c985a3168a 0x11dc2e68771071a) (w 0x2b4c44e87970ab2 0x10dc42a889303fe 0x206417481aa8ee3 0x12ec2618b6516d2)) (q (w 0x22342f784090ee2 0x1494294838b111e 0x1aa4271847f09ae 0x15640ff889310aa) (w 0xea23b8c8990f2e 0x2c562c4858b0072 0xc4a5a2c3a70b21 0x16743364b67853a))) (q (q (w 0x224c5b0877096d3 0x126c336477183fe 0x179c2ce8a890716 0x1aac3568899111e) (w 0x1e5c3b88ad3113a 0x19640ff889310aa 0x1dc607d84b483ff 0x22223cbc6470d35)) (q (w 0x26843cb4ad385ba 0x1aac358889d111e 0xf6c5424b619126 0x2b8400e857e950b) (w 0x1e043c9870d0aae 0x130425e837d0ea2 0x1e6c3b1852f0836 0x1f943eb87bf0f06)))) (q (q (q (w 0x222c3f187e90fd6 0x10dc1cb889110a6 0x1f8e0eb85aa8aaf 0x99c31b47e58cea) (w 0x153c2bc4ae18c96 0x2dce077881896e3 0x106c3ab804f07ad 0x1d243b187d9126a)) (q (w 0x12f43f5837d0f7e 0x10dc3f386a50982 0x12dc4e2852e8e93 0x224444587488eaf) (w 0x22640ff8b610b5a 0x18da3a4c895072e 0x1e7613881f50f3a 0xc0c15e832115a5))) (q (q (w 0x15fc0908b57035a 0x13d439c879b09e2 0x1fa42ab87470fae 0x1e7444386a50fde) (w 0x78c1cb8749110a 0x170c2e3888d0a9e 0x14941ed8529111e 0xf942d6861d10aa)) (q (w 0x22645b088930716 0x155e354889503fe 0x227439cc9c30f2d 0x155e44981ff0aae) (w 0x183a3a4c75106f9 0x1d463c5878d0f82 0x1c3e1be89990e1d 0x15e42bf81cf0b35))))) (q (q (q (q (w 0x186c2d381aa8f17 0xfec200828f143e 0x191c3cb86370d3a 0xa3c29d83708f3b) (w 0x192c17386370ce2 0x186a3f4c23f0356 0x1be40b247eb9696 0x106c3b1c7630f7e)) (q (w 0x1fe409089998102 0x10ac200846309e2 0x22341cb86ad0fd6 0x1aa42928529111e) (w 0x224c42a879d113a 0x1e761ed85c30a9e 0x155a3f5ca6906f9 0x7fc449838b0f3a))) (q (q (w 0xd944444557912a 0x29a626586708f3b 0x1a92569c13909e5 0x2af43f44b35966a) (w 0x1abc44788891512 0xe1444988550d5a 0xd4444447e98c92 0x223c55e81ab0d6a)) (q (w 0x1a7428a849f051e 0x2d3c3f4889d0f2e 0x18dc1c2889310aa 0x3bc56e45158c92) (w 0x12ec26588190fd3 0x224c44c8a97086e 0x29aa42ac895072e 0x10ac3c6861b0f3e)))) (q (q (q (w 0x3bc25b8add0ef2 0x1de625d84cb1032 0x21543bc8b4b0cd9 0x14a4447888d072e) (w 0x153c35485150a4a 0x22540ff86490c66 0x38425445158aae 0x1de659d85328aaf)) (q (w 0x1e6a42acb350601 0x20420d479b93fe 0x1a944a4853493ff 0x2cd628189569293) (w 0x24d259dc33d0625 0x196428a4b4b872e 0x2d3e29286a88a2b 0x2d3a539c52714e5))) (q (q (w 0xf6c1c54b578cbe 0x2dd632f86a896c3 0x14542ac865f163d 0x15642e1889316c2) (w 0x186a28ac51503fe 0x5f43fc4b618b3a 0x5925bbc0811112 0xd415e4b798102)) (q (w 0x2043fc4b7b857e 0x2dfe16e867096fb 0x9f22adc1950ab5 0x63c0e3427d8326) (w 0x195e2b88656838f 0x9ea2afc1950abd 0x644100427b8326 0x80e0c882028403)))))))) (q (q (q (q (q (q (q (w 0x812103c191040d 0x63c0e442058322 0x9e60c982788393 0x17ea13bc19304ed) (w 0x15b42d545fb8ade 0x17fe2b785fe8b57 0x26922fcc56f0bf1 0x64c4ba49a58a52)) (q (w 0x27e633189f892eb 0x2b0a2aec1950ab9 0x196c5b44ac38cc2 0x7ae0c481ea96d3) (w 0xf5a5c0c6b50a6d 0xdd41ea43d786ea 0x16662b2859887ab 0x19122cdc5650b35))) (q (q (w 0x15a432146458ad2 0x9860c582608c87 0x6ca12fc18b04bd 0x159c2f141b3830e) (w 0x17862b385e08bc7 0x7a223ec37708f9 0x61c0da41e98312 0xe7e1b9839e836b)) (q (w 0x154a2aac18d0aa9 0x15bc52f4553831a 0x255e294895694bf 0x1bea4cec5271339) (w 0x1ac455846fb8cb2 0x2d9632d8b649563 0x2b5a1b4c3691395 0x65450e49cb8a2e)))) (q (q (q (w 0x274e0cd89d2943b 0x2ca2501c6af1405 0x1b040024ad78986 0x1b0e36180048d83) (w 0x1235dc6bb0009 0x1afc00246bd8d7a 0x1afe37f8196800b 0x65a37fc701032d)) (q (w 0x1c140cb47018e06 0x84638a8210832f 0xdf2381c74b06f9 0x1fbc352437d8e9e) (w 0x1bae3f086ea8d4b 0x1b5a370c7d70dc1 0x1e3437146d78f7e 0x1bbe3c686ee8dc7))) (q (q (w 0x1b9236cc7470db1 0x1d1c37846e58e8e 0x8463a382108de3 0x1d52382c7d90f21) (w 0x1f6438447158fb2 0x1c463ec87108e13 0x1f323a3c7db0f69 0x1f6c35d474b8fb6)) (q (w 0x1bfe3ed86fe8d77 0x1af2381c7db0e05 0x1f543a646bd8faa 0x1d3e3dc875a8e9b) (w 0x1c02002c7b90009 0x1ee41be47018f72 0x1b063c086c086fb 0x1b7a3a4c7810e91))))) (q (q (q (q (w 0x1cec38c46df8e76 0x1cbe39d872e8e33 0x4a361c73b0d85 0x674009418f831e) (w 0x6560ca8012833b 0x4a0c8c1910025 0x66c00941938326 0x1cee43180128337)) (q (w 0x4a3aac8730025 0x21ec009475b90fe 0x1e3641b80128f03 0x4a3c8c8770025) (w 0x2c0d540138fee 0x3e00781aa8017 0x1552008c0110355 0xde42a941ab86f2))) (q (q (w 0x6ae2b181aa8aa7 0x157a2a9c5630aa5 0x100c52f45558ad6 0x1ed635789708abf) (w 0x28721b4c66306d1 0x27d42bc47b980be 0x14544498b5a8f7f 0x1f5610e8a2e8f9b)) (q (w 0x1f5e007800b0325 0x8123ecc31f06c5 0x85410247db80be 0x1cf23f0c3170626) (w 0x1d141b247ef8d9e 0x20de3de860c8fef 0x2d4238bc6c10e2d 0x126c31d486387b2)))) (q (q (q (w 0x1d8c20e48738c6a 0x21ee2928b2490ef 0x2b8a3eac7d50c35 0x225c44c8adb0f5a) (w 0x1a7c11085fa90ff 0x3e407a86c293eb 0x1b1252fc167143b 0xe3c51a4b298662)) (q (w 0x2df420c4b5b8732 0xd925c1c42b08d6 0x714160473f8e7e 0x11840b98548970b) (w 0x1fbc1b34b878a36 0x2e2e39e83649713 0x282a5c6c6c30edd 0x2e3e00780110016))) (q (q (w 0x2e4612784770c6d 0x10ec3b1c7630831 0x1dc0b24b938102 0x22642e787de972b) (w 0x160415e47df912e 0x16742fe45818cde 0x2e6607789fc972f 0x167430d85cd0e7d)) (q (w 0x2e7619f86a09737 0xf525cfc5cf106d 0x4d44434ba180aa 0x2b541b188390642) (w 0x2e9623b84ec9747 0x1fe03f839b0835 0xe6e44985030715 0x2e3a5d3c65b0d51)))))) (q (q (q (q (q (w 0x2ea644982e705da 0x18323f7c7ef06c5 0x126c34f4bab8b9a 0x2ebe10b85fe975b) (w 0x2ece2e18bb18b96 0x2ed634d85cd0c0d 0x188a4b5c24f12d5 0x198c3544bb78c7a)) (q (w 0x2eee04081669773 0xe340b280770851 0x282a5dec4b30242 0x2efe2738af5167a) (w 0x4845e0c6fd16f1 0x25943b28b829787 0x2f0c27783cf111a 0x11ac3fc8a73111a))) (q (q (w 0x173441b4b838a8a 0x2f1619083649787 0x151a5e3c5cf0c0d 0xa545c74bc98a4a) (w 0x19c434d869f0bda 0x2f2e4498651157a 0x1a6a5e6c0ef1425 0x2f3e32889f593ea)) (q (w 0x1a6a597cb43165d 0xf3c2744bd18ca2 0x12e420a8bd388ee 0x25944d9876517ab) (w 0x20640788bd7933e 0x10ac44683971666 0x225426385250a8a 0x2cce32e88850cb6)))) (q (q (q (w 0x2d0a5d9c3dd1765 0xf3c2778bd98242 0x2ecc44b855110fe 0x149433c86a508ae) (w 0x291c185820097b7 0x17ec1ee84ef0b96 0x194434f869b0442 0x2ccc5398bdb113a)) (q (w 0x19742ae8895110a 0x226c2928b4f0cb6 0xe2c263839b10f6 0x18f4338439b9126) (w 0x2f6e34682c51667 0x15e25eec3211279 0x93c1894bdf872e 0x2f40714be18242))) (q (q (w 0x186a05ec15f02b6 0x224c5c740e38856 0x2f8e0428a34971f 0xe2a5f2c437167d) (w 0x2aa228fc51f0a42 0x9045c74aa9893e 0x178610785e097cf 0xc4a533c59314cd)) (q (w 0xef430d4be98526 0xd9c4444beb8782 0x1a242f8889c97db 0x224c243848d0716) (w 0x6c20e4bef8b9a 0x170a5f8c399096e 0x193c31a4bf38ab2 0xfb41f4841497eb))))) (q (q (q (q (w 0x13c00d86c297ef 0x11f25fcc41b082a 0x2fee25984b70166 0x2cc23e8bf90edd) (w 0x25125fec4b3096e 0x2ffe32f81ff0b3e 0x103c5ff85b3112d 0x1dac0d58bfb071a)) (q (w 0x10cc3a489cd0f26 0x173444a888b1122 0xff41f14bff9136 0x1fae3f58bfa9803) (w 0x1db428a83af06f9 0x22442598bfb08ee 0x1832601c89b1116 0x1df42804c0587e6))) (q (q (w 0x262429b477d8e9a 0x302621b894c980f 0x2e044444c0b9132 0x179c1ed85c2981b) (w 0x30461a5800e981f 0x106c20a804f07ad 0xfcc1f485b29827 0x305636287a687e7)) (q (w 0x186a60bc3db0f99 0x20c3614c198d26 0x85c1bf85fe9837 0x15645f985cb03fe) (w 0x7141d28590983b 0x16441e0858a874b 0x308619f8314983f 0x308e34f862f0625)))) (q (q (q (w 0x20e4612c4ff0a65 0x20c51a4c27826a 0xc54147827a9853 0x1c7c0b14c2b862e) (w 0xf0c1e3897a985b 0x13bc0658484985f 0x14141ed8a851863 0x1832542c525070a)) (q (w 0x2a7c2a44c338bb2 0x30de1c68588986b 0x2eea61cca031111 0xe5c2594c3b81de) (w 0x30fe23b84b2987b 0x22544a2c65f1289 0x170c0fa85fe9883 0x54c08f4c438b96))) (q (q (w 0xc520a9c371023a 0x181a622c33b03ea 0x1f52623c42f0bb2 0x189a624c37f0b3e) (w 0x30c42744c4b88ee 0x20da626c3fd1863 0x314644c8c4f8856 0x32c629c3e309dd)) (q (w 0x31565678485001a 0x315e33082710579 0x47408f80bb01c9 0x3961a38b8e8177) (w 0xd8a62ccba71129 0x14341c54c5b858a 0x101c5d74c5d8a22 0x2b9a5d7c5c30b96))))))) (q (q (q (q (q (q (w 0xd8c34682c50c7a 0x1e3c3c287451392 0x16745cd842b0a6a 0x2e3c122879c9737) (w 0x17143298319042a 0x1e762f28a4f0d42 0x317e6098a6d1399 0x2d2c260839707d2)) (q (w 0x25ea630c48f086e 0x10ac21b88990b4a 0x20e4501889c98c7 0x319e01c81c698cb) (w 0x13bc23b83cf0e85 0x319c2c4474389da 0xa3413e4c678b16 0x2262634c2c30582))) (q (q (w 0x224c2158437172e 0x31ae25d8670972f 0x19dc636c2c506cd 0x92430d88890d26) (w 0x12ec44c87f90b4a 0x2b2421584370872 0x25944c484f50a6a 0x11b2637c6a50e8a)) (q (w 0x31c630d81d917ce 0x18a40e2825b1109 0x154c054847b1416 0x31ce4e687050d6e) (w 0x31d623d80f50971 0x11e4219842d1851 0x31d42598415083a 0x14d2614c39717e2)))) (q (q (q (w 0x262c2d6853718c2 0x10dc4b2898915c6 0x304c255862298ef 0x27343828a6d0aa6) (w 0x14d425e84c10d06 0x262c4c485d91702 0x2b8c4b288371452 0x1622382c437133e)) (q (w 0xe345784c798b42 0x75409088190b1e 0x16ec5c784f105e2 0x126c58a8c710bd2) (w 0x19d432a8381070a 0x224c2ce8b69151a 0x31ca63dc65b111e 0x1684623838b090e))) (q (q (w 0x224c2c485910b26 0x15cc429888b1122 0x9745834c738cb6 0x2c1e23d8629049e) (w 0x31f627b84bd0a5d 0x2c1c35b8c331399 0xe3c639854f0b82 0x24d40418085071a)) (q (w 0x13941ed83e10832 0x214c4458891079e 0x170a583c4370b5a 0x2d0c4424bc39786) (w 0x164c33a82dd1867 0x31ce4b286cb12be 0x22146228259110d 0x2ccc622c2dd1752))))) (q (q (q (q (w 0x13c423b86230c52 0x2f0c2a78c730242 0x286c4c48c7d160e 0x25944448a291316) (w 0x10dc382899f15c6 0x222c4488c7b1132 0x22742d6888f081a 0x226c5d3865b0ae6)) (q (w 0x16241df8b148e0b 0x22243a28c6c960f 0x1284124878f0cde 0xf0c4ac846d0a6e) (w 0xf6c2dd861b0856 0x12ec447840d1126 0x134c265838a8b77 0x20640908b0c9667))) (q (q (w 0x12ec24b84cb09e2 0xafc1498656961b 0x206444282e315ce 0x196c07380ef01f6) (w 0x13c409089469787 0x2224622866e98e7 0x188c3148b810c7a 0x1dcc4d987c30f0e)) (q (w 0x31cc23b84e3096a 0x226c32d8b0d1786 0x2b9a3c3c59d0976 0xd941628b050526) (w 0x1d145c7888906ce 0x90412382490b7a 0x10e430d87f90d4a 0x153c2dd87870856)))) (q (q (q (w 0x223c206859d160e 0x12ec605865b113a 0x16ee4478ba70e0a 0x107425e808317c5) (w 0x10cc1cb8c751852 0x1d741eb4705885a 0x10440b2805314be 0x222c448842d0e0a)) (q (w 0x14d23c3c5ad10a6 0x1af43ac8c1309f6 0x1e1c20d8083010a 0x31d42d688531116) (w 0x262c3658989072e 0x267c57189651366 0x226c2dd8787912a 0x2b222ddc89d111e))) (q (q (w 0x281c2868a8d0976 0x1fe412488891736 0x13d444e88930872 0x2a32582c59d0cb6) (w 0x167432d8b69094a 0xb145d48bec961b 0x1a2431e866f1737 0x2f0e27a85cd0bd2)) (q (w 0x24de24f8401126d 0x272449b8bc30c35 0x14bc3c787850e8a 0x16745828b0d0976) (w 0x13d444e88930cb6 0xe042d28a8c960b 0x1c142088a129787 0x302e2f3861a97c7)))))) (q (q (q (q (q (w 0x2522614c5a11519 0x2c1444c8c73886e 0x22742dd878709ea 0x2e3a2ddc88f1136) (w 0x19d410c878783b2 0x293c2ce86a10ca6 0x2e3a582c65b0bca 0x12ac6064c7b852a)) (q (w 0x153c3128623188a 0x19b433a85890c7a 0x10541c5838d0b42 0x224c1e784e507b6) (w 0x287c3504c0d8cb6 0xbc45c74a1f8bda 0x164c33686750ca6 0x14dc26188190c1e))) (q (q (w 0x26245d38c0d143e 0x2594514898b1436 0x2f2c44d899f15c6 0x2c1444c84370cb6) (w 0x303625d8c08960b 0x9143c787f71111 0x8642158b8f0a6e 0x1a8430d86530632)) (q (w 0x12ec2f28a4f0b3a 0x303660688988fef 0x31da3fbcb050fee 0x1e7444c888b1122) (w 0x19d23cec6a50e8a 0x29143ce4b0585de 0x16ec44787f7112a 0x2e3c11f88888f3b)))) (q (q (q (w 0x1fde16281d906ce 0x1e74622cc6f1385 0x16ee44788930b76 0x196c2ce8bc31629) (w 0x226421b88368f3b 0x31be449840d0f3a 0x31ba63bc13109d9 0x224c3ce88990b9e)) (q (w 0x2c1a637c89d081a 0x196c2068c7f8b3a 0x31be44b855518de 0x2264640c437173d) (w 0x227444b8c6f1907 0xc4417b888698df 0x85c2da868b0442 0x31c412785cd145e))) (q (q (w 0xe1432a863d0c4a 0x226c546866d0cea 0x224c5e1889d112e 0x28bc2c98bde945f) (w 0x1b3c3ee8551081a 0x1ea44cf8a2914fa 0x223c6378895161e 0x2f5a517c8971136)) (q (w 0x221407d839717c6 0x224451786a70cba 0x2cac3b288531116 0x223c637889512ca) (w 0x320c44b4a2f9136 0x2f7e1cb878a97af 0x10b427b87490f4a 0x154429b8ac90866))))) (q (q (q (q (w 0x267c53e86cf0f06 0x2f5c3008a2f0976 0x224444e8c6f112a 0x225c447889b1116) (w 0x194c3fb4a2f8b76 0x196c2ce8b690cea 0x1d9438284148fef 0x2cba382c3971656)) (q (w 0xf3c27881211582 0x18f431184770e0a 0x15e42c986750cda 0x214c4458891072e) (w 0x28a453e89650d96 0x2212597c551133e 0x1a9c32e874317b2 0x28a44b286cb165e))) (q (q (w 0x154458787a9133e 0x1cf43fb8b2f912a 0x3d45fc47f78d9e 0xd1c4438aef095e) (w 0x1df43a98653171e 0x17342e8869b0d42 0x19e4429888b1122 0x13045b2860d091e)) (q (w 0x25943b286cb0f76 0x226421b85370a6a 0x226c2aa8a2f0fee 0x16ec44b86cf0f06) (w 0x2eac35047f7911e 0x226c3fb8b2e9757 0x28bc2dd8897111e 0x28be32d8c7e8fef)))) (q (q (q (w 0x14da597c3530d41 0x19ac5da4be38976 0xb643374bb58b26 0x28bc6064c6f8ca6) (w 0x1b043864c0d881a 0xf4c0e780210366 0x15fc63a87e7096e 0x22441cb87050af2)) (q (w 0x2cac2a888531116 0x25944cf8a7d0043 0x1fdc25d8c0d112a 0x225c2aa888f1136) (w 0x2e7c44c41b38b76 0x224c5cb879d0fef 0x227444b8555081a 0x30363d2878a8f3b))) (q (q (w 0xf4426084bd0e92 0x22441cb87050042 0x29f42a888531116 0x25944cf86010043) (w 0x226c3ce889517ae 0x2cfa382c89d112e 0x1e7625d84f5172e 0x25944cf8be50041)) (q (w 0x1c1425d879d112a 0x311427a88971136 0x223c44985bb0366 0x6ce1ed8af68043) (w 0x16ee32983430d3d 0xb8440c8ad71109 0x32413d470585e2 0x2e3a3cec311062a))))))))) (q (q (q (q (q (q (q (q (w 0xf1454647058e0a 0x14945d34ad78702 0xf3c6184af78042 0xe5c1cd84150702) (w 0x25943b28525150a 0x15142158af7112a 0x2cfe010852515ef 0x225c2e78c4f0a89)) (q (w 0x2e0c44c889d167e 0x30a259fc0210a4a 0x5f461c4b838cb6 0x1d725cbc43b0ff2) (w 0x304c04180850d86 0x2f5e1cb8c750836 0x164c44c8c47172e 0x2b5c5468bc30a96))) (q (q (w 0x227429288531116 0x1b3c3dd85091072 0x226c4b28b2b0eca 0x14141cd8b83112a) (w 0x224c0108b3f0a06 0x2ddc5094ad78b5a 0x152a5bbc98d18ca 0xf3c20a842b172e)) (q (w 0xe5c5bb8899175e 0x2b5c32e888501f6 0x142441c889d0a4a 0x22544b28765148a) (w 0x140c282839b1706 0x2b5e4498021167e 0x2e5e35f871103d1 0xcd419b83d112a1)))) (q (q (q (w 0x12e43ef887f08f2 0x197444280fb16ee 0x15fc2c981cf151a 0x222c44883970af2) (w 0x13d444e852510a6 0x2cac1d785091072 0x15444cf8a7d12ca 0x2e0c44a889b112e)) (q (w 0x2cfc28185050736 0xcd656b88930042 0x149419a850715ed 0xfe461849518042) (w 0x141c2a28385151b 0x2b5e0108525066a 0x2bde4cf8a290c45 0x2b5c1cd838118a9))) (q (q (w 0x103419a850712a2 0x2afa19ac0210a4a 0x58c25a812108ee 0x206425d852501de) (w 0x259459586cb09a2 0x8419a88931512 0xcd616c86708043 0x1a824a8c29d0cad)) (q (w 0x168c5a94ad786ae 0x76433a4b3f8cb6 0x2e3a5bbc5a716a7 0x84c1254c298ca6) (w 0xe041c2839a9873 0x20640788884988b 0x2e3a627c2e105e2 0x2aba632c35506ae))))) (q (q (q (q (w 0x2a7c6054c71806e 0x31fe2ac8b069817 0x320e32c864b0669 0x321621c82410ff1) (w 0x305e2d08c171839 0x1ce260ec4830c75 0x3122643c89303fe 0x88434f4c498786)) (q (w 0x18cc5ba855a9913 0x3b40b14c8b8cb2 0x101c1fe84e8991b 0x2e1607f8b84991f) (w 0x2ed43e0cc070f81 0x12ec2ce8899086e 0x301e200838a976b 0x290a648c2710625))) (q (q (w 0xe5c259877712a6 0x11dc1ed8bf3112a 0x7fe28a81ff0f9a 0x18ca521c437178d) (w 0x22542ad8397187e 0x2cac52188990b3a 0x225c36789650f76 0x164c1e3866b03fe)) (q (w 0x8425d888f0cb2 0x2cac27b8bfc83ff 0xe5c4b28be50eca 0x134c5b94bc7886e) (w 0x12cc25b84770a2a 0x9ac31b45158976 0x1fb428a4b738c96 0x103463f8895072e)))) (q (q (q (w 0x14560ff80210cb2 0x13dc2078bef0965 0x186c2e68bff0b66 0x153c5f1842b085a) (w 0x103444a8c49160e 0x227425d86590c3a 0x31f45fe440f912e 0x2f8e564888e8fdb)) (q (w 0x10b45f184f70fd5 0x103c1cb87ed0866 0x2cac3d48c811132 0x2c3c3c187dd0eca) (w 0x145444b86cf12ca 0x222c448889d03fe 0x223c010861d10a6 0xdec60941ff8976))) (q (q (w 0x26e45fc8bfd0eba 0x1d5c3c180eb13d2 0xa5438240eb8a5e 0x13d43cb869f0bda) (w 0x31fc44a839701d6 0xf1c63188190cde 0x222c2d68c8709a6 0x196430e840d10a6)) (q (w 0x7fc32384bb111e 0x12ec5f140eb8042 0xab45c884b486f7 0xd8c39e871b1372) (w 0x222462782e1110a 0xb1414a8ba9171e 0xc641108bb50cde 0xdec27a87970d3e)))))) (q (q (q (q (q (w 0x191c25d888f0cb2 0x2d7a207c02103fe 0x156c1cb863308ee 0x191c075840f112a) (w 0x8432c84bb03fe 0x1fe40ec8be681d7 0x2dc460741ff8872 0x169444a87cd072e)) (q (w 0x2252207c5930b3a 0x1d646098397182e 0x311c63e84c10e9a 0x103c44c843717ca) (w 0x223c44588910b5a 0x1eec3c18021113a 0x29f44b287650d9e 0xd8a28ac593133e))) (q (q (w 0x22140d786c5065a 0x206417782e31112 0x130c1f282090ea6 0xe2c5c784c1097a) (w 0x11dc23f828d0966 0x19c43198635058a 0x214c44588911126 0x2274075888f0cb2)) (q (w 0x1052297c3970042 0x1a245c785af190a 0x15f4297863d0c96 0x22542ad83970af2) (w 0x22642ce85a70b4a 0x164c28a88971486 0x1cf444e888f0042 0x1d9436787dd0f76)))) (q (q (q (w 0x267c53e89651656 0xe341cb8c408a2b 0x1a242ec8c5e8b5f 0x31f4260866d0c7a) (w 0x222c448843717ca 0x2274075888f0cb2 0x1d9436787dd0f06 0x14542d785ad12ca)) (q (w 0x10ac29a45d98042 0x1a242e6861b0e0b 0x176444c866d0c7a 0x2274075888f0cb2) (w 0x1b3c3ee87830042 0x2a4434445d98a2a 0x3ac01086590b9e 0x145436787dd113a))) (q (q (w 0x14d22ecc5d9112e 0x19b433a864b03fe 0x1e0c28a85d91132 0x223c01086590d9e) (w 0x31845e341ff81d6 0x290c44b8c17112a 0x214c44588910c02 0x1eec44e888f0c3a)) (q (w 0x7fc4b287650d9e 0x2df228ac5930042 0x106c1e7840b08c6 0x13fc41c8071082a) (w 0x2e3c2fa888f113a 0x14bc324838b0c96 0x156c2c983970afa 0x22544cf8a7d081e))))) (q (q (q (q (w 0x7fc27a85a70b3a 0x1cf44b287651656 0x22642d280210d9e 0x1faa207c8930a2a) (w 0xe5c20784330a5a 0x145444c859d112a 0x2cac30e888b1122 0x227427d84f712ca)) (q (w 0x103e01081ff111e 0x300c3ac84c10e99 0x22442d685af1826 0x225a28ac61d1116) (w 0x1d9421b85151902 0x13ec27b89651656 0x840ff888f113a 0xfe430d4515881e))) (q (q (w 0x20641778bec8a5f 0x1cf429b85af8986 0x19d416286cf0f06 0x223c075840f0cb2) (w 0x2ffc30d45d98042 0xdf43b68bfb072e 0x176421584330a5a 0x13ec20785151132)) (q (w 0x7fc59587a909ee 0x222c4488965161e 0x8444e888f0c3a 0x186c2f4878683ff) (w 0x1456639888e881f 0x3922ecc5f30d39 0x321463d40e5852a 0x1e5a2fac5e50d3a)))) (q (q (q (w 0x270c3abc38b0be2 0x156c319878788fe 0x16944a585350bea 0x224c28a88990b3a) (w 0x19c43368abd111e 0x196407581ff0c8e 0x88463d45158042 0x145427a87970d3e)) (q (w 0x7fc3238abd0ce2 0x3ae010865901d6 0x3aa010cb250041 0x30c2010c0210a4a) (w 0x3ae5d98baf070a 0x19ba0ffc1dd0b55 0x15453745158c7a 0x10841df8b508beb))) (q (q (w 0x1fae24b89568f9b 0x5923f6c3d91861 0x12cc23b84f30242 0x1084212838d00ee) (w 0x2a4610b820094df 0x2a5a5afc6550ce1 0x282a54bc3810ca2 0x1912045c08f0116)) (q (w 0xa0e31186290506 0x255a5b8c6510715 0xe2a5bec4a50936 0xe143f64b91979e) (w 0x270c5e8838a976b 0x1cf42d78ac8978f 0x297a2d7c2c50d9e 0x59a5e7c165024a))))))) (q (q (q (q (q (q (w 0xf7407544ad895a 0x1cfe503873e81d7 0x25a5e8c29316cd 0x4845ca40978492) (w 0x25a5f2c31517c7 0x172c2128b3d00b6 0x103c32b8676812f 0x1a645d985230682)) (q (w 0x4dc27980cd0626 0x16c5058c310402 0x2cf41bf83810782 0x85c5a88421084a) (w 0x2f9e1ee85cb0b86 0x3142559cab30c19 0x22341ee85c30b9a 0x2fb6449855d0042))) (q (q (w 0x281c5f7cc5d09dd 0x1e3c3a283631746 0xb145d488890a6a 0xe2c44e8b7d0cee) (w 0x2fb422a85e50c26 0x85c5f3842b0806 0x22341ee85c30b96 0x224c2ae865b0042)) (q (w 0x281e447837b0d52 0x16bc2568bb70ced 0x267c51489b314de 0x109403b86a508ae) (w 0x10841e08021111a 0x226c010888d16a2 0x12ac3e78282895b 0x181425e857906fa)))) (q (q (q (w 0x2f1c1d785350a66 0x16cc44e85cd0ba2 0x12b41e783d910fe 0x223444588911126) (w 0x28a453e85510042 0x1e0c58787a9133e 0x226c44b88950d9e 0x2e6c33b44ad9132)) (q (w 0x30c43ea8693043a 0xdfc1c085a517d6 0x18922d7cb510842 0x1d240cb864104a6) (w 0xe54243889d0baa 0x15e41c58bc7035e 0x186c2c985a50af6 0x16cc2dc85cd041a))) (q (q (w 0x12b42d783cf07b2 0x214c44588911126 0x29f42a88021111a 0x2c3c3d4899f1452) (w 0x225c44a86a50e8a 0x1b3c3c187051136 0x196c32e8885140e 0xdee447837b0d52)) (q (w 0x12d42598023073d 0x16e02d84248047 0x2efa256c49f0fd5 0x255c27785af8196) (w 0x11dc5de460587ba 0x1c161ee895709de 0x1fae1a8834d171d 0x59a503c33f0621))))) (q (q (q (q (w 0x1fac34f4b9b81f6 0x2ef612287ea9747 0x18225dfc3cf0849 0x221a5f3c66f0b26) (w 0x1f443214beb956a 0x7c1cf4bed8e92 0x2ffe1fd8a8297fb 0x2fb2601c5930b1d)) (q (w 0x1a3c344828b0922 0x120c09b84f28d13 0x305e1fe861a97db 0x1f52520c44f1481) (w 0xe2c22a8c3f8b4a 0x19d4325840e9883 0x2d435b440f8cda 0x30bc554838a9893))) (q (q (w 0xa3c13b4c518bca 0x318e13a831698c3 0x22342948b2506f5 0x1d243e8437b8042) (w 0x181e3e0860698e7 0x286c2da8af90be9 0x2c3c571887f0f52 0x8444588910aa2)) (q (w 0x17d644b88990b9e 0x26cc25b8bfd1425 0x13c0b247c1933e 0x2ff60f3812b0b6e) (w 0x273438a8a1d0f81 0x13dc29684430ea6 0xe9c21447c189f6 0x4cc5118a0b0116)))) (q (q (q (w 0x13bc6188a450196 0x18144ab83dd01d6 0x309c5d2408b8a52 0x1c541cf88870966) (w 0x1f044e6800117fa 0x222c44885370886 0x13ec27b84f510a6 0x2234447837b0a52)) (q (w 0x1b3c3c185cf0042 0x1ea44b28b2b0d96 0x14b441b4001961e 0x225c2fa85cf0002) (w 0x8444688990116 0x20e427d84f709ea 0x226c447837b09fe 0x26e43824001913a))) (q (q (w 0x14dc3c7878308ae 0x13d4302842b111e 0x84446852906f6 0x172c2f482008117) (w 0x12b45b48a450b86 0xe2c09a813316fa 0xf74227845509de 0x20e427a88930c0a)) (q (w 0x223c1bd852909fe 0x2e9a1cfc021111a 0xe9e010888d0a52 0x15e435b83b91399) (w 0x59407c84b1009a 0x11dc27681211602 0x1a0c31286230172 0x29bc1e785b90b66)))))) (q (q (q (q (q (w 0x1f0c53e85370856 0x1e0c3658b2b0f52 0x1b3c4b28b0f133e 0x22441d388950aa2) (w 0x13dc27a88531116 0x223c1bd852909f6 0xe7c44b8021111a 0x2e644d8001113a)) (q (w 0x196c2ce8bb918cd 0x12c62445f596ca 0xe743148a131602 0x29f43c584ab095e) (w 0x1544587899f0f86 0x1d243d285f5112a 0x2e425d84c1139a 0x18041cf88970aaa))) (q (q (w 0x214c44588910002 0xdec29484fb09ee 0x226c010888d111e 0x79c2dc4001913a) (w 0x7160e28b448173 0x21cfc48318ed 0x84446852916ea 0x22140958bea8beb)) (q (w 0x2e5401880fb14be 0xe54213875300ee 0x12d425980e7071a 0x1816429888b1122) (w 0x14127804d166d 0xe2c330876d10e6 0xe8c44280b317f6 0x2d0c0b18165071a)))) (q (q (q (w 0x4d45ca8887084e 0x181423b84ed0242 0xf7c1ec8a0b002a 0x2cac29b842b14de) (w 0x1b3c4b287830d96 0x17d444a808b0ab6 0x13dc429888b1126 0x41cf861d09f6)) (q (w 0x20e4010888d0a52 0x13d4447889d09fe 0x31043fb40b386f6 0xf741ec847f112e) (w 0x227444984ef09da 0x17d6010888d0a52 0xc14181832504bd 0x3d40b286c3009a))) (q (q (w 0x2c04365873301f6 0x5438c8965161e 0x4d409988871416 0x13043a985f50242) (w 0x18741cf80b30a5a 0x13ec41c85290002 0x224444e84ff09ee 0x8444688531116)) (q (w 0x61bd84f5111e 0x189a059cb2b0f91 0xbc433a425f8c7a 0x17d632d85a3073f) (w 0x2232302c3a118f1 0x2d0a341c02116b2 0x71a382c8850dfa 0x10ac4a6471983a6))))) (q (q (q (q (w 0xc2c52d869e8edb 0x172c52380cb0402 0x255c1ee8a1f09de 0x84446852909ea) (w 0xdec1d38a450002 0x1a0c32e8c328403 0x1ea43e187430242 0x15444b28b0f0d96)) (q (w 0x14a427a8201112e 0x22540008021111a 0x8061bd889b074e 0xf644d285af09d1) (w 0x1fde20187c18a52 0x18e4064830918c1 0x1b2c5cd463989da 0x109c03b883792ca))) (q (q (w 0x13bc1ef8a0b0746 0x11fc24185af0716 0x1a0c33088850c72 0x22343fb85291126) (w 0x1db434d869f0042 0x156c1bd84f5111e 0xe9c00082010116 0x13b409087048117)) (q (w 0x13d434186610c56 0x84446852906f6 0x2ac2045c2010116 0x109a1d3c4490ea2) (w 0x8841ac45af8746 0x319417482ef01ca 0x2af433888190d3e 0x130c32c86470f2e)))) (q (q (q (w 0x4100808b0976 0x61bd84f5111e 0x149c213838d16a9 0x22340008c45134e) (w 0x2f32045c8930042 0x22e40c808b00ee 0x1084077838d13f9 0x149c4498a8907b2)) (q (w 0x5bc04540e58976 0x269c29385450a92 0x844468001188a 0x22e00085091126) (w 0x2064212807701c9 0x149c54484d107b2 0x462289a701cb 0x8064498021111a))) (q (q (w 0xf3c0f18be50849 0xcac43f85b5110e 0x1f7c2e785510632 0x115c3d480eb112e) (w 0x225452286a5161e 0x13d430e808b1072 0x31144d385451132 0x8444685271126)) (q (w 0x2e0c44e82010002 0x1514282839b0c3a 0x224c62289a70402 0x4010888d0a4e) (w 0x173439f888886f7 0x291430d83dd012e 0x224c5c185a51882 0xe6c1bd889d0c3a)))))))) (q (q (q (q (q (q (q (w 0x8042a284f50a0a 0x462289a70a4e 0x22c4498021111a 0x80607781668117) (w 0x4045887b1135 0x16942078c408117 0xdee1bf88930cb2 0x103e54485051861)) (q (w 0x1dc5748bcd1031 0x1f041cd83bf084e 0x269c04585070a8a 0x22342938893188a) (w 0x19c2000c0010042 0x1fac34e40218ca6 0x25ec2f285a70cd6 0x169c3358ba28117))) (q (q (w 0x18ae329869e8737 0x17cc1228b8f0fd6 0x1a721cdc39b0c36 0x19ac1c587eb080e) (w 0x127c44983c70b4e 0x1a7c2f88b708c73 0x16942d387eb0d42 0x194c33b46839126)) (q (w 0x17cc1228ba9171e 0x8fc61447058c36 0x185439fc7eb0d3a 0x1a82382c7050b4e) (w 0x12941c54751977a 0x1a0c3f584010d3a 0x224c1e286130b4e 0x1cfe122873e8803)))) (q (q (q (w 0x2ea45c786530cdd 0x26823b6c23f048a 0x1f062a58549099a 0x1a6c3efc6670d51) (w 0x21fe0768ad08fef 0x282e3498ba90ced 0x1a7250ec64f0d3d 0x184c34d4a6f8c9e)) (q (w 0x2d563668302968b 0x1a7c33b82ed0fd5 0x19ac34d47eb8802 0x27825b8c5f10c36) (w 0x3c44e349e184b2 0x22544428531072e 0x1fe432d865d0872 0x222425d82490eda))) (q (q (w 0x227426988190d6a 0x18e435888990d5a 0x224c1cd84f51386 0x1ac444c86b51112) (w 0x2b3a4e3c6ad113a 0x17945c1c38b092e 0xf0c49b873f0be2 0x222444c889d138e)) (q (w 0x224c35a86b10d5a 0x16225cac88d0002 0xe5c44a865b0b3a 0x20407789fd071a) (w 0x2a1440c85550ff2 0x134443d8505158e 0x1abc44c88891512 0x27f625d88930d56))))) (q (q (q (q (w 0x226444381271725 0xe6c19f88390ff2 0x2e625c9c17502fa 0x3342424ba38102) (w 0x91c5d187f8974b 0x225410c8397171e 0x22243598899145e 0x1a8434d86531726)) (q (w 0x20642aa83cf07fa 0x131c43d8a851862 0x12ec4498a8909a2 0x27f444e85070a92) (w 0x2e544478001111a 0x2a242638a8c9727 0x22742838b9310f6 0x22345ca888f13fa))) (q (q (w 0x223a4fec0011126 0x39644986ad01ca 0x11e4322843f18e5 0x262425a86250a62) (w 0x1eac3d789b31452 0x154407882590b66 0x2254442827f110e 0x8145c783151136)) (q (w 0x137c32c865b0cba 0x1a643fc805d079e 0x1db410e82450b9a 0x92421384211032) (w 0xebc1df84d30c36 0x225c27a89c30c72 0x222444c808b0736 0x224444986b50d62)))) (q (q (q (w 0x22e44e84bb1116 0x131c283887b0fd9 0x2274045888f1512 0x27f4000889301ca) (w 0x3962268a888117 0x9642d987350601 0x221c44d88850aa2 0x484645865d112a)) (q (w 0x2b9c18c833f079e 0x1a7c27484ed0cde 0x225c25084971752 0x31441c585cd0be6) (w 0x22742278683178e 0x1ac435688891132 0x24dc072888f0d6a 0x4449808b0786))) (q (q (w 0x1c1444e408b93fa 0x1ac435688891132 0xb34568439b8d6a 0xcdc3c586c50c42) (w 0x1d4c34884b90f46 0x27244d98a7d0e06 0x12fc31e827f0862 0x2e3c25386f50dee)) (q (w 0x3bc1008ba30cee 0xdbc2f485cd048a 0x17f430d8885072e 0x2f0c586865d112a) (w 0x222c44888931136 0x16941d784f510a6 0x5ec40c86ab1132 0x5f43fc888d0102)))))) (q (q (q (q (q (w 0x223c44e86af1112 0x19d2100c0010736 0x1694100865906de 0x1aac35788991112) (w 0x141444e838b1072 0x152c28385030a12 0x224c1cd888f0a8a 0x129a100c08b0002)) (q (w 0x316444680ef072e 0x5ec40c84318102 0x11ac28187f90a8e 0x223c44c8889153e) (w 0x227435686ab0d5e 0x223404580011126 0x3152253c2010856 0x19443a885f10bca))) (q (q (w 0x282a348c7eb0c8e 0x1004348873f0be6 0x1ad435888891132 0x8040458001111e) (w 0x10c43fc4401894e 0x22240bd817d1032 0x10ac44688990d66 0x129c28385470402)) (q (w 0x10c620080010116 0x96c03d86c10fa1 0xab420d807f0506 0x1dcc392898b0f86) (w 0x313c25c877b0eee 0xb1414a8885171e 0x19741cb855108ee 0x225444b8acf0cee)))) (q (q (q (w 0x17cc3098b271136 0x21ec5b48abb149e 0x121c3288bc70ff2 0x2a7c22f846b08ca) (w 0x19e420085070862 0x214c4458893094e 0x804215888d0116 0xe2c32887ea80f7)) (q (w 0x227422784551386 0x1ab41cd88891132 0x1fe44986b50d62 0x2c341ee8a45012d) (w 0x2264444837b1882 0x22741c586ab0d5e 0x151428385030a0a 0x25e03f888f1126))) (q (q (w 0x13bc2ae8a470275 0xf745e5833f0902 0x5d45c88abb166a 0x1acc44e88890ca2) (w 0x140c44c85470d56 0x11344d3845308b2 0x224c03f888f012e 0x25e2838a7280ff)) (q (w 0x4045807f00f5 0x1fe30c876c80f7 0x271c4448899113a 0x223c35a86b10d5a) (w 0x1a9c000888d0a4a 0x18e4341408b80f6 0x222444c889d0eda 0x223c35a86b10d5a))))) (q (q (q (q (w 0x1a9c000808b0a4e 0x1ac4585408b80f6 0x2c2a100c07b0002 0xdee03d80010d5a) (w 0x19c41b884a512a1 0xdee1bd889c8737 0x2c2a03fc07f0e09 0xdec03f88890d6a)) (q (w 0x1a9c04582011132 0x1aa2000c07b0002 0x128432b407b8cd2 0x1aa2045c66f00ff) (w 0x2acc55842018cba 0x78c2da437b8892 0x286c2c9860e8803 0x121e32e86748863))) (q (q (w 0x129e01a80c7031d 0xc5231cc1fd0b8d 0x13fc3bc468383f2 0x1c160fd83168d23) (w 0x29ea39ac5590b95 0x4ac36146c98d92 0x145c1c5473f8252 0x1db62a287518a36)) (q (w 0x1de618d82cf06c5 0x1eae18a828f062d 0x1ebe367831f1715 0x22ac008800f10b1) (w 0x1fb609a83148fd7 0x1c6601882290e31 0x18ca3f5c00b0fd5 0x2ae23fcc4a1092e)))) (q (q (q (w 0x7ec18a48198a52 0x214e30b89de9073 0x1552443c5590ff1 0x167432d85891916) (w 0x22460498428911f 0x224e57981c90455 0x8aa443c65f110d 0x32c27448958072)) (q (w 0xd5434f489789de 0x131c6058a88913b 0x27f60dc858a938f 0x1a9c24f849709d9) (w 0x2a3613583109417 0x4d41a48c2309d9 0x1faa558c5130d4e 0x116c2a447eb9156))) (q (q (w 0x2ae617283709567 0x9d41894b0b8696 0x109c1fd8a8a84eb 0x2592545c6a7084a) (w 0xd2c3f54b358d6a 0x161c0e44b8b869e 0x268e10c89a2971f 0x2e4e5f985591761)) (q (w 0x2c1c5cac3c70715 0x18d25d4c559110e 0xc425d8c26b0c96 0x1ca5dec3150192) (w 0x2f2e0ab8159043e 0xd921d0c3a10715 0x270c2764be58632 0x2ff6149827a97d7))))))) (q (q (q (q (q (w 0xd72605cadb1215 0x3140c94c23851e 0x13bc24c8c06984f 0xa4c13b4c0789e6) (w 0x30aa614c63b0c66 0x1b245e24c3383f2 0x31160e082c08d93 0x31260c8818f0455)) (q (w 0x16242c881d7038d 0x313e18f8364838f 0x2a462e58a910b85 0x10a421283bd180d) (w 0x31661ee85ca980f 0xaaa630c7c30c4d 0x158c51b42ab84b2 0xdac1794c6586f2))) (q (q (w 0x31ce3388abd052a 0x18a234bc69712a1 0x1ea43e185b9144e 0x31de0ed811a944f) (w 0x31e601880330b21 0x13ca63dc449125d 0xdc2c84c7d890a 0x121424c84ee98ff)) (q (w 0x12642424ad395a6 0x29761d18a5c9903 0xe042858bad17d5 0x32162ce858a975b) (w 0x321e2a58517134d 0x1f022fbc5f70d41 0x29ac3364c8b81ca 0x324e1e083aa94d7)))) (q (q (q (w 0x28da64ac3bf0755 0x189264bc06900d6 0x169430d4c998aa2 0x6a45ca866e9937) (w 0x9da5cac27712ea 0xfec14785c9060e 0x32762f5869b0d3a 0x1a7426e83070b91)) (q (w 0x13843544c9f8d36 0x1aa426b869e9943 0x25d465085cb060e 0x32741c583c70cde) (w 0x191c31a8633019a 0x9da64ec6590ff2 0x32740d4856f193e 0x196431a8633019a))) (q (q (w 0xd1c34e4c9d8c8e 0xa342b687d70bda 0x19c455e866d12ea 0x18d431980cd193a) (w 0x172a64ec6590c8e 0x266264fc5c507fa 0x10ec30749998876 0x32960fd80009947)) (q (w 0xf1c2d581a104ee 0x196431a8633019a 0x1ac421b8606994f 0x32a619988428c0f) (w 0xf1c1c58ca7193d 0x329e32c87f90ada 0x1f5c2f781f50b91 0xe1c1ed84d505e2))))) (q (q (q (q (w 0x310a2e4c28d06fe 0x327443d85c91942 0x329c33789750ff2 0x196431a8633019a) (w 0x22e409388408b93 0x2314093884c9887 0x32ae0938842994f 0x310c65386071176)) (q (w 0x1dc44da8b42995b 0x229a657c593195a 0x229445886078c0e 0x9ac148815d195e) (w 0x164c2d187d7051e 0x15bc2e684090bde 0x14a45f98b93160e 0x138427184d70a4a))) (q (q (w 0x33423b8c9d16ea 0x196425d86350c66 0x76433745c98b92 0x15bc3eb838b0b52) (w 0x170c2e58bb103ea 0x1aa460784e1172a 0x18cc06687f90b92 0x17122e4c6590c6a)) (q (w 0x3ec5684b938bd2 0x32866508632972b 0x172a657c6b31261 0x1f5c4ba81f51942) (w 0x15b455e8671051a 0x18cc06685c90cda 0x10622e4c6590c6a 0x1ac45844975886e)))) (q (q (w 0xc8453186a49613 0x3286360871294c7 0x8e446d41e983d2 0x2c3ad4cb1901e) (w 0x2a659c91b001e 0x1f5a65ac233045a 0x217265bc233045a 0x4445f800f0016)) (q (w 0x32e60fc819090bb 0x2c007801110c1 0x3fc1614cbb91a6 0x8541894cbd837e) (w 0x3342794cbf862e 0x1983 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,1139545960151974069),(17,103375185313602399072010312),(45,8191291231262544846987),(61,15638184153),(63,1135041812513890484),(69,76171403523804570842497204),(75,1139543211977146575),(89,3039575),(92,13355924648406880313355),(93,534854176828936409132123234440),(94,544757697290793403921059741836),(113,132506990739537),(114,1026944424662933711),(117,76171255940846431783076047),(169,66801121396443998319747208),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(217,139103993348301),(218,1324114368224616454),(226,9076838540037728952455),(227,74357461319984127709397126),(228,1035927981128999046),(244,163425616233561760373040824326),(245,1342130966025822218),(255,131957033582792),(256,1818807),(257,1053944579064430763),(258,1053937981860438154),(259,1053944578930204810),(264,15975366789580596789260),(299,16616688732438838669006218255830958086),(303,1666466560019677234),(304,11289920815357093109778),(314,1094478076094660755),(315,837769598330101906),(316,1089973376620331187),(317,1089971177462849682),(318,1089973376486105234),(321,112443752373284640605765714),(341,11437499272096421175334),(410,1108019663248744629),(436,8523422688884410474671),(445,4722875449007676260369),(446,14794739153262386675778),(461,623996137666957504196684218528),(463,1108013066178863257),(464,8523422699330979070151),(466,9076838540037326299271),(467,4722875446808653004817),(490,1486230763086635018),(491,1486246156249423882),(505,1630361895557636173),(512,1630397080600928354),(519,73148424815414653138665674),(536,1914157943327957072),(552,1026937277300465809),(555,3547423),(574,1522279351851835410),(579,127557845844151),(595,116009685147786),(598,129207180632271),(650,135255500980341),(655,1139536064882999453),(663,1085497268139303115),(681,194620672491619),(682,16242262243),(683,73752592536779443454320793),(685,15705358563),(686,16577757411),(687,130307833077932),(704,74357940957863985347485874),(706,133056142303399),(716,1621353597059530792),(717,1621357445551554600),(725,1080992019110232232),(727,8191291231262477500551),(733,139102986395829),(740,1099011915513610422),(748,1139544862318100653),(752,13429734148749316948029),(753,13429788193594314162220),(762,127008089907353),(763,1139531665762648237),(764,1135039063399416012),(765,1080994218401956012),(766,76171219020335037466517712),(767,1135039063399170220),(770,1108012517094449353),(771,554652147894093435380882333750),(789,139102986404021),(796,1062978718233125003),(801,1675403390463148084),(802,1675407238955171892),(811,1135041812513849524),(833,846779546028163211),(836,517250467903342506548398626695164291776578),(840,38690238350584107707596829),(843,1103514964445528253),(850,3539072),(859,14351864145614343323654),(860,8486502186836680622214),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,38690238422652148112695355),(869,3514655),(870,3547451),(871,3383424),(875,3481873),(876,3547409),(879,3350805),(880,3449113),(881,3514649),(882,3547417),(885,3416349),(887,3514653),(888,3547421),(889,3383583),(893,1094493469056270503),(894,2351232),(895,14499591230488700059682),(896,14794739135668052885538),(897,14499591248083033849922),(898,1058448728716075162),(899,16309272759),(900,3186983),(903,10884029409635961733186),(904,3186987),(906,3187015),(907,11326598117525976858630),(908,12215181455),(909,3383607),(911,1292603468309823568),(914,3547447),(916,11548112178695171801122),(919,3350841),(920,3383611),(921,3416379),(922,1094503917571096746),(924,1139544312227070152),(925,80273610948675),(927,15089733922307694616582),(929,7505387898412310108050120418091106),(930,3547457),(931,3219821),(932,14942313105852063088706),(933,3219829),(934,14647165200672710262850),(935,3285323),(936,1026944424931295389),(937,15052993570294320398402),(938,1035908187906162790),(939,76473524293737987429793992),(941,1089951383434608754),(943,1508776251497447504),(945,360331405865205774),(946,3514703),(949,3187027),(950,68917073752784910748811421),(952,188022394601527),(954,23018553366),(956,11806492703664504217625),(958,307039356319737415769300418588),(960,1080944184179867760),(963,9335147008512937844936),(965,891425031278863905493223014470),(966,702641815480746012),(968,1053922586415644778),(971,139104530301148),(973,2941263),(974,8929070911221921120426),(980,3416427),(981,102816485294234),(982,3481963),(983,70373106737181),(986,1441220604597854264),(988,8929287106547042967691),(990,3022976),(991,1544791853705740358),(992,9335079445722031587488),(993,3416435),(994,1670894292203814954),(998,8486502192334641946826),(1002,9298244509318241714380),(1003,8412526043962317013138),(1004,11806492703664504242205),(1005,1053937981860438171),(1007,16443490521),(1008,8633918497494601515146),(1009,8855486620552901755047),(1010,609139043364113186382964785319),(1011,70374650331191),(1012,4722803380417381056537),(1013,819754099772031030),(1014,103366643761309),(1015,70373106745400),(1019,1139540462996783321),(1020,1108019114164297941),(1035,684627416971264024),(1036,129206576603334),(1051,8590385166),(1052,1058449279075868826),(1065,8892389104352958570671),(1066,576493741612089370),(1068,819735405792378934),(1070,8412553066109837049914),(1072,864771402066083904),(1073,8486502187386772496584),(1075,927821796849270862),(1077,1008886590141939808),(1079,7822338331537795268742),(1081,1108019114164265138),(1083,355825057190330382),(1085,1990881),(1087,252231819058159630),(1089,1135006073687965820),(1091,1094503917571219669),(1095,73753367381105228958548166),(1096,8191286724913870004363),(1097,8486322025257252274310),(1098,896312544523829383),(1099,122060556288147),(1102,1139544860908757149),(1178,12322934001327489499206),(1179,125359158403281),(1180,999912930287362190),(1181,2629919),(1182,8590467132),(1183,157788509052988),(1184,8191286726563405881489),(1185,102816283074587),(1186,1094503917638443206),(1187,4722803380417380696086),(1188,70375254491216),(1189,2891904),(1190,70375254458448),(1191,8855473062466563088465),(1192,1135041812513849533),(1193,3481959),(1194,1914086473058533414),(1195,129207381934287),(1196,1026940026280878283),(1197,68916963049800271264268430),(1198,96218408665131),(1199,70376328331344),(1200,1058448728514674830),(1201,9076626847213594812551),(1202,3506304),(1203,576491542320398358),(1204,8855139778499468304443),(1205,1107986675684237335),(1206,886439423818548630703670313030),(1207,1094477525801844870),(1208,11806492736650255753272),(1209,157233853964302),(1210,12322934001327489499150),(1211,139104596893867),(1212,995401079087431744),(1213,1139543212648366288),(1214,1026944424863858842),(1215,1139545961964126386),(1216,1139543212648317130),(1217,576496490458038286),(1218,8892344075504450134176),(1219,1108019664926736585),(1220,3514721),(1221,3481935),(1222,8892344075504450085024),(1223,1008911879848861720),(1224,2580767),(1225,1008911882130563130),(1226,1135030260057505857),(1227,1134987379708313724),(1228,508950193299996689),(1229,1026944424931369167),(1230,9335079445721628926112),(1231,3440768),(1232,1139536065151606984),(1233,16980345005),(1234,139102114128026),(1235,1026944424327389391),(1236,8301989711202151415872),(1237,2629943),(1238,2810167),(1239,1292563883072208918),(1240,16980418780),(1241,3449175),(1242,2810143),(1243,48383209455638),(1244,3383639),(1245,252231819058167830),(1246,10588949044705714552854),(1247,2810191),(1248,9076838516396282732694),(1249,139103523545288),(1250,2892119),(1251,8892389116999087431897),(1252,3416445),(1253,72543851211628798608523421),(1254,14315123807345938333762),(1255,16980418748),(1256,846779546028261515),(1257,56826413437437686706446470),(1258,139104530137272),(1259,106115422896301),(1260,1108019114365698226),(1261,1139516821147631770),(1262,846779546229497995),(1263,1062978718233223343),(1264,34758831188952051053969430),(1265,1139545961964257458),(1266,1094504467595583658),(1267,16510623951),(1268,3383631),(1269,1135035207524417638),(1270,138551418126448),(1271,139104530268376),(1272,2744607),(1273,1292577078822617102),(1274,9335151511563212128460),(1275,1135039057694302232),(1276,1044962120432017583),(1277,1040432130981970062),(1278,9076843046387410395305),(1279,1504246261309030417),(1280,1134992872366907451),(1281,8389140509),(1282,8929061886975671803965),(1283,1139516821147631786),(1284,9298212941231439749181),(1285,135804250398874),(1286,8634085096041432768608),(1287,7563885732483294199948),(1288,1035930179346415643),(1289,8590114830),(1290,16510656696),(1291,9076640358562769608851),(1292,594278926894212714844285698190),(1293,3481969),(1294,1139544311153000629),(1295,1139539913106604205),(1296,1135039063399211180),(1297,1080987070167130256),(1298,8523395675534191083655),(1299,1032509093829110908675204464682),(1300,3449203),(1301,8634076141075893010570),(1302,999912930018443345),(1303,1085494518957678798),(1304,102816753819802),(1305,1855553419583389752),(1306,2028448957264014187361744988487686),(1307,2028404384168011861222355525255174),(1308,977373487780929670),(1309,1630414672786972770),(1310,8191291231259122057351),(1311,8633913992245169733770),(1312,1085492868750647503),(1313,911162559152462534475478999119),(1314,16242229475),(1315,129207784136843),(1316,1058467972115906702),(1317,129207784038539),(1318,1139543212648317098),(1319,1139544862318485724),(1320,9335079444071958790344),(1321,999920077649698963),(1322,139104060407989),(1323,788221204657979531),(1324,11585073225236054728730),(1325,134706416476306),(1326,8892330556458223648903),(1327,15090724718074006716426),(1328,139102986403949),(1329,4722929468561154261034),(1330,1630433364417462346),(1331,132505110683753),(1332,1108019663047426201),(1333,108207937752590639482814534),(1334,3187019),(1335,1139544312226742453),(1336,9113718516837114306720),(1337,1085491220020134095),(1338,74659471328392705182220430),(1339,1139544860908855483),(1340,114852675792884724251983932),(1341,13577380167729594327120),(1342,3449191),(1343,125359426871496),(1344,7084252354570109820987),(1345,1026942225639637192),(1346,133056679387341),(1347,864795044787683484),(1348,125359426838732),(1349,611611296333134167924079714446),(1350,1094478076094881962),(1351,8634112159971199967296),(1352,8670987639222433071242),(1353,135254427238505),(1354,7084382990303103352984),(1355,76473634969699930108264661),(1356,135254427238569),(1357,1058442130840731787),(1358,1085491219147604166),(1359,1085492869623087313),(1360,9298267031714425143508),(1361,1094477526070542490),(1362,1013431976714641568),(1363,139104060407869),(1364,139104060383445),(1365,999920078119674058),(1366,138551351058529),(1367,119310837670022),(1368,1139546511719751837),(1369,8302034753246746378385),(1370,1094477526070509718),(1371,9076892583234264277146),(1372,869298094323531929),(1373,139104597319868),(1374,135256306548905),(1375,122059885224090),(1376,19193348121),(1377,1094498968359362743),(1378,9076626847213997441171),(1379,8302034753246612430993),(1380,70375254491224),(1381,1108012515953549478),(1382,270248416054059033),(1383,8634076146573720010956),(1384,252231819058135054),(1385,73148203350883731512639627),(1386,1441220604597829661),(1387,1139540462862180509),(1388,7505387856700126030729720984199195),(1389,13356005721448725102666),(1390,4722803380417381056534),(1391,869298094524833945),(1392,1108019113090277557),(1393,3473536),(1394,576522881959002192),(1395,134155989737656),(1396,1026944424662892697),(1397,134702725243050),(1398,4722803380417380696078),(1399,157234122432534),(1400,53331011780633),(1401,96218677321870),(1402,999913480378343563),(1403,576524531696156754),(1404,111225898279994892151955529),(1405,129207784259723),(1406,2744448),(1407,576504187979350030),(1408,8590147606),(1409,70374045958161),(1410,1108013066179059865),(1411,9076843046387410739406),(1412,13577312604388730871887),(1413,869294244623523993),(1414,76171255945347832521400536),(1415,3408000),(1416,576529479565672540),(1417,576529479565672508),(1418,9076843046387410649288),(1419,9597616150),(1420,70374650331158),(1421,576517383058481174),(1422,576529478290440221),(1423,1108019114164265170),(1424,38690238400125902631952440),(1425,869297544769020057),(1426,1990878),(1427,9076897095081235513553),(1428,1012672734756945604285477224482),(1429,3514711),(1430,8302034751047790174353),(1431,1139540462862344349),(1432,1504317179809054790),(1433,125358889861273),(1434,28723388481),(1435,576493191252230170),(1436,134156727763122),(1437,869297544366366874),(1438,999913480378728583),(1439,127008090022057),(1440,1108019663248744601),(1441,19193585690),(1442,9335151512112900833489),(1443,67103057766469779151585335),(1444,1013416031648415897),(1445,12322934004627232383050),(1446,1067476821644869837),(1447,2015457),(1448,8486502187386772472008),(1449,135255501242537),(1450,1950091627960025114),(1451,16309346529),(1452,2015439),(1453,2028448958170856148560897942634506),(1454,1107986124989841558),(1455,1108004269884637365),(1456,132506990731472),(1457,9076748444953826705555),(1458,127008761381033),(1459,1103484725191131290),(1460,134156593717464),(1461,9076843046387410460841),(1462,1108019114164019381),(1463,170428060852274),(1464,9335137989768072790221),(1465,1108019113090310325),(1466,16309346526),(1467,135256105222313),(1468,157235464585233),(1469,1107986675685277831),(1470,134705946730703),(1471,1108019663248826551),(1472,1585320401054597185),(1473,579424855348621282471648526536),(1474,9076838516946373910663),(1475,1013431975707648145),(1476,8590467128),(1477,7121294492848293650486),(1478,12507189738243388162054),(1479,9113587888805199011974),(1480,76473413581748347780825288),(1481,1085496717980573866),(1482,30790016974862),(1483,247605539200120032794440384522),(1484,48383209447438),(1485,19193585678),(1486,1139540462862344379),(1487,576529479364337744),(1488,1486230763086635051),(1489,396360202615726097),(1490,133055135768755),(1491,1892574),(1492,609139950242958855489034240204),(1493,111230510447942461811466320),(1494,9335079444072160002202),(1495,9298240006267967611082),(1496,1108019114164052149),(1497,9298240006267967496396),(1498,1089993170379989197),(1499,1666466560019808338),(1500,15503966391),(1501,157235464552465),(1502,103366643761299),(1503,999913480378237003),(1504,70374045990929),(1505,76171403523809519383281865),(1506,1441222257891876923),(1507,1139540463399305416),(1508,123709823844512),(1509,544755278406032920444406988938),(1510,8590139406),(1511,15090724718074006839310),(1512,134702725243034),(1513,122060555313227),(1514,846851940368483134197918646294),(1515,56831271429371022594806211699009929250),(1516,19194404919),(1517,940908786764365277938059804729),(1518,70377133318203),(1519,891425031278863905493223071816),(1520,103366642786331),(1521,19194405007),(1522,175934545068097),(1523,111230252301609621911380076),(1524,1103485275349622938),(1525,9335079444071958773914),(1526,1094496768799236243),(1527,8412715207792929251482),(1528,12619077197076688879623),(1529,1094504467595583690),(1530,9335160520411197120690),(1531,1504253408134668358),(1532,8296332496021207130562548075782162),(1533,12619095225769453584454),(1534,1103514961828012178),(1535,1026942225639629000),(1536,1067481768373346442),(1537,1108012515215065193),(1538,13577380161131182161997),(1539,8412715210541842514062),(1540,576522881220673615),(1541,896344759033901351275193958474),(1542,1000363754735977369684345946182),(1543,132506923581645),(1544,68915893012521213693763723),(1545,100957481266335730660638790),(1546,13318999609771288756258),(1547,1085495067505434827),(1548,9335156015712461103312),(1549,123615579938415747535069190),(1550,1108019114163978387),(1551,1108012517094400166),(1552,1139516821147566234),(1553,9298023808193931870364),(1554,12987084357369814777885),(1555,98416425255046),(1556,74357904041848494076903570),(1557,8929066404872709161106),(1558,4722803382616403951638),(1559,1139543212648243401),(1560,1089993170380030154),(1561,73146911988719982226849931),(1562,72846193360510996046315680),(1563,1108013067185963079),(1564,864786797443743888),(1565,157235464577041),(1566,1540287703315791951),(1567,9298244509316631068873),(1568,76171219020332837369405644),(1569,927843788289327131),(1570,9076838516946374090902),(1571,111225898334040836526432333),(1572,788210208669253766),(1573,1666447868389384242),(1574,8929291606847666159821),(1575,1441222253865295901),(1576,9335137998015148269772),(1577,70730351792729715171868810),(1578,73148646162831638923952332),(1579,1094477526137757862),(1580,129207784562858),(1581,1441253594174595132),(1582,125359158263965),(1583,55497419007051623021921723318199173186),(1584,1878064824006098994),(1585,1094477525197996179),(1586,245127845437653925773738852358),(1587,74357498236005666428141736),(1588,74357866968201516813566098),(1589,135256306286681),(1590,175934276632641),(1591,1139545961225707701),(1592,119310837670039),(1593,74357940890289100081602712),(1594,188024206442515),(1595,7969822195092963901588),(1596,1108012517093924999),(1597,8929305058264664907793),(1598,8929224047354489028754),(1599,9076838540034977226887),(1600,133055739748498),(1601,133605159788725),(1602,1108018014988288166),(1603,564568668182836511250916311197),(1604,1139544862049927341),(1605,76472970819354883369066656),(1606,157233853972505),(1607,130307027779789),(1608,1094478076094898330),(1609,128108541304966),(1610,126458401448070),(1611,16616688715103144019930474951534026758),(1612,13651113095330943262770),(1613,132506990543049),(1614,1139544312159944886),(1615,129207784546474),(1616,11031450212346624032774),(1617,13577380161131920351249),(1618,15772115115),(1619,1080966175620202523),(1620,8264843975289668640829),(1621,1008892084880891931),(1622,4868332964280543353680240044605467),(1623,1135039056150757441),(1624,1089967324742025232),(1625,8929034874177625145458),(1626,1026926829993582727),(1627,8412584591307698462866),(1628,842269349062525062),(1629,864790096045736000),(1630,9076622340865188372615),(1631,102816283992218),(1632,999910179964403859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2661c6630b21 0x15642c84cc5983e 0x33261cb88d4998f 0xc42665c5590b15) (w 0xd1c3ce4ccd852a 0x3226644869a999f 0x334611581f1147d 0x334e0f885ed0b89)) (q (w 0x33560f682190629 0x23e2666c28d1999 0x8aa66bc4390892 0xa341614cd9837e) (w 0x3376323869c99b7 0x22b266fc3971149 0xce41b84ce18aa2 0x339620385fa99c7))) (q (q (w 0x339e34f869d03f6 0x2c52674c1fb0b95 0x33ae2b583830ada 0x1a7a202c4050a91) (w 0x2b6a672c69d19ca 0x119c1c54ced8f52 0x270c3504cef88c2 0x33ce0f88b9299e3)) (q (w 0x19bc33883c70fc5 0x12841c087e48fc7 0x11ca3f2c7e30cae 0xc4a238c47106fe) (w 0xa4c14e8aeb00be 0x33d621b853488e7 0x1a7267bc0610275 0x151267cc6530686)))) (q (q (q (w 0xb842434cfb953e 0x33fe3288cfa99fb 0xe2a680c5e50d39 0x4d4276446988d2) (w 0x1e6e3cd85789a07 0x2b92682c4030b85 0x2512572c6ab0b9e 0x162a683c3c7077e)) (q (w 0xf742124d098b46 0x2ab44ca88ce9a17 0x147c1ab86a2932b 0x343616e82bc955b) (w 0x25562a8895515c5 0x8aa687c2dd090d 0x33413e41ef83de 0x8aa688c2930c5e))) (q (q (w 0xe142374d13856e 0x130c411446f8702 0x345e14982bc9a2b 0x241468cc4c31059) (w 0x20c426189089a37 0xaf4062827c9a3b 0x2ba44c64d1f8582 0x196431d4d2186fe)) (q (w 0x34961778b489a47 0x19b2693c4bb0ce9 0x15c41c4856d09aa 0x7e46134d298706) (w 0xdc2695c313062a 0x2baa696c2ef067a 0x13d45d54d2f83f6 0x10dc4524d318f76))))) (q (q (q (q (w 0x14244be4d339162 0x34de06f811e9a6b 0x344127863d0541 0x27240a283010d1a) (w 0x34619586eb0e66 0xa861bf838509a9 0x157a2aec56b0ab9 0x129434b455f843a)) (q (w 0x31be32e8c6e8d2f 0x2c2a302c65b0c09 0xe45c74b0b82da 0x278e32c89e28073) (w 0x2b825c7c16d1a59 0x1abc5e24ae18cba 0x29ee3558a7a978b 0x326a3ebc0110fad))) (q (q (w 0x1aac53c4d2d88aa 0x2dfe32e8b7e94f3 0x2f0a3dcc56b0f71 0x6346324bc38706) (w 0x33d63588cf498cb 0x2a5a590c6ad1641 0x1ac45214a978712 0x1fa626187e89487)) (q (w 0x2a2a364c6b30d91 0x6240f44a8b893e 0x2eb61c48bac83d3 0x2ab23f1ca150fc5) (w 0xdfc4314aad834e 0xdee358837a90c7 0x103a603c529180d 0x197c5d4440f898e)))) (q (q (q (w 0x40c00481049753 0x41632c8bb08207 0x311a57cc6b115f1 0x24dc5454bb18d56) (w 0x30ce0068c329517 0x3aa431c52910c5 0x1abc5ee40eb8a52 0x298e3578a6297bb)) (q (w 0x17ea207c525081d 0x1b4c0434c47842e 0x22fc42e4d398d7a 0x34ee0df8c6890bb) (w 0x34f600380090275 0x15ea69fc4f509d9 0xf746034d418aa2 0x23f421c88109a87))) (q (q (w 0x1fcc21c88409a8b 0x23f41cb89269a8f 0x19740e087e29a93 0x353603186b89a97) (w 0x353e32e8d4b0581 0x16626a8c529084d 0x10ec4774c15982a 0x25451e4d539006)) (q (w 0x19bc14982be9aab 0x198c6224d578cba 0x35661ee8938988b 0x356e2e28c9f0bfd) (w 0x3c6aec0111891 0x32d61168233196a 0x13ba662ccc50b21 0x11dc0674d5f8a4a)))))) (q (q (q (q (q (w 0x358e06183129ac3 0x1a823edc7db0625 0x141c3504d658be6 0x35a619b81969acf) (w 0x6526b5c1fb0b89 0x15ac005800f0022 0x16d40f183109adb 0x35c613187d69adf)) (q (w 0x23ea6b9c011031d 0x2e5a6bac80f0876 0x33041894d778416 0x14a42794cc1826e) (w 0x34c06a8c969af3 0x1b0a069c147028a 0x13ba06ac1250246 0xd146b84d7b826a))) (q (q (w 0x8aa6bec317062a 0xd415f4d7f811a 0xafa6c0c27118ae 0x360e01a81bb1ae2) (w 0xc6018802f0581 0x36161e283c30ce9 0x195a059c0b30c4d 0xc42313c27104c6)) (q (w 0x30c18b4d878432 0x362e13783109b13 0x17126c6ca4b12c1 0x13ca6c7cd5b043a) (w 0x70415e4d91879e 0x34fa6cac6631b27 0x6f46b84d3f88ee 0x365e33182bf0582)))) (q (q (q (w 0x343a6ccc1bd1989 0x1fc33a4d9b8116 0xbb432d85a315ce 0x151c0ed81529b3b) (w 0x14fc33b415382f6 0x9641564d9f8d2e 0x33340ec8d6c9b43 0xb641708d6c9b47)) (q (w 0x369e1a183129b4b 0x205a6d4c5290751 0x2c414800f0022 0x2c3c848179052) (w 0x36ae4898011001e 0x1a9c16f81b70581 0x36be0f68bbc9b5b 0x36c6008800b0321))) (q (q (w 0x44007800b10cd 0x99415e4db391e6 0x36de11d80009b6b 0x36e63128a290ded) (w 0x36ee32c86470cdd 0x21aa6decb330ced 0x36fe00780110016 0x206a6e0c0ef1039)) (q (w 0x4a6e1c0fb01de 0x24046df4dc5801e 0x4400587549b7f 0x32ca3aac90f001e) (w 0xf3c2db490f8022 0x3ec44f4cb38b9a 0x37263558ae29b8f 0x32326e5c0fb055d))))) (q (q (q (q (w 0x8646d14dcd824e 0x374616583629b9f 0xbfc180805103d5 0x73414481969ba7) (w 0x194c4ca4dd58ad2 0x364e3538d929baf 0xa742398d63031d 0xa6415e82bf006a)) (q (w 0x19b26b1c2930d4e 0x36ca6ecc5710ada 0x106a6edc2e905e2 0x14a46854ddd872e) (w 0x377e27b87489a17 0x16da594c32d1651 0x13dc3a94de183c6 0x13ec6ef4de389f6))) (q (q (w 0x379630e8d1e9bbf 0x361a6f3c2690625 0x23c5124d8783f2 0x289603b8bbe811f) (w 0x225a5dfc7ad0b69 0x1b0c6f14de987ba 0x319e0e98c669bd7 0x2cf26f6c095147d)) (q (w 0x4ac35b4def87ba 0x37ce2ce8ae69be3 0x34226fac4d10ce1 0x2efc6e44df78372) (w 0x2d543524df98b9e 0x179c1ed85c696ab 0x37f622688629bf7 0x37fe0bd8ae914e1)))) (q (q (q (w 0x19c2700c17506e1 0x1ada701c64b05ce 0x11345744e0581ee 0x6c1db8a349c0f) (w 0xfc402484950156 0x58c29985350d1a 0x1f740a3814502ca 0x1cc437786cb1312)) (q (w 0x49c27f83010e6e 0x41a024c6ad0656 0x14942a240ab81b6 0xfc64d38544828f) (w 0x19d224ac48d0c89 0x49c18046ef9666 0xa3c149869e8e63 0x382e29284ec9c13))) (q (q (w 0x151a706ccef0a99 0x33ba707cc35098e 0x38462a385490992 0x19b2709c6470d3d) (w 0xb945a44e158d26 0x2d261a6862a85cb 0x166a70bc73314b1 0x166e2bd857f076a)) (q (w 0x1afc6f8c1291be1 0x38160798e049c33 0xdc24c2c5271309 0x2a244c64e1b85ce) (w 0x387e544854a9c3b 0x15242a5851b1511 0x388e3288a409c43 0x125631284950c51))))))) (q (q (q (q (q (q (w 0x3272712c7d30aa6 0x1e547124c9d8ab2 0x2ace0be8ab29c4b 0x1fba713c9a10a8d) (w 0x15646624e298d6a 0x38b60f885c69c57 0x171a5b6c65d16d9 0x11a2717c213043a)) (q (w 0x10cc20a446988c6 0x1d743a983d70722 0x1f8c14987e48723 0xa6414a869c87af) (w 0x36ec1e381fe9c63 0xa3c6724e3393aa 0x2daa71ac1a50ca6 0x46a5b5c66303be))) (q (q (w 0x99c5fa4e37807e 0x15f25fac6630ab2 0xfac2f14e39835a 0x38f606f81589c77) (w 0xb8c2d084d3090d 0x2c3c3d485b89c7f 0xaf2721c5511c83 0x1512722c28f052a)) (q (w 0x6dc68f4e4795d2 0x289651285b69c93 0x2682725ca890a8d 0x5e47084e4d88ce) (w 0x393e02e8e2e9c23 0x2e6a130c71704c1 0x1a9c4b147178102 0x3c0c782c292c7)))) (q (q (q (w 0x1a9c6b880110016 0xc5c10a835c9ca3 0x1b9c0964e538626 0x169c45846e78d7a) (w 0xddc25c4e558fd6 0x2d41304e5786e6 0xb241b342618316 0x26ee07d89ba9cb3)) (q (w 0x171a72dc09315e5 0xb1c35f45ef8bde 0x20c04286e69cbb 0xc5461183169cbf) (w 0x7ec6bf4c2383f6 0x16a62d486749aff 0xe3c260843315b9 0x398604a822a95bb))) (q (q (w 0x398e456859d1161 0x2032022c3cb0089 0xf2e66b8801086e 0x163a239c473001d) (w 0x1aac4834cd78b46 0x399e261881e9ccb 0x127c734c3c709a9 0x2dea735c6710cde)) (q (w 0x3c6d84b7b8d4e 0x194c17486709b63 0x3762737c6a71cdb 0x17944054e718d4e) (w 0xb5c7284e73901a 0x39d635382bf05be 0x243a3edc7db0621 0x84c18a490f9236))))) (q (q (q (q (w 0xd1c6b24e77868e 0x300273cc4db1acb 0xaf2600c0630b7e 0x2c0078e7b831e) (w 0x213419989309cfb 0x1ece35b87b29cff 0xc5a5f4c34117d1 0x1d4a740c7d71b62)) (q (w 0x39d2741c4fd09f2 0x6f468f4e759ae2 0x3a1e2ce86749d0b 0x56a5f4cbe90ce1) (w 0x35c46d3406d80da 0x2ca46f14e89801e 0x2c0088dc49d17 0x25fe353897e9b8b))) (q (q (w 0x3a061a183471d01 0x1b2746c2930fad 0x169c33a406d86ae 0xd5c29085f69d1f) (w 0x27540eb8d1e8a43 0x39f22fbc6a7090e 0x39ea73ec6a70fae 0x4cc0988e7b8326)) (q (w 0x15646cc4e918d4e 0x189c3384d998d4e 0x3a4e12c88548c4f 0x3a3e35382f11d1d) (w 0x3a56174864b0ce1 0x23e274bc3970afd 0x19c274cc8f70b9e 0x443c64e9b853a)))) (q (q (q (w 0x4623c6c00f0016 0x1e0274ec4cb01c2 0x3a7e007800b0022 0x87e1ad821f02ad) (w 0xb4a1adc2210b89 0x27c45cd47298e52 0x3a8e325866e9d43 0x28d2752c47709e1)) (q (w 0x13643504ea788f2 0x3aae2f88b609d53 0x592756c2131b61 0xd346724eaf824e) (w 0xa7431a4eb1834a 0x24c2759c6a7051e 0x2ae275ac6b10d5a 0x4473e4ab98672))) (q (q (w 0x3ade65188c49cfb 0x182a70bce170de9 0x3f40c7460b8b26 0x1a9c15f82bd16f6) (w 0x6943278ce496f7 0x3aee735869e9d73 0x248a74fc9171d3d 0xb640104ebd872e)) (q (w 0x3b066d88a069d7f 0x2fca403c8071b89 0x2b0239ac735042e 0x23f25f9c8231886) (w 0x21326e2c84109fe 0x20ca761c93109fe 0xec0854ec58986 0x3b1e261882a8077)))))) (q (q (q (q (q (w 0x278a764ce9911f9 0x2eb45d24ecb8fae 0x4d42898d030626 0x86e10d815c974b) (w 0xd3c6084ecd869e 0x3b3e09984ea9823 0x203a768c4a50cad 0x3a12769c8fb0872)) (q (w 0x35ca742c1a10cc6 0x1f8a6b9c00f0016 0x3f45624ed58c8e 0x28543f28d1e958b) (w 0x15443a14ed78cba 0x3b6e2e78b109db3 0x342633181bd1a11 0x1e3276ec1910b95))) (q (q (w 0xf7c73d478d908e 0x351427f8d469dbf 0x20ba770cac9129a 0x130c40e4ee38986) (w 0x3b9e26188129dcb 0x3752686c65d1a19 0x14a45244dd5830e 0x3ba63598ca29493)) (q (w 0x11ca559c5271565 0xb646ab44738ae2 0x36760d08d9c9aaf 0x30520a9c2eb02a5) (w 0x6245cb4c158aca 0x35de0c48d76972f 0x3b522fbc2e10bed 0x1ac41d34ed58cb2)))) (q (q (q (w 0x95e0c58256874f 0x366a348c6ad0d21 0xd245d24d9b85ba 0x3bae26f8314974b) (w 0xf5a3f2ca150fc9 0x197c31943d7942a 0x19846c04eed8ab2 0x2dce32c8b729b03)) (q (w 0x17da690c3831a41 0x1aac5cf45f78342 0x3bbe21c8ddc973f 0x121424c838518a5) (w 0x64c18b44999456 0x3bc610b8db098a7 0x2412760c7d71d81 0x3bc5774ef38b9e))) (q (q (w 0x3bde4c58ddc9deb 0x3be619d8339121d 0x36fa3f6c33d0fd9 0x2ba42a54efb8696) (w 0x151c2648c349dfb 0x30d621d8ddc8993 0x3c008818f1989 0x141c4d84eff8016)) (q (w 0x3c0e11980009e03 0x2b02782c26f0325 0x2e8a783c82f194e 0x204441988fd1a92) (w 0x20ac77a88489747 0x111c3a44f099182 0x2e5e02a8b96888f 0x111a700c34b1c01))))) (q (q (q (q (w 0x68472444478882 0x3c2e19587309c93 0x21424ccc1271331 0x2c02786c8c91d5e) (w 0x6b451f4f0f8242 0x3c4e57788489e23 0xd4c2a4855f0d41 0x8941884f158a3a)) (q (w 0x7b46d84f17857a 0x3c5e6b88f169e33 0x9bc78dc263196d 0xc541a38e889e3b) (w 0x3c7c0f98e889e3f 0xc4c137819083e7 0x5ac0364e89862a 0x2bee0fe8afa80db))) (q (q (w 0x55278fc3191279 0x9bc18b4f2182d6 0x144c2764f2383f6 0x46451c81149e4b) (w 0x19841398c1c9473 0x62c0c68628983b 0x16e031805a9e4f 0x314e79181fb18a5)) (q (w 0x3a22791c23d101d 0x3b6446b46838d06 0x2d8e0668b629d13 0x3a2646a8e8911b5) (w 0x108276cccc91199 0x13fc41f4f299482 0x2f744304f2b91ba 0xf642754f2d932e)))) (q (q (q (w 0x3cc611887d69e5f 0x28fa753c47b1d4d 0xf645444f33805e 0x3c560ba8f149e6b) (w 0x2aea79bc14b1575 0xf742e58bb30616 0x37b60df8dec9e73 0x3c6611581d91e31)) (q (w 0x2b4e006813915a5 0x313279dc0430799 0x15bc30d4c4d870a 0x2bd42774f3d8ada) (w 0x2dac7424f3f87be 0x3d0665285c49d0b 0x10e1e681db0085 0x18d20edc33314f1))) (q (q (w 0x19643388abd152a 0x1fec77488b09e87 0x3cf46204f45914a 0x3d260ed88b09e8f) (w 0x1e727a5c1f91125 0xfe41f14f4d8cb2 0x3d4648b838a9e9f 0x15c42b682f30ced)) (q (w 0x1fca7a9c1a90346 0x2044084f558102 0x3d661a58e1a9eaf 0x2de27adc64b16d1) (w 0x33f27aec4390e3e 0x119c2a54f5f8b4e 0x1aac35788d89ec3 0x3d960ba8e209ec7)))))))) (q (q (q (q (q (q (q (w 0x241a7b3c2ed1531 0x8cc6b64ef39de6 0x2cb27b4cb0b045a 0x26bc0b14b2d88ce) (w 0x1ac435a88d8935f 0x3db64c883049ed7 0x23627b0c17d1ec1 0x7b43eb496992d2)) (q (w 0x3dbe18a831304d6 0x242a7b8c1b919ad 0x32bc46e4ef39de6 0x39944854caf9ec6) (w 0x35b47654e659d6a 0x3b2e2d3861a9d6b 0x39446b88ccd057d 0x39440db8b5c9ca3))) (q (q (w 0x11cc19a800e96bb 0xcd40ee8cfc866b 0x64c017822a866b 0x3362239c26f056e) (w 0x8644e84cd9805e 0xba40bf898c9ca3 0x243c33686770d4e 0x17cc349823d046e)) (q (w 0x13342328c9b0b4a 0x246c6db89a10a3a 0x1ac46db892e9ec7 0x3dd65b88a889ee7) (w 0x226a7b1cf631135 0x24cc35788db0476 0x13345398f631eef 0x3dee48d8a7e9ef3)))) (q (q (q (w 0x11645448669182d 0x19a47bd8a728cd3 0x246c32d8f7916a2 0x2e62334c4590a4e) (w 0x305e212838d00ee 0x116429383fd0842 0x3de45b088629ef3 0x2a2425d84d11062)) (q (w 0x11647bd891b14e6 0x2f0c70a8a729ef3 0x3de42668c9b0b4a 0x243a334c4590cd2) (w 0x19b433a865303b2 0x8747b185450d4e 0x3d8e2668c9b0b4a 0x19c434f8295121d))) (q (q (w 0x17cc1c58651157a 0x243a7bcc91b0be2 0x1a6c2d38219053a 0x1a9c7bc861b0d42) (w 0x3dee48d89a10a8a 0x3dea4dbc0ef136d 0x246c7b189a11eea 0x3d644874f639eee)) (q (w 0x1a6a11fc245047e 0x1abc49986511ef2 0x151c353823f11b6 0x246c3a88a9f098e) (w 0xd54487423f88ca 0x2af45938aad0d46 0x22cc7508ddc848b 0x2da449282450cba))))) (q (q (q (q (w 0x1abc04089330ca2 0x1d4411f817511b6 0x1194215866911f6 0x2a7c263846b101e) (w 0x11dc567423f9236 0x9163b089b30972 0x377403b8f190001 0xbc441880f1048a)) (q (w 0xa54487835903aa 0xe5c30985f30cee 0x197434d869f1166 0x10ac47d891b0d4e) (w 0x2da44928db7149e 0x914593869a848b 0x119433489a10ca2 0x246c54f84c708be))) (q (q (w 0x2d7a11fcf63047e 0x8fc7bb424585ce 0x19a64d88756847f 0x352449387bf0965) (w 0x1f3479e8f348d47 0x22823abc52508b2 0x20ca3dfc8b50d5e 0x2352556c81f0d5e)) (q (w 0x234a593c9270d5e 0x33ea48fc91f0d5e 0x261c3344b5f8a4a 0x2750c6590c8e) (w 0x1e6c20e4f598462 0x1abc466479b872e 0xb8c5564f6391fa 0x3dde07d80ef0f7e)))) (q (q (q (w 0x8fe2928b25047d 0x12e27bcc6af1259 0xeb479d4f7b936a 0x3cee3578810875b) (w 0x3df601980270799 0x59a701c6591c05 0x15127bfcddd13e2 0x271c33b4f8194fe)) (q (w 0x3a7c3558882938f 0x3e1617682e71f07 0x24946ba80811efd 0x3dfe407892f11f6) (w 0x325c2238079013d 0x11ec3e887d30d86 0x1b5c314849508f2 0x1bd437c80150f86))) (q (q (w 0x26ec5608997059a 0x23b444081210272 0x1f1424a47d1923a 0x35453a87d3079e) (w 0x1bd45dd8ac111fa 0x78c1138015144e 0x1f446198315132e 0x2204499824f04d2)) (q (w 0x1f1613f88b511da 0x15e41c684291a91 0x16e42da83cf0c06 0x1bd437b87a914fa) (w 0x4840f182271582 0x15443e283130622 0x363a301c9271266 0x180c49687c583f6)))))) (q (q (q (q (q (w 0x27b442888331022 0x370c0be81751106 0x8cc116836d02f6 0x194c6d8879c8c07) (w 0x36dc30189cf1576 0x21ec119822d06da 0x180e354865b0aba 0x189433e867b01a5)) (q (w 0x1bd400a86eb0f86 0x2b040c98551059a 0x48409c89291376 0x2ef418a8d8f049e) (w 0x23a443c86790622 0x1ec233dc6ab122a 0x16e419b85d70422 0x1b0464b83cf032e))) (q (q (w 0x12c09182cd14ea 0x2b040b382ad11f2 0x5437a871d1776 0x9a41868193144e) (w 0x24544748879049e 0x8460f1827f0d56 0x34c0d782cd135d 0x1ea42da867f0d02)) (q (w 0x312437a80150dd6 0xc4c09081371582 0x7e449485510422 0x19ec0f1822703f6) (w 0x20bc4068e9f1246 0x213447489151162 0x180c355892f10f2 0x5d4354855d0cb6)))) (q (q (q (w 0x5ec6e18db702fa 0x21ec119822d06da 0x83c60a40d38a4a 0x260a108c60f0c1a) (w 0xa6417946038102 0x19ee1c6841a85e7 0x19c233ec45f1d55 0x59233fc2d91a2e)) (q (w 0x1a060938c4f1276 0x1e0c3dd8c050a69 0xccc427471d887a 0x88c0ae47d19266) (w 0x26be09a8d7c932f 0x37ca513c1d91c91 0x155253ac2d91a2e 0x301621185910b82))) (q (q (w 0x3056003800d0201 0x28d2627c42311f5 0x2da2245c48b016e 0x8745b04a358ca2) (w 0x345e3508932992f 0x13d418c85cd0d0e 0x43405681629afb 0x8e444d40ad81d2)) (q (w 0x7ec57940e9901e 0x3aae574854c821b 0x3e1e1e183bf1031 0x301611382251809) (w 0x3e2625d8e6f1a39 0x6dc15e84730581 0x864754447383f6 0x233a754c5ed1c5e))))) (q (q (q (q (w 0x6fc4b04e679cce 0x398404981929f17 0x36261378d889f1b 0x361a7c7ccd90201) (w 0x28aa6c3ce510566 0x8aa7c8c137018e 0x7e415b8d711c9e 0x6fc137818e9c9f)) (q (w 0x330a7c9c2c1057e 0x24d446c4f958382 0x3e666f98f6a9f2f 0x7647cdcf591975) (w 0x234c3538cf11b0a 0x3e6a7cec69d0ca6 0x3dac7ce861b0b4e 0x265434e8653119e))) (q (q (w 0x295449b86709f37 0x3e76353829d052a 0x3dac7cfc2370001 0x270c34d4fa1919e) (w 0x3e9610c8f9a9f47 0x3e747d28fa11975 0x3e867cd88d3132a 0x169c65d89c314a9)) (q (w 0x3e8430d8c9b0432 0x234c4678f6b1f36 0x24047d14f9b932a 0x1acc4838c9b132a) (w 0x36fa7d0cf9b0d6a 0x169c7d086531eb2 0x1acc48389950c36 0x241a7d0cf9b0d6a)))) (q (q (q (w 0x3e6c35a86b31eb2 0x375c7ce869c9f47 0x3e6c35a8901132a 0x3e7c4834f9d9f42) (w 0x36fa7d0c6b50d66 0x1ad47ce8fa11f46 0x39b46df4f9b9f36 0x3e763538b331d1e)) (q (w 0x16947d0c9c30d3d 0x1a9c338866d052a 0x96409389ba9f47 0x18dc4c989091f4b) (w 0x136c26b88430626 0xb6434f88a70a26 0x1a9c1628295051a 0x26da7d3cdd7132a))) (q (q (w 0xe5c1aa89931956 0x39ac481869f0b76 0x3e8c25d8fa71be6 0x3e7441286a71bae) (w 0x1acc48385f30be2 0x233c4ca8f9b0ade 0x32ac7cf8dbe9957 0x233c35989070be6)) (q (w 0x23ba655c9951f36 0x32ae6558f9d8a52 0x236a7d1c2591375 0xc4c31b88b71f4a) (w 0x144c26d84d7107e 0x1a7c65586b50d4e 0x228414682c5132a 0xa5465586b505b2))))))) (q (q (q (q (q (q (w 0x49c5784fa79bae 0x22dc41f85291db2 0x39ac34f85bb06aa 0x19c47cc8b33103e) (w 0x15bc3538dd71f4e 0x26547cd8f6b0be2 0x3322578ccab0d6a 0x3326353838d0b12)) (q (w 0x2e6404082470ffd 0x169c2f285551992 0x26542f98af11976 0x23342618f6b1f36) (w 0x332665586b50a52 0x169c66481d91b75 0x26542f98af11976 0x32ac35a8f6b1f36))) (q (q (w 0x3e665998e8e9993 0x32ec7cc8cc9103d 0x1ad42f985f115e2 0x3e6c2b78cab1ed6) (w 0xa5434f4af1932a 0x32ae35386530ce2 0x332640f82e31141 0x26d625c89b51775)) (q (w 0x2a72578c52515e1 0x2bc479a8a9d982e 0x247c544845f0976 0x26542688aad195e) (w 0x3e6e30e840e982f 0x2654657891f047e 0x1343d985e29f4f 0x2fc42d985b9041a)))) (q (q (q (w 0x1e643b28b2b0f52 0x15e43cd847b0f3e 0x154430d85930d46 0x12ec300823f125a) (w 0x3d8c476888107ca 0x2d846a48927079e 0x2a2422f8fa707fa 0x305c4ca8caf123e)) (q (w 0x2a2411f861d150a 0x178e4ca8caf123e 0x1a8e22f83d91539 0x204444823d0ffd) (w 0x1abc5b08ed91732 0x117c3518f630bc6 0x247c54484d1155a 0x2bc44ca8caf0976))) (q (q (w 0x29fc11f861d189a 0x247c5448af1099a 0x271a2f1c995195e 0x1a8e0d081d91da2) (w 0x172c05182271871 0x17f435183dd1a16 0x2c345228459130a 0x18742f1891f14e6)) (q (w 0x1e664ca8caf047e 0x29fa3cdc2010f7d 0x29cc3cc87b38b4a 0x178c4ca8caf123e) (w 0x22dc35788c88f33 0x2a7632e8b40930b 0x2ab60068a4718f9 0xba43e1825f138d))))) (q (q (q (q (w 0x11dc25c817f0ee6 0x3d8c5868b27072e 0x1efc07d85a50f32 0x247c53f8bc30cba) (w 0x32bc11f861d0a8a 0x265457885e30a96 0x1cdc3658b4284bf 0x97c2798121060a)) (q (w 0x3bc45568a91047a 0x2c3452285cb03c6 0x16943518c9b0a06 0x19743df898504b2) (w 0x151448f8a7f1786 0x265411f861d15e2 0xf3212fccaf0bc6 0xe60e4802b0072))) (q (q (w 0x8ac4b085bf04bd 0x197435180390002 0x29fc5e185a51936 0x247c5788545161a) (w 0x178c4ca823f0c3a 0x2bc42a28509195e 0x235a12fc5e3132a 0x1ecc2fe43cd9ef2)) (q (w 0x265448f8af10a8a 0x2622dfccaf0bc6 0x292c2d28f7d0146 0x29142df825f14fe) (w 0x2bc42a58545161a 0x32bc11f861d123e 0x28e3cc85e3132a 0x2654232891f14fd)))) (q (q (q (w 0x3ddc243425f995e 0x26cc25c80fb0f7e 0x2c9c1cb8ddd0ec2 0x1dc21587991ec6) (w 0x3d646b645bf8bc6 0x106c1c6858f03aa 0x153c31187c71316 0x18f432a8675162a)) (q (w 0x8fc2df8b690cb6 0x10ac3cc8f630bc6 0x32bc0518a9f08ca 0x16fe03b8995123e) (w 0x13b41e781210ec5 0x97c2df847709d2 0x10ac3cc8f6315e2 0x21da12fc0770146))) (q (q (w 0x1e6a2dfc0770242 0x13b423b84b901f6 0x29fc2e183cf0b7e 0x184c48f846515e2) (w 0x265411f861d148a 0x1dc6ee87611366 0x2c9c1cb80a30856 0x3d8c657825f0b3a)) (q (w 0x119453f425f8f32 0x265448f8caf0146 0x262c5958bd48b7f 0x271a351c7210e46) (w 0x8dc30c8db10caa 0x6b40008cf30456 0x1a8c6d082b1058a 0x10ac3cc8f6304b2)))))) (q (q (q (q (q (w 0x97c48f80a3153e 0x8fc30e8ba7148a 0x19743df80fb195e 0x265457885bf0d52) (w 0x10544f88b4284bf 0x13a427683cf0242 0xf3c42980008e43 0x10ac3cc8f63082a)) (q (w 0x11dc3904737995e 0x1cdc3b089b30972 0x1efc07d825f130a 0x1e647b186a90cba) (w 0x2bc42df80a30856 0x16fe79d87fe84bf 0xe5c5938af1174d 0x97e3cc8f6304be))) (q (q (w 0x1cde007800b1ab9 0x1d944ff47618462 0xe5c2a885790f3e 0x8fc2c9859d164e) (w 0x16fc21587991ec6 0x265465780a308d6 0x26d21e6c25f079a 0x19b432e87bf01f6)) (q (w 0x29fc56784770936 0x1e647b185e315e2 0x247c54f846508be 0x32bc051846b0b7e) (w 0x11ae1e6825f132a 0xe5c593865b1629 0x97c2aa83cd08d6 0x8fc30e80a308ca)))) (q (q (q (w 0x1e647b18995195e 0x97e57886a88147 0xf3604089f31775 0x11ae65d86b51b7d) (w 0x16942f9866d1bae 0x233a2dfc0a31a5a 0x178e7b589070d66 0x6a40d181a708d5)) (q (w 0x1a741a3846a8ec7 0x3d423ccc0a319f2 0x1e6e2f189a90d66 0xa5455e82151b61) (w 0x24c6a6479f8ce2 0x80e1018207000e 0x23523d9c5a70f31 0x236a3dfc9030d6a))) (q (q (w 0x36c23e3c92f0d66 0x932429c2f105d2 0x11643b148778342 0x1ad446b491f9e7a) (w 0x3e8c4504985920a 0x3e8c453499591b6 0x26564ca86b51212 0x11aa4d4cccd0f39)) (q (w 0x24224dac219052a 0x22824e3c5510d6a 0x11aa4f9c8a70d6a 0x194c34985451f3e) (w 0x2bc42f986150cee 0x1acc65d49ff8146 0x191c59c4a4b9d3e 0x2ab612c88c49523))))) (q (q (q (q (w 0x1a7c586c2951495 0x292a593c0a3143e 0x322414a846b14e6 0x142c34f8abd0ce2) (w 0x3852525c0a30ca2 0x37644e18d2d0b4a 0x16945a985be9673 0x3a8461883d90716)) (q (w 0x28c57880971672 0xfc22dfca4b1bb2 0x292c2df85e30a0e 0x16fe0518af11bb2) (w 0x3ce40a5887706b1 0xf742f6869f1abe 0x1e6c5c88bc70ca2 0x151c6fe89b108a6))) (q (q (w 0x2bc42f185070a8a 0x157432d80a3081a 0x185c5e3479b8b7e 0x169c0ec867690ef) (w 0xe346e184b89497 0x370c0b34b39884e 0x2d4e30a86769683 0x2f1c34f8a4b136a)) (q (w 0x247c1c083850ca2 0x2e66051879b012e 0x375c5eac2e90ced 0x11ac0ec8c7697e3) (w 0x271c2d94c1797e2 0x1dcc3d687c31d12 0x10c20f8b390eee 0x30400480c7182e)))) (q (q (q (w 0x19742768477090a 0xf3c520865b0f7e 0x17342d283dd130a 0xf641c58d2d0be6) (w 0x16fc32c8af11862 0x28c04b8b99123e 0xb144ca40c18f36 0x2bc4529899313fe)) (q (w 0x1ad446d49c78242 0x3df452e49ff9212 0x6740cc846a9673 0x30427389c71672) (w 0xe2c69685a50be6 0x30c452083d907be 0x196432e8af11732 0x1e6c04b891f0b7e))) (q (q (w 0x24c03240c18146 0x16e1ef8af500b6 0x49c3638da11075 0x264c0b389950dee) (w 0x24e46608dc300ee 0x1a6432c89ff0cba 0x67433b82e9058a 0x143c03a824b00b6)) (q (w 0x292c23585bf0a26 0x2ce469685f30d26 0x3044e184550b4a 0x1e6c48f80a3012e) (w 0x28c451f406595e2 0x16c03284df083e 0xe412582e90086 0x1d4525867708d6))))))))) (q (q (q (q (q (q (q (q (w 0x17cc34985e51672 0x144c69684550b4a 0x25c06089c30a1e 0x197432d879b123e) (w 0x10e0518af10b7e 0x10a02dc4cd0bc5 0x1f7c34f4065899a 0x1d60218af10146)) (q (w 0x2d02060caf10401 0x15442d987b108ae 0x27fc30281998f7e 0xf3c03b85cd0aaa) (w 0xe044ad8819130a 0x134c57883bf0706 0xf0c30d80650182 0x92e02183c700b6))) (q (q (w 0x196431b81d91529 0x1a4c060824b1b76 0xf1c30d807509ba 0x134c051805b0786) (w 0x7644da40758086 0x2b9c0cc89fe8497 0x1a54060824b1b76 0x1944c284d300ea)) (q (w 0xf1c30d85cd079e 0xe0402d895b00ee 0x20640518af10706 0x3ca402183bf0786) (w 0xe041c183bf00b6 0x58a032c04315e2 0x2fac090865d1b86 0x28c24b8af11666)))) (q (q (q (w 0x1941ec891f0716 0x1d657886a90086 0x15444ff86590ff1 0x1d437a87a90b66) (w 0x223c4c2855b0f7e 0xf741e78af1098e 0x2aa42e684970942 0x1941ec891f0716)) (q (w 0x5fa03ac0a30086 0x8ac000414b8296 0x2ccc4db898e8333 0x48403a838d098e) (w 0x247c1c5849717d6 0x19402184bb15e2 0x2a2203ac3d90146 0x178c283824b9362))) (q (q (w 0x28c02183d900ea 0x15240a58e1280eb 0x357c4d889a71862 0x178c2688507098e) (w 0x1d4051804315e2 0x125c3c384848297 0x2bc44e18a51112e 0x1d405180650086)) (q (w 0x18ca021c14b123e 0x234c1c540658cb2 0x22da03acf510d66 0x207a0a5c8c50d66) (w 0x269220fc82f0d66 0x10822dfc0a30242 0x16fc4db838d07b2 0x28c544867d083e))))) (q (q (q (q (w 0x15240bc85450976 0x22dfcaf10086 0x26c42df4787847a 0x37f403a45bf8146) (w 0x16fc7ba84cd098e 0x28c4d88af10a8a 0x10c3c385e28b7f 0x178a2dfc5bf0f37)) (q (w 0x10e021845d08b6 0x28c2df85070f35 0x1ad447740438086 0x23422dfc043119a) (w 0x2e0a3cdc8ff0d6a 0x178a3d8c9c316e2 0x79437f47df9f3e 0x16d40c381cf0f46))) (q (q (w 0x1eb42bc857f0f16 0x370c25b877712a6 0x19743ef846b04fe 0x15443cd85e30c02) (w 0xe5c269898513fe 0x12ec1d785bf0f7e 0x326c2e685f304be 0x28c5788b250f62)) (q (w 0x73e3b185e30086 0x2bc40e7807b12f5 0x1e6203dc5e30146 0x17944bd8ecb0cd6) (w 0x1eca0e7c5e30146 0x1bfe2f1861b0cd6 0x1d2c188824f0929 0x1e2c2da87a303c6)))) (q (q (q (w 0x1dcc4a987ad0f86 0x9fc6e184b70eee 0x178c30084bb0cf2 0xebc2df83970f36) (w 0x27fc2a880a30cba 0x2b4a3a5c9850cb2 0x1e7411b820500c6 0x315434c874b08d6)) (q (w 0x10c578865d0cb2 0x17c459985f30b9a 0xe043b180a30bc6 0x191c3498c54840b) (w 0x1ec4102825e8e97 0x1ec4c981cf0dfe 0x10c0518af10f7e 0x155203dc7630bc6))) (q (q (w 0x16744bd8b0716ea 0x28c578807b0cb6 0x2b3a03dc5e30086 0x24dc23181cf98a2) (w 0x11a424b8af10086 0x28c3b185e300f6 0x8dc52a846a840b 0x100c2f180a30462)) (q (w 0xf0c000820508da 0x10c3b1807b126e 0x14f412580a280f7 0x73a102c07b08be) (w 0xe241c2849f092e 0x73e02180a315e2 0x92e107820d0605 0x2bc41e1c50718a9)))))) (q (q (q (q (q (w 0x1ec0e780430146 0x73c28c8b70839f 0x73e03d82050146 0x15b433589a1149d) (w 0x81405181cf12f6 0x8fa0e7c07b099a 0x73e03d81cf0c3a 0x81646a86b31245)) (q (w 0x11dc09087750969 0x11a61fe8c8f09de 0x154424fc5890409 0x1dcc55787c30c46) (w 0x11dc24284b50012 0x1e5c2aa87c70086 0x199c335863d0b5a 0x107c07784690d36))) (q (q (w 0x146457884bb09a2 0x1ec02d84c700ea 0x127a311c1cf0146 0x4844db838d072e) (w 0x19ac3338623157e 0x11a43cb869b0aaa 0x107c25d8af101de 0x131c03a851909a2)) (q (w 0x73c2d6807b00b6 0x1acc47c44698146 0x1fda24fc043119a 0x2bc435989290bd6) (w 0x16c26380750a32 0x127c23480a300f6 0x199c12f4623839e 0x28c28c85eb0d36)))) (q (q (q (w 0x235c02d84c700ea 0x1ec0e7849f08d2 0x5cc2a3405b8c46 0x2af4593407b8a3a) (w 0x5fa0e7c05b0ce2 0x194465d8cef0bea 0x28c50f81cf0ca6 0x16c2a3854511a6)) (q (w 0x33220e7c5e315e2 0x115c5dd8b9b01de 0x361404084190ece 0x234c67780750ffe) (w 0x15141fc83cf0856 0x28c33c8f6b12f2 0x1d602d8af10bc6 0x32243388abd1619))) (q (q (w 0x16c03a8651175a 0x19e47b5897909de 0x12e2234caf10146 0x3b6407d8415137e) (w 0x11a432e865b1142 0x13b42778477079e 0x25e42a2842b0086 0x178c05186791ed6)) (q (w 0x3dea234c05b15e2 0x3ec3908b4308ee 0x197432d88a11db2 0x25e42a2842b0086) (w 0x16c05186791ed6 0x11a409085e315e2 0x11840e78b908a33 0x234c051807b08ce))))) (q (q (q (q (w 0x16c57885e30a8a 0xf145a68b9080f7 0x12144f78797193a 0x12e476c807b08de) (w 0x10c23b84e70196 0x178c2a280a311a6 0x31ca065c05b15e2 0x19442378abb02f2)) (q (w 0x10c06584e900ea 0x1bdc4d985190a8a 0x3dac4bc854702c6 0x2bc402d80a30cf2) (w 0x32e23481210bc6 0x28c03a8ba7152d 0x73e28c805b15e2 0x191c6418c891975))) (q (q (w 0x1ec59f846f090a 0x225c23b84b91db2 0x26cc06581cf09d2 0x151402181630dee) (w 0x28c33c8f6b12f2 0x4842f18af100b6 0x30c203dc51908d2 0xb8c23789d500ea)) (q (w 0x3ec40f88a11c22 0x234c021807b01de 0x19e47b589790a8a 0x16c57885e30146) (w 0x3bc1e640758a32 0x6b44b0814a80f7 0xb2c1578da10002 0x2946e1841f0d46)))) (q (q (q (w 0xe142378b9102f2 0x10ac48b80430702 0x2bc402d85470a8a 0x197445880a30bc6) (w 0x19643e380750d66 0x97c32d8205072e 0x32e07d83cc814b 0xe5c0528cef101a)) (q (w 0x197432d88b1040a 0x2bc42a2842b04be 0x1acc48b85e300b6 0x28c2f1850700ea) (w 0x2964c68e2680eb 0x199454f8c1919f5 0x1794567414b8ca2 0x38c433b41cf8be2))) (q (q (w 0x81602d80a31bae 0x1ffa12fc5070a89 0x21da1e6c8030d6a 0x26c420fc45f08ca) (w 0xf3222fc5070a8a 0x117c0408001047a 0x1d402d80a315e2 0x117e3c38074879b)) (q (w 0x1bd411587a90801 0x15441d68b411efa 0x2da433680390f7e 0x17343498bf118de) (w 0x8dc1188c9b08d6 0x25ec4c2845f0002 0x27bc4ff83cd0086 0x143c285838b0b4a))))))) (q (q (q (q (q (q (w 0x141c02d80750ec6 0x81423540398146 0x1d430b82370462 0xeb61cb80ca840b) (w 0x169401c82050001 0x143c28587630716 0xe605180750a0e 0x13a45b4864714b5)) (q (w 0x37741e787bf112e 0x2e6c37c898b0832 0x2bc421580c113e6 0x28c1e6807500b6) (w 0x17c43a542058072 0x28d42ce8b6112f6 0x2f4c20e440196d2 0x1be44d9898b0972))) (q (q (w 0x117e5cd80fb0dee 0xe5c22f80c113e5 0x10c10284010f7e 0x2bc41e6807500b6) (w 0x2b5a060c0a30072 0x107c2a242058be6 0xe44d8807500b6 0xe605180c115e2)) (q (w 0x1a6a03ac65b16ed 0x2d1433b40c199fe 0x23cc57880c0879b 0x10c2df805b0146) (w 0x151430b8039093e 0x16c01c849f0b7e 0x376c0bf40c195e2 0x8c464d86930cee)))) (q (q (q (w 0x16942a0851d047a 0x16c05280c11342 0x16fc05188f315e2 0x401c849f0086) (w 0x36cc118888c8073 0x2da432980750087 0x17c4302886e80b7 0x35b4008800f0016)) (q (w 0x16c5208c9716c2 0x28d403a85710ca6 0x2e2465d405b96d2 0x17cc16281d90ca6) (w 0xe430d86750cda 0x189415283668147 0x1cf453e8a290af6 0x39ec72a86cf133e))) (q (q (w 0x164c01c86710c7a 0x278c48785511976 0x293400587910fae 0x3c0088db11ada) (w 0x2963008f3d0b4e 0x294060c2c51711 0x169c01c8cbb0eaa 0x3e82052cf590146)) (q (w 0x2943298671052a 0x28e79e80a30b4a 0x2f1a052c0391425 0xa545a944019a5a) (w 0x292c34f8f3d0016 0x12a220fc5f30ca2 0xa6e14d819d0902 0x1dc14d88370fd5))))) (q (q (q (q (w 0x292c20f83ab084e 0x270c1ef86510d3e 0x1a9c01c8b510716 0x218c20085f30cba) (w 0x13b214dcf3d0146 0x216424280fb1e1e 0x3e7c008441f8072 0x1a9c79e8f3f083e)) (q (w 0x107e2f9865d0cb2 0x292c33b80c11975 0x17cc01c841f0d26 0x137426f80ce883f) (w 0x109403b80a488bf 0xf7c6bc40a588be 0x2940ce848515ea 0xba434f8dc30206))) (q (q (w 0x19dc1468297052a 0x169459c841f0ca6 0x218c200829b0702 0x28c35386590cba) (w 0x36fa051cf3d00b6 0x29621585f31292 0xe414bc42b1291 0xa6c4808bc68537)) (q (w 0x113c22a8039014a 0x292a052c0a308b2 0xa6e0d18a410ca2 0x10063678a33119d) (w 0x296051829b0149 0xa5433b8613178d 0x194c0d4844f08aa 0x2940d486531f42)))) (q (q (q (w 0x388a052c0a308aa 0xbc440f429b8ae2 0x38a44a68cbb0986 0x322420082c50072) (w 0xc6422c842b0072 0x1a7c1e68295058a 0x28c05284f50536 0x29632e8ebe8147)) (q (w 0x10e0518f5f0086 0xa6e3128a29133d 0xb142bc84b112cd 0x29f433686710b26) (w 0x73c34d43cd933e 0x19dc18f8c5a8803 0x270c28985a51082 0x11dc1e686a70802))) (q (q (w 0x96431286290c7a 0x267c51488f511e6 0x233445286cf0e7a 0xe4051805b0086) (w 0x16940608676879b 0x233447980391386 0x2f643a144018146 0x1ea44cf8a290802)) (q (w 0xe44b286cb161e 0x1a9c47d8043114a 0x115631e841f8146 0x13d434980e31291) (w 0x13a42978ace81c7 0x199447780e3039e 0x2bdc23b841f0296 0xe447986a708aa)))))) (q (q (q (q (q (w 0x38e05188fb0b5a 0x1a841a38b771b65 0x173434a8d6e8297 0x22e458787a90296) (w 0x93c32980e3079a 0x267c514863d0c4a 0x52e05188fb0072 0x141c64d829711dd)) (q (w 0xe447989c3039f 0x52c34984f50146 0x52c63686708297 0x2334367873d01c6) (w 0x9da071c0390146 0x376c06685d9068e 0x3d0c31986351cda 0x10c4ea86470cb2))) (q (q (w 0x154407140438146 0x16b42ad804311f6 0x10e02d80a311ea 0x10c47b8401149d) (w 0x73c1c540e38146 0x23cc01c84f507f6 0x52c78f86a08297 0x23342e180e30ca2)) (q (w 0x10c47b85e50072 0xc641b140e38146 0x29144ea8cdd058a 0x10c47b85e501c6) (w 0x28c46686cf0e7a 0x2021c03900b6 0xef42c4405b846a 0xe542bc40e3962a)))) (q (q (q (w 0x73e26685aa8297 0x2b0214bc22d0001 0x1d1422b83631286 0xef659584b886c7) (w 0x19d21e6c1ed0001 0x1a9c2d08c1f0566 0x10066308b0e87f7 0x1a9c14e828f0c6d)) (q (w 0xd6e0f8835a883f 0x8b435382331e2d 0x16e222ac1a90672 0x1fca22fc189031a) (w 0x30ec40944619776 0xb04638867488d3 0xd7c01c836688d7 0x12a61ee8d78893f))) (q (q (w 0x146669087510991 0x55a175c2eb1645 0xb9c751452f81b6 0x19b417986748a83) (w 0x173c3558b1285e7 0x2b6c5cb85b48b7f 0x178e33d858e8bb3 0x6e411581dd00ee)) (q (w 0x184e59989d48be3 0x109421383d90741 0x33413d43a188a2 0x18d622485348c47) (w 0x14da332c4cf1659 0xf6c4ef467b886e 0x14a45da46938bd6 0x1ad60e18e608d47))))) (q (q (q (q (w 0x1bfe0d2865319c9 0x1462390c1fb1499 0xa942cd451982de 0x101c30a8dbc8e87) (w 0x1d2e2dd865319f2 0x1c662c68719084d 0x28da3b1ca7f0a8d 0xc0c026801b03ca)) (q (w 0x25943658b0102ca 0x1d4a3b3cb0f0e66 0x1d4a3b9c4bd0982 0x3ab2217c435085e) (w 0x252221ac37103b2 0x27323bac6ad09fe 0x2ffa3bbc43f088a 0xefe2128427077e))) (q (q (w 0x1e4640682391131 0x141c3ccc5250a91 0x13a467b84ec8f37 0x3bc25f810a8f63) (w 0x12fe11c80008217 0x198c4e047b391b2 0x1f1e09b87808f7f 0x1f7e1a183471d3d)) (q (w 0xa543fbc65d057d 0x6dc48b8d711d3e 0x6fc34147f98432 0x4e43c048378ff2) (w 0xc440df88370192 0x1f1a437c7f903da 0x245c4378d7113ba 0x6fc41b87f9036e)))) (q (q (q (w 0x1fe61128d8a8f8f 0x1a0c01c8f1f11b1 0x8ac1318059196e 0x1c3e389170576) (w 0x3a7a41bc1f9001a 0x21be14a81d90432 0x1643414837906e 0x7e441b80070456)) (q (w 0x245c78e46838f8e 0x1a0c32e8f92906f 0x236401c8b888d07 0x1a0c162883710ef) (w 0xb5c16f8e9e8d07 0x1a0c32e82c2906f 0xb1443b46838f8e 0x93216dce9f05b6))) (q (q (w 0x7e43e3c22b0112 0xb6c16a8876911b 0x21bc18842db858a 0x1a0c15a82db03da) (w 0x129c2ad8ac285b7 0x7e40fd8c570382 0x12ec549857890df 0x15444cf8b1b14fa)) (q (w 0x36243c04877872e 0xb6c3418d8110de 0x70463f8cc490df 0x39c47c88771246) (w 0x223e32e82db0d06 0x223a045c08b090d 0x24bc2aa865d16b2 0x1e02437c92910de)))))))) (q (q (q (q (q (q (q (w 0x1a0c0fd8d8919b2 0x223c01c886e911f 0x1fe414e8e9e90df 0x1e0415e81b71a96) (w 0x8b432e8683184e 0x3c6c15e47f985b6 0x245c3fc8009006a 0x21bc32e82db0d06)) (q (w 0x21be14e8d4a8ff3 0x32dc447c039161d 0x24a42a886250f86 0x245c4918a451b1a) (w 0x93c49787f9001a 0x18f432e82bd04c6 0x3dc244cc2db18ae 0x247e32e8b3f18e2))) (q (q (w 0x247c44c81dd0cdd 0x1fe40fc86831cb6 0x35c244cc2db0cba 0xaf448b88990432) (w 0x1fe44e882db0cba 0x8644378e9e9133 0xc4444c81b705b6 0x1a0c15b87f903f2)) (q (w 0x2e6c45942db9132 0x1fe638280008d07 0x2e92437c65b1d0d 0x298a44cc6a71562) (w 0x3ec6d0491f83c6 0x250e12c8b36926f 0x37344adc9911e15 0x1aac4b2497984b2)))) (q (q (q (w 0x115616a845492f7 0x11541168233100d 0xc6403b8982930b 0xe40fc89d10456) (w 0x1a9c16080e70ffe 0x14543124983836e 0x20242a8888f0f86 0xdc23989f91016)) (q (w 0x203c0ee89830026 0x315c160824f04de 0x76435381b7057a 0x197c6654013930a) (w 0x12dc4d68da088e7 0x260e62880428a2b 0x25c66d089ab12e1 0x12dc25c848908f9))) (q (q (w 0xc7470c8164930b 0x115c07b82c70592 0x1a945098b89127a 0x1afa4c6c35f0072) (w 0x58470283010636 0x259c6f88e5c931f 0x1b3412b898f1602 0x95e1af80390d4a)) (q (w 0xc741648083010a 0x1cf41b28367131a 0xd9e1af80390d9e 0x8fe355823f125d) (w 0x20c2389c71303d5 0x2a924c7c90902f6 0x5bc2a4499382de 0x15742e249958a3a))))) (q (q (q (q (w 0x26b625d86769357 0x21fa4dac237125d 0xf24541487f8596 0x2e6a1e4c1150232) (w 0x2de24dbc0fb1ef6 0x1acc301493f927e 0x22e32e808a8c07 0xad4131827103ba)) (q (w 0xe041e38626937f 0x9c432e808b0b56 0x8dc798462784c6 0x1f5a4e3c2631383) (w 0x197450a82631ca2 0x26fe4df82b7056a 0x2e7a14dc5510535 0x2cc25a49dd886e))) (q (q (w 0x277e29284d48167 0x2b243658bbb11dd 0x13d4294803912ca 0xdfc2668c470d42) (w 0x22c25d84a113be 0x8dc00984870cde 0x3ab4183823503ba 0x9c44b08cb519b2)) (q (w 0xc415b80e704c6 0x197450a8f0501fe 0x240a009c001056a 0x130c3f844a1941a) (w 0x2b2469f84b493bf 0x8024f9c99f1366 0x1b0c3b940138026 0x2e1c0b98e4a93ff)))) (q (q (q (w 0x322c4ce4a0d8ea2 0x28544e38000943f 0x402519c2b50cba 0x150c50c4a359666) (w 0x3b8c4834a19884e 0x4c0fc8d12946f 0x1c13781009497 0xadc4e84a4f8026)) (q (w 0x4a4e8c0010026 0x15c20549bf937e 0x1a5c34a8a4b00ba 0x121c3378471146a) (w 0x9bc13881dd046a 0xc240f98a33000e 0x4c15a865d142a 0x15e00089bf13a2))) (q (q (w 0x285400983470669 0x15c2688001137e 0x274432e82b5149e 0x236473f836480af) (w 0xd1e65488ce866b 0x102e1e58d53120d 0x2238c527143d 0x197450a81f31cb6)) (q (w 0x15c4e883070612 0x2009c2b50026 0x189a009c013137e 0x396c4fd822b0566) (w 0x15e00081f90126 0x8c41598a150e6d 0x7e404982370456 0x22a0f9c2630cba)))))) (q (q (q (q (q (w 0x2045c2e10b4e 0x11b202bc05703e6 0xe1c6ec8f3d0a72 0x411e89c70706) (w 0x1f9202bc0570cba 0x19747288d870382 0x366c159888c83e7 0x2d740d1856d142a)) (q (w 0x9c432e81f903e6 0xf5a0f9c01304c6 0x7cc00042b59b2e 0xad4160405780ae) (w 0x19743eb82e10116 0x22e009826304e2 0x197450a82e31a51 0x273c78187d683e7))) (q (q (w 0x98e14b8263067e 0x98c16e8a150115 0x39f2045c6a7052e 0x275c0008455036e) (w 0x22c68686a7142a 0x4e418b408b85ba 0x135c319426383f2 0x10dc68a42b58d4e)) (q (w 0x1bf47574309946e 0x18e4253445580ee 0x3acc20f855b09c2 0x25546db8e64894f) (w 0x209229cc903120a 0x2bec0f18b7b159a 0x242452285390b8a 0x14a44778397094e)))) (q (q (q (w 0x210c1a683191176 0x240c72281ad0696 0x1a9c14782bf1b26 0x22c1198dbf05aa) (w 0x2c0c47744a7845a 0x29bc73245398a52 0x99c15f80e70a72 0x39c29c45a78d4e)) (q (w 0x18e6329869c8c4f 0x189c16083d7057d 0x169c35386391cca 0x169e5dd8f9c87af) (w 0x39c34e8e650a71 0xf5c6c98c450526 0x129c11d82391006 0x8b41198dbf05aa))) (q (q (w 0xe3430589f887af 0x354c61a841b1206 0x23bc040823b120e 0x1be450d898b0a52) (w 0xf5c2e688030b4e 0x353a1ebc23901ce 0x129e15f823b0526 0x8cc6df82d507ae)) (q (w 0x129a1ebc22d0d4e 0x23d2253c2d50d4e 0x14e640485291606 0x150423f81131cd1) (w 0x169e3538ae11906 0x28dc69384311b91 0x10c673286a71d8a 0x21dc50d860f1251))))) (q (q (q (q (w 0x25247bf8ae31b8a 0x2c2c2c983cb0d4e 0x8942188d0f1ab6 0x29144a684bb0cfe) (w 0x1a9c29483cb0b4e 0x8e416a83d7045a 0x129c073823b1cca 0x194c0898eba844b)) (q (w 0x14e2218c6a7014a 0x8e42188e65044a 0x39c16a836d0476 0x44c33f4225894e) (w 0x8940e086a7094e 0x22e475b87fc8227 0x1e243668a1b060a 0xf2c09085370f1e))) (q (q (w 0x288c0398c0502ba 0x168425d84d5070a 0x1a747328b7f1cd6 0x27e466185930b7a) (w 0xc401b8a3f03c6 0x22c0808c151f1e 0x6a41b483d7045a 0xa4c127823b1b6a)) (q (w 0x6046c982670522 0x1a9c11c84a70226 0x22e16a82250382 0x391414e83690fc5) (w 0xb540458db706e2 0x39f2045c6a70352 0x22c11682dd03e6 0x106a045c0010466)))) (q (q (q (w 0x269c71041138876 0x36c20c0c8a50a4a 0x2b6a0f9c1d51462 0x192c6f94225879e) (w 0x31e466842d585b2 0xb760e08cc5000e 0xda626180f1096d 0xcfc5038eeb1c11)) (q (w 0x10942af8cf087af 0xff462344319272 0xc4c21884df173a 0x7ec6728cb50526) (w 0x109a218c33f045a 0x2bba1fcc42907f2 0x8fc49944a792b6 0x2c044b58854847f))) (q (q (w 0x804292808a8a73 0x169e00982c08117 0x27622dec4591e79 0x2a8c10a81f31ada) (w 0xa540ea82710cc2 0x198415f82c31922 0xa6c46d41f384e2 0xa6e01c88d711aa)) (q (w 0x333a161c50f0d45 0x4e43ad460b834a 0x311c30585fa8c4f 0x1a560e18c1e8c73) (w 0x3e82313c1370c4d 0xaf2328c3810ca2 0x37da2d3c65d0b4e 0xb7c15d47e38cb6))))))) (q (q (q (q (q (q (w 0x169a43bc0ff0376 0x20ddc1bb05c2 0x15bc778488d812a 0x25ae6c9800092b7) (w 0x3dc24dfcf730071 0x191c03249d18cb6 0x10e6db804280cb 0x2e4a4eccdb70071)) (q (w 0x1ab461241f583ea 0x288e16b8ac4943f 0x18d2519cf850071 0xe2432846358d62) (w 0x19ee358867a8ca3 0x3e62203c4071899 0x197433f4a358346 0x1c76358871c8cff))) (q (q (w 0x29d2525c00d1f21 0x8746b54a4f8cba 0x298e32e8f4c94a3 0x33c22fecf3d0bf9) (w 0x34c01c4a6f939e 0x1abe357897081a7 0x33124b8cdb71305 0x198c16e49838d4e)) (q (w 0x17e631c85f885bb 0x2c7231cc6ab1db5 0x1acc1b24a758d5a 0x122e1bb848a8d67) (w 0xcd2549c3771d4d 0x22ac0c043358072 0x11ae32e846a8303 0x2a561af803906c9)))) (q (q (q (w 0x2a960b386f30e7a 0x1e7a2a0c6590a81 0x1ac4604479f9bb2 0xf0e29283c29553) (w 0x2e6a3a5c2e90e95 0x151a557c6e70096 0xd3450e4ab182ea 0xcfc4e78ec0943b)) (q (w 0x2b4e1e78d5e958b 0x2b5e42886ab1099 0x253476287751dcd 0x2bd657e8c3495e3) (w 0x562586ce090fad 0x7bc51f421f843e 0x262589c00103df 0x8aa58ec009001a))) (q (q (w 0x2c8e03b800103da 0x982593c4391291 0x8843eb4b2d8502 0x2ce64f18e130f2e) (w 0x1e5a59fc22f0001 0x354a110ce130442 0x37425a0c41912ea 0x2eec4014b458e7a)) (q (w 0x20f419988c896a7 0x193c44e4a019402 0x2d767c6822a913b 0x2dfe2778c8109e5) (w 0x25c1c2851ad1 0x256c2e54b8799d2 0x258c73d495b8b86 0x2e4e35382d71446))))) (q (q (q (q (w 0x22b25cccebd11f1 0x6b40cc4bad81f6 0x2f4e5998b04976b 0x12d445680f11055) (w 0x10dc4664bf1987a 0x2d944ad4c0591b2 0x2db42e44c098ab2 0x164c71c4c178c96)) (q (w 0xfa41ba8c5e9833 0x309632c8e94983f 0x2eb261cc0fb15dd 0x12d4259877119be) (w 0x1f1e0fe87c69877 0x14cc29b84331bc5 0x313609a8d34988f 0x316e71084671419))) (q (q (w 0x30ea630c7571f01 0xd341724c6d8976 0xf1430c85aa85cb 0x31c63238abc98df) (w 0x1b2c4528b790ff5 0x31ce580896501f6 0x2bba63bca3f0001 0x276456b49bd937a)) (q (w 0x2e163318b8498f3 0x13047414c7d85c6 0x39d263fc5351702 0x18745e14c819b5a) (w 0x322e1738ce29787 0x2f865808be112cd 0xf9e1f383ef0b65 0xfbe0e881cd0af5)))) (q (q (q (w 0x31c46ec82951d69 0x2c4214ace1313aa 0x1544460457b8d5a 0x338445746ad9186) (w 0x20477b86f898e3 0xe2a648cbbb0872 0x331a256c4ad1f0e 0x297c3b94ca98cbe)) (q (w 0x19963328a7e995f 0x59c45080e703e5 0x88414a4cb79736 0x2a3619c8a8c852b) (w 0x184c4ea8a891cd5 0x112309c6470cb2 0x4846a1404583c2 0x2e6c0b180771983))) (q (q (w 0xe2a663c0fb11a6 0x255a443c8871a0e 0x350c23f8d3d18ba 0x37b400049578702) (w 0xe40738a129993 0x22c66488609997 0xaec16b8eac9993 0x207c12780ff10ee)) (q (w 0x115c3668ac1060a 0x1a940f1808b11a6 0x6fc73088b70072 0x330243bc08b10c2) (w 0x25443b808b11a6 0x4664808b10c2 0x404a8f8a90ef 0x3306045887710c2)))))) (q (q (q (q (w 0x3c620e2c6630389 0x2b0415d881f05ae 0x10a4090830d006e 0x25941e786cb16fe) (w 0x15540e288d51c86 0x78c294870711b6 0x404a81bf1cc2 0x218443b8cc111ae)) (q (w 0x716045803911a6 0x169c04580390181 0x3060e28001037e 0x241c48284a11815) (w 0x1c00480c08577 0xc366f88ac08183 0x28f243bc0091a75 0x1c6f64a3d805e))) (q (q (w 0x14a46f74c0b8002 0x332644880009983 0x333e00380931e95 0x266ec0910001) (w 0x3fc43b4ccf999e 0x1524703854690ef 0x35cc6b68c8499bf 0xd2c1a7801099c3)) (q (w 0x33be763890299c7 0x178a533c42b14cd 0x37c2114c0770452 0x178e0b3816300fa) (w 0x246c710842b173d 0x23ec5e0880e99e3 0x1aac35a81c31afe 0x291431381fb1266)))) (q (q (w 0x33de0fd83150242 0x1aac35a8bc111f5 0x2f0462746b59266 0x1ee454d8a210b0a) (w 0x1ad40ca805900c2 0x2ef418a8cb10242 0xd7c11682331df2 0x7ec49789330d56)) (w 0x30c7c5148a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,102816619585687),(16,1139545960151974069),(17,103375185313602399072010312),(24,1107986675684991111),(28,1572993),(29,46528334626506628647457288874960748550),(33,139104395919438),(34,128102769434758),(36,309515236545801054768156917789),(43,9298163418683137220747),(45,1384593),(48,623994928667413951022668046450),(50,139104530219218),(54,76472675437226785036771473),(58,132506655064233),(61,360331405596762129),(63,1135041812513890484),(69,1581239),(71,8523395675534191108231),(75,1139543211977146575),(81,9335137987568378314830),(82,139102717927605),(85,6715321992094548140166),(86,10552798666439797186579),(89,4280162587441778540566),(92,13355924648406880313355),(93,534854176828936409132123234440),(94,544757697290793403921059741836),(96,113812004331655),(101,360331405597007889),(104,69289822828910869462437631637948964890),(105,8301877106366920007809),(106,15089733908563463725062),(113,9076843046387410673870),(114,1026944424662933711),(116,133053859905552),(117,9298249016216605442255),(129,12215058583),(130,133605830910133),(133,1261054626585804808),(134,1058448728514699406),(137,12322933991431280402446),(163,123709823844560),(165,1612345848116297801),(169,8302034751046783672473),(192,68009899592553247575490614),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,11409866894),(205,95117554827398),(206,99515601338502),(213,194621209362531),(217,139103993348301),(218,1324114368224616454),(221,102816619503751),(226,932345737978658880),(227,74357461319984127709397126),(228,1035927981128999046),(231,8855486620552700567720),(237,114852565058373786924490781),(244,19949416044135956002979846),(245,1342130966025822218),(247,8633913992245639692430),(249,1094477526070411414),(250,1085496717980688557),(255,131957033582792),(256,1818807),(257,70730646949642642327437483),(258,1139543211641249949),(259,1053944578930204810),(264,61147084234340677006088849697511112738),(269,8117414164280441520276),(271,5111711971772808855189187672096916),(272,139104530170029),(274,13356357008817132494946),(276,827018303740870001258878599247),(287,1135040162104877170),(290,1108004269884711093),(293,1414190210337841178),(299,136123914217843328727649065152279419633670),(303,1139534415682797776),(304,282270278373146871828672757766),(305,102816284008587),(314,1094478076094660755),(315,837769598330101906),(316,1089973376620331187),(317,1089971177462849682),(318,1089973376486105234),(321,112443752373284640605765714),(330,1139545961964208344),(331,1581229),(333,73148646198845036336513074),(336,123159866613912),(341,11437499272096421175334),(346,1099011914909606109),(349,7342856270845887814182767992504394),(353,139104462954701),(362,1094507216105824437),(365,1080966727188471920),(366,69823804938909941658673325),(370,1139534413736353945),(373,869297543762387097),(377,74357498168432980319862936),(388,72543814246047864993816657),(390,117578587792402862385078278),(410,11807051246234491912304),(419,8265006121920630620221),(429,1058470169931014317),(433,130873119857278282312908825),(435,30226060373202688971038754),(436,1540284403572727833),(445,508966138031046673),(446,14794739153262386675778),(456,555396320233986056471815483610283811291146),(461,623996137666957504196684218528),(463,1108013066178863257),(464,69823878797958125796335758),(466,9076838540037326299271),(467,508963939007791121),(470,463914747386322961),(478,235850747658262),(479,68916963067817418620002446),(481,76473487368722992814735564),(484,564567458592767445992035500180),(485,1080977169931051089),(486,12550774955),(490,1486230763086635018),(491,9334966838136812249258),(499,1630361895557537869),(503,1612345298024603689),(504,68917073752787110309036239),(505,1630361895557636173),(508,999912930488664206),(509,69823805015487629206413491),(512,576524531696025650),(514,8302034753246612160653),(515,133056813580493),(517,1080987069696835665),(519,1089996469250498762),(527,1094497319091937461),(535,123314603015258981840576578),(536,42041703709570601816428006954790903950),(538,8412584595705812050080),(547,122407908650548009959440401),(552,1026937277300465809),(554,78623671803933),(555,3547423),(559,199018785882147),(560,10552240250873872351254),(564,10552240255271918862353),(565,8560217101138226765990),(567,1080981022584717456),(568,1139536065151492256),(569,1094503917638443174),(574,1522279351851835410),(579,127557845844151),(581,2028471242300489109506482273075206),(586,112443752373284640605503538),(588,73148646162823938449752202),(591,21475369016),(592,8634112177563386011744),(595,562982392370012182),(596,129206710821018),(598,1058471271321952460),(607,1581201),(612,72846193360510996045889689),(650,34759864256161974921388054),(652,8892357587953001930905),(655,1139536064882999453),(656,139101979648157),(663,66496823744058005826723980),(668,74355727132347923939418138),(672,133606233612469),(681,194620672491619),(682,16242262243),(683,73752592536779443454320793),(685,15705358563),(686,2023651),(687,15906717905),(701,563013732344275036),(704,74357940957863985347485874),(716,1621353597059530792),(717,108816532138533191453835302),(723,102816686727334),(724,1108004269079330985),(725,1080992019110232232),(727,8191291231262477500551),(733,139102986395829),(734,132506520920271),(735,563013732679901244),(740,1099011915513610422),(748,492749638781132747009060418482659999973416),(752,13429734148749316948029),(753,117578587792402862385053713),(759,1058458625931321514),(760,827018303703724308785292509263),(762,127008089907353),(763,9335056922773676286121),(764,73148867591322213893497014),(765,1080994218401956012),(766,9298244509318241820880),(767,1135039063399170220),(769,4169319980767075549201),(770,127008761307337),(771,554652147894093435380882333750),(773,9335142475223409205418),(777,9335147001365642444984),(785,1089987120515678387),(787,1089973924563828850),(789,139102986404021),(794,1585329197751697425),(796,563013732679901276),(801,1675403390463148084),(802,1675407238955171892),(808,16980287676),(811,1135041812513849524),(818,8412728729588336894097),(820,9335147008512400982216),(829,1585329197751664719),(830,1139543212379873485),(831,118759538204838),(832,576496490390986766),(833,1288162546549669902),(836,517250467903342506548398626695164291776578),(840,4612122915974116999197),(841,1139539912099848367),(842,9076838540037326233735),(843,134706416558269),(849,133055672606925),(850,3539072),(854,8634112156672665083962),(855,37783174906860530037088278),(857,175929444278332),(859,14351864145614343323654),(860,8486502186836680622214),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,4612194984014522097723),(869,3514655),(870,3547451),(871,3383424),(875,3481873),(876,3547409),(879,3350805),(880,3449113),(881,3514649),(882,3547417),(883,163425615864559321056148537350),(885,3416349),(887,9076843044736666632345),(888,3547421),(889,3383583),(893,1094493469056270503),(894,2351232),(895,1139542662825083061),(896,14794739135668052885538),(897,14499591248083033849922),(898,1058448728716075162),(899,16309272759),(900,3186983),(903,10884029409635961733186),(904,3186987),(905,1819512526527094794),(906,3187015),(907,157235464822801),(908,574474002033427427185128947894),(909,3383607),(910,226506979418189),(911,1292603468309823568),(912,9335137998015013806255),(914,3547447),(916,247607352773352924822072737816),(919,3350841),(920,1414163272303001629),(921,3416379),(922,1094503917571096749),(923,8412526041763293757582),(924,1139544312227070152),(925,80273610948675),(927,15089733922307694616582),(929,7302553856236453104770742550421544),(930,3547457),(931,3219821),(932,14942313105852063088706),(933,9335137994164105814169),(934,14647165200672710262850),(935,3285323),(936,1026944424931295389),(937,15052993570294320398402),(938,1035926881885814886),(939,1085493969134756047),(941,1089951383434608754),(943,1508776251497447504),(944,8892357563210836279438),(945,8412728729588001734816),(946,3514703),(947,174242352316368503129464844244816872292370),(949,3187027),(950,68917073752784910748811421),(952,188022394601527),(953,15052993577442018426946),(954,68725986951197),(955,117269494288329120636485649),(956,11806492703664504217625),(958,307039356319737415769300418588),(960,1080944184179867760),(963,1974417),(965,891425031278863905493223014470),(966,810742502202245148),(968,131954348261392),(971,139104530301148),(972,123709823778976),(973,139103322112160),(974,8929070911221921120426),(975,1108019663248793771),(980,3416427),(981,102816485294234),(982,3481963),(983,70373106737181),(984,8191345276106266869906),(985,131951127035968),(986,1441220604597854264),(990,3022976),(991,1040432131183337622),(992,9335079445722031587488),(993,3416435),(994,9298240006267967332527),(995,594282250333222840224126910603),(998,8486502192334641946826),(1000,9298248970028995584061),(1002,9298244509318241714380),(1003,1026919683100868776),(1004,11806492703664504242205),(1005,8633923006042299809964),(1007,9335133469124001595504),(1008,8633918497494601515146),(1009,127008761045161),(1010,623996137667043080285581639847),(1011,70374650331191),(1012,576514083986653209),(1013,819754099772031030),(1014,106115422830749),(1015,70373106745400),(1019,101167352135830),(1020,129205167079578),(1027,810742502202146832),(1035,810742502202212376),(1036,129206576603334),(1051,8855270421928506237040),(1052,1058449279075868826),(1065,1026922431410167961),(1066,576493741612089370),(1068,819735405792378934),(1070,837768498281513018),(1072,864771402066083904),(1073,126457797533901),(1075,927821796849270862),(1077,1008886590141939808),(1079,132506655064248),(1081,1108019114164265138),(1083,74357866968201517417570439),(1085,1990881),(1087,292764215704494094),(1089,1135006073687965820),(1091,8966176092744169758924),(1094,13892706439),(1095,3408064),(1096,8191286724913870004363),(1097,8486322025257252274310),(1098,896312544523829383),(1099,122060556288147),(1100,139104798335133),(1102,1139544311152943261),(1159,1089970077414260850),(1167,770184260119650354),(1178,12322934001327489499206),(1179,1396179110363332663),(1180,999912930287362190),(1181,2629919),(1182,8590467132),(1183,4722722302978362130449),(1184,8191286726563405881489),(1185,4722884429266077171738),(1186,1094503917638443206),(1187,4722803380417380696086),(1188,70375254491216),(1189,2891904),(1190,70375254458448),(1191,8855473062466563088465),(1192,1135041812513849533),(1193,3481959),(1194,4722884455657577693222),(1195,601709891897271851209110700167),(1196,1026940026280878283),(1197,1058470170803470504),(1198,96218408665131),(1199,70376328331344),(1200,1058448728514674830),(1201,8228076619822955438215),(1202,3506304),(1203,576491542320398358),(1204,8855301932278463569979),(1205,1040454121818611890),(1206,886439423818548630703670313030),(1207,1094477525801844870),(1208,9335137998015148163150),(1209,157233853964302),(1210,12322934001327489499150),(1211,139104596893867),(1212,4612203964823819755545),(1213,28723617905),(1214,1026944424863858842),(1215,1139544311354507442),(1216,1139543212648317130),(1217,8523413698178970861702),(1218,12619095225768245116946),(1219,1108019664926736585),(1220,3514721),(1221,3481935),(1222,30225580753349874091835406),(1223,8929093414921842720792),(1224,2580767),(1225,8302034753246343700633),(1226,9335065933272942092441),(1227,71636972226331059042861204),(1228,4169319983515787567121),(1229,1026944424931369167),(1230,9335079445721628926112),(1231,3440768),(1232,1139536065151606984),(1233,16980345005),(1234,139102114128026),(1235,1026944424327389391),(1236,8929070911222122463402),(1237,135805525647530),(1238,134155989352537),(1239,8412557571358597644445),(1240,16980418780),(1241,3449175),(1242,1089967328433422448),(1243,45084674809870),(1244,3383639),(1245,30790016974874),(1246,4243016879570331869206),(1247,133049564938337),(1248,1085492866602918063),(1249,139103523545288),(1250,2892119),(1251,8892357567059663937711),(1252,3416445),(1253,72543851211628798608523421),(1254,14315123807345938333762),(1255,16980418748),(1256,127006881996969),(1257,56826413437437686706446470),(1258,139104530137272),(1259,106115422896301),(1260,1974401),(1261,1139516821147631770),(1262,563012083009724495),(1263,684626314707804176),(1264,34758831188952051053969430),(1265,139104530219186),(1266,1094504467595583658),(1267,16510623951),(1268,3383631),(1269,1135035207524417638),(1270,138551418126448),(1271,139104530268376),(1272,2744607),(1273,8191047993444910432278),(1274,9335151511563212128460),(1275,1135039057694302232),(1276,1044962120432017583),(1277,1040432130981970062),(1278,9076843046387410395305),(1279,2028481147634192094949026859925510),(1280,1135009371148263485),(1281,8389140509),(1282,8929061886975671803965),(1283,1139516821147631786),(1284,9298212941231439749181),(1285,135804250398874),(1286,8412728729586927640721),(1287,7563885732483294199948),(1288,1035930179346415643),(1289,8590114830),(1290,16510656696),(1291,9076640358562769608851),(1292,594278322246790425846043771022),(1293,3481969),(1294,1139544311153041589),(1295,1585335794821431325),(1297,1107986125795041427),(1298,896335691500381770113010188303),(1299,9076888057641786794153),(1300,3449203),(1301,8634076141075893010570),(1302,999912930018443345),(1303,1085494518957678798),(1304,102816753819802),(1305,1135039059909247105),(1306,1085490119434379417),(1307,1080987066072694873),(1308,455612715245090992391564951686),(1309,1630414672786972770),(1310,999913480378310791),(1311,8633913992245169733770),(1312,1085492868750647503),(1313,111225787599529900205940815),(1314,16242229475),(1315,129207784136843),(1316,129206509420686),(1317,8634076138875594662035),(1318,1139543212648317098),(1319,1085494516071702694),(1320,1058470169796796589),(1321,999920077649698963),(1322,139104060407989),(1323,788221204657979531),(1324,11585073225236054728730),(1325,134706416476306),(1326,8892330556458223648903),(1327,15090724718074006716426),(1328,139102986403949),(1329,1112492474604355754),(1330,1630433364417462346),(1331,132498466873425),(1332,1108019663047426201),(1333,108207937752590639482814534),(1334,3187019),(1335,139104060244156),(1336,9113718516837114306720),(1337,1085491220020134095),(1338,68725987016733),(1339,1139544860908855483),(1340,14020088508102268911676),(1341,1657393389933256784),(1342,3449191),(1343,125359426871496),(1344,7084252354570109820987),(1345,1026942225639637192),(1346,133056679387341),(1347,864795044787683484),(1348,125359426838732),(1349,9113718514638158160014),(1350,1094480824873951402),(1351,8634112159971199967296),(1352,139104530088114),(1353,284756435243629658348332335110),(1354,21475369020),(1355,9335160518762198401237),(1356,135254427238569),(1358,134154915602585),(1359,1085492869623087313),(1360,9298267031714425143508),(1361,1094477526070542490),(1362,35738154614798),(1363,139104060407869),(1364,62128917250127),(1365,999920078119674058),(1366,8855274888140710928435),(1367,5800932572261017090843213941587974),(1368,8302034753247350628509),(1369,1013430876330533009),(1370,1094477526070509718),(1371,9076892583234264277146),(1372,869297544567718041),(1373,139104597319868),(1374,135256306548905),(1375,122059885224090),(1376,19193348121),(1377,1094498968359362743),(1378,9334921798841533825192),(1379,8302034753246612430993),(1380,70375254491224),(1381,1108012515953549478),(1382,270248416054059033),(1383,8634076146573720010956),(1384,252231819058135054),(1385,123709823336523),(1386,1441220604597829661),(1387,1135039057962737692),(1388,7505387856700126030729720984199195),(1389,13356005721448725102666),(1390,576514083919568918),(1391,869298094524833945),(1392,133604757135541),(1393,3473536),(1394,563012083009781840),(1395,134155989737656),(1396,1026944424662892697),(1397,134702725243050),(1398,4722803380417380696078),(1399,157234122432534),(1400,9297861658262958252112),(1401,96218677321870),(1402,4722875446257688649742),(1403,576524531696156754),(1404,13577312604388663763017),(1405,129207784300683),(1406,2744448),(1407,576504187979350030),(1408,8590147606),(1409,70374045958161),(1410,1108013066179059865),(1411,9076843046387410739406),(1412,13577312604388730871887),(1413,106115020071065),(1414,9335079442970366541992),(1415,3408000),(1416,576529479565672540),(1417,1053944578997272718),(1418,9076843046387410649288),(1419,9597616150),(1420,70374650331158),(1421,576517383058481174),(1422,113259563843727),(1423,1108019114164265170),(1424,37782916796576828725092408),(1425,102815948390415),(1426,1990878),(1427,576514084792033297),(1428,123617277192009961460531234),(1429,3514711),(1430,282270278373169389826809610246),(1431,1139540462862344349),(1432,1504317179809054790),(1433,125358889861273),(1434,28723388481),(1435,576493191252230170),(1436,76473524235190092762087592),(1437,869297544366366874),(1438,999913480378728583),(1439,1417361),(1440,827011653689239581708784320526),(1441,19193585690),(1442,15200693613227128840217),(1443,67103057766469779151585335),(1444,139102986444981),(1445,12322934004627232383050),(1446,1067476821644869837),(1447,2015457),(1448,8486502187386772472008),(1449,10552546495649674813462),(1450,576493741612023834),(1451,16309346529),(1452,2015439),(1453,2028448958170856148560897942634506),(1454,7637758287067730985106),(1455,8892357587952868196564),(1456,132506990731472),(1457,1108001519159402643),(1458,127008761381033),(1459,1103484725191131290),(1460,134156593717464),(1461,1040455771153162409),(1462,133605830877365),(1463,170428060852274),(1464,9335137989768072790221),(1465,133604757168309),(1466,16309346526),(1467,135256105222313),(1468,157235464585233),(1469,8228076619823156764810),(1470,134705946730703),(1471,1089993169171595410),(1472,1585320401054597185),(1473,1000293334364073784938147889181),(1474,1040432681274515591),(1475,129207784521915),(1476,8590467128),(1477,7121294492848293650486),(1478,12507189738243388162054),(1479,106115422724249),(1480,76473413581748347780825288),(1481,8228072115123816439946),(1482,30790016974862),(1483,30225912763214154443350056),(1484,1080990368231456839),(1485,19193585678),(1486,1139540462862344379),(1487,68727060914256),(1488,1486230763086635051),(1489,76170813065820640186957912),(1490,1139543761531396253),(1491,1892574),(1492,73450914551760238665121996),(1493,111230510447942461811466320),(1494,126456051843095),(1495,9298240006267967611082),(1496,13577366650333038239821),(1497,9298240006267967496396),(1498,11409670183),(1499,1666466560019808338),(1500,15503966391),(1501,157235464552465),(1502,103366643761299),(1503,1914089222441812010),(1504,70374045990929),(1505,9298267031163595464819),(1506,175930249584699),(1507,1139540463399305416),(1508,123709823844512),(1509,544755278406032920444406988938),(1510,8590139406),(1511,15090724718074006839310),(1512,134702725243034),(1513,9076843044736666706073),(1514,1099005866924220569),(1515,56831271429371022594806211699009929250),(1516,19194404919),(1517,940908786764365277938059804729),(1518,8389140539),(1519,891425031278863905493223071816),(1520,6936818015217612414998),(1521,19194405007),(1522,175934545068097),(1523,111230252301609621911380076),(1524,74356907742013834306756762),(1525,9335079444071958773914),(1526,1094496768799236243),(1527,8412715207792929251482),(1528,103371643899063401802514511),(1529,10552465453950153457742),(1530,9335147005214604058805),(1531,1504253408134668358),(1532,8296332496021207130562548075782162),(1533,12619095225769453584454),(1534,1103514961828012178),(1535,1026942225639629000),(1536,130305953980587),(1537,1108012515215065193),(1538,8855365002463449587776),(1539,1026934528051200142),(1540,8966176092743364329652),(1541,1053956124741918855),(1542,1000363754735977369684345946182),(1543,132506923581645),(1544,8412584596254762442891),(1545,100957481266335730660638790),(1546,10201784459),(1547,133606435209397),(1548,1612416770911297606),(1549,123615579938415747535069190),(1550,133605830877331),(1551,55497419007054343252594314072614830150),(1552,1139516821147566234),(1553,623992811276126011666770133146),(1554,133605159772313),(1555,98416425255046),(1556,74357904041848494076903570),(1557,8929066404872709161106),(1558,4722803382616403951638),(1559,1139543212648243401),(1560,1089993170380030154),(1561,8929066404873044705419),(1562,12322934004626023915534),(1563,1108013067185963079),(1564,157234122645533),(1565,12618608887593540714578),(1566,1540287703315791951),(1567,9298244509316631068873),(1568,76171219020332837369405644),(1569,927843788289327131),(1570,1040432681274695830),(1571,8276094666767776804783863443873858),(1572,788210208669253766),(1573,1666447868389384242),(1574,1026944422649266333),(1576,9335137998015148269772),(1577,71031291808897980798419078),(1578,73148646162831638923952332),(1579,1094477526137757862),(1580,129207784562858),(1581,8412728729584243286161),(1582,125359158263965),(1583,55497419007051623021921723318199173186),(1584,596756620582909863266388402376),(1585,1094477525197996179),(1586,29922832695026112912244742),(1587,74357498236005666428141735),(1588,74357866968201516813566098),(1589,135256306286681),(1590,12618608893642466050130),(1591,128108541386920),(1592,8634112154473641828406),(1593,927841588461174810),(1594,188024206442515),(1595,1053944578527314058),(1596,138548935139356),(1597,8929305058264664907793),(1598,127005875183751),(1599,8276094666766854454060031758835741),(1600,564568062428483459448483029142),(1601,133605159788725),(1602,1108018014988288166),(1603,564568668182836511250916311197),(1604,139104597278893),(1605,106115422920864),(1606,157233853972505),(1607,130307027779789),(1608,463924093234888721),(1609,128108541304966),(1610,126458401448070),(1611,132506654998701),(1612,13651113095330943262770),(1613,132506990543049),(1614,1139544312159985846),(1615,129207784546474),(1616,11031450212346624032774),(1617,13577380161131920351249),(1618,15772115115),(1619,1080966175620202523),(1620,1094503917571063974),(1621,1139533316036952245),(1622,4868332964280543353680240044605467),(1623,5801016763971969805713629325148170),(1624,1089967324742025232),(1625,1630433370859986986),(1626,1026926829993582734),(1627,86447162084859751961198606),(1628,842269349062525062),(1629,864790096045736000),(1630,9076622340865188372615),(1631,102816283992218),(1632,129206576603271),(1633,1040455772025577638),(1634,9076838540037661704326),(1635,10552596069886634491959),(1636,999912930287337611),(1637,12886138894),(1638,102816753819818),(1639,1035941726299537547),(1640,6862977020473640075402),(1641,1139539913509036205),(1642,102816082665626),(1643,1108012515215089830),(1644,824254950485975175),(1645,9076631350813624942742),(1646,13892722831),(1647,68917073752787109704630425),(1648,74357830277400092577464488),(1649,8412584596254762442899),(1650,9335151511563211866284),(1651,626471413208682846405227020459),(1652,1058470170803527855),(1653,135255434240206),(1654,15385147569556775780426),(1655,1035951069798907993),(1656,4908900264202669317568314295066731),(1657,1085496717980590253),(1658,1585329197751697487),(1659,5111766454132002641836232678457457),(1660,139104060137653),(1661,72846193360510996046348500),(1662,127557845835945),(1664,1139544862318485692),(1665,999920077649698973),(1666,1058470171273437386),(1668,127008761110697),(1669,129206576603278),(1672,134704335896755),(1675,8929287102146378956914),(1676,1053925882802741337),(1677,1053965468308422745),(1678,1089994265327452249),(1679,74357866968202067710476454),(1680,8892344075503443116185),(1681,133605831098546),(1682,123708011675801),(1683,135255500980313),(1684,135255299981464),(1685,6936818041062713122950),(1687,1103511113872875695),(1688,124528694319555208301748304),(1689,8855364996965891448886),(1690,1026944420837302426),(1691,65288783476248604570755208),(1692,193138594659002634868287946758),(1696,13208386729564038815782),(1697,1058471270650429582),(1698,9298086833846011830353),(1699,7600761199081552486428),(1700,1135033563760001095),(1701,9003092073048182218919),(1703,9003092073048182218902),(1704,114363102445710),(1705,8265069165717538734161),(1706,8191291231260732743815),(1707,127555631227030),(1708,1058467972115931278),(1709,9298240006267967209642),(1711,123709823729818),(1712,6567734527056520831059),(1713,1103504516803125429),(1714,1139543211641364653),(1715,139104060448956),(1717,1062978719843836079),(1718,124806650757288),(1720,8412557571359201657000),(1721,1026919682631073959),(1722,8929151952371149840465),(1723,30225396254380090508771338),(1725,999920077112828061),(1726,1089933789302071357),(1729,609135415000036175628993880199),(1735,1135039063265132714),(1736,122059884806219),(1738,1040432681274720431),(1740,601709892007997351097684795526),(1742,1135040162508054697),(1743,73148572389366691179987105),(1744,11437499272096421175318),(1745,1022419932166848682),(1746,124806986391724),(1747,1139513522210095258),(1748,122608969900166),(1749,1053941280395296874),(1750,8228072111824878903446),(1751,846779546028318867),(1752,1026919682631098536),(1753,927840490828922958),(1754,9076626847213997572243),(1755,1974465),(1756,1292596872448065586),(1757,139104530268344),(1759,1008905284121591904),(1760,102264782405655),(1761,12215058455),(1763,102266795671575),(1764,28455182449),(1765,170428060852262),(1766,1288061932712206361),(1767,1022421031812800682),(1768,11806492703664571342873),(1769,94911671576630870917136428),(1770,1819518574713471015),(1772,16510656728),(1773,927843239607869518),(1774,1504258905759932430),(1775,122408351372412926619615298),(1776,1630397080600928330),(1777,123315045737123898500644930),(1778,74355800923858063028699251),(1779,846779546430816403),(1780,1058467972988395667),(1781,20771215915288153484462596383238602758),(1784,14351864159359312551942),(1785,134156593717432),(1786,1108019663852732569),(1788,563012083009732650),(1789,132506923409578),(1790,126458938384589),(1791,74659582089924692397269145),(1792,1013416031379955869),(1793,133605159870645),(1794,14351864157160289263626),(1796,139102986346675),(1797,123709823795354),(1798,68917073743777711762178193),(1799,8892357587953002447008),(1800,8412728729588269785233),(1801,139104530170044),(1803,10588949045255738941466),(1804,2028404386283927211470834052063238),(1805,106115490029728),(1806,72846193360510994972483744),(1807,8412728729587464896672),(1808,8412728729587464536221),(1810,1010270902270495160034423898162),(1812,53330676514872),(1813,74357904082392436937375878),(1814,1062978718233125037),(1815,15772237997),(1817,1139544312495521976),(1818,1139542662825025715),(1819,65289410679054060817121425),(1821,13429788193594314154028),(1822,66497856869815823421882521),(1823,127007083389081),(1824,576519582752784426),(1825,4722884455657577725994),(1827,68917073752787109772099737),(1828,74357866968202067710435497),(1830,9335079445721964486801),(1831,4766930814040091064588401508540555),(1833,76169411027718040785748122),(1835,22951780374),(1836,1441222253865263145),(1839,195614475623089175148057739279),(1840,932341341542989959),(1841,1049438776252481590),(1842,138554573062273),(1843,1008911879848534080),(1845,9076897085734312673432),(1847,1139533315768230041),(1848,15369756888),(1849,9335119933581074186256),(1851,139100771688602),(1852,9335137991415326679195),(1853,9076626847211648532614),(1854,68916999794653686249390248),(1856,9335079425928473149594),(1857,123314123386407213708361757),(1858,8929264587446643253417),(1861,20771215915288153484462613428554760226),(1862,1103507265045233832),(1863,1085490120239685785),(1864,8228076619821747495046),(1865,4722884429816101527578),(1867,1612345298024783910),(1868,8855491110951476633678),(1869,1108004268274024629),(1870,7859141725703172726934),(1871,1080962878159519856),(1874,120959836307539),(1876,139103993323693),(1877,68917073743773313178796185),(1878,125356406562984),(1879,157234122432526),(1880,9335151511563211907253),(1882,9335147001362890719400),(1884,9335147007963584495797),(1889,9298239962829606887517),(1890,1134990677303369817),(1892,9298240005716868702286),(1894,8117436682278578372756),(1895,8191345276107340619915),(1897,8929151952371149709393),(1898,9335147007963316027559),(1899,623994928667391429176039235764),(1900,1035941176878358592),(1902,8670987639219748421766),(1903,74356575772678101706883206),(1904,76169927396920721639481432),(1905,1080947480969617497),(1906,837753100084912186),(1907,702645111263797276),(1908,13577312602188029632529),(1910,1099011915513651410),(1911,12322888965331215327246),(1913,9298240005718076661856),(1914,157234122432537),(1916,8929093430319905046642),(1917,67706967192906584519057504),(1918,68917073752780512433537177),(1919,609136323207223064474328334504),(1920,16980418785),(1921,1581225),(1922,842273747645841542),(1923,10552618576337484054640),(1924,10552573540341210349670),(1925,1414199006430904349),(1926,10552672619533012271118),(1927,10402922518),(1928,8633913992243559088167),(1929,10552573523844911292438),(1930,9335106467319795687581),(1932,68915671633582329186009230),(1935,12684623937),(1936,56825306493165181198278796),(1937,1090003612719792144),(1938,1139532765609566362),(1939,203417369329699),(1940,72846193346994698733568198),(1941,9298023790046486437952),(1942,9298023784551680098363),(1943,8191345276107676557466),(1945,70729023424472431063023751),(1946,1026944424662917323),(1947,9335151503311975456923),(1950,16175112400),(1952,129758144512187),(1954,911196412064095052748571549750),(1955,76171219020324041007947980),(1956,7707909915617228704051703931387933),(1959,1053957225595887754),(1961,1031443074810036376),(1962,702640712008826895),(1963,1134986279256711183),(1964,1974445),(1965,1094507216106094773),(1966,4722803382616336842769),(1967,132505648160937),(1968,8302034751047320739985),(1970,8412728729587464806557),(1971,135254427312297),(1972,1022423230030520473),(1974,1292565532004139034),(1975,73450656103665879947215002),(1983,73148867559781619311984662),(1984,8412728729588001800392),(1985,9298239976027773534337),(1988,76473487323685894948274265),(1993,74355837817346210112127114),(1994,1040455772025577647),(1995,827016488875797518287096037440),(1997,1026944424662876275),(1998,123160268374094),(1999,1974441),(2000,1139544861445783740),(2002,517946396499173405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24244df8d1d1591 0x1ad66a188fa8b0b 0x2a223dccba71249 0x10d2510c547158e) (w 0x4d459d44359c36 0xd440a9890e9537 0x54e69284d105ca 0x14946908a7f0991)) (q (w 0x141470e8a7e85cb 0x2892264c5251c1e 0x28965718a130f5a 0x34c2563c5131af5) (w 0x11244df89490d9e 0x33a41eb879c9677 0x30c21ebc08b03f6 0x33a450285130ca2))) (q (q (w 0x2e9c52283191136 0x30043504c4f91b6 0x144c1ee8bb51803 0x231c50282f90562) (w 0x1a0c09080771072 0x197445980fb1686 0x115c39286a9189e 0x226c01c88db0d4a)) (q (w 0xbe41564c4f8632 0x1a9439280ed1602 0x24bc11e8ed2855b 0x26fc44d8aa9129a) (w 0x1dc5524cff91f6 0x393c045810d11b6 0x20e43828c2b0632 0x7e400680e71236)))) (q (q (q (w 0x26fc7874d079136 0x1c00681069a1b 0x236c5f2830e9a1f 0x1cf4687808b056e) (w 0x26fc049822b0d9e 0x39c686889b03f2 0x18346be836497cb 0x24bc6588cf5086e)) (q (w 0x1cf43c187bb047a 0x23ec58186cf101e 0x226c4df80e717ca 0x34361b288da97cb) (w 0x309c18783191df2 0x1dc11581d3006a 0x2c04509873d0242 0x26fc073889b0d9e))) (q (q (w 0x1da403e844a9a1f 0x12443a987030d86 0x1a3453c83b70baa 0xc6456489490b6e) (w 0x301c69584f5079e 0x21f45258a53081a 0x226c48d891911d6 0x2a468781e31256)) (q (w 0x2f943ad80c70186 0x2b8c3d686cf0fba 0x2c04509804b00ee 0x34aa225c9bf01ce) (w 0x24cc4ed88db1e3e 0x1d6c61380c30896 0x112e5f289bf1136 0x3b4c67a823d125d))))) (q (q (q (q (w 0x25242158d5511f6 0x26fc36787831136 0x236c55383648bab 0xf3c2db85cd173a) (w 0x4842ea84f509de 0x2b8c580873d0f5a 0x24ac4df80e70d9e 0x112c5f28d0f03c6)) (q (w 0x1c0e11d88da86cb 0x173c343892f127a 0x13bc49983cf0b6e 0x1eb409084f506ca) (w 0x112c5718b010baa 0x24ac4df80e71136 0xd965f28d0f03c6 0x112e01a802f12c1))) (q (q (w 0x1d6c61380c30e09 0x2f941b285d58896 0x175444d43659136 0x1aa23b4cd070bab) (w 0x291c4b08a450b06 0x226c2ea876900b2 0xadc15888b280b3 0xade0d680e7049e)) (q (w 0xc6477c893d11b5 0x8ac0e982b7061e 0x1a943928a1300ee 0x74e44d81f901ce) (w 0x74c01c8c21047d 0x242444d81f90c4e 0x276c11f41d386ca 0x16452542b78072)))) (q (q (q (w 0x24ba187c1d30eb6 0x109c53c83c10faa 0x141c4cd8a7f1266 0x1dc7058abf09ea) (w 0x246c36787dd1426 0x31c02c892b01ce 0x30c15b8d2b0632 0x24240e98c270eb6)) (q (w 0x74e44d830f06ca 0x10c44978a7b1265 0x28f4730842b08b2 0x1eec3658bbb11f6) (w 0x226c48d86cf12ca 0x16401a892b01ce 0x24240e9802f01d2 0x8ec37f40e986ca))) (q (q (w 0xbc44d891b196a 0x74c074823f067e 0x3a61b2890900b2 0xb2c672874b1061) (w 0xae4459827b17fa 0x24f45c483190626 0x226c48d86a919aa 0x2c0409088db0012)) (q (w 0x74c07380e90072 0x5bc69b42b780b2 0x22cc165883109a2 0x33c215cc2c50b4e) (w 0x20c4497830f82de 0x22cc48782cb046e 0xb1442785a70572 0x7b449e8b890666)))))) (q (q (q (q (q (w 0xd94484889b0456 0xa401a80591256 0x236c01c81d3005e 0xa615b893301d2) (w 0x1bba02cc0351e65 0x19ba074c6a705d2 0x1a9c0fd8ccd15d6 0x26fc11f890883a7)) (q (w 0xae65ee88da856f 0x3aba1b2c0e702cd 0x263a218cf0b1322 0x22cc0688dcd09fe) (w 0x22c65a836f06da 0x2c3c5ee845711b6 0x49c44d891b0d4a 0x231c42782b71266))) (q (q (w 0x231c42782b708aa 0x115611d8d0c81a3 0x32822c1c4370ee9 0xc0412581eb0162) (w 0x5d406841eb8606 0x149c1df854a8497 0xefe22a889a8607 0x242222ac52911f5)) (q (w 0x1fda2eac5251676 0x3e24299462785c6 0x2fdc3b946ef9212 0x262c07a84af17f2) (w 0x19ec67a8ae31602 0x2464475887d086e 0x2de4791474b937e 0x252a3adc6fd1136)))) (q (q (q (w 0x1da62928909137e 0x26fc3ad874b125d 0x1494484876908aa 0x1d6e257841a8e97) (w 0x2c141628b8911b5 0x183c2c986a70cea 0x253425d86cf0f76 0x1da62928909137e)) (q (w 0x19c04f808108a9 0x243c42780df02ba 0x8dc4078319027e 0x1da4497823d077e) (w 0x48444d894909ea 0x1b3c36a873d0e96 0x19e2928909137e 0x242422ac5291da5))) (q (q (w 0x2fa442746d58a4a 0xb145e28333118e 0x1cf4353893d1712 0x1bbc4998cb10d9e) (w 0x1b5404d8235121e 0x48444d84bb0a5a 0x26fc36787830e96 0x1b5603385251212)) (q (w 0x236c658823b18f5 0x38f448746ef9136 0x115444d823502d6 0x24f418c813f109e) (w 0x1b5456484f50dde 0x1d2c09089bf00ce 0x2c62033c5251212 0x3bc4a68a130826))))) (q (q (q (q (w 0x26fc29488fb1a3a 0x19c41885251212 0x1d6a22ac21900cf 0x24ca36acaa9086e) (w 0x203c4638bdd0baa 0x8bc49788db062a 0x1154118822d0426 0x226c3a5812100ce)) (q (w 0x325c2ce80e280cf 0x115603386a881c7 0x1ee22eac0770d05 0x374c12886c50b2e) (w 0x22c03088b3118e 0x1a1c2ed893d11b6 0x226c48c887d0c1a 0x1ccc36787bb00ce))) (q (q (w 0x24cc2d68601161e 0x18453d892a80c3 0x1d4c52a87111266 0x1c741dd85cd139a) (w 0x24bc487860f0c1a 0x23ac11d822d0466 0x1b3c3dd889b1232 0x25344a4848f09ea)) (q (w 0x26d44874061937e 0x1a7c2e686530c1a 0x3a2c49986a11346 0x197426088b30592) (w 0x226c48c88eb10fa 0x1aa418c84f5137e 0x18446d893d1712 0x1eec033894d1292)))) (q (q (q (w 0x1f12030c9bf0d9e 0x1a242e7892b19ee 0x2464475892f0e3a 0x24f418c87dd1136) (w 0x1cf44998bc5118e 0x14b41db89bf0d9e 0x10fc407425180c2 0x2ca408c877302d6)) (q (w 0x22cc48782c901be 0x8dc2c2865d0462 0x23ac43e825108aa 0xb14295889b1232) (w 0x24f4199884f1712 0x24cc5e288c70052 0x19c4df86cf0e7a 0x466030852d0976))) (q (q (w 0x20e418a8de11255 0x1a1c6bd8135079e 0x231c08c8ac909ea 0x24cc1998bc5109e) (w 0x1eb4367873d1136 0x26fc49e831915c6 0x2504407411980ce 0x10dc22483fd11f6)) (q (w 0x8dc4978c4f0bf6 0x226c2dd86a1121e 0x462128c31900ce 0x3e4a1dbc067174a) (w 0x182c18a8a630272 0x16ec12886a1042e 0xc641af889b0052 0x4645c482c5127a))))))) (q (q (q (q (q (q (w 0x26fc0338ac909ea 0x2fc10d402980c2 0x2c340d2827d0192 0x1974724891b057e) (w 0x18ac48742179136 0x3b7c67f421b89ea 0x48479284ef16c6 0x69468f81bf1602)) (q (w 0x392410b80e70436 0xb1418c889b0cba 0x281456484f51712 0x19c4df893d0052) (w 0x2d1c47d42178232 0x22cc4c6836700ee 0x2464475887d042e 0xa446380610856))) (q (q (w 0x802014c067137e 0x1c743b9421780ce 0x1b141b38043125e 0xc7410b88b30592) (w 0x2464475887d118e 0x2e2449e82850d9e 0xa425d8119137e 0x10c497421b876e)) (q (w 0x1b143b9842d087a 0xb2410d884f065e 0x2464475887d1166 0x2e2449e828500c2) (w 0x46401484bb137e 0xa603086ef042e 0xae2030c067174d 0xbe44b341198496)))) (q (q (q (w 0xd7c01c8b010fde 0x26843a887d08437 0x94601489091236 0x5bc42783331a2d) (w 0x20c426882510a8e 0x24f45c483190596 0x2424033835f0072 0xd3453742b98052)) (q (w 0x24bc4878b9f1266 0x236c11d8233045a 0x24ac44d855f0572 0x9441df42b98856) (w 0x1752128c35f0072 0xafe35284570546 0x2e2416584d11061 0xd7c01c80291212))) (q (q (w 0x1cf41288545076f 0x19c1af80390d9e 0x1c0c01489090572 0x246c7c042519136) (w 0xae4014890900ce 0x35d415f8424877f 0x76c46d823914f6 0x213c36787bb0fba)) (q (w 0x1d445ff8933056e 0x226c48d84f51342 0x24ac014890900ce 0xefc128892f0572) (w 0x1dc79a8424857f 0xadc5818a1311f6 0xa448480671236 0x16ec46344558572))))) (q (q (q (q (w 0x8cc1168127121e 0x3dfa2afc89b1602 0x3b422a8a890586 0x5ec0be8831101e) (w 0xefc12880611236 0x242415c82bf0a92 0x236a128c0670052 0x9461df8251076e)) (q (w 0x19c199830f109d 0x264a15cc0291212 0x17e46b342bf8a3a 0xae449982bf140a) (w 0x2e2418c82cb1062 0x24240338601127a 0xdfc49582a30052 0x141c67d42b984a2))) (q (q (w 0xdfc0338ae9057f 0x246c01489090702 0x20c41658b88861f 0x94415c892f061e) (w 0xae44978a9f187e 0xdfc01489091236 0x3bf215cc2510702 0x7a4512430f82f6)) (q (w 0x12c091807d11f6 0x323419b8a131606 0x213c17a8a7901da 0x5d412584f5101e) (w 0x23ac2a585451ec2 0x1a9422b86cf0fba 0x226c11d892f0b9e 0xc3c41889331256)))) (q (q (q (w 0x9441bf82b911b6 0x246c03380291212 0x2424128837f1512 0x37721dbc91b0052) (w 0x119c47d880f0102 0x24241db842b08a6 0x94403089250052 0xf0a1dbc9650eca)) (q (w 0x114c1db838106fe 0xefe014890904a2 0xf0e01485071211 0x5d46e1855f109d) (w 0xc3c1db82a30a92 0xdfc15c88db077e 0x19c014890904a2 0xae61db83c31236))) (q (q (w 0x141c187c4cd0a89 0xa4484823f00ce 0x1840768f7e876f 0x54c418846708a6) (w 0xe412883b708ca 0x242415c823f00ce 0x1ec41842518052 0xe411f8153072e)) (q (w 0x10ac030892500ce 0x119c407845311f6 0x249203dc0291212 0x204497806115ea) (w 0x203c22988fb08ca 0x1ec014890908ce 0x1f1408c88c680f7 0xa4484889b1266)))))) (q (q (q (q (q (w 0xf5a08cc061148a 0x2a2412f4153867e 0x2424033891b0232 0x1ec1bf82510052) (w 0xe0461782be847f 0xc845a2883084bf 0x34446d85190d9e 0x19c48d88c70496)) (q (w 0xadc49980291212 0x92e26f8c2281a3 0x92c0a7814d1071 0x33a40fa823b061e) (w 0x246c11f825f01a2 0x2914014890900ce 0x1ec44d825100c2 0x246c1bf807b1c3e))) (q (q (w 0x1ee014890900ce 0x1dc04081210d69 0x5e440786831686 0xa8c01489091236) (w 0x19c48d876281a3 0x134406880291212 0xa448482cb1062 0x115c46d807b04a2)) (q (w 0x236c5c480390d4a 0x2d2448740678072 0x246c66989a10466 0x24240308a451136) (w 0x2a1454440d18052 0xb9c1b8829d0cee 0x8b408c85ab121e 0x226c48d823b0466)))) (q (q (q (w 0x242403d825100c2 0x94406880670052 0x22ca014c06700f6 0x32ea014c029042e) (w 0x8dc1188d95199a 0x18604588d3138e 0x19e6ca8dcf0621 0x163c20c85930ebd)) (q (w 0xf3c3ff80330876 0x864717822f13a6 0x234c01c81d91ae2 0x23344b080770cc6) (w 0x23640e0826f16ba 0x1ee04581fb00c2 0x10ec5dd89f10be1 0x39ec0448e4f0ffe))) (q (q (w 0x1ec622803101ce 0x234c1378b5d119a 0x23640e089610cc6 0xc604581fb00c2) (w 0x30c66c8a4710c1 0xc43df870500ce 0x3052018c08b03f6 0x164c114406185ae)) (q (w 0xe458b89fa80cf 0x1efc03dc0e70116 0x76416c8db081a3 0x22c46980d103e2) (w 0x2bf408940d19b2a 0x262c033860e8233 0x10ec3678ae30f76 0x19c25488cc80cf))))) (q (q (q (q (w 0x270411788d90ffe 0x347c1708cbb19a2 0x3413280c9019a 0x70433188d30072) (w 0x19e045803101a2 0x182417f86850c49 0x1eec36687c31c4a 0x1b3c3528b0f0e7e)) (q (w 0x78c2c9854f166e 0xdc66c858f1986 0x23643e38861002a 0x6840d2827f149e) (w 0xe4033827d18d2 0x198c2b988cb10be 0x93c45b85ad0382 0x22c018802901a2))) (q (q (w 0x2792018c08b1112 0x7747568cbb043a 0x22c469847304ce 0x222401880d10382) (w 0x89c44440318116 0x12ec33f40678116 0x3e541c680391632 0x22240e080310aaa)) (q (w 0x3463480e70116 0x3a140338a3f1d5a 0x15540e0866311a6 0x19e04588890062) (w 0x19c0f68d091ae1 0x2224018855511a6 0xb6475640678116 0x19c6ca8b6b11a6)))) (q (q (q (w 0x22c44480310aaa 0x22c444807b00cf 0xb8c5e6881e80f7 0x27ec03b807b188a) (w 0x22c444803900ce 0x9cc66587be80cf 0x19c04a809310c2 0x3a03dc08b1112)) (q (w 0x234c04c823100c2 0x2702030c08b005e 0x77c03087bf051a 0x22c444807b11a6) (w 0xb5c60a87be80c3 0x8dc118800f04ce 0x1844fc80330132 0x1ec444806711a6))) (q (q (w 0x99c4e040618116 0x234c03080d19b2a 0x18604580671112 0xe42c987bd1945) (w 0x4620a6c7ff11b2 0xe40a689f9071a 0x233403088d91112 0x18604587ff00f6)) (q (w 0x1ee1c680390231 0x237425d85cf06f5 0x1ffc4678dbb0ce6 0x1ec46689e70116) (w 0x7644fc8d950c5a 0x23641268d0903ba 0x19c01888d70cc6 0x1844fd82130ffe)))))))) (q (q (q (q (q (q (q (w 0x32ea03dc08b1112 0x84c03d823705aa 0x19c444806113f6 0x20446640618116) (w 0x3c6451880c3038a 0x234c51f8c57156a 0x233203dc0770116 0x17c4698081180e)) (q (w 0x19c3ff807b00c6 0x18403b89fb0382 0xc604580311112 0x32ec13382d91b29) (w 0x22c444822f046a 0x2b62018c03100ce 0x144c23b84ef079e 0x2abc0b140619e4a))) (q (q (w 0xc845ed87b480cf 0x15646078ba880f7 0x46625d82f28187 0x20ba0a6cca90051) (w 0x22920bcc6b11b6e 0x339a0e2c7fb0102 0x8b45628a8d0c9e 0x77e19f823b0466)) (q (w 0x54c52284db174d 0xcfc53b8ce51072 0x2b14329823b03be 0x7b430541538466) (w 0x54e04581df02a6 0x1ac445341df8002 0x5e441241f59162 0x85e32d858a82f3)))) (q (q (q (w 0x87641780f11161 0x152a114c0071989 0x1a5c353867718de 0x8fe01c83710736) (w 0x92e40886ab1019 0x22c45a86ab1161 0x1aac48e42518072 0x2dd4014425f922a)) (q (w 0x5e60bc8038856f 0x20ca15cc5711d19 0x1aac49142bf8d56 0x141c70542d5924e) (w 0xcfe31d8028861f 0xdee49686ab1251 0x18841dbcd230051 0xafa1dfc4770a9e))) (q (q (w 0xe4045821d01e2 0x1ac46df421d84a2 0xd3437f42bf9d3e 0x240c35889228787) (w 0x196c633821687af 0x23bc35888f888ab 0x119e0938f6c88cb 0x5f43e08e4d1441)) (q (w 0x193c758455f8a4a 0x68c0d38f828b0b 0x196c11f45d58352 0x231435588c88bb7) (w 0x1754283869a8be3 0x103a315c5710ade 0x11c42a3846f12b2 0x21ec283879b0abe))))) (q (q (q (q (w 0x103e31585250072 0xc8e19182550601 0x2a0a237c2e7057d 0x1a7434f83c70bd6) (w 0xb9c1a686530cde 0x2a4401444718072 0xe4176846e8abf 0x18ae64e8e3288df)) (q (w 0xc3c12c87c31895 0x18f409d80290dea 0x3c0088eb51b9a 0x1fac3c6885d19ca) (w 0x3c541168ac5102e 0x8cc04589cf0786 0x469285251b6e 0x8b415f463b8072))) (q (q (w 0x4119863b0786 0x103a1e1c0391b6e 0xe46db846f06de 0x273c238802088df) (w 0x27141b444718786 0x200a1b4cee30a62 0x5e2298ce730d62 0xe404581f506d2)) (q (w 0x206447c41798d62 0x19dc1e283c10196 0x22c0fa817909a6 0x2922065c6b10072) (w 0xe345cc8c59044e 0x31641138d0a82f3 0x32c21583cb06d3 0x411c86b102f2)))) (q (q (q (w 0x32e2ae865b0072 0x5e621583691aa5 0x31641ee82271271 0xeb423243698d4e) (w 0x32c483817906d2 0x196c2ae83d70a62 0x7d427a89c308e2 0x194c55d869d0d3e)) (q (w 0x411c89cf0b5a 0x22c1e18db708de 0x12143d840cb8072 0x4429281750a0e) (w 0x194406582bf158a 0x22c23783710c56 0x401c8db70466 0x411683c3139e))) (q (q (w 0x20461a40cb8072 0xdb420782be82f3 0xd44000823b0466 0x32e01c80cb069a) (w 0xa20facb570051 0x176c2a342bf90e6 0xa740658e030ce2 0xa21a8c03906e2)) (q (w 0x26f42f84369964a 0x40ba80d318f2 0xe40458dc304a2 0x32c4ec8e6509a2) (w 0x17c409389e0875b 0xc641a5833915ae 0x28cc12883ad06e2 0x4119822d1f06)))))) (q (q (q (q (q (w 0x276473284d11b86 0xeb601c808b0196 0x32c4ec8e6503ea 0x26f412841f5835a) (w 0x17c21e0c0cb13b2 0x5d463c83c115d6 0xa44a8837101f6 0x7d47018671048a)) (q (w 0x28cc1288e65035a 0x2764065822d1f06 0x196c00080390466 0xce4069837083eb) (w 0x3e0c5198e650116 0x8cc4ec80cb045a 0x42a122c0010072 0x28404e84470282))) (q (q (w 0x65c38481b50032 0x27b447683270d7e 0x97c093897914b2 0x8cc1168f8304fe) (w 0x7d411580770ae6 0x94401482450be2 0xe411c824b13ee 0x61c06589d90002)) (q (w 0x28cc7008e648033 0x2764065822d1f06 0x27600080390466 0x2b4415881cd0031) (w 0x1bdc36386e104b2 0xc6469286f90dae 0x3abc37a873314b2 0x9440fa822b00ee)))) (q (q (q (w 0x17c404e8ad7024e 0x27647328029048a 0x3ec01c80010196 0x2d5c06589d904a2) (w 0x6606589d91cca 0x39942a081cf1c05 0x2764065822d1f06 0x6400080390466)) (q (w 0x3abc0938e168143 0xce45da85f100ee 0x8b47c182510632 0xa41d6809d15ae) (w 0xe411980cb0142 0x2e8a085c9d90002 0x150c2f8897910c6 0x27dc085837101a6))) (q (q (w 0x22c25d8a8909a2 0x28cc2ea82511cca 0x8e404e8ad7045a 0x32c4ec80010072) (w 0x42e05080290032 0x154412c8db915dd 0x2bac1bd85f101f6 0x94433b863d1ab6)) (q (w 0x8cc1168f831466 0x27456b80010072 0xa406589d905aa 0x42c00c80a1148a) (w 0x15442e2892c8283 0xc9c36287d3092a 0x6bc39987c314b2 0xf044bc86f5030e))))) (q (q (q (q (w 0x97c12c8aef024e 0x27456b8f8304fe 0x284522802905aa 0x5042d5837f0bfe) (w 0x411680190466 0x94407d89f70072 0x17c204ec0cb13b2 0xdc404e81cf81a6)) (q (w 0x28cc732808b1a4a 0x401c80cb045a 0x8fc2a6409d93b2 0x504637809d06da) (w 0x28cc00c80a10216 0x27647328233045a 0x6606580390002 0x8cc75686a71d35))) (q (q (w 0x399401c80010a8e 0x6410a8a330baa 0x27601c836d0196 0xe6a050c36d0071) (w 0x3ab41a88e030d4e 0x28cc04e80a10466 0x6401c8001042a 0x27606585d51cca)) (q (w 0x78c12c846715dd 0xa40e780a18032 0x8cc0458ead1c06 0x10d407d817518f2) (w 0x399404e80190baa 0x32c12880390002 0x2b342f8409d93b2 0xc641a5833915ae)))) (q (q (q (w 0x27dc01c801903c6 0x32c04e8e6509a2 0x10d429d8b748217 0x13342a085ab0216) (w 0x8b473285d51b62 0xe4000823b0466 0x50604e80190196 0xa40ba80a115ad)) (q (w 0x134410e82510282 0x411d809d1cca 0xdc204ec0cb0072 0x36c42f8809d0216) (w 0x8b451980190466 0xe4000823b0baa 0x34c21a409d8196 0x17546d8809d0672))) (q (q (w 0x8ec119822d1cca 0x22c00080cb0032 0xe637e80198072 0x2d0a04ec0771125) (w 0x6458b40a18072 0x34e00c893c8197 0x645e0410b8632 0x73e63180288283)) (q (w 0x231446c89691279 0x306c0b241f58032 0x1b2c3b980f901ea 0x25945648b01085a) (w 0x232c42f80191292 0x35210ac8cd11a2 0x1b2c3b98cb7010a 0x25244b28ac9085a))))))) (q (q (q (q (q (q (w 0x8540908127116e 0x233446888cb10be 0x2b7474142158032 0x64042816101aa) (w 0x1dcc76c8bfa843b 0x228436180310ede 0x8745808b4301ea 0x232c42f8083010a)) (q (w 0x13f427c88cd11a2 0x2594365899f1366 0x7cc450423f8032 0x2e6c0738121116e) (w 0x8fc50981651d5e 0x6430e89650d96 0x233c41f8529042a 0xbc454c42158a4a))) (q (q (w 0x8d41178736847f 0x92e00c8964848b 0x284a128c01912bd 0x64581425f8032) (w 0x2fdc1f58b1085ab 0x214361875d1826 0x1d9420a841b009e 0x2eea1a8c01912ca)) (q (w 0xdee00c84390e3e 0xf7c2948c5d1d9d 0xeb64f280288737 0x9f21e0c559182d) (w 0x1984014427d8c3a 0xf5e32c80288787 0xa2133c2670051 0x9b4014426b84d6)))) (q (q (q (w 0x103e325802884db 0xa2223c64f0051 0x18dc01444658c66 0x11be2ac802888cf) (w 0xa2238c61d0cad 0x18742aa453192de 0x150e31680288a77 0xd822a6c6310051)) (q (w 0x187413d43618032 0x14de00c853684f7 0xa2299c0190a65 0x193401445558c8e) (w 0x11fe23f80288ab3 0xa2242c61d0909 0x18bc01444838906 0x176e00c860c8bab))) (q (q (w 0x1a3a2f8c0190c21 0x6430445ff8032 0x183600c868a8c13 0x1a3229ac0190a69) (w 0x197c01446118032 0x9c613880288c57 0xa213cc61d04f1 0x9cc014462d8c92)) (q (w 0x183e00c860e84e7 0x296a317c6fb0051 0x187452246318c3a 0x18de30e8aa08c67) (w 0xa231dc0191591 0x2adc01446479586 0x192e38380288c93 0xa2326c01912cd))))) (q (q (q (q (w 0x644a3464f8f2e 0x196657080288caf 0xa232fc0190fcd 0x643674661928a) (w 0x1a0e00c86a48cc7 0x2c3a342c019133d 0x64571468b8032 0x1a3e00c8b368d1b)) (q (w 0x1a22352c0191601 0x187462a46898032 0x1ac630e8c308d57 0xa235ac0190fd1) (w 0x2fb401446cf9906 0x3ae30e80ea8daf 0xa2377c0190ef1 0x644a645c98b92))) (q (q (w 0x41608280288df7 0x1a5a37ec61d1865 0x644aa46978c3a 0x1c1e30e87e48e07) (w 0x2bda13ac2750051 0x278c01447098032 0x1c7e00c87ae8e23 0x30b23a5c0191291)) (q (w 0x18746cf475f8032 0x1da630e8d9c8ec7 0xa23bccdbb0051 0x30a4014478d96e6) (w 0x1ce639c80288f2f 0x37423cdc01910a9 0x6457f47af8032 0x1fe30e807e8f63)))) (q (q (q (w 0xa23dcce130051 0x2fd401447bd93aa 0x1f065b680288f7f 0x390a3e3cc9d0051) (w 0x25fc01447d18032 0x1f9e00c8b548fcb 0x2b723f4c0191cb1 0x18743ce47f78032)) (q (w 0x203e6cc80288f3b 0x3a4a39ac7350051 0x3ae401448198032 0x213e30e8ed69063) (w 0xa242aceed0051 0x187472448619daa 0x21ee60e802890e7 0x3d72203c61d080d))) (q (q (w 0x3dbc014487d8032 0x226e7ad80289113 0xa2108c0190421 0x187451348b39546) (w 0x126630e8498918f 0x2e2246dc61d1351 0x19401448eb8032 0x23ee4f7802880cb)) (q (w 0xa2334c6690051 0x18745fe49099c06 0x1f6600c87d8921f 0x250a340c0190d01) (w 0x643b349198032 0x11ce23980288ecf 0xd8a48dc0191635 0x150401443638032)))))) (q (q (q (q (q (w 0x249600c8e408a83 0x2f9a20fc41f0051 0x1874351492b8032 0x24be00c89f28d47) (w 0x2c622fcc61d0bf1 0xad401449338032 0x14e600c8538856b 0x2bc214dc61d0535)) (q (w 0x7cc014493d8032 0xb0e30e82c283e7 0x3b824a1c61d1855 0x6420049458032) (w 0x251e00c8af48803 0x182a49fc019127d 0x2c7c014460b8c3a 0x252e30e8b7e9293))) (q (q (w 0xa24a6c01915d9 0x6463942218442 0x2556604802892a3 0xa24acca1d0051) (w 0x2ce4014489d913a 0x1fbe00c87ee92bf 0x311a4b2c01917c1 0x6463f49678032)) (q (w 0x25fe00c8baa92df 0xa2309c6130051 0x645934887910e 0x21de30e8876931b) (w 0x188a14ac2950051 0x255c014461d8c3a 0x255e00c8a248c47 0xa2156c0190559)))) (q (q (q (w 0x38ac01440d181a2 0x6600c807a931f 0xa203dc0c30051 0x309401440c38b0a) (w 0x85610a80288b0b 0x3842014c3c10051 0x15b42c543c18cca 0x162e35387d71ada)) (q (w 0x38da332c9691189 0x5ac507496989a6 0x264e3a5890a9323 0x1fba4cfc6630fb9) (w 0x8bc00749a18596 0x263446649a3846a 0x1a342a88bbe9353 0x26f647a88f7136b))) (q (q (w 0x181e45286071cc5 0x26fe46187031181 0x28b24e2c6630f75 0x96414d49c780ee) (w 0x2aa445c49d39142 0x19324eac8c51176 0x78c49249d984b2 0x278e55488b093c3)) (q (w 0x49c4f2cdc30d49 0x2aa445286a31666 0x12ec41d84f51156 0x1ac24f6c1df113e) (w 0x36dc45849ef9556 0x125c35549ed93da 0xc6454a46ab959e 0x326c6388a6493e7))))) (q (q (q (q (w 0x1ac41c583cf0c0a 0x14ec45786a31156 0x27dc4f9865093ef 0x198c346873d0f5a) (w 0x27ce45586a3095a 0x2d844568c7117bd 0x1aac342840714fa 0x1aae45288b11152)) (q (w 0x1aaa4fbcb7118a1 0x229421987490f4a 0x13f445188a913e6 0x27dc4f688a109f2) (w 0x12ec29b842b1162 0x13e645584f51076 0x2ccc4568dc31235 0x14a45b88a2f114a))) (q (q (w 0x22c44fb853b09f2 0x14dc21584f51156 0x42c35044f98976 0x31c41e785b30b9a) (w 0x2e441c086050d62 0x1a8c29486011156 0x1a343d6853b115e 0x19ec45286a3095a)) (q (w 0x22ac4f688a109f2 0x1e0a27cc4f50976 0x13e627c86ab8cc6 0x13e627c84bb0c75) (w 0xe141ed850f0d61 0x27b60bd8dc28a1f 0x229c4f9c4d11b85 0x30dc4564a0589f2)))) (q (q (q (w 0x246c333866b1266 0x143c452869b0a76 0x28145448f35080e 0x229c292850713de) (w 0x101e25d88ab09f2 0x382c27cc1210d49 0x2a2428284b508ee 0x12ec1258b2b1156)) (q (w 0x143e53a88a68a0b 0x22d441d84bb0a0a 0x12ec2874505880e 0x14144f988b51076) (w 0x3cbc4524407880e 0x1fec5608bbb0242 0x12d423b8525141a 0x206c12586cb1656))) (q (q (w 0x13342688dc30a36 0x101c25d88ab1512 0x143e4d986848a0b 0x229c25d8dc3125d) (w 0x146e20381350a0a 0x2fbc24283ff0a5d 0x134c2658abf0a22 0x22ac09a851b1666)) (q (w 0x13d431d43ff880e 0x14be3c185368a37 0x38607081511c19 0x1d4403780a71d55) (w 0x38408b40a7807e 0xad2070c06f15d2 0x5cc62d411788de 0x97a0a8c8ab0a4a))))))))) (q (q (q (q (q (q (q (q (w 0x370c06546679b86 0x22d419087ee8cd7 0x262c34649ef913e 0x1fec040866693e7) (w 0x602502c8a502a2 0x2f243fd851702f2 0x606458850502a2 0x602506cc871791)) (q (w 0x22b4458897b0eca 0x31c42e785d88303 0x227c19887c5115e 0xb441678885152a) (w 0x228440d8bdd093e 0x1eb40c0817502de 0x22d4331868d0e7a 0x60645886331152))) (q (q (w 0x34c3dd831912fd 0x1514450842b0cc6 0x604292851d1562 0x199a0c0c5051162) (w 0x5bc2848a73038a 0x6060c081510a0a 0x604167c5091791 0x14142a241818a0a)) (q (w 0x2b4a2a2c5250a12 0x7145bc84190242 0x1b2c28488a50ff6 0x10ac12581510eca) (w 0x2e9c0c045458a8a 0x28320c0c5450a4e 0x149c0ba8f6501ca 0x147408587b88a8b)))) (q (q (q (w 0x15144508bdd116a 0x42e0c0889f1156 0x265418c8dc30c05 0x1766292851d0f72) (w 0x27a420c850915a5 0x2f1449f873d0242 0x2a2221dc43b0642 0xa5432785d90806)) (q (w 0x22ac21d88b50a3a 0x5443fd818107ae 0x22b44e888848807 0x1fac03880bc8877) (w 0x10ec5c5837105ce 0x1be44c58113071a 0x131c6e189471776 0x22ac5e484d11512))) (q (q (w 0x100c45081750ff6 0x14244528151038a 0x1c644f88b10216 0x22ac333816f05c9) (w 0x2f60a881c500e2 0x1db45bb85a505e5 0x2f7445a410b8a32 0x1334263853f0cd2)) (q (w 0x11644508e210216 0x1c405e85270a8a 0x227c0c088ab07ae 0x1c44558c4c80e3) (w 0x2f60e2825e80e3 0x279c038816f1409 0x279a038c18107ae 0x11bc3e2410b87ae))))) (q (q (q (q (w 0x5463dd86088227 0x1d2c31d84430d11 0x3a2a201c6630fba 0x100c2ed83b903a2) (w 0x34c475871d0c12 0x46a201c6630f76 0x1d0c24a4045808a 0x1c0436287cf0f4e)) (q (w 0x17fa21dc2c70592 0x168447d44c78bbe 0x8cc1a68dbe8a3b 0x20ec4cc87fa869b) (w 0x14fe45580710782 0x1d2c3b28bf718bd 0x1bec25e84c10496 0x16b421b88a31152))) (q (q (w 0x21bc0ea87ea8a8b 0x18ac44d8c8501c6 0x1034455846f00f6 0x18b42a78a6a80f7) (w 0x11fc26583d71292 0x38e3428a7d1b86 0x10ac23181c50835 0x15e42c9861b081a)) (q (w 0x106e60785e70a9e 0x19d445082c50f69 0x16944558b3317a6 0x38c20d838b07ae) (w 0x1a143b2874514fa 0x22ac45a824b0d06 0x22c403d88ad1b86 0x261a03dc89f0a8a)))) (q (q (q (w 0xf5c39c8555185e 0x8f444240e38bca 0x38c03d441b8ff6 0x1ee45585451162) (w 0x5ec0e286811141 0x103445582e50782 0x1c441d85251b86 0x14fc45840e3913e)) (q (w 0x1ec453852501c6 0x17c203dcdc3113e 0x3abc041841303d6 0x1c441d81270656) (w 0x286c39988a708ae 0x37243458aa90d06 0x227c4518857116a 0x3e42d688b10f8e))) (q (q (w 0x22b43308593095e 0x38e03d838d072e 0xae40048cf3038d 0x11fc15f88550f2e) (w 0x38c607859f0716 0x11bc0a6866103ae 0xe341cb88ad0c56 0x1bea03dc8ab00f6)) (q (w 0x229c25d80e38856 0xbec2df414d8a0a 0x2b6c2db861f1582 0x216409884eb079e) (w 0x173c2b9808f0046 0x92c59586cb029a 0x1a2c3d484ad115e 0x273438a84490ff6)))))) (q (q (q (q (q (w 0x1bec1f684f70886 0x2ccc40d88a31152 0x125c681889f0736 0x14a420388ab0716) (w 0x1414453863b09ea 0xf52011c40d0976 0x31c44da85b303ce 0x340c44f8023115a)) (q (w 0x14a4203838b092e 0x22ac25688af0b9e 0x29b434587a909ea 0xfb427b8443139a) (w 0x103425d86fb0c76 0x228c4548505114e 0x26d45d085b28047 0x173c45788ad18e2))) (q (q (w 0x3d1c4e688b114da 0x22a41c083af0c0a 0x22bc45286791146 0xc344e6408f8a76) (w 0x31c42bc8395073a 0x1f542c9859d1cc6 0x125c4588d03113e 0x12b4047838b0046)) (q (w 0x215c45488a50a52 0x13d40a684071146 0x1a1453e86fb07da 0x92c365868b0f52) (w 0x19e44558b331036 0x1414453863b09ee 0x106c45840238976 0x1bec01184370872)))) (q (q (q (w 0x8e28288a70976 0x22a45f884790ef9 0x314429d8a2f1146 0x103421b84331162) (w 0x229c203813d0976 0x22ac59983ed0a0a 0x194c6f9408f916a 0x27f424f87eb058a)) (q (w 0x1674450853b08aa 0x22ac6db8c51192e 0x22d4331873d029a 0x2e420a6c65b0046) (w 0x534256853b0c0a 0x229445a88ab09ea 0x1a144d98023011e 0x1414453863b0df6))) (q (q (w 0x22ac256414d8976 0x26cc011808f114a 0x229c31d86fb0d0a 0x1c22047c4bb0a0a) (w 0x1df40e3c4790926 0x22a4221808f18e2 0xfb4203813d1146 0x229c25d86fb0c76)) (q (w 0x23e0a680230a0a 0x71c3be83b90295 0x23c4588c5118e2 0x8c45a814d115a) (w 0x4f445588a31152 0x1bec31d83ed080e 0x29f428288a70976 0x8f43fd40238d0a))))) (q (q (q (q (w 0x2aa4047c4391162 0x53629488a50297 0xe141bf850509a9 0x10e445241eb8046) (w 0x1fec28886fb0d46 0x101c25d81eb02d6 0x7ae0118505114e 0x1bec4528437011d)) (q (w 0x141445384bb0a52 0x23e0f583ff110a 0x52e25d814b0df5 0x5943a980f90e7d) (w 0x1dc27b8445096e 0x109445a87fb071a 0xf6416189410842 0x22a40a6814b114a))) (q (q (w 0x22141f288a310ae 0x18ec011808f113e 0x92c36586851366 0x229c25d86fb0856) (w 0x77439b40238a0a 0xa4405f827a811f 0x9e20a5c31302b2 0x278c453414d851e)) (q (w 0x28a434241eb914a 0x351411e8930851f 0x16240e9853a857f 0x7f429d41d38d4e) (w 0x349a172cc49198a 0x3ba44758593058a 0x200a186c6630f76 0xa64670432b93be)))) (q (q (q (w 0x8dc118886f16d2 0xcac1868e668737 0x1d603a82f2861b 0xb8416c8da51dfd) (w 0xef412542f399d6 0xe042d08636877b 0x280454088dc87ff 0x106e4cf8a78880f)) (q (w 0x196c261891b0ea9 0x68c0d48d291202 0x220a210c829034e 0x69c0d181a912f2) (w 0xcdc5cb89b4888b 0x1ea420d85cf15b6 0x245a19bc5510d16 0x35ac48983370476))) (q (q (w 0x94c15781af0002 0x22fc341864d0e4a 0x15ac2848847088a 0x220c3aa856f0ac2) (w 0x13d40d381a30352 0x96454d88be866f 0xcdc291864d049e 0xb1432d8389070e)) (q (w 0xbbc41480f107ae 0xcde2b8856d0cee 0x244c345855119d9 0x23cc6db83dd122e) (w 0x220c32d87550842 0x69c0d181a907ae 0x259445f441b879e 0x2ac41b58847088a))))))) (q (q (q (q (q (q (w 0xcdc358841b0a8e 0xe24177882901e2 0x15b433b82c51ce2 0x211a19bc3d70ae2) (w 0x106e0b7836b95aa 0x68c65d836b1105 0x1d1428481a70352 0x3d4c20d85470d06)) (q (w 0xb1432e86a71976 0x220c2b8856d0cee 0x68c0d486830e8a 0x19744558337034e) (w 0x14f45a8436b9e02 0x15442d983cf09d2 0x11dc48b89130b9e 0x23cc25a85bd1766))) (q (q (w 0x1a2c48d89b30f52 0x3c478088830d0a 0xdac25d84d11052 0x196c32e87551156) (w 0xe0c2b581a907ae 0x1a9c1c381a70346 0x106e7a0891286d7 0xc64210c1271031)) (q (w 0x15c434e8353108e 0xf5c04588ab0ade 0x144c1ac4445917e 0x69c0d4844506b3) (w 0x26c42b785710d3a 0x115616289ac888b 0xc642b687ef0c76 0x15c434e89b109ea)))) (q (q (q (w 0x32ec1b589010ade 0x6a40d18445158a 0x11544754445834e 0x15c430d842b0df6) (w 0xdac480856f0ada 0x118e2e789b488ab 0x78c22a89170836 0xc6419088bf0f3a)) (q (w 0x220c2b7856b01a6 0x196c3aa844507ae 0x19740d481a3034e 0x2d2c5d988f28837) (w 0xe1c2b5895b079e 0x1a344c5836b1202 0x245c0d181a9088a 0x1bec25d833688ab))) (q (q (w 0x22ac222836b1202 0xcde20d88d30cba 0xf3c21b8b5111e5 0x1154489855115b6) (w 0x24043538383122e 0x1ea43aa888306d6 0x68c0d484450d16 0x10ac79e842b034e)) (q (w 0xcde1eb865b066e 0xb1429c436b8d52 0x111619b8b4e8837 0x14a430d878708d9) (w 0x15b41c3838306d6 0x26c21c1c4450ade 0x69c0d489cf06b2 0x22fc5ee8cba86b3))))) (q (q (q (q (w 0x69c0d183591106 0x277448043598352 0xe1e1c18917088a 0x69c0d180d31975) (w 0x11242ed44558352 0x24bc29488f288db 0x245c26180ef1552 0x13fc42381350706)) (q (w 0x111448089b11106 0x69c0d1835909ea 0xe1c48944938352 0x14a400088f31ad6) (w 0x220c1ac856f0ad6 0x26c40d481a70346 0x1214201438789ea 0x56406d83871a06))) (q (q (w 0x201c249882902d6 0x115418c868708da 0x211c09a86630f76 0x13d44d8888309fe) (w 0x238c43685610712 0x245c22289011976 0x6a40d383590706 0x12ec6ec41a38346)) (q (w 0x1114480863b066e 0xbbc50a41a38346 0xcdc69481a3066e 0x149448041a38a56) (w 0x302a0d1c36b0346 0x404060802f1492 0x32c62440c1818e 0x39c06080ff0002)))) (q (q (q (w 0x11fc1c540c1818e 0x28f41fc853b1596 0xbc2c885291492 0xf7c66440cb8346) (w 0xef2060c0c10a52 0x3041c680e708ee 0x13741ec8e468183 0x69e0d185290846)) (q (w 0x19dc338865b03fd 0x11645e4849b0222 0x69c229899b134e 0xbc01b810309a2) (w 0x68c06080c7020e 0x2f5478c8a3e8223 0x18640d3c1a30cee 0xd400381030002))) (q (q (w 0x40c5998107005e 0xe0423a8a490c62 0xfe40888a3d090a 0x41c01b8529005e) (w 0x6a60d180c1018e 0x400381ff034d 0x18c41c081a908ba 0x28f45248035090a)) (q (w 0xbc1fc81031666 0x31c08380370a52 0xc4a0d3c1a30182 0xb1418c86730baa) (w 0x2f7447580d31186 0x6a61eb88d7125a 0x34c3f48e8b0e95 0x22c448a88d9120e)))))) (q (q (q (q (q (w 0x117c3418745173e 0x1a2c59587a91cae 0xebc21580e70496 0x123c09f877c83ff) (w 0x1a94069892f0e3a 0x247447686631326 0x7fc46e89311216 0xebc1e28bd30352)) (q (w 0x11fc14a838b1482 0x39c59981a707ae 0xfe40888a490206 0x139c1e78a3d0856) (w 0xbc01b842909ba 0x30429480c7020e 0x280445b402f8346 0x196c0654111880e))) (q (q (w 0x41c01b8035005e 0xa52017c0c1018e 0x25742dc403587ae 0x32e70482768183) (w 0xe2a09fc1a31821 0x68c4ce41a78346 0x7fe0d1897c8353 0x270a14ac1a314e1)) (q (w 0x68c4d343378346 0xdae0d18a8886b3 0x421c1c1a315d1 0x68c00740118346) (w 0x2e0d1800a801f 0x2f1a1c3c1a31881 0x68c5c843898346 0xfe60d18c5c8717)))) (q (q (q (w 0x3e6a201c1a31665 0x68c07244078346 0x108e0d1851e81cb 0x301a222c1a31515) (w 0x68c3eb44538346 0x11760d18bea88ab 0x2902242c1a31335 0x68c5ff44938346)) (q (w 0x126e0d18cb4892f 0x1ce226ac1a31b05 0x68c6ff44e78346 0x148e0d18e808a3f) (w 0x39f229cc1a31b61 0x68c794453d8346 0x15160d18f348a7f 0x29fa2b0c1a31111))) (q (q (w 0x68c3a8456b8346 0x15be0d187608adb 0x3e822b8c1a310a5 0x68c39b45918346) (w 0x16f60d189ae8b3f 0x34d228cc1a30a31 0x68c75645d58346 0xf260d183c88bb3)) (q (w 0x25c2228c1a308a1 0x68c6b945df8346 0x180e0d18b5e8bcf 0x318230dc1a31901) (w 0x68c4af464f8346 0x19a60d18c5a8cc3 0xe82339c1a31381 0x68c6a143a18346))))) (q (q (q (q (w 0x184e0d186128d03 0x221a181c1a30605 0x68c670469d8346 0xfc60d183f08d47) (w 0x337a38ac1a319c5 0x68c07447378346 0x188e0d1862281d3 0x12b2264c1a30991)) (q (w 0x68c21a44ad8346 0xf060d183c0886b 0x387a122c1a30489 0x68c06847398346) (w 0x1d0e0d189a281a3 0x29a3a8c1a313ed 0x68c07040a78346 0x23e0d1808e81c3))) (q (q (w 0xdc20d1c1a30735 0x3bea1a6c22d069a 0xe6e11683710466 0xb9c176822d1b7d) (w 0x150421088ba85cf 0x18246df85930672 0x8cc11683191086 0x271417383710736)) (q (w 0x241c04588a71de6 0xbb4173834c85db 0xbb61b782e78476 0x24ac33b86a70f99) (w 0x1546bb85bf0c7a 0x41415d8463079e 0x10ac20585930b2e 0x242c7798b9f0c12)))) (q (q (q (w 0x240c2ad82f511fe 0x1ea433187bb04fe 0x77c48289070d16 0x8b411982391b7e) (w 0x36fa15dc23b05da 0x164c11682330a82 0x1622176c9070c12 0xef41c687190d4e)) (q (w 0x2e6c025807d1526 0xbb429d80fb1686 0x164c21583b90882 0x18245cf88030816) (w 0x198c36587bb0472 0x229c47f88690496 0xaec48289070116 0xaee11d8ef31216))) (q (q (w 0x23bc40180811681 0x54e0a982ba85db 0x14a40b88b5311dd 0x1a9436581271086) (w 0x22c45380fb0496 0x15cc10142bb9176 0x6b40da822d0456 0x9646d082b1059a)) (q (w 0x1dc34286c70576 0x5b44128b5311de 0x1aec385824b0d96 0x210c0b8880300fa) (w 0x2384434825f024e 0x3ec352812b0252 0x22ec04588a705ce 0xf5c33a420382a6)))))))) (q (q (q (q (q (q (w 0x6b41e28dcb058a 0x28642138a3f08ea 0x114c1c683d907be 0x1cfc3b78203130a) (w 0x200c5a9807d11de 0x4a403b884302e2 0x2cac3638121024e 0x1a14352825f0d96)) (q (w 0x238443480fb0496 0xaec45d808b114e 0x54e173823b02a6 0x122405b8b8d08f9) (w 0x2141cb891b077a 0x80e12f86a50096 0xaee25d84f50069 0x197416c84d50b4d))) (q (q (w 0xbe45b742cd834a 0xb9e16587af1582 0x5621a6c0fb0779 0x16ca1b7c3f90262) (w 0x1eb42bc841514ce 0x1a143468a7d1316 0xee61bc837506e6 0xd32210ca7d0d09)) (q (w 0x44a1a6c37706e6 0xa3c31444418f8e 0x228c1e18b4e851f 0x27cc49a447d869a) (w 0x237a1bac37506e6 0x228c1e1837516b2 0xdd623e88e1069a 0x23a2244c50b0715)))) (q (q (q (w 0x192c451437586ea 0x17a471644d5869a 0x172c11b8d6c8a17 0x8dc29c45418a16) (w 0x30f2285c50b0a82 0xa425d88e50a1e 0xd3445183770d9e 0x258c139873a8a83)) (q (w 0x39c41082e30c4e 0x143c2598e570986 0xdcc2a0850b07c2 0x222c29488df06ee) (w 0x23841a688a309aa 0x3421f0c37508fa 0xee4472823105e6 0x222c29488df0786))) (q (q (w 0x239c1ba834d1146 0xa3a068c4d507c2 0xdd6068837706f2 0x20841718c451115) (w 0x395c25980e70986 0xd34451837706e6 0xf0e18f87308773 0xf861a6865d1145)) (q (w 0xef223ec2b90c4d 0x12ce073837706e6 0x93c53e83e112d9 0x239425983750d0a) (w 0xd34451837906e6 0x1f2459583b886e7 0xddc1bc824f0c52 0x3461b988e101a2))))) (q (q (q (q (w 0xee21bac745093d 0x365416283750ef6 0x238404588cb01a2 0xdcc445834d1146) (w 0xdce21b860e81a3 0x14941a682011145 0x4dc0c740d181a2 0xd360df8afb18a6)) (q (w 0xdde48581df119d 0xde608887ef0429 0x9121dcc38d0cbd 0x379a1f0c0770f56) (w 0x1d3c37444b38682 0xfac029812d07aa 0x2492096c9b5124a 0x1a9226ac5ad151e))) (q (q (w 0x2a285c82501da 0x24ec1b041bb8376 0xb6c462450f82c6 0x162632a81a68a83) (w 0x2ecc1ee8d051981 0x13bc44b813a8b7f 0x33a40e186328277 0x9ea2f4c9611892)) (q (w 0x1eac2cf427b9c12 0x4360fd810d19aa 0xac46e5804b1659 0x115c3928b431736) (w 0x168c23946e981a2 0x242c5ee88ba88e7 0xb046e1470b919e 0x163a38cc6a701ce)))) (q (q (q (w 0x1a9c17081bd08d6 0x18bc38c41bd8b46 0x11ae0cf8dc305c2 0x2a62317c46f16c9) (w 0x335a398c6a703b2 0x1e0c4dc84b7071a 0x1cee07d81b90d4e 0x149424280950b5d)) (q (w 0x125c2f745af8ad6 0x25dc309855b078e 0x88415a87790f7a 0xb340dd42b58aaa) (w 0x245474589308377 0x3d1430782c910f2 0x34c16286750b26 0x102c3a586a711d6))) (q (q (w 0x3443468a1b0a56 0x233476c8f96859b 0xf3c346898b059a 0x3aa41178e2f0462) (w 0x3ec10144978a52 0x233442f88a111aa 0x914404452b81a2 0x97c1018bbb00ee)) (q (w 0x12ec2c2800101f6 0x17be068868308ae 0x61c0c68e9710e1 0x290c11888b08c27) (w 0x127c16286750b26 0x184c2f788af116a 0x29f400086a70976 0x1d143468a1b0d0a)))))) (q (q (q (q (w 0x546f545ef8d06 0x22e40e480190252 0x4840258cd503de 0x23f45cd8b4300ee) (w 0x17bc45288f110ca 0x67c29486a70a56 0x115c3a2868b1392 0x130400084970d06)) (q (w 0x192295c0d10976 0x156c295803509ae 0x12ec2608001092e 0x376c54c8db2806b) (w 0x23c1cf44d78d4e 0x2e6c10180770eaa 0x115c2c286a701f6 0x1a1453e86130d06))) (q (q (w 0x1cc43f5408f81a2 0x42c28035011e 0x14a401a84d70976 0xde201ac4bb0b0a) (w 0xb1405f85c5132e 0x14c40cd81f106b6 0x168434a82b90cea 0x139431681a7076e)) (q (w 0x2bec1ed84d909c2 0x1f1c23789550b92 0x49c0a0408f8d4e 0x23bc40188431176) (w 0x363a0a0c5250a52 0x231a1bcc1f119a6 0x1b5412f439f8d4e 0x1a9c20d87ee8a57)))) (q (q (w 0x93c1e188cc8837 0x39c45286270116 0x115c3668aef1686 0x22e44208c430d06) (w 0x13fc7aa45a18a52 0x8c440345c99eae 0x7122f7ce8f1cde 0x93c5a180e70c4e)) (w 0x1240938aef1d5e 0x35143fe87f5100a 0x1a560688d470872 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,102816619585687),(12,940931152999229109767573610555),(16,1139545960151974069),(17,119309226369078),(20,129208119894130),(23,14161666199),(24,15503646784),(26,569519822770087905587026993241),(28,287),(29,46528334626506628647457288874960748550),(33,139104395919438),(34,576945347090337350419834077318),(36,309515236545801054768156917789),(43,9298163418683137220747),(44,8633913992244163068039),(45,1384593),(48,503678055741797515926379177390889671024667),(50,139103389237362),(51,5800932572261017090843213606043654),(54,76472675437226785036771473),(56,123707273224246),(58,609139345669368577133441892504),(61,71031254910872693613445143),(63,1135041810835865715),(69,1581239),(71,39050758164986893902325535195666907250),(75,1139543211977146575),(78,8486322025257252208655),(80,450586),(81,9335137987568378314830),(82,139102717927605),(83,68007981018575742002372745),(85,6715321992094548140166),(86,10552798666439797186579),(89,4280162587441778540566),(92,13355924648406880313355),(93,534854176828936409132123234440),(94,927841588460568598),(96,109414243783225349304500298),(97,9335133493863415980146),(101,9335043395481851289746),(104,67),(105,532540),(106,15089733908563463725062),(112,557121380504172481232485064840),(113,14026547288),(114,123709622460623),(116,1044957722788143257),(117,9298240006267967496307),(129,12215058583),(130,124257364779122),(133,15101190258),(134,1058448728514576526),(136,1135012671697158205),(137,76171182131349937167130738),(139,9003069580891253350514),(140,74357498060341090765176921),(150,19109822912281026055049791260118442002),(157,8191345271708220358794),(159,869298643206905995),(160,1004404981955166304),(163,123709823844560),(165,544750443698991235197847158899),(166,851282596369686643),(168,226506979508328),(169,1053965471060451424),(188,1504264404861575185),(192,1013409982253522998),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,11409866894),(205,95117554827398),(206,99515601338502),(209,1108018014988206255),(211,14228750536),(212,1139534415280070816),(213,194621209362531),(217,139103993348301),(218,1324114368224616454),(221,102816619528327),(222,1040454123295006889),(226,927841588460568591),(227,63228496027733),(228,1035927981128999046),(231,842266599142613106),(233,574474001922638864805197635699),(237,114852565058373786924490781),(239,16980123835),(244,19949416044135956002979846),(245,8855446074959027961910),(247,8633913992245639692430),(249,842273745968218226),(250,1080969476168712304),(255,123709823385754),(256,1818807),(257,4206321563002535690262),(258,1139543211641249949),(259,1053944578930204810),(264,7464206539423253415472264923906082),(266,1004408280489803840),(267,127558852821158),(269,292766415130648598),(270,2028481148843228595028099030278159),(271,5111711971772808855189187672096916),(272,139102986281074),(274,13356357008817132494946),(276,9076838540037661704331),(287,135254427115673),(290,98967791739022),(293,428),(296,7584153680),(299,136123914217843328727649065152279419633670),(303,180238),(304,282270278373146871828672757766),(305,102816284008587),(307,100617462112370),(309,102816485367922),(310,99517816004722),(312,102816619585650),(313,100617327632498),(314,846779544618819698),(315,837769598330101906),(316,837769598330101875),(317,9335043393282626437235),(318,837768498751094899),(321,112443752373284640605765714),(327,63228495937586),(330,1112512817515847840),(331,1581229),(333,70730646814484620961644594),(336,123159866613912),(341,11437499272096421175334),(342,274752016621166617),(346,9335088451819224277106),(347,15503966322),(348,134702188298408),(349,139095872086105),(351,76169927482478118369501265),(353,139102114127987),(358,41875550197716273513788754991447081025),(359,123709554950301),(362,5301780497),(365,1080966727188471920),(366,69823804938909941658673325),(370,40878446617088799627378963224189780083),(371,96725503838561265414234137),(373,869297543762387097),(374,100953571006987253626699850),(377,9076838529041136279724),(385,8302030243050049241230),(388,72543814246047864993816657),(390,609134206258539865104402030671),(391,139103322128538),(401,11585073224685896048666),(405,1008889889079107600),(410,11807051246234491912304),(411,16980353224),(415,1108009767241400434),(419,8265006121920630620221),(422,8670987630975894544551),(424,2535588434585059065879507564249106),(428,123709286916303),(429,1058470169931014317),(432,175926223011896),(433,15975722638823687389209),(434,19194372110),(435,30226060373202688971038754),(436,1818738),(437,15101272268),(439,7379544394185233825939),(441,1657386792259428431),(442,29058670648),(443,1008909129190473792),(444,1080993118353219757),(445,436899746691596305),(446,14794739153262386675778),(449,123709622419609),(451,9298244509316899528908),(452,139104060276936),(453,9335133493865228107976),(456,555396320233986056471815483610283811291146),(461,67706967170390235112775776),(463,8228085627022210310259),(464,8523395677733214363790),(466,9076838540037326299271),(467,508963939007791121),(470,1062978720179241074),(475,124258908258418),(476,13355384887),(478,5503500310),(479,97863179329587),(480,123709957546129),(481,1414166021082071069),(484,66800678634040638034854036),(485,1080977169931051089),(486,12550774955),(490,1486230763086635018),(491,2023538),(496,6899870506970986455055),(499,1630361895557537869),(503,1612345298024603689),(504,8302034753247350784207),(505,1630361895557636173),(508,14832697501),(509,69823805015487629206413491),(511,9298267025666037325939),(512,63779392602162),(513,14564294809),(514,8302034753246612160653),(515,123709622403187),(517,1080987069696835665),(519,16443154546),(525,8228072051344423739418),(527,1004418178309595250),(528,359),(529,139103053611165),(535,123314603015258981840576578),(536,562982392370012174),(538,106115489947808),(541,33801217365466830882112354177482867187114928603170),(544,72544220187026724446658674),(546,1112510618559701134),(547,139104664068210),(549,1058448728514551943),(552,116562259992721),(553,113813010727054),(554,98968060395688),(555,3547423),(558,1139532765609918618),(559,199018785882147),(560,10552240250873872351254),(561,4612203994514123972650),(562,1108019663920054386),(563,1108019662846050418),(564,10552240255271918862353),(565,8228220727312906076183),(566,1657386792527863825),(567,129208120270962),(568,1135041810500321395),(569,1058472917367832690),(574,9039728849418764624022),(575,14295916658),(577,14161174642),(578,123709890896079),(579,127557845844151),(580,9335133493864758345928),(581,2028471242300489109506482273075206),(585,132505379938511),(586,112443752373284640605503538),(587,39050737882577290250655108499501752392),(588,70730351729650729193914483),(589,106114953109646),(591,21475369016),(592,8634112177563386011744),(595,562982392370012182),(596,129206710821018),(598,129207180583116),(601,842272646657949843),(607,1581201),(611,14020088496555383291949),(612,16175079584),(618,69520318695538267999698986),(619,67405584364795909844967502),(627,139104060244082),(636,1269782),(642,1013429225384730678),(645,1008889885857603610),(647,292766964886224918),(650,34759864256161974921388054),(652,1085491220153868441),(653,14831853656),(654,1139537713814904946),(655,9113704996141822124185),(656,139101979648157),(657,1139514622124294298),(661,1504264404458921998),(663,226505905602640),(664,842271545871089778),(665,193520556802136),(666,193520556802128),(667,193520556769360),(668,98967590625448),(669,15705333875),(670,8228076619823291138216),(671,8892330559207405863110),(672,1080964527627829306),(673,134705409581170),(674,123709622444235),(678,124808731189362),(681,194620672491619),(682,16980549746),(683,73752592536779443454320793),(684,139104664330354),(685,15705358563),(686,2023651),(687,139102315233394),(688,6936818041063652671602),(693,15101305032),(694,123709890822301),(695,1085466477988216974),(696,101716369694873),(701,563013732344275036),(704,74357940957863985347485874),(705,563012082338488349),(706,118759403757682),(708,134703866249397),(709,69823694141348060060778662),(712,139104597115068),(716,1621353597059530792),(717,108816532138533191453835302),(719,810744151738220686),(720,1004404981955240014),(723,102816686727334),(724,1108004269079330985),(725,1080992019110232232),(727,1013431426086199431),(733,139102986395829),(734,842273747042107549),(735,9298240006267967496327),(740,76168082668444314283663375),(746,123705796829338),(748,12080996520),(749,202317723697232),(751,1139543212648136782),(752,13429734148749316948029),(753,117578587792402862385053713),(755,98967590600871),(756,581892876117889761751952605299),(759,626470505887254931118241218576),(760,1657386792527921232),(762,127008089907353),(763,9335056922773676286121),(764,72544293987523164351414387),(765,1080994218401956012),(766,9298244509318241820880),(767,1711436585126035516),(769,1085491220020134100),(770,127008761307337),(771,4726356097054833870585038337933366),(772,202317723697256),(773,9334894774494520754291),(774,1711436585663037500),(775,202317723664464),(776,1711436585662906428),(777,196828017057827),(781,67404514350054094482382998),(782,950359589014364275),(785,71032251147682251260616818),(787,100617260572822),(789,16577781874),(790,16443416690),(791,1058472920521973874),(792,134704335569011),(793,15436898419),(794,1585329197751697425),(795,9298267026215793229939),(796,563013732679901276),(797,6510313560),(801,1675403390463148084),(802,1675407238955171892),(803,1017928977057505394),(804,9076816019840971260018),(805,14899667058),(806,30790016974870),(807,72846267147487290079174856),(808,16980287676),(811,436897547735482390),(812,115461003321458),(815,5906153527),(816,9335070435771178877042),(817,413),(818,8855301948774091194429),(819,12215058446),(820,1013431972687749265),(821,12215058575),(825,132503232209071),(829,1585329197751664719),(830,1139543212379873485),(831,118759538204838),(832,129206509060238),(833,432),(834,420),(836,63140865383266934065693321275441217602),(837,416),(838,424),(839,32438948806682),(840,4612122915974116999197),(841,1139539912099848367),(842,47525012526618379669519971539124625487),(843,134705007009907),(846,1058472920589369458),(849,9076883578780969697448),(850,213014),(853,353),(854,8634112156672665083962),(855,37783174906860530037088278),(856,999920077784039539),(857,175929444278332),(858,53331683229721),(859,14351864145614343323654),(860,8486502186836680622214),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,4612194984014522097723),(869,3514655),(870,3547451),(871,118759538204786),(875,999910180501217394),(876,3547409),(879,3350805),(880,3449113),(881,3514649),(882,3547417),(883,163425615864559321056148537350),(884,130870426092171431447281670),(885,3416349),(887,1441187618846318617),(888,3547421),(889,3383583),(893,6510280784),(894,6899902034917157068915),(895,1139542662825083061),(896,14794739135668052885538),(897,517972787932479526),(898,1058448728716075162),(899,623996137593211042705433747571),(900,63779392733266),(901,1135030264286101600),(903,10884029409635961733186),(904,139103388975218),(905,1819512526527094794),(906,869298643206906003),(907,157235464822801),(908,1004403883114692631),(909,3383607),(910,226506979418189),(911,4362559517),(912,9335137998015013806255),(914,3547447),(916,247607352773352924822072737816),(919,3350841),(921,3416379),(922,1058472919582482546),(923,8302034753246746378393),(924,1013431975909359776),(925,106696226981152013993836599),(927,15089733922307694616582),(929,98967791739019),(930,3547457),(931,3219821),(932,14942313105852063088706),(933,6510313552),(934,14647165200672710262850),(936,9335137998014611398864),(937,15052993570294320398402),(938,1035926881885814886),(939,1085493969134756047),(941,12322825905590583353358),(943,436899746758737942),(945,70125999567881095278239859),(946,3514703),(947,17780452848009836217045239751548026898),(948,1135034112643768435),(949,3187027),(952,188022394601527),(953,15052993577442018426946),(954,68725986951197),(955,117269494288329120636485649),(956,139103791677554),(958,307039356319737415769300418588),(960,1080944184179867760),(963,1974417),(965,891425031278863905493223014470),(966,115461271756914),(968,131954348261392),(972,123709823778976),(973,32989308665882),(974,6936818044912748806259),(975,1108019663248793771),(980,3416427),(981,102816485294234),(982,3481963),(983,1441187618913443865),(984,43435675926542),(985,131951127035968),(986,1441220604597854264),(990,139102717935730),(991,9335110974215340597362),(992,124257096343666),(993,3416435),(994,9298240006267967332527),(1000,517972787932512298),(1004,1441187618846343197),(1005,8633923006042299809964),(1007,9335133469124001595504),(1008,8633918497494601515146),(1009,127008761045161),(1010,1139533315365552242),(1011,32989308600346),(1012,175926222970921),(1013,819754099772031030),(1014,106115422830749),(1015,4362567736),(1019,53331616145430),(1020,129205167079578),(1031,581901642158387173051782447218),(1035,810742502202212376),(1036,517946946456313882),(1048,9335133493863080435826),(1051,8855270421928506237040),(1052,1058449279075868826),(1063,623994323835348580904077787251),(1066,1099007517198532722),(1070,837768498281513018),(1072,9335133491663788630130),(1073,126457797533901),(1075,927821796849270862),(1077,1008886590141939808),(1079,132506655064248),(1081,74355800923858062693179507),(1083,74355800919350063542624371),(1085,124257096065138),(1086,436899746691629073),(1087,292764215704494094),(1089,1135006073687965820),(1094,13892706439),(1095,3408064),(1096,8191286724913870004363),(1097,8486322025257252274310),(1098,896312544523829383),(1099,122060556288147),(1100,139104798335133),(1102,1139531664151781490),(1113,842273747041992818),(1133,6936818046562150465651),(1141,532536),(1156,118760209293426),(1159,1103481976277581939),(1164,517946396431958042),(1165,56630755057686),(1167,770184260119650354),(1170,58830449360938),(1175,999883786181869590),(1177,5906153494),(1178,12322934001327489499206),(1179,1396179110363332663),(1180,999912930287362190),(1181,2629919),(1182,1134992878205673552),(1185,6899902032168378056819),(1186,9298086840444423774296),(1188,1108009767442989170),(1189,999910178286616691),(1190,436897547735482382),(1191,8855473062466563088465),(1192,113261912653850),(1193,3481959),(1195,67103057766451086044250134),(1196,1139531664957284466),(1197,1058470170803470504),(1200,1058448728514674830),(1201,8228076619822955438215),(1203,1010265462141132823407404638274),(1204,7416419864085382987921),(1205,1040454121818611890),(1207,1010265461218782099575719600157),(1209,157233853964302),(1210,12322934001327489499150),(1213,28723617905),(1215,13577943169914851172432),(1216,1139543212648317130),(1217,8523413698178970861702),(1218,12619095225768245116946),(1220,3514721),(1221,3481935),(1222,53332488609809),(1223,74357608916459112495104114),(1224,61963241226527355190780044),(1231,381),(1232,35738154885145),(1234,139102114128026),(1236,7600923302829278887953),(1237,135805525647530),(1241,3449175),(1242,517973337956999210),(1243,45084674809870),(1244,3383639),(1245,30790016974874),(1246,70730646877534465519370282),(1247,70730646787462470421659686),(1251,999912930017943567),(1252,3416445),(1253,72543851211628798608523421),(1254,14315123807345938333762),(1256,127006881996969),(1257,579425458704555253046377447483),(1258,8855446074959296397370),(1259,106115422896301),(1260,517946396499173398),(1261,1139516821147631770),(1264,94015425626186),(1266,12215058458),(1268,3383631),(1269,1135035207524417638),(1270,1013416031245574167),(1271,9297996782740225589302),(1272,2744607),(1274,9335151511563212128460),(1276,1044962120432017583),(1277,1040432130981970062),(1279,2028481147634192094949026859925510),(1281,8389140509),(1283,1139516821147631786),(1284,9298212941231439749181),(1285,135804250398874),(1288,1035930179346415643),(1291,9076640358562769608851),(1293,3481969),(1295,1585335794821431325),(1297,1107986125795041427),(1300,3449203),(1301,8634076141075893010570),(1304,102816753819802),(1306,1085490119434379417),(1307,1080987066072694873),(1308,455612715245090992391564951686),(1309,1630414672786972770),(1311,8633913992245169733770),(1313,111225787599529900205940815),(1316,129206509420686),(1318,1139543212648317098),(1320,1058470169796796589),(1321,999920077649698963),(1323,788221204657979531),(1324,11585073225236054728730),(1326,8892330556458223648903),(1327,15090724718074006716426),(1328,139102986403949),(1332,1108019663047426201),(1340,14020088508102268911676),(1342,3449191),(1347,864795044787683484),(1351,8634112159971199967296),(1353,284756435243629658348332335110),(1354,21475369020),(1355,9335160518762198401237),(1357,106115422896285),(1358,134154915602585),(1362,35738154614798),(1364,62128917250127),(1366,8855274888140710928435),(1369,1013430876330533009),(1372,869297544567718041),(1374,135256306548905),(1375,122059885224090),(1379,1139532765072941213),(1389,13356005721448725102666),(1391,869298094524833945),(1394,563012083009781840),(1395,134155989737656),(1397,134702725243050),(1399,157234122432534),(1401,96218677321870),(1404,13577312604388663763017),(1405,129207784300683),(1411,9076843046387410739406),(1412,13577312604388730871887),(1413,106115020071065),(1417,1053944578997272718),(1418,9076843046387410649288),(1422,113259563843727),(1424,37782916796576828725092408),(1425,102815948390415),(1428,123617277192009961460531234),(1429,3514711),(1431,1139540462862344349),(1432,1504317179809054790),(1434,28723388481),(1438,999913480378728583),(1439,1417361),(1441,19193585690),(1445,12322934004627232383050),(1446,1067476821644869837),(1449,10552546495649674813462),(1452,2015439),(1453,2028448958170856148560897942634506),(1459,1103484725191131290),(1460,134156593717464),(1463,170428060852274),(1464,9335137989768072790221),(1468,157235464585233),(1469,8228076619823156764810),(1470,134705946730703),(1472,1585320401054597185),(1473,1000293334364073784938147889181),(1474,1040432681274515591),(1475,129207784521915),(1479,106115422724249),(1481,8228072115123816439946),(1482,30790016974862),(1484,1080990368231456839),(1485,19193585678),(1487,68727060914256),(1491,1892574),(1494,126456051843095),(1495,9298240006267967611082),(1496,13577366650333038239821),(1497,9298240006267967496396),(1499,1666466560019808338),(1500,15503966391),(1501,157235464552465),(1502,103366643761299),(1505,9298267031163595464819),(1506,175930249584699),(1508,123709823844512),(1509,544755278406032920444406988938),(1511,15090724718074006839310),(1512,134702725243034),(1515,56831271429371022594806211699009929250),(1516,19194404919),(1518,8389140539),(1521,19194405007),(1524,74356907742013834306756762),(1529,10552465453950153457742),(1531,1504253408134668358),(1532,8296332496021207130562548075782162),(1533,12619095225769453584454),(1536,9335043406478376927403),(1537,1108012515215065193),(1538,8855365002463449587776),(1542,1000363754735977369684345946182),(1543,132506923581645),(1548,1612416770911297606),(1551,55497419007054343252594314072614830150),(1552,1139516821147566234),(1555,98416425255046),(1564,157234122645533),(1565,12618608887593540714578),(1566,1540287703315791951),(1569,927843788289327131),(1570,1040432681274695830),(1572,788210208669253766),(1586,29922832695026112912244742),(1589,135256306286681),(1590,12618608893642466050130),(1592,8634112154473641828406),(1594,188024206442515),(1595,1053944578527314058),(1598,127005875183751),(1604,139104597278893),(1605,106115422920864),(1606,157233853972505),(1607,130307027779789),(1608,463924093234888721),(1609,128108541304966),(1610,126458401448070),(1611,132506654998701),(1612,13651113095330943262770),(1613,132506990543049),(1615,129207784546474),(1618,15772115115),(1619,1080966175620202523),(1621,1139533316036952245),(1622,4868332964280543353680240044605467),(1623,5801016763971969805713629325148170),(1625,1630433370859986986),(1628,842269349062525062),(1630,9076622340865188372615),(1631,102816283992218),(1634,9076838540037661704326),(1635,10552596069886634491959),(1638,102816753819818),(1639,1035941726299537547),(1640,6862977020473640075402),(1641,1139539913509036205),(1642,102816082665626),(1644,824254950485975175),(1645,9076631350813624942742),(1646,13892722831),(1652,1058470170803527855),(1655,1035951069798907993),(1657,1085496717980590253),(1658,1585329197751697487),(1660,139104060137653),(1662,127557845835945),(1664,1139544862318485692),(1665,999920077649698973),(1669,129206576603278),(1672,134704335896755),(1676,1053925882802741337),(1677,1053965468308422745),(1683,135255500980313),(1687,1103511113872875695),(1689,8855364996965891448886),(1692,193138594659002634868287946758),(1696,13208386729564038815782),(1700,1135033563760001095),(1701,9003092073048182218919),(1703,9003092073048182218902),(1704,114363102445710),(1707,127555631227030),(1708,1058467972115931278),(1711,123709823729818),(1712,6567734527056520831059),(1713,1103504516803125429),(1714,1139543211641364653),(1718,124806650757288),(1723,30225396254380090508771338),(1725,999920077112828061),(1736,122059884806219),(1738,1040432681274720431),(1744,11437499272096421175318),(1745,1022419932166848682),(1747,1139513522210095258),(1748,122608969900166),(1749,1053941280395296874),(1750,8228072111824878903446),(1751,846779546028318867),(1753,927840490828922958),(1754,9076626847213997572243),(1755,1974465),(1759,1008905284121591904),(1760,102264782405655),(1761,12215058455),(1763,102266795671575),(1765,170428060852262),(1770,1819518574713471015),(1773,927843239607869518),(1774,1504258905759932430),(1775,122408351372412926619615298),(1777,123315045737123898500644930),(1778,74355800923858063028699251),(1780,1058467972988395667),(1784,14351864159359312551942),(1785,134156593717432),(1786,1108019663852732569),(1788,563012083009732650),(1789,132506923409578),(1790,126458938384589),(1794,14351864157160289263626),(1797,123709823795354),(1804,2028404386283927211470834052063238),(1812,53330676514872),(1818,1139542662825025715),(1821,13429788193594314154028),(1823,127007083389081),(1833,76169411027718040785748122),(1839,195614475623089175148057739279),(1845,9076897085734312673432),(1847,1139533315768230041),(1851,139100771688602),(1852,9335137991415326679195),(1857,123314123386407213708361757),(1861,20771215915288153484462613428554760226),(1863,1085490120239685785),(1864,8228076619821747495046),(1868,8855491110951476633678),(1870,7859141725703172726934),(1871,1080962878159519856),(1874,120959836307539),(1876,139103993323693),(1879,157234122432526),(1889,9298239962829606887517),(1890,1134990677303369817),(1892,9298240005716868702286),(1894,8117436682278578372756),(1900,1035941176878358592),(1902,8670987639219748421766),(1906,837753100084912186),(1907,702645111263797276),(1911,12322888965331215327246),(1913,9298240005718076661856),(1914,157234122432537),(1921,1581225),(1922,842273747645841542),(1923,10552618576337484054640),(1924,10552573540341210349670),(1925,1414199006430904349),(1926,10552672619533012271118),(1928,8633913992243559088167),(1929,10552573523844911292438),(1936,56825306493165181198278796),(1938,1139532765609566362),(1939,203417369329699),(1941,9298023790046486437952),(1942,9298023784551680098363),(1947,9335151503311975456923),(1952,129758144512187),(1956,7707909915617228704051703931387933),(1959,1053957225595887754),(1963,1134986279256711183),(1964,1974445),(1967,132505648160937),(1968,8302034751047320739985),(1971,135254427312297),(1972,1022423230030520473),(1998,123160268374094),(1999,1974441),(2002,517946396499173405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5940958caf0a6d 0x13ec422883d106a 0x14d42e48f0d09fe 0x16840a085290d2a) (w 0x1726068868308ae 0x1df404083f5013d 0x1b642d088450fe6 0x14d42e486790d06)) (q (w 0x50429b84bd0982 0x20144ff409f81a2 0x3e407a80830fea 0x49c5778eaf16f2) (w 0x2045e743f581a2 0x22f43fe885b0ee6 0x27c27e80d107ea 0x16840a085370a6a))) (q (q (w 0x2dc204fc68308ae 0x17bc2698403066e 0x27c21583cb0872 0x50400085290b92) (w 0x370204fc6ab0b42 0x11a40408bbb1d5e 0x50604f852917e6 0x5021fac4c30a6d)) (q (w 0xe477a41418072 0x5043f887fd0fe6 0x75c2d34039813e 0x14e20a0c2e119fa) (w 0x41f0822f046a 0x11a60688b5a83af 0x9d45de855113c1 0x16866da8de489fb)))) (q (q (q (w 0x2d0c03b81210219 0x22c0fa45c99736 0x1a9407688b10bdf 0x8e404f86a88d2b) (w 0x4dc2f746ab8cb6 0x48405041318262 0x4c609888b10bdf 0x1f821e0c5250781)) (q (w 0x178c3bb46d585b6 0x329c35246d981a2 0x17042dc89288e63 0x184427a84f1079e) (w 0x198c34687dd0f5a 0x157c49881e30a9e 0x9d418c83b7039e 0x14c4233863d0262))) (q (q (w 0xda43538009001a 0xc843d941cf8906 0x23e44c68611101a 0x1f7429289070a52) (w 0x8bc20542758cc6 0x274420a8e9f0a63 0x79c1d4800108d2 0xf3c1f185b906fe)) (q (w 0x13d427d84f709e2 0x103c2af893104ea 0x21e4054800d0012 0x241c47c8131122a) (w 0x153c0e788c50a4a 0x92c3b284670c7a 0x24a4294868d0f5a 0xda4353833f0ab6))))) (q (q (q (q (w 0x178430842758906 0x1e943a38ddf0af6 0x10b4219878b0f46 0x2e642af893106a2) (w 0x9d42d6846f1246 0x198c34687dd12a6 0xcfc233854f0c7a 0x120c48a88790152)) (q (w 0x241c29488f90d4e 0x9d606883690a4a 0x6b466282031245 0x21e434286c70562) (w 0xd4606880fb11f2 0x13640ae82230b89 0xd420aec35b03e2 0xda429486a70a86))) (q (q (w 0x9cc4588009049e 0x95c12f41f184ea 0x3b342dc88d903ce 0x162c1e789290412) (w 0xe64278846f0b46 0x246c32f83f91246 0x6b40e684bb078e 0xac4338866f109a)) (q (w 0x1eb436382c515de 0x1a34342864d0d96 0x7c4232854f0496 0x120c098891510f2) (w 0x231429488f90d4e 0x2fc136824f039e 0x9d413988b101f6 0xe20e7c0d106d2)))) (q (q (q (w 0x3ec32641f18472 0x2eec11c880c84db 0x1c3c0da427581f6 0xe641cb847907da) (w 0x1dc42998537039a 0x26cc3c182b1096e 0x9d437b86f30d8e 0x3ec12789150fee)) (q (w 0x3a7a13ac00101a2 0x248c20585a3045e 0x3ec134891b0df6 0x23e429289070002) (w 0x1bc79043518a52 0x102c4988049109a 0x23140a686fb0b22 0xb2c417840306a2))) (q (q (w 0x12ec1e3827511b2 0x9b416286710cde 0x4c448a88790546 0x1a9c05f824f039e) (w 0x1494483852911f2 0xb8c6a7426d81a2 0x104c37d42758002 0x97c51b83519266)) (q (w 0xd6e483882f01de 0x7041178b1d19a1 0x9d41ad437f801a 0x149447c826d1162) (w 0x240068c270a52 0x1994653879a84db 0x20da1d4c08b118a 0x87c28883c9045e)))))) (q (q (q (q (q (w 0x3461380bf02d6 0x3c94132808b0012 0x102a10fc0cd0262 0xb146ee8a3902de) (w 0x248c12587ef0eca 0x70466843e391f2 0x309c05f819f07c6 0x22c46c8009001a)) (q (w 0x6dc48f822a87c7 0x2c7404083e31d3e 0x24c4190821f101a 0x93c09883a91e4a) (w 0x99447c88c5019a 0x87e000808b11b2 0x13b448384f510f9 0x2042188931061e))) (q (q (w 0x23e4462884d194e 0xc845524265901a 0x24c446c80fb0102 0x28e41328f2502da) (w 0x23140988009101a 0x2132132c8b111f2 0x10c60b583e3894e 0x45401f836f07c5)) (q (w 0x309c05f824f0862 0x117208ac009001a 0x3ec08a893112d2 0x2fc127813104ca) (w 0x334004800d184e 0x6840a688b1118a 0x87c0e78279051a 0x241c51b8532822b)))) (q (q (q (w 0x87c2848f06843f 0x87e36584ed09ea 0x4c4331824b0f06 0x9961368115019a) (w 0x5a41f781b11c31 0x2dbc13f80770562 0x22c413c889301f6 0x93c48a88790cba)) (q (w 0x23140f281e30aa2 0x1a344a9824b0d96 0x1f4400086850d8e 0x24a427983cf1246) (w 0x1b020b4c0d10952 0x2dbc1588dd50362 0x1aa21b7c0d101f6 0x3340e7800902d2))) (q (q (w 0x18141fc41698262 0x3ec27688c507c6 0x24c2218cbb91162 0x53413c84310dfe) (w 0x9b412781691772 0x4c413284a90a76 0x248a0a6c1cf019a 0x8cc74f416989fa)) (q (w 0x9a40008265845a 0xc3c0c14431829a 0x20bc1e4814f06ba 0x76403b809110fe) (w 0x2364458879d15e6 0x1f8c0b4445d9d3e 0x93c74f845d060e 0x13cc1e78a53017e))))) (q (q (q (q (w 0x12a429d892904d2 0x73c1368abf04de 0x240068c270262 0x5a6066814d0862) (w 0x5340b482191b5d 0x2e9c31941698002 0x28ac0e780010f8a 0x334136814d02d2)) (q (w 0x1aa210cc131001a 0x7ec34c85c50aba 0x294c10c80011072 0x33400681691456) (w 0x8660a6826d0262 0x38a40ee82c50cdd 0x1a9c4ed852311b2 0xc4c18c8525120e))) (q (q (w 0x10c625d879e84db 0x55c08f806f0805 0xf406d816b058a 0x236474f835b1c52) (w 0x3b0c2058a9b0966 0x32fc31d86fb09ea 0x1494483852911f2 0x10c409883130632)) (q (w 0x1a9c18b831304da 0x1fe201ec2190262 0x12e2136c1310432 0x2e6a154c7030552) (w 0xaa45cc845300ee 0xf3c27984770c52 0x24943658b2b0f86 0x248c2a8824b0d16)))) (q (q (q (w 0x24a436a88b1174e 0xf40e7800d04da 0x4c410c831703c6 0x3413786d4807b) (w 0x18f46a585a084db 0x38a430882c50cba 0x142449889070642 0x1f7400081f51e4a)) (q (w 0x4c427a85290cc6 0x231404588d9039e 0x12a429484ed04da 0x1634491426f8262) (w 0x10c626e84528553 0x15440d683c50551 0xe3431482b1084e 0x1a141de87c30d8e))) (q (q (w 0x11dc29480fb0d16 0x4c4340853b1252 0x154414742a9839e 0xaa44588bb91246) (w 0x1a0449484770a52 0xf640d381cf0262 0xbdc069428f8902 0x150446c89230fa2)) (q (w 0x24a4294808b1772 0xf3c0e781310d02 0x248a154c077051e 0xf160f187d10c0a) (w 0x22c412c88c5062e 0xf640d3828f0552 0x24a40668481079e 0x4c403b86810a76))))))) (q (q (q (q (q (q (w 0x1dc21884ef039e 0x20ba147c1310a52 0x33412f80ef0c4e 0x97a154c28f018e) (w 0xaa445880fb051e 0x1ccc345428f8002 0xac400e825e8553 0x1afc6f886850d8e)) (q (w 0x245443c82c9058e 0x276406888c511b2 0x12a449481e504b2 0xaa418082ff118a) (w 0xc840e7825901ce 0xa3c792893111b2 0xaa646285290262 0x9e2076c0ed0d5d))) (q (q (w 0x9e60e7814d0526 0x36c41782cb01d9 0x73c46c82a9019e 0x24c41518279118a) (w 0x14a4098828f1e4a 0x33c06e826481db 0xa8c13c828f0262 0x40a067c00101da)) (q (w 0x1c5206ec0cf0546 0xb1406e8adf0466 0x39c4ec80ed0002 0x33e46281cf019e) (w 0x3aba06ecca70d29 0x1a3c36581e3013a 0x96415186ab0496 0x20bc0fa884d118a)))) (q (q (q (w 0x240678ca701ba 0x22c204ec001039e 0x276147809d04de 0xa3c52986970079) (w 0x4c418981cf0a52 0xf140d3403d813a 0x5a434b84a5062a 0x12a429d8929007a)) (q (w 0xf3c55f8a53039e 0xa3c294809d09e6 0x3264491403d8262 0xae434587e30f86) (w 0x20e46d789290a76 0x93c10c863d0002 0x4c41898131039e 0x33e09887f8813b))) (q (q (w 0x69419d83451ca5 0xce41a0833481bb 0x2743ef80dd1d3e 0x37609886630e7a) (w 0x2eec00082351019 0x3ec12586cb11f2 0x33c13688b101ba 0x2032067c131007a)) (q (w 0x412f808107c2 0xc1c45880fb11f2 0x2404e80cf1e0a 0x27601e8131001a) (w 0x1544494815d12b5 0x18cc34587c30c4a 0xea415c837f1246 0x14941ad80011b5a))))) (q (q (q (q (w 0x93c0e788f90262 0x240068c27017e 0xf40a6863d0526 0x272a004c09d04f2) (w 0xea4792847100fe 0x9e4004811506b6 0x93c066814d0526 0x27401e88f90262)) (q (w 0x15444944009839e 0x1e0c23b821e80ff 0x33e33184010496 0x7d420080db1ac1) (w 0x240e7809d0262 0x3b63608c0c81bb 0x254c09580850c42 0x1a9412f83bd098a))) (q (q (w 0x248c5cc891b0d1a 0x3bc47c891510f2 0x187c076410381a2 0x13144a9812b010a) (w 0x1a9412f83bd019e 0x2e64081891b0d1a 0x245443c80a91246 0x231401e88f90262)) (q (w 0x20bc07781cf013a 0x1752067cbb901a2 0x27409881f502de 0x29c07040ed8116) (w 0x33e07680ce814f 0x55c05384051795 0x3406d816f0a12 0xf0c0bd88d8814f)))) (q (q (q (w 0x1bd4283873303fe 0x21341f18aef1262 0x29c06384ec81c3 0x231409880e10a12) (w 0x20443f40a7813a 0x5d40b988d9101a 0x22c412c88f90baa 0x3ec053882f0e62)) (q (w 0x4c406788b104b2 0x73c04e88c5007a 0x31e1ad88f8814f 0x10b41cb8bf70e95) (w 0x1b0c3868773036a 0x4ac04283510d82 0x92c3b286a504be 0x3860e680cf81a2))) (q (q (w 0x193436380ed8562 0x245443c80a90d0a 0xf4053890711f2 0x73c04e88c504b2) (w 0x3f4313410381f6 0x29c06381031162 0xffa053c009007a 0xb8c5bd41038d4e)) (q (w 0x14940638009001a 0x3682004c03d014e 0x22c412c80fb01da 0x241c34286c70012) (w 0x21e405480a70a4a 0x231401e88f9122a 0x15b2004c1cf013a 0xd6201ec737099e)))))) (q (q (q (q (q (w 0xf42a585470a2e 0x34435e403d82de 0x160688004814f 0x1b0a063c0d10d81) (w 0x34452f40ed81a2 0x4c6068877c822b 0xdf20a6c0d10e99 0x3443a4415781a2)) (q (w 0x5a606889cc82bb 0x1ada0e7c0d10ea5 0x34435d421981a2 0x9960688bf8843f) (w 0x2f5a136c0d10d11 0x34439f426f81a2 0x7a606881e884f3 0x377a06ac0d101a9))) (q (q (w 0x3446f1428f81a2 0x12606880488553 0x3812183c0d10721 0x3446f8433b81a2) (w 0xd6e0688e828683 0x9821bec0d10dcd 0x3445e7426181a2 0xe460688e5e86ff)) (q (w 0x95a1d4c0d10ecd 0x3441b3425781a2 0xf0e068877286cf 0x1dda1e2c0d1085d) (w 0x34469c43e381a2 0x1016068896687ff 0x178a213c0d112dd 0x344033442f81a2)))) (q (q (q (w 0x10c60688e8a80cf 0x80a10ec0d10439 0x32e400040d181a2 0x104620881648407) (w 0x356222ec0930f01 0xf5c4a444658a52 0x129632d86a288e3 0x68a253c08b13d9)) (q (w 0x149c1f841a38cb6 0x12a6315898e87e3 0x193a179c65d05e5 0x206445044c58a52) (w 0x114a267c0d3116e 0x1ae4448858714ae 0x14a41ef80070126 0x1b2445a409396b2))) (q (q (w 0x22c445788a1113e 0x229c31a87fa87bf 0x11dc4db44dd9162 0x145e049800089fb) (w 0x145c2948de91db9 0x14a444b8517032a 0x23f421b82be8a83 0x153e00085251216)) (q (w 0x2fdc26084bd0261 0x1a344c5874b1702 0x153c2afc6630f06 0x22c46e891d0e3e) (w 0x153e292890b11fa 0x23f421b82bf0001 0x115c1a881668adb 0x3bc2b68b810f1e))))) (q (q (q (q (w 0x237447e88331d8a 0xb94133456d8116 0x31144b580fd0bb2 0x27ec0e081bd18fa) (w 0x15ee00086a705c6 0x15ec622807706c9 0x153a1b2c2e30002 0x15c131454f9a92)) (q (w 0x1a9c2d38a17031e 0x161e00082e312c6 0x286c2c9837313d5 0xd946d486f913f2) (w 0x23242a785731c7e 0x23f417189630b0e 0xd9600085251216 0x247411c836711b9))) (q (q (w 0x3d5c45a88c91102 0x23f445a80fb04be 0x220a1b9c0010a52 0x1e3c39d86e903a6) (w 0x1ad41fa838d0732 0x24c44f582bf0462 0x15cc17a80fb11fa 0x183a0e9c8fd1552)) (q (w 0x1ad450d838d1806 0x1a9c33d84370f12 0x163c1c686b48a9f 0x6b42a789eb057e) (w 0x23f4353857303a6 0x74c48d892683a7 0x3ec47e88331d8a 0x153e07d891a83a7)))) (q (q (q (w 0x3022c5c23d0f89 0x21454981ad07a2 0x1c0c3d480770106 0x1a2c12f83bd0aa2) (w 0xd4319858b125a 0x324440882390a9e 0x220448e89271a92 0x22d407d88fd0fee)) (q (w 0x19c415c8b668183 0x8bc1f088830ae2 0x1a9412f81211eae 0x74c07d85f50d4e) (w 0x242c45a88fd0002 0x2aa415f86fa87c3 0x74c06083e10976 0x23f445a83730002))) (q (q (w 0x306292890b0a52 0x14a406083650ad9 0x5a2060c5251216 0x8340f441d38432) (w 0xd962108d40857f 0x32420fcc1f90001 0x2fdc1e1437381f6 0xc6c10843e184ca)) (q (w 0x23ac06987bb03a2 0x1e92128c66304a2 0x7442e8859902ba 0x7fa0e8c60f0bb6) (w 0x152a0ffc295088a 0xa562938547090a 0x10861d883ed0915 0xfd431d804b003e)))))))) (q (q (q (q (q (q (q (w 0x198c3c189731686 0x2cac07884b50d96 0xd4412f44458496 0x1ffa293c4bb06a3) (w 0x152e46a88d902f2 0x34a2b6c2c511d5 0x31d41c8458d8222 0xf4c05c4591872e)) (q (w 0x1e6c15386a48173 0x168610c86be8b33 0x1d2a2e0cd6d12b5 0xe5c3d845c5885a) (w 0x24c2d787808bb7 0x2ab445840938012 0x17860e089828b5f 0x178e3528121197d))) (q (q (w 0x18163538cdb0581 0x10b420c83e90e95 0x17da1f4c24b0eca 0x18f430645f78282) (w 0x187e0a980008c1f 0x188611581d90bb1 0x1ca2315c4510849 0x6c41ff464f839a)) (q (w 0x199637e80008cbb 0x36aa344caa9105d 0xdc43388f67053a 0x1a5606387128d1f) (w 0xac4142820b0c9d 0x1ccc3638a59060a 0x2d0c4dd86f50dee 0x4241af891110ea)))) (q (q (q (w 0x22bc461825901f6 0x36dc2fd43058116 0x56c35082230812 0x49c425816d06a6) (w 0x56e46183050242 0xc8c15883270c9d 0x1bdc39986c714b2 0x49c5778fa50dea)) (q (w 0x21d40ad85131096 0x3ec084835f1222 0x22c45788c304b2 0xca4263815682b7) (w 0x88e16987290e56 0xa14182c2890c21 0x12f426082238446 0x36841588533039a))) (q (q (w 0x1bcc4e486c70f06 0xc8e12c86f50dee 0x11e431f84bd0165 0xac40d68c768167) (w 0x23dc3c785170e4a 0x3ec26087f70a66 0xc9e03b808b115e 0x1b64204c4bf1015)) (q (w 0x131e39189890a6a 0xc9c11181cd0562 0x4241918b9b133e 0x56c49680b306be) (w 0x22bc07d88c304b2 0x88e43a89110116 0xc8c11184c716dd 0x4241af891110ea))))) (q (q (q (q (w 0x9640ad892d0166 0x22c45780fb1186 0x5a421784088447 0x3ec48888750982) (w 0x122a191c08b115e 0xc9e29b83b1003e 0x12c07d85150ee2 0x262459589bb172a)) (q (w 0xc8c12c8b6f0e46 0x21d45b787230d96 0x230c12c80b31222 0x13ec04588af01f6) (w 0x122e0ad892d0446 0xb4c000827f0935 0x1bdc36382b1039a 0x24441e1872f0646))) (q (q (w 0x964059810906be 0x22c45780fb1186 0x56c496822309f6 0x23da059c0770916) (w 0xe34209842b1aa2 0x26cc3c184b70a6e 0xc8e03b86f70de6 0x26243b88327096d)) (q (w 0x2d0c095824b1656 0x21d407d80b30646 0x22c45788c31222 0x56c496822309f6) (w 0x12dc1d885368167 0xc8e27d82a90786 0x12ec32d822d0d1d 0x6c425b89210002)))) (q (q (q (w 0x22c45780fb004a 0xc94362402582da 0x9413c8a590652 0x1e0c15881cd0646) (w 0x1bcc39986c71366 0x2cc5cd86f50dee 0x212c111848b058a 0x9640ad892d0092)) (q (w 0x3ec48888751186 0x2e3c012c08b115e 0xa1c14281448093 0x26ec15881cd05a6) (w 0x1b1c37a86eb01f6 0x202a059cb430dee 0xc64034837102ee 0x3b406b81450286))) (q (q (w 0x1cbc059825b04a6 0x4241af88750dbe 0x22bc5a186f50dd6 0x202a034c2ef0116) (w 0x10f421f89290492 0x1f6c09b8cb88287 0x51418c83130622 0x93c12989d701ae)) (q (w 0x1a405980150006 0x55c1e1872d0dba 0x1d7c25e814302ba 0x212c50f84ff0982) (w 0x1bcc37587830092 0xd7c4888b430dea 0x22c45780fb0212 0xe01281df125a)))))) (q (q (q (q (q (w 0x5246e586c70dd9 0x2484405806b0362 0x17d412182d30d8a 0xc6419c8dab0396) (w 0x94c4eb831301ae 0xd7c4888875049e 0x1b7c084808b115e 0x1265c7884b0e5e)) (q (w 0x2e6c034c01d0561 0x1ae07d86f30e36 0x7341698b830609 0x2ce07d8b6f0562) (w 0x2ca0a2c07d0811 0x1bdc0a186c702ba 0x5143c18b9b0a6a 0x354024806b0fba))) (q (q (w 0x13045c7884b0246 0x244443a84bb097a 0x42404588af06be 0x48401281df125a) (w 0x3b2024c72f0006 0x12dc025847b003e 0x115c4dc8b9b0ee2 0x3ec299878f0f06)) (q (w 0x22c45788750092 0xfdc2ff40498006 0xc4c06b83190292 0x1c9c059824f04a6) (w 0x51410c80c70db6 0x1bc439289c91736 0x14d43c7878508ae 0x18ec25e83c30286)))) (q (q (q (w 0x2e3c42581250246 0xd7c48888750092 0x24b4084808b115e 0xc090802503be) (w 0x5b419e814a8093 0x12427a84ff1096 0x77c49680030242 0x36aa001c08b004a)) (q (w 0x960008233045a 0x212c0b6815901be 0x36aa024c4f509fe 0x1241a7834b1e06) (w 0x3ec27c84ff1096 0x92024c08b115e 0x124496800312b2 0x2d6447b402589ea))) (q (q (w 0x411c880b06f6 0x3ec001802507ae 0x3464012c08b115e 0x1ae04282788093) (w 0x1c9403b8f110561 0x24ca059c68304be 0x1244888875088a 0x22bc012882d01e2)) (q (w 0x7c38140258116 0x7646354049803a 0x23bc47e85230c76 0x13d435385250bfe) (w 0xf3c2d884f109e6 0xc5418c86630fba 0x3e412f40d783c6 0x16cc10681e90092))))) (q (q (q (q (w 0x1ea409088b901ae 0x18f431480b708ee 0x154434587c30c4a 0xe7426084b681af) (w 0x29c0a680f911de 0xf5427987590a4a 0x26d449283eb079e 0x48443288f101ae)) (q (w 0x123423b824b1656 0x154431480b70c4a 0x249205bc68b0f86 0xdfa028c05100a6) (w 0x1d643ae80a70092 0x249409683eb07aa 0x2d418b81e3136a 0x1b2c02880b7049e))) (q (q (w 0x48443285510496 0x195431b40b79172 0xac206bc6a70cda 0x86c45d410984b2) (w 0xc22091c8cf114e 0x4b630088250a52 0x50e27a874b1049 0x198c413871d0261)) (q (w 0x3d425782648263 0xdfc10e8162828b 0x1d94098835b028a 0x208c125874b0d96) (w 0x2054413812d0a52 0x4b641284c1097a 0x90419584390285 0x4c641284bb0086)))) (q (q (q (w 0x1a841028d65150d 0x28dc6db85f30262 0x20947628653025a 0x349c0ea8620825b) (w 0x97c0ee800100ee 0x16a40d341318d4e 0x50e353869303b2 0x205c2fb8dc30261)) (q (w 0x3b1425d8653025a 0x322440b412d904a 0x5263538abd1956 0xcdc2d283090e95) (w 0x13d4353866d0a52 0x2094762812d0292 0x15c782412d8976 0x1a9c5188be880af))) (q (q (w 0x52e66a80008293 0xaa4095806b0229 0x207c19080190836 0x205441386a70116) (w 0x1f7439e824b0d96 0x4a4070414d8cc6 0x9645a18da10562 0x209c0a6881b1b86)) (q (w 0x1c9412586cb102a 0x358c33840e18d06 0x169a0a6c6a705b2 0x6f47af82e10e0e) (w 0x90418441578d4e 0x205c4c6874b0fe2 0x3b940a6867902ae 0x4b4294882301c2))))))) (q (q (q (q (q (q (w 0x56e25d88250982 0x13fc40983cd0b79 0x5340ab881702b6 0x208c0708ee50cf2) (w 0x12ec260812d0a52 0x10b40e74157904a 0x56e773893d01aa 0x56c0a48131102d)) (q (w 0x484042800119aa 0x206c6e18b431736 0x1b2c0708ee502ae 0x205441384bb0496) (w 0x208c41284c1097a 0x38609686790a52 0x11a40a2876b1309 0x13ec154852d02d2))) (q (q (w 0x1f7409581290032 0x106c3b28b2b0e7a 0x207c190824b0cc6 0x209c25d86a70116) (w 0x209426084bd102a 0x3842948823025a 0x17140e74019903a 0x97c04282790552)) (q (w 0x207400c8dc30d4a 0x130425e8815104e 0x14a4411812d104a 0x4d45018ee68033) (w 0x205a0abc271197e 0x1b3c40f81570282 0x4b441284bb0116 0x19c20a0c01901c2)))) (q (q (q (w 0x1e3420784e31462 0x44c24b41578d4e 0xc2457280011a36 0xdec3f88241146e) (w 0x19e441284c10976 0x3842948823025a 0x44e0a08dc30032 0x4d41a285610001)) (q (w 0x4642c9811282b7 0x56c77384ff0d4e 0x50425d8157102e 0x209409680e10032) (w 0x640ab8817052e 0x55c09884bb01c2 0x12ec00c81411b86 0x39e473b401981c2))) (q (q (w 0x4dc09c819a81c3 0x6202bc057197e 0x29412241138986 0x2f7406040a580ee) (w 0x45a980a50233 0x22ec125825f0d96 0x23bc04588cf0976 0x29600c80ef0a52)) (q (w 0x97c186812103ad 0x1a9c07089070d4a 0x3bc29488ef0116 0x2940a68dbf0032) (w 0x2c8a070c1130976 0x15c000825f037e 0x2940a68dbf01c2 0x44c00c84bb01de))))) (q (q (q (q (w 0xddc165836280af 0x5c41cd40e1914e 0x2d4c42188cf058a 0x49c00083670c9a) (w 0x92c28582590d96 0x3c447f88691176 0x193412780e0825b 0xddc16580f10d06)) (q (w 0x136c51840e1914e 0x863538cab0042 0x233c0a483471341 0x172466a81531b7e) (w 0x142c00086cb0242 0x23bc09680e10496 0x12ec02b88a70a52 0x4c202bc1130032))) (q (q (w 0x6402b81a101de 0x386090814a80af 0x292078c1c103dd 0x242424d40a58226) (w 0x1cf439282e7119e 0x1a0c03b80010d96 0x3bc12f824b0cc6 0x294453412d9176)) (q (w 0x6402b84bb025a 0x38435240a58226 0x640778dbf01c3 0x15c05281570226) (w 0x2940ab81310976 0x15c00c84bb01de 0x28c45e886708033 0x29609080578d4e)))) (q (q (q (w 0x62089c24f077d 0x1c8400040198a4a 0x17b40fb83ac825b 0x1efc254880f0bce) (w 0xe940d34131800e 0x21ec0d9855910d6 0x1a9c237813110aa 0x144c42141318a52)) (q (w 0x4ac094865c8283 0x5362e480008293 0x10820abc05102c9 0x18ec37d88f110ca) (w 0x97c025801f06a2 0x92c59584b50d4a 0xb4406c803a82b7 0x1c7c37786dd0da2))) (q (q (w 0x87c24f8bbb071e 0x233c47788bb000a 0x11ec23c815b10d2 0x1cf400f804b096a) (w 0x97c37186cb1656 0x92c33189330d4a 0x1600c80ef0a52 0x178201dc15b1265)) (q (w 0x43448181bb0a76 0x23bc000891b01c2 0x97c01d812100ee 0x14a429280050d4a) (w 0x127a002c0ef0032 0x233c45380d98596 0x1494331803b0e7a 0x6407780050a52)))))) (q (q (q (q (q (w 0x1f041338580800b 0x1a9c179853d081e 0x11fc1e381a682db 0x196416c82a10cde) (w 0x5b43aa86cf081e 0x5c629285290d4e 0x11c40cdc3fb034d 0xf6c270869d076e)) (q (w 0x33620ddc46f0e6a 0x365406281010426 0xe42080c001188a 0x59c05688b910b6) (w 0x1d1422b86e50f6a 0x3bc1fa86570f1e 0x2340ca40ad8d22 0x70416e81ef0112))) (q (q (w 0xf2c21b80010012 0x5c08740898a52 0x1bcc3708279022a 0x1cf43a082a90256) (w 0x1ed42218b210a1e 0x22e447c8e990642 0x325c04488f110ca 0x40416280ad0856)) (q (w 0x3bc00280190376 0x200bc0c10a52 0x1bcc0b3807701e2 0x3d6448386b30e7a) (w 0x5c45d81bb0642 0x30429280ef000a 0x23bc0ad84b6802f 0x226125891b1656)))) (q (q (q (w 0x14a4077801902e2 0xd44481408d8a4a 0x6f4056c08911ea 0x14942948019011a) (w 0x2c4a046c00501de 0x1f940988e6b0566 0x11dc0ad85550442 0xc425a84b7002e)) (q (w 0x97c0568b2b00ee 0x14a400c86a70496 0x23400280ef0a4a 0x5c13885e2802f) (w 0x5e0778005011a 0x233c45382cb0245 0x92c59584b702b6 0x1e346df408d81de))) (q (q (w 0x12d425b847702b6 0x64078c24b1656 0x1ba2080c5250a52 0x7c2c788a7035a) (w 0x168c25b838d02b6 0x1a0c12f80ad1656 0x7e00c86a70496 0x168c2378b070c5d)) (q (w 0x7c080410f8d4e 0x23417a80ef000a 0x6400b85290a4a 0x1407780e0800b) (w 0x5c2948525011a 0x6dc29e40058032 0x66c04740178b4e 0x138434e8471067e))))) (q (q (q (q (w 0x43c237895b07b6 0x355a00fc5290d4e 0x39c38c808d9832 0x64342891b14fa) (w 0x23e48d8dc305b2 0x3be00c851b0441 0x10cc5fd876b02d1 0x26cc4c58bf709ee)) (q (w 0x1a14346863b0df6 0x370c00c803a8203 0x2d4a087c08b0a52 0x43c47780010472) (w 0x22c6e1868308ae 0x162928529000a 0x370a012c0251209 0x167401d80e71aae))) (q (q (w 0x208c00c8aa9105e 0x325a087c0050a52 0x640de881701c6 0xea071c529000a) (w 0x14a400c80e31b86 0x14a4411810f0d12 0x38e00288250032 0x20c0b280530bb5)) (q (w 0x2fdc2198c3d1526 0x3e422b89b31316 0x1a14346863b0df6 0x43e1cb891b0d06) (w 0x38c41585291046 0x209440a88270032 0x370c1a84115800a 0x14411801902da)))) (q (q (q (w 0x23a091c1a50342 0x64091882b072e 0x23e00285291046 0x13d441787511065) (w 0x2aa4080846b0856 0x6448d86fb0c76 0x205c0028397104e 0x142948823011e)) (q (w 0x3bc08088328247 0x209441380190246 0x38c4158397022a 0x3be00285291046) (w 0x20cc3f882470cc1 0x40421c84f5105e 0x156c37d863b1552 0x20ac1cb88270032))) (q (q (w 0x23c07180ef000a 0x209408a85291046 0xb92002c525000a 0x27ec5c28c4501fa) (w 0x59c1ba8077058a 0x660e080050d4e 0x64073856d1889 0x1b2c34180010062)) (q (w 0x15ba00cc5290496 0xc65b4886f0532 0x147378ea90b3d 0x2ec40b4408f80ee) (w 0x215c44f88b10682 0xfe40ac40e39152 0x934069811102d6 0xba4338829d053e))))))))) (q (q (q (q (q (q (q (q (w 0x48400286a70b3e 0x3be12f80770d4a 0x40c077822f0599 0x97c03b8031011e) (w 0x1c3208ac0050bea 0x302091c1b5018e 0x21404782790646 0x234446688b719ea)) (q (w 0xc408a88d910be 0x92c59586630f06 0x1dc35280050bea 0x13d4036403184be) (w 0x22c438f8cf51076 0x1e0c002889f038a 0x1a94090825f0cc6 0x96c45e85a080db))) (q (q (w 0xb1c164818b04b2 0x6b40368dcb0562 0x39bc2cf820903de 0x1dc3418725000a) (w 0x97c04286a50096 0x16bc52188c280db 0x6b407182b104b2 0x3bc58a81ef0b26)) (q (w 0x1a9c03680c10206 0x1a0c39286630f76 0x1dc35280050bea 0x214018853b0346) (w 0x7446d0406d84be 0x235c45088b711b2 0x15cc03688d1180a 0x1a0c39286630f76)))) (q (q (q (w 0x8a2036c0310346 0x96415880b3035a 0x14ec03688a51172 0x1a0c39286a70062) (w 0x15c66a859e8063 0x48403b803100db 0x142fa86a504be 0x10dc1f08cf48063)) (q (w 0x215c45281a31162 0x12bc07d80f51152 0x1e0c25e84c10062 0x12ec12587650cc6) (w 0x8bc02b8dbe8063 0xd9c09088031176 0x229c07d8b431776 0x233c43488ff11de))) (q (q (w 0x92c36580010062 0x1425d85f50032 0x100c03640318a52 0x274454988bb07ca) (w 0xe341cc838f06ce 0x21a447f88ef114e 0x48403b804b119e 0x97c01d8933096a)) (q (w 0x2cac00280010d4a 0xee01880190496 0x3ec01181a303d5 0xc400c80010076) (w 0xb7c42e40198a52 0xc600286a71bca 0xc201dc12f0965 0x2582018c85d036e))))) (q (q (q (q (w 0xd3430d8cd90132 0x145c9803103f6 0xdcc3fe403195f6 0x250a02bc8c1113e) (w 0x33a4272810d163a 0x15c45c408f83f6 0x18cc0188633011e 0x15bc07e8dac8063)) (q (w 0x2640028b931892 0x2bec00286a710ee 0x38e07d810880af 0x10dc1cb8bf704dd) (w 0x16942c440ef99ea 0x217417480e90ce2 0x143538a350806 0x161c2c5808e81d3))) (q (q (w 0x23e31980050e42 0x202202bc23d00ad 0x3bba081c8ad0e2e 0x33a084c7fb038a) (w 0x38c64881af100a 0x184c081810901f6 0x1b2c3b2872514fa 0x92c34186850252)) (q (w 0x456074810d92a2 0x19c45e185891b65 0x376c2ef8a350806 0x22b2097c0050d4e) (w 0x184c46a890d06ce 0x229a098c68514fa 0x21a447f815986ce 0x4bc11e8115119e)))) (q (q (q (w 0x303c04780e900ae 0x64319800119e6 0x213c669845480af 0xb8c5c98b7b10e6) (w 0x23e31980050d4e 0x13d426b8cab0599 0x1d2c46684bb0982 0xc4205810d0df6)) (q (w 0x18cc57d8057011e 0xc600280010032 0x10dc25e84c1183d 0x27545a5839719ea) (w 0x231446088b9117a 0x4561b388b081d3 0x184c07788d9122a 0x1d9433187830262))) (q (q (w 0x1a1453e824b1656 0x524071412f8032 0x21944528b431736 0x26c074812f11ea) (w 0x198c3c185ad0062 0x1c9412587650d96 0x2bec02b808f0d06 0xc600080190c66)) (q (w 0x23fc47781591175 0xc204dc8cf10d2 0x2bec047809b06f2 0x6402b86330002) (w 0x2a5c0a184548063 0x13642dd84030e0a 0x33a43e28c9f09ca 0x15c01881fb14a2)))))) (q (q (q (q (q (w 0x18cc00280010d4e 0x1bea018c5290032 0x10e404082d50eb6 0x1d9447a823d1012) (w 0x306433f40578496 0x1417186a70cea 0x39c04686048103 0x29f404084bb015a)) (q (w 0x2edc54e40818d0a 0x23600284bb0956 0x3d41f981c703a5 0x11c04680ad0c76) (w 0x219447b88670aa2 0xe5c1ca839d11e2 0x14f451180570102 0xe7c353887705c6))) (q (q (w 0x1f0c3d480050002 0x8c400c80310d16 0xb5440140478002 0x36fc302823d01ce) (w 0x1c0c0d682310002 0x23bc4828903072e 0xe7c0188019008e 0x2baa023c5290002)) (q (w 0x2a7400b82630322 0x2b425d82e30026 0x186c07380fd01fe 0x8c4009c0050002) (w 0x6402385290002 0x23d409888c0802f 0x2363c3810c808f 0x19d411e829f0089)))) (q (q (q (w 0x3a3c2b8800f0ce2 0x1400086a70976 0x1c00b800d020e 0x30ec27a8ea4811f) (w 0x17c031808f0c76 0x641258b2b002e 0x37c022867480bf 0x12ec747800f05d2)) (q (w 0x5c00681070d4e 0x411e8039000e 0x8dc0e4400f800a 0x11dc278805d0456) (w 0x3c31d8c3b09ea 0x17c11e80390266 0x2cac00b8001000e 0x28fa003c0190496))) (q (q (w 0x8aa007c1c90132 0xae08d80270056 0x2c17480df00b2 0x3a3c11e8039001e) (w 0x6400280010976 0xc40038207002e 0x16611e800e808b 0xba401580fb0045)) (q (w 0x8f4005803901be 0x2b4073823700b2 0x40038207008a 0xc400c8017000a) (w 0xd9447b40078a52 0x411880068057 0x14a41b388ee800f 0x21a447f88bb114e))))) (q (q (q (q (w 0x5c0038045919e 0x1d540528b42800f 0x1dc0364059915a 0x1b2c0b1825f0242) (w 0x164c06b405f8496 0x31c43f585790042 0x29f402f84af01f6 0x164010c4bb0d0a)) (q (w 0x1400084bb1d1e 0x229202cc24b0d96 0x22a407d8857021e 0x2b45d6806d81f6) (w 0x5c018801900b2 0x14a40008231000e 0x12ec747802080b3 0x411880310a9e))) (q (q (w 0x23bc4538007000a 0x6402c8903002e 0xaa406040078a52 0x230421b8250802f) (w 0x235443888f51246 0xae1cb802a8043 0x121c04081ad0b26 0x1dc2cf82d70cfe)) (q (w 0x12ec002800104be 0xb8c040853c80b3 0x13040108059095e 0xe7c00c8031000e) (w 0x248a010c0050002 0x9d202cc8f51552 0x8405680e708fa 0x41cf8019000e)))) (q (q (q (w 0x29845844021800a 0x2124427859306ae 0x1c7c171848709ea 0x23d449188c119ea) (w 0x1eec3c1800511aa 0x15f2040c1a50cc6 0x37942c981ad0056 0x12ec04082e3090e)) (q (w 0x1a1453e80050d4e 0x6940188019000e 0x19ec2a888f68057 0x93c13e80dd0c4a) (w 0xb8c6a786270c7a 0xac056805901ce 0x1a2c3e186630f06 0x400c8031000e))) (q (q (w 0x8601081a5000a 0x10dc0708145084d 0x21c447a80591092 0x198c3c188d5121a) (w 0x3062015c24b0eca 0x17c2d38487095e 0x1400084bb05c6 0x1bea040c68514fa)) (q (w 0x16f401580810a62 0xb6c009819f03da 0x6400380010042 0x8631e87088027) (w 0x3792009c5290025 0xb8c15e866f0526 0x1c0c2bc81ad0b26 0x3e7400286a7072e))))))) (q (q (q (q (q (q (w 0x169a015c68514fa 0xe5c38181ad05c6 0x240c250802b1f3a 0x640028013120a) (w 0x1b405640138062 0x245408a88c48057 0x20647c88d910f2 0x15e410c856502d1)) (q (w 0xf4c6ee8551010a 0x10dc0778bf718ea 0x184c67a83971696 0x12c38e8a92811f) (w 0x2d0c07181b10c52 0x22e42a882591736 0x23c443288f7114a 0x12f42608081011e))) (q (q (w 0x198c3c180470056 0x92c59587650d96 0x1a0c392868b0f86 0x64003868514fa) (w 0x11429480130062 0x8fc02f40458026 0x143538bad008f 0x20610c87a080bf)) (q (w 0x2e6c3c581b10106 0x245445885510e06 0xe5c0478c751252 0x12ec25e84c100be) (w 0x1b2c33187830002 0x1141258b2b0eca 0x1c3428a7d0c26 0x17e00c80130062)))) (q (q (q (w 0x1b6056806d00b1 0x23dc45280b71685 0x1b2c036805f11ea 0xc400c80070496) (w 0x1e02282f50026 0x1435380fb008d 0x1e29480068063 0x11e32f84bb0061)) (q (w 0x240c0228001072e 0x4c00388a70032 0x1e29280071f3a 0x7c400340138476) (w 0x2c2f38cc48033 0x8b47b48233008b 0x17e00286a71616 0x286c4a685f1120d))) (q (q (w 0x46c2c986f90976 0x9c019858f02ca 0x70c22585cd00ee 0x64c14885c70bd2) (w 0x48427281390816 0x1eac11c8bbd0622 0x8cc6b68da30672 0x77c3e281fb045a)) (q (w 0x4c294805f0032 0x149400380050d4e 0xce1168006804f 0x102c5cf87751099) (w 0x1c0028ab902ee 0x11635380448133 0xcc06080990ed2 0x17c009801903be))))) (q (q (q (q (w 0x54c001853b0a52 0x14940138007000a 0x36dc00340138002 0x217411c810c804f) (w 0x8b41198db31b7e 0x22c29480191616 0x140008013000e 0x1458580988033)) (q (w 0xc43f54099800e 0x22c03684bb0066 0x1f140a980030132 0x9c00280010c66) (w 0x6429481df0182 0x20ea001c0070026 0x102c3ba803105d6 0x1b425d80030486))) (q (q (w 0x30401387c502a6 0x400c81df0a52 0x18cc003808b000a 0xaf2001c5250026) (w 0x1a9c0e082d704ce 0x37ca003c003000a 0xc00282e9081e 0x111c08b88308027)) (q (w 0x66001889d06aa 0x148421184030a39 0x9e00180050442 0x1bea019cbdd1215) (w 0x32b405040998816 0x1632052c5930c0e 0x2b9c05285cd09ce 0x4c17484bb09a6)))) (q (q (q (w 0x40038585081e 0x85400285730a52 0x35b402240078006 0x4003822f008b) (w 0x16c002809f0a52 0x107a003c005013e 0x1bc4c8815f09c6 0x100c1fc809902d6)) (q (w 0x161400984bb09a6 0x1400380df0a52 0x164c0a8406f8006 0x644838ef30cc6) (w 0x103c00982e915ce 0x14001806f0052 0x1742784013800e 0x9cc0c9854d1d22))) (q (q (w 0xb742bd896b07f2 0xc1718c7d1c7e 0x6629480050002 0x1ffa014c5290599) (w 0x1b2c01488cd0e2e 0x92c1ef84bb0982 0x7c7ac840b0132 0xc00c80270002)) (q (w 0x14a40098045000e 0x4c0228001045e 0x114013870b0a52 0x1e00385290026) (w 0x12ec205865f07bd 0x17d411b8779071a 0x6f417885a313a2 0x1c0dc805b08e6)))))) (q (q (q (q (q (w 0x14a400280010006 0x1704270833e800f 0xc3538d6d08aa 0x3ec03d88a48027) (w 0x100c2f584e68033 0xc00287bd09a6 0x20243fa80d0803f 0x22e2013c00305aa)) (q (w 0x304294802717ba 0x9e00282e3003e 0x9c46682d50ffd 0x16aa013c0070a52) (w 0x100c0fe866f1bf6 0x1b3c5c9840f09a6 0x400186a70342 0x4a014c00505c6))) (q (q (w 0x4014822f046a 0x9d42a18afa808b 0x4c1398231031e 0x1a9c6d686270582) (w 0x417189630006 0x39c013405d800a 0x1c014804500ba 0xbc41748012804f)) (q (w 0x7e0028ea9003e 0x14014c0350159 0x14a40138019000e 0x6406840458006) (w 0x114434890311de 0x1c2948003004e 0x1161188906804f 0x12ec5ee87bd0181)))) (q (q (q (w 0x2354460805700b2 0xb8c00180070a52 0x40202bc0050002 0x164c06084870976) (w 0x8c42be856310c2 0xb0422a81ad0afe 0x3440738dad0c4e 0x1a9c3098057072e)) (q (w 0x1f0400282e30002 0x1a1453e80030ab6 0x1d2a02bc007004e 0x9e41f187bd002e) (w 0x12ec25e84c100fa 0x22412f86a5085e 0x92c36585290006 0x115415a8118802f))) (q (q (w 0x5c0738dad0c4e 0x22e443387431002 0x2334478886511ea 0x21ec3e0852900ae) (w 0xc00380270ab6 0x1400082e312c6 0x5e40228dbe802f 0x39c40187651b5a)) (q (w 0x21ac06887430496 0x5c434890311de 0xb8c3e0887b12c6 0x156c00280010006) (w 0x5e0038529004e 0x11645288a90201 0x30405684b10cbe 0xd461d847700ca))))) (q (q (q (q (w 0x2cac2ad8003000a 0x14a401380170496 0x3ec0684027800e 0x240c47788a700af) (w 0x5c013805990d2 0x1e00385290006 0x64432384e31165 0x7ca00bc003032a)) (q (w 0x32f400b80fd026e 0xc353827104c6 0x200bc0050002 0x17629380278062) (w 0x1c00b8529017a 0x16142fa87ea80df 0x12ec03dc003000a 0x17400b8b3f06a2))) (q (q (w 0xf0a02ec00700de 0x1bec3b2806f828a 0x71421c8b3507d2 0x3ec42b88a90ff6) (w 0x12ec11e81ea8113 0x22840448b3f00f6 0x14a4000805d01f6 0x11a02ec007002e)) (q (w 0x3ec294800102b6 0x17445280270976 0x17600380170a52 0x12ec1c689d101e1) (w 0x3ec013804701c2 0x4001805d114e 0x11e00380170a52 0x34bc3d584e308cd)))) (q (q (q (w 0x7ec00186a704d6 0x10e4297405d8002 0x1ee08487fb13d2 0xc00f80450181) (w 0x1faa00fc0170a52 0x156c08281eb048e 0xd403d801f167e 0xc00288ad072e)) (q (w 0x1c00b80470a52 0xa607d8028803f 0x14a40018005003e 0x7e0038017008e) (w 0x1400f80291149 0x5c02385290006 0xc0238059000e 0x1e00380170a52))) (q (q (w 0x9c41d4017897e 0x54c4a287750976 0x102c0ef84410182 0x17c11c823b0072) (w 0x22c29480010006 0x4c007401f800e 0x2b7c119813f0016 0x8e401c8b0b045a)) (q (w 0x14a4002800105de 0x2e00f80070116 0x8b402e82330025 0x3e0058001000e) (w 0x135c01881090205 0x251436587650976 0x156c0a981050496 0x8b400b8b8f001e)))))))) (q (q (q (q (w 0xc00f800b03be 0x22c29480050002 0x192c001c525000e 0x1e00182b6800b) (w 0x20ea005c0030d51 0x25422e400f8302 0x10b427d85348027 0x7e5ee88fc802f)) (q (w 0x2142198393082d 0x154c3c980c7051e 0x13bc23b83cf0c52 0xc2d684f509da) (w 0x9e400b83c2804f 0x198c35280850f06 0x86a014c25f06a2 0x1c7c41d403181f6))) (q (q (w 0x4ec5be8f36806b 0x141c0d483f11abe 0xe6001851707ba 0x1012022c0fb0051) (w 0x159c58440478786 0x79417f40598aca 0xe3403b84fc80bb 0x144429f842509d6)) (q (w 0xc1c283d9089e 0xc7c2cc87d880bf 0x1ee331873d024e 0x24ba044c0f702cd) (w 0x25600186a50242 0x1ae12f806b0d49 0x1ac07b80f301d9 0x27e0e28eae8133)))) (q (q (q (w 0x29645b8c39107d 0x1e546af81ab0449 0x2de352806b0242 0xe8201ac0710069) (w 0x2ca05ec0030122 0x592060c00101f6 0x48434040d78106 0x37e1a086be81bb)) (q (w 0x3860f285d70b69 0xbdc2da8e3b1249 0x1b143db87d3092a 0x1a14514831b063a) (w 0x6c02780c681cf 0xbdc3528165124a 0x1f4c24a825d05f2 0xc6c18e86c5032e))) (w 0x1a14514824b0d96 0x1e3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,223),(2,1499250),(3,1892466),(4,16107331696),(5,246),(7,1013409979434450972),(8,98967590600851),(9,8855369496720516964464),(11,1585335794821357645),(12,8670897558433523712023),(15,1135020361030049851),(16,134697892724818),(17,119309226369078),(18,128657894416490),(19,2268343350421034819254806426978886766280091101879699914762),(20,37782621648664502143827990),(21,569520125518051622416728989784),(23,14161666199),(24,35738087784503),(25,1135030257842659387),(26,1013409976079048758),(28,9335110970919020519610),(29,102816485187731),(30,1013431975841865881),(33,139104395919438),(34,37782621648664502144000034),(35,123323420671525002857275468),(36,517972787932028935),(40,58830448975883),(43,513466987671117858),(44,1657386792058101839),(45,1384593),(46,11585037196439035723821),(47,8892263001361348771895),(48,503678055741797515926379177390889671024667),(50,139103389237362),(51,708119233924916915255352901638),(52,11437229051168694591495),(53,1842015682263531542),(54,594280740356679559737519120472),(55,6774572424947250004084645540675607),(56,123707273224246),(58,609139345669368577133441892504),(61,35738087776285),(63,8855491060922825105507),(64,1625818158386462726),(68,157233853874183),(69,1581239),(70,596756619771059410407868981307),(71,3992312564940877937791402084827602642425995336),(73,8855450586806670975088),(74,6510280726),(75,1139543211977146575),(76,15089792469104259776522),(77,8265069192110717452384),(78,131953945895024),(79,86445796980738655305252893),(80,450586),(81,9335137987568378314830),(82,10552402403555369549879),(83,1787947744971800582),(85,6715321992094548140166),(86,1035951073422671894),(89,70729023424457031457062934),(91,4036741171620577100805210067687187909783601174),(92,13355924648407215857675),(93,534854176828936409132123234440),(94,1040448076048097425),(96,1053944576647553074),(97,9335133493863415980146),(99,1823976541990764550),(101,9335043395481851289746),(103,2028481144611250239523107339681810),(104,513466987670945814),(105,532540),(106,1841990941238583302),(107,157235464585227),(108,175926222970905),(110,129206508961819),(111,247605841431574934802063908870),(112,13356005718149585920045),(113,1396179110363324454),(114,123709622460623),(115,4036603680097959908329012669650698692985159714),(116,58492806733624658422368670970203086906),(117,9298240006267967496307),(118,1841990940500246534),(119,58492969225599454308442043683881738274),(120,20605366676720011140524113887939067938),(133,15101190258),(135,34760417793613067897659426),(136,1135012671697158205),(137,6644457523),(145,30829084315358019092299782),(150,1139543212648317115),(160,1139533865858891804),(163,123709823844560),(165,12550774938),(166,157245934886967),(169,1053965471060451424),(171,1288088323876831243),(174,1824012830304206920),(180,1747451636638908488),(192,1013409982253522998),(202,124804368777350),(203,14905419600110310195234),(204,11409866894),(206,99515601338502),(211,14228750536),(213,194621209362531),(217,139103993348301),(226,927841588460568591),(227,63228496027733),(231,1837523629186318408),(237,114852565058373786924490781),(239,16980123835),(245,8855446074959027961910),(250,1080969476168712304),(252,12550758539),(255,9113704996138869014670),(256,1818807),(257,102815814008966),(264,7464206539423253415472264923906082),(267,127558852821158),(268,1751918947952836614),(269,292766415130648598),(293,428),(299,16616668450029234759063359578326515718),(303,180238),(304,34456525915544701768908806),(310,7707625168855826912316079257256008),(315,837769598330101906),(316,1842004685469474822),(317,9335043393282626437235),(321,112443752373284640605765714),(330,123709555335328),(333,70730646814484620961644594),(340,15053106169082507141192),(341,11437499272096421175334),(342,274752016621166617),(348,134702188298408),(349,139095872086105),(351,4021651440487777779718),(353,139102114127987),(359,123709554950301),(374,100953571006987253626699850),(385,8302030243050049241230),(387,67797402372312751034157163526645973002),(391,139103322128538),(410,11807051246234491912304),(411,16980353224),(413,1751930493898776586),(415,1108009767241400434),(416,1751932692922064902),(428,123709286916303),(429,15052993577442286829597),(432,175926223011896),(434,517972787999858726),(435,3689704634850560368674),(436,1818738),(437,15101272268),(439,6287836686233079832536956499279882),(446,17530678889124769464139782),(449,123709622419609),(451,9298244509316899528908),(452,139104060276936),(453,9335133493865228107976),(456,23878424912839258813906959),(467,508963939007791121),(468,2170465433734650055646644197867538),(476,13355384887),(478,5503500310),(480,15100747921),(481,1837523630058840140),(482,15053052125886106181711),(484,66800678634040638034854036),(486,12550774955),(491,2023538),(499,1630361895557537869),(500,53331616178190),(503,1612345298024603689),(504,1013430876934668495),(505,1630361895557636173),(508,14832697501),(511,23575307942155871548686342),(512,63779392602162),(513,14564294809),(515,123709622403187),(517,1080987069696835665),(520,1288074028951101466),(531,123323420558933361764605981),(536,2535548817784198423395765091368994),(538,106115489947808),(541,33801217365466830882112354177482867187114928603170),(552,116562259992721),(553,113813010727054),(554,98968060395688),(555,3547423),(559,199018785882147),(560,10552240250873872351254),(561,4612203994514123972650),(562,129206509445262),(566,1657386792527863825),(575,14295916658),(577,14161174642),(578,123709890896079),(580,9335133493864758345928),(585,132505379938511),(586,112443752373284640605503538),(588,70730351729650729193914483),(589,106114953109646),(592,8634112177563386011744),(594,1085494515870302376),(595,123708011454487),(598,129207180583116),(607,1581201),(610,8892366595151317557448),(612,16175079584),(615,7084387493898434871322),(618,69520318695538267999698986),(622,106394327572149129712468022),(642,1013429225384730678),(651,1695883),(652,1085491220153868441),(655,9113704996141822124185),(661,1504264404458921998),(668,98967590625448),(669,15705333875),(672,1058466872604311686),(674,123709622444235),(677,100954161410910393748545600),(679,56630755057719),(683,73752592536779443454320793),(685,15705358563),(686,2023651),(687,307039356467293355609600565276),(693,15101305032),(694,1515585),(696,101716369694873),(705,563012082338488349),(710,1135012671697158209),(712,6936868841790661624321006060658703),(717,108816532138533191453835302),(719,810744151738220686),(725,1080992019110232232),(735,9298240006267967496327),(746,123705796829338),(748,12080996520),(749,56630151036942),(759,1269815),(760,1657386792527921232),(762,127008089907353),(764,72544293987523164351414387),(765,1080994218401956012),(766,9298244509318241820880),(769,1085491220020134100),(772,202317723697256),(773,9334894774494520754291),(774,1711436585663037500),(775,1711502556964683836),(777,196828017057827),(782,950359589014364275),(783,128657894416480),(785,71032251147682251260616818),(789,8191309245661054115982),(790,16443416690),(792,134704335569011),(793,15436898419),(794,1585329197751697425),(796,563013732679901276),(797,6510313560),(801,1675403390463148084),(802,1675407238955171892),(804,9076816019840971260018),(805,14899667058),(806,30790016974870),(808,16980287676),(817,413),(818,842273196212314227),(819,12215058446),(820,1013431972687749265),(821,12215058575),(825,132503232209071),(830,1139543212379873485),(832,129206509060238),(833,432),(834,420),(837,416),(838,424),(842,32038157726939636452900870),(850,213014),(854,8634112156672665083962),(856,999920077784039539),(863,14315123789751604543522),(866,15089887040847405711394),(867,3449143),(869,3514655),(870,3547451),(875,999910180501217394),(889,3383583),(893,6510280784),(896,14794739135668052885538),(904,139103388975218),(907,157235464822801),(914,3547447),(924,1013431975909359776),(930,3547457),(933,6510313552),(939,1085493969134756047),(945,70125999567881095278239859),(946,3514703),(954,68725986951197),(960,1080944184179867760),(963,1974417),(968,131954348261392),(972,123709823778976),(973,32989308665882),(974,6936818044912748806259),(980,3416427),(981,102816485294234),(982,3481963),(983,1441187618913443865),(990,139102717935730),(993,3416435),(994,9298240006267967332527),(1000,517972787932512298),(1009,127008761045161),(1011,32989308600346),(1012,175926222970921),(1014,106115422830749),(1020,129205167079578),(1036,517946946456313882),(1073,126457797533901),(1079,132506655064248),(1094,13892706439),(1095,3408064),(1097,8486322025257252274310),(1098,896312544523829383),(1100,139104798335133),(1133,6936818046562150465651),(1141,532536),(1159,1103481976277581939),(1164,517946396431958042),(1170,58830449360938),(1175,999883786181869590),(1177,5906153494),(1178,12322934001327489499206),(1179,1396179110363332663),(1180,999912930287362190),(1181,2629919),(1185,6899902032168378056819),(1189,999910178286616691),(1191,8855473062466563088465),(1192,113261912653850),(1193,3481959),(1195,67103057766451086044250134),(1204,7416419864085382987921),(1210,12322934001327489499150),(1213,28723617905),(1215,13577943169914851172432),(1216,1139543212648317130),(1218,12619095225768245116946),(1220,3514721),(1221,3481935),(1232,35738154885145),(1234,139102114128026),(1236,7600923302829278887953),(1237,135805525647530),(1242,517973337956999210),(1246,70730646877534465519370282),(1247,70730646787462470421659686),(1251,999912930017943567),(1252,3416445),(1257,579425458704555253046377447483),(1266,12215058458),(1268,3383631),(1271,9297996782740225589302),(1272,2744607),(1274,9335151511563212128460),(1281,8389140509),(1283,1139516821147631786),(1284,9298212941231439749181),(1285,135804250398874),(1288,1035930179346415643),(1300,3449203),(1301,8634076141075893010570),(1304,102816753819802),(1309,1630414672786972770),(1311,8633913992245169733770),(1313,111225787599529900205940815),(1316,129206509420686),(1318,1139543212648317098),(1321,999920077649698963),(1326,8892330556458223648903),(1332,1108019663047426201),(1340,14020088508102268911676),(1342,3449191),(1351,8634112159971199967296),(1353,284756435243629658348332335110),(1354,21475369020),(1357,106115422896285),(1364,62128917250127),(1369,1013430876330533009),(1375,122059885224090),(1379,1139532765072941213),(1389,13356005721448725102666),(1394,563012083009781840),(1397,134702725243050),(1399,157234122432534),(1401,96218677321870),(1404,13577312604388663763017),(1428,123617277192009961460531234),(1429,3514711),(1431,1139540462862344349),(1432,1504317179809054790),(1438,999913480378728583),(1441,19193585690),(1445,12322934004627232383050),(1446,1067476821644869837),(1463,170428060852274),(1468,157235464585233),(1475,129207784521915),(1479,106115422724249),(1485,19193585678),(1491,1892574),(1494,126456051843095),(1495,9298240006267967611082),(1497,9298240006267967496396),(1501,157235464552465),(1502,103366643761299),(1506,175930249584699),(1508,123709823844512),(1509,544755278406032920444406988938),(1516,19194404919),(1518,8389140539),(1521,19194405007),(1536,9335043406478376927403),(1538,8855365002463449587776),(1543,132506923581645),(1552,1139516821147566234),(1555,98416425255046),(1569,927843788289327131),(1586,29922832695026112912244742),(1590,12618608893642466050130),(1592,8634112154473641828406),(1594,188024206442515),(1595,1053944578527314058),(1605,106115422920864),(1606,157233853972505),(1607,130307027779789),(1609,128108541304966),(1610,126458401448070),(1613,132506990543049),(1618,15772115115),(1619,1080966175620202523),(1625,1630433370859986986),(1635,10552596069886634491959),(1638,102816753819818),(1639,1035941726299537547),(1641,1139539913509036205),(1646,13892722831),(1655,1035951069798907993),(1658,1585329197751697487),(1660,139104060137653),(1664,1139544862318485692),(1665,999920077649698973),(1669,129206576603278),(1672,134704335896755),(1677,1053965468308422745),(1689,8855364996965891448886),(1696,13208386729564038815782),(1700,1135033563760001095),(1704,114363102445710),(1711,123709823729818),(1723,30225396254380090508771338),(1725,999920077112828061),(1736,122059884806219),(1744,11437499272096421175318),(1747,1139513522210095258),(1755,1974465),(1761,12215058455),(1763,102266795671575),(1765,170428060852262),(1770,1819518574713471015),(1785,134156593717432),(1786,1108019663852732569),(1788,563012083009732650),(1789,132506923409578),(1790,126458938384589),(1797,123709823795354),(1818,1139542662825025715),(1870,7859141725703172726934),(1879,157234122432526),(1890,1134990677303369817),(1892,9298240005716868702286),(1900,1035941176878358592),(1907,702645111263797276),(1913,9298240005718076661856),(1921,1581225),(1924,10552573540341210349670),(1925,1414199006430904349),(1929,10552573523844911292438),(1938,1139532765609566362),(1939,203417369329699),(1941,9298023790046486437952),(1942,9298023784551680098363),(1952,129758144512187),(1956,7707909915617228704051703931387933),(1959,1053957225595887754),(1963,1134986279256711183),(1964,1974445),(1968,8302034751047320739985),(1999,1974441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c207bc477061d 0xe207ec3e70ba2 0xc28c40ff895a 0x2c412a83a88203) (w 0x20fa058c6a50f36 0x22dc090812700c2 0x223c3d486851452 0x3c9442140618006)) (q (w 0x502081c003061e 0x58406841058a0e 0x37f407f41078bb6 0x4261998a9481ff) (w 0x14c05780f906fa 0x198c39e810701a2 0x15a42b3860c815f 0x48403b8680820f))) (q (q (w 0x62086cb431736 0x45600180d10c96 0x49c2768509107d 0x17c208bc0030242) (w 0x2e9a08cc5d107da 0x214044412f8006 0x4c600182008113 0x13ba099c4f509d5)) (q (w 0x9e40234139975e 0x24c4014801701f2 0x43a023c879122a 0x1d94295410f8786) (w 0x2454087413b8496 0x59409d80f904f2 0x92c36583e904be 0x4f4216855e8277)))) (q (q (q (w 0xe5c48a81f5021e 0x164213855e827f 0x1eec3c1813f086e 0x43a02cc3970cc6) (w 0x1641908017020e 0x4ec042808301da 0x1f743c1839718ea 0x1661258b2b0cc6)) (q (w 0x1f2c23b84bd0505 0x5841a08f25015a 0x219445c81211886 0xc33c86851452) (w 0x2a4c21684268277 0xef4041859101da 0x2d0c04484c118ea 0xac1cb80fb1736))) (q (q (w 0x216c46088b9113e 0x1b2c3318783117a 0x125209fc24b1656 0xb1c3e980cf0ac6) (w 0x2dbc0358129039a 0x96407d8b4301c6 0x28a4363824b0d96 0x12ec015406b8d0a)) (q (w 0x4fc04688f50086 0x24b2046c131025e 0x41c01440cf97ba 0x1f7407d806b0642) (w 0x35c076406b8cc6 0xf0c63a80f904f2 0xac1cb80170052 0x1ac45688a9116a))))) (q (q (q (q (w 0x1b2c33187830c26 0x1a1453e824b1656 0x23400fc13f003e 0x1a6a046c131025e) (w 0x18f423b89f5191e 0x16206bc6250c52 0x16645688a510ae 0x31941e185dd0c11)) (q (w 0x23d447888f90aee 0xb1c076806b0276 0x4a40c381cd003a 0x2d0c071821b0096) (w 0x4fc02c80fb1736 0x1eec36586c700da 0x4bc331824b0d0a 0x220202cc08d0262))) (q (q (w 0x6240c688751bf2 0xa400b806e820f 0x215c45a81eb1a66 0x1e0c45288a9113e) (w 0xa612587650cc6 0x1be43c891506cd 0x4c402c812f003d 0x4ee0018368803f)) (q (w 0x4fe001801f06d1 0x19438884830195 0x7340c381228197 0x151c7b0856a8247) (w 0x50e0ba85d48283 0x506001817d0281 0x40a2c2390ff9 0x4a409182b08293)))) (q (q (q (w 0x712091c2591b42 0x271c37d41518472 0xee40acc00304be 0x57e3168a6882b7) (w 0x5860178c27067d 0xa542b580e50a91 0x116c18140e58006 0xf2048c0911566)) (q (w 0x18f4200403d8006 0x4e6001813882db 0x9da0b8c513165d 0x19603287110906) (w 0x144c0b88cb309dd 0x11dc09941798006 0xbec1e7862914f2 0x31c42318adb05fa))) (q (q (w 0x4ce0018121115a 0x1f74458802506d2 0x1ea43428a290cc6 0x22c45a812f0d16) (w 0x2254449418b8006 0x5440c6c0030852 0x118c56d81e3079e 0x22b4000802518e2)) (q (w 0x1a2c3d4808b1162 0x5941b48077025e 0x92c36588b50316 0x1c420c5c0030116) (w 0xbf431e8d110802 0x3c940bc869f08ee 0x49c41d851306a6 0x22c34587a90242)))))) (q (q (q (q (q (w 0xf0c31d418f8006 0x13c35080ed09ea 0x1f442e683eb0632 0x1912027c9b50fce) (w 0x18a431284790516 0xe9c1ff41918602 0x165c07e810f0786 0x1f2c0c882550d7e)) (q (w 0x79c0f2821901da 0x198c3dd80f5009e 0x1a0c36686851452 0x6c33c868b0f52) (w 0x1a9412586cb02ca 0x22a409788ad18e2 0x192027c08b10ae 0x62c0c7804f0186))) (q (q (w 0x40a980250ab6 0x13e04588b1025e 0x37542e981e51369 0x31c09185510c4a) (w 0x97c6d082b1003a 0x28a4363810701f6 0x964094812b0d0a 0x3841b786248187)) (q (w 0x248c43c89310aa2 0x28a436382590186 0x4bc34587a90d0a 0x9b2061c1290256) (w 0x13bc27a874b087a 0x37e42db8563079e 0x1a2c3d486630fba 0xda207ac0030b9e)))) (q (q (q (w 0xc02780250186 0x33d431a80868187 0x29c07686d30552 0x1b2c0618b42810f) (w 0x25fa053c04f0496 0xd4c2898239129e 0x198c3dd89231422 0x7941b740c3825e)) (q (w 0x13cc41a83cf0b72 0x18a431284771e4a 0x28a436382590aa2 0xc34587a90d0a) (w 0xfcc2ba811881fb 0x1dfc31a89850a02 0x1e0c13c83ff0ede 0x92c59586630f76))) (q (q (w 0x4ac093868b0f52 0xef2087c0d10252 0xe74158857f0226 0x1a1453e86c70362) (w 0x6240bc88348227 0x44c25e810e8233 0x3f407d8b9b125e 0x4ac33c824b0d96)) (q (w 0x48409381190252 0x3f6001868b0f52 0x13bc1fe822d0bf5 0x3f4653851302e2) (w 0x2d0c00181210186 0x13c12586cb014e 0x13e0008153004a 0x33d2053c3cf0fa1))))) (q (q (q (q (w 0x4e41ee88f5004e 0x4ac090863304b2 0x248c438890d0252 0x92c3b286630f06) (w 0x9e49386851452 0x30e34f847702d9 0x9c1a985131e4a 0x2844090813b04b2)) (q (w 0xc097808b115a 0x9e027812f1206 0x23f447884c1010d 0x2d2c0158187003a) (w 0x4a40958b9b01c6 0x1b2c3318783004e 0x1a14363824b0eca 0x4e41ee83cf0116))) (q (q (w 0x13c09786330242 0xac02388f88057 0x484027813907ba 0x4bc33187830c66) (w 0x24d41d980868057 0x22940f58975010a 0x22d409c83cf07ba 0xac45488571162)) (q (w 0x198c12587830eca 0x13c097808b0c66 0xda4094812b0242 0x9fc169402b8006) (w 0x130c1a0849b0e4e 0x1dc0c3801d039a 0x2e6c0718b6f012a 0x1b2c1af825901f6)))) (q (q (q (w 0x11e34286c70496 0x112445281c50831 0x13bc3fd83cf07ba 0x22c441d85130472) (w 0x49c090808b008e 0x13c015824b0eca 0xae00183690006 0xf3c1ee823905d9)) (q (w 0x11e48381210272 0x41408183530185 0x4843198259008e 0x1d940938843114e) (w 0x23ba023c08b0496 0x2e6c06880770d02 0x92c365804701f6 0x22c01588a710d2))) (q (q (w 0x9c090804f025e 0x1341058694804f 0x206448c80f30312 0x3ac014402b8036) (w 0x1b2c0b2802b0c66 0x9c09786a50496 0xa6045804f0b5a 0x8e423284751a15)) (q (w 0xa40d980ef114a 0xac45688571162 0x1d94595816500ee 0x92c35287830d96) (w 0x4bc04586330cc6 0xda4013804f0b5a 0x28445340298006 0x9c04580290057))))))) (q (q (q (q (q (q (w 0x188c1d540278002 0xa62328a49034e 0x23d2013c23b004d 0x2023c8090e2e) (w 0xc643f34027804e 0x16cc12d82be809f 0x11dc1e78629124a 0x33d427a84ed09de)) (q (w 0x1e0c45d889f1172 0x1ea43428a290cc6 0x12435688c50d16 0x2304461808b04be) (w 0x216001812f004e 0x350431a83b506b5 0xffc076837d137e 0x2cc51f825b035a))) (q (q (w 0x1e0c42d88bd0a2e 0x1443428a7d0cc6 0x97c02480770d5a 0x30e20688c11186) (w 0x1ab40288dc7010a 0x22c46188bb113e 0x48401388c5025e 0x2160458dc680a3)) (q (w 0x14409d40eb804e 0x92c365889f1686 0x36dc00080270116 0x594029897480a3) (w 0x1a0402840838106 0x97c03b86a50242 0x16b445d80e901d6 0x1d94331878300a2)))) (q (q (q (w 0x9e09780270496 0x97c03b80dd0d49 0x411d802680a3 0x1460428050804f) (w 0x22e40428bbb0291 0x14612586cb00a2 0x170c01c8b4d1765 0xf74203800307ba)) (q (w 0xe60978633004e 0x37f428f866b0051 0xe4354812f0116 0x27a014c003004e) (w 0x14140c0883b0282 0x144013808b01f6 0x64014824b0d96 0x210200cc0290116))) (q (q (w 0xc641b8817508c2 0x6b411581e305fe 0x36841588239058a 0x1b1c12586cb04b2) (w 0x49c34186cd0d0a 0xe612f80770d4a 0x1a940008127001e 0x342007c0270116)) (q (w 0x27e4208085906a 0x5ec1e085d5008e 0x48412586cb004e 0x3c22023c12f0d4a) (w 0x49c0238143013e 0x92c35286cb0242 0x11e0078027025e 0x22b442b81151149))))) (q (q (q (q (w 0x4bc045800f008e 0x36dc02880290032 0x6606888b8801f 0x128c35281211795) (w 0x145c04880fb089a 0x14242a4854706b2 0xa6001802702ea 0x12ec014854f1171)) (q (w 0x9c0ba85090a8e 0x22c44f812f1182 0x174c51d40298006 0xfbc1c681970852) (w 0x31c13086ad137e 0xa0411c87fd00fa 0x1dc51f81ad055e 0x1a9412f80b5024a))) (q (q (w 0x1c9428b80fb0166 0x1ea43428a7d0d06 0x230442d88bd0d16 0x230c045889f025e) (w 0x512023c003001e 0x11c45c80fb1776 0x227c4628029107a 0xa6045824b0d96)) (q (w 0x3ec35281210285 0x11e045802700e2 0x48403b81ff0d51 0x9c07d86a504be) (w 0xe0c6e140518006 0x14441d8dfd15de 0x4bc12586cb052a 0xda2028c0270116)))) (q (q (q (w 0x3c07d80b304b2 0x2bba007c0030a2e 0x5ec007883b1b86 0x22c12586cb00a2) (w 0x3e0238029004e 0xe478980851885 0x1b2c07d86a515de 0xa4013812f0496)) (q (w 0x3aba013c00f008e 0x3c013883b02a2 0x92c3658029008e 0x3e6db80010116) (w 0x9e55482bb0e95 0xa6677894f0df5 0x249201cc00301ad 0x28a431484771b22))) (q (q (w 0x13ba023c0030d0a 0xc27440518006 0x22e00184ea810b 0x2afa048c00309d9) (w 0xc324409f8006 0x2d60018b3c8167 0x1b5a068c0030d61 0xc52940d78006)) (q (w 0x3a60018a5c81bb 0x340a075c0031271 0xc51540ed8006 0x40e0018d7a81fb) (w 0x252a082c0030931 0xc33441138006 0x4660018956822b 0x2b1a092c0030e71)))))) (q (q (q (q (q (w 0xc31541398006 0xa5426680e48007 0x51c2d285fc81cb 0x50622c8757098a) (w 0x20a1c2270001 0x126c000414595e6 0x5463f180008293 0x20a9c59f0001)) (q (w 0x19cc000416d99a6 0x5d63e2800082e3 0x2049c0930001 0x4c00040c38186) (w 0x5e60c680008027 0x69a000c0bd0001 0x3c66340bd8b4a 0x9a0c0c68308ae))) (q (q (w 0x6044668c0501de 0x233c46a885f0b5a 0x1d94331878311b2 0x9e007824b1656) (w 0x62e34184570219 0xa8c00780590135 0x1ef202cc18b004e 0x3ec05684bb0ada)) (q (w 0x9e013818b00b2 0x1662b485630c49 0x45a04dc0ff004d 0x3ec5a183bd08ee) (w 0x3c45b868308ae 0x9c0078ed901ff 0x48407b41178136 0x115c07d8b43077a)))) (q (q (q (w 0x230445c83970d06 0x9e04d802701ef 0x2d0c00e818701bd 0xc7404dcb9b01c6) (w 0x115c01882c701a6 0x96402c86830e4a 0x37e16486851452 0x45c01381878062)) (q (w 0x62c00f40278276 0x45e00788b71176 0x20c27b8099060d 0x604466801719ea) (w 0x235446788d911ba 0x9c2d6800f10be 0x1a0c22b86630f06 0x28a402c824b0eca))) (q (q (w 0x63608b82590d0a 0x2f74485810d003d 0x3c3418457031a 0x1502086c117004e) (w 0x45e1ee85bf175e 0x152c08ac1730229 0x3c2c41f8181119a 0x1d9445b8259021a)) (q (w 0x9c46e88d912f6 0x43600786830d9a 0x6060138633022d 0x2e6c5a181090b21) (w 0x2cac39e81811172 0x23144bd86630d96 0x9c42d88c11192 0xd9c47e418d821a))))) (q (q (q (q (w 0x28a402c8bdd1102 0x63412c81810d0a 0x9e09d810d004e 0xdac09284851791) (w 0x2f433a410d9bfa 0x2f620183d702be 0x3c45d808d116d 0xc643298d00811b)) (q (w 0x78c17f8f9f0bb2 0x11446e4125949a 0x11642f88cf119a 0x23f4440806b1215) (w 0x164092804517ba 0x1a0c34286cd1452 0x3c04682590c66 0x326a035c0270316))) (q (q (w 0x26041c483cf1662 0x2332046cc0f0bca 0x1ffa0c0c8fd17ba 0x4ea0c6cf2b1352) (w 0x15c493406b80d6 0x63e3428a7d0c26 0x20cc16582ad0f5d 0x1aa0c8c6630e7a)) (q (w 0x3c0c58ed901fe 0xf044d0881c81ff 0x2eec03387fd0666 0x115c07d808918ea) (w 0x216c1258b2b0d06 0x22e41cb808d1192 0x1ac0c580271182 0x92c3b280ff0c66)))) (q (q (q (w 0x96402c836680d7 0x60444086851452 0x1ac12c812517ba 0x62c00786830d9a) (w 0x4ec07f80270c66 0x7c45d4027825e 0x1292035c00f116e 0x100c43785f505d2)) (q (w 0x115c0418098811b 0x3fe12587650d06 0x22ec07d80c31685 0x9c3418457118a) (w 0x4961c084888187 0x964060c0270181 0x2d0a061c5170186 0x3c46b8a8f00c2))) (q (q (w 0x186013868308ae 0x3408980630331 0x30403b8121035a 0x3ec12f8b4301c6) (w 0x115c061806b04b2 0x1252006c6830e4a 0x1f2c12b855101c2 0xd040958123058e)) (q (w 0x3ec5cd8b4316de 0x1ea4341872508ae 0x28a412c80590d16 0x844fa40638d0a) (w 0x141c18789a508ee 0x3401386ad0bde 0x35da010c00d01ee 0x154069806b865a)))))))) (q (q (q (q (q (q (q (w 0x84464846315b6 0x230c45b88c50fd2 0x3c45e88c10d5a 0x1a2c3d486630e7a) (w 0x61c5474021804e 0x248a02ac027001e 0x15401c407f80fe 0x9c3428a290a0e)) (q (w 0xe60108259001a 0x11dc28485ef0115 0x3c2c31483cf107e 0x236446b8a8f15b6) (w 0x1a0c366800f11ba 0x1a2c3d486851452 0x8412c800d004e 0xf442440558072))) (q (q (w 0x23ac165807b1056 0x384320809a8117 0x1a0c39284570322 0x189402c868b0f52) (w 0x30612c86851452 0x304007803d0b19 0x1544331873d0fd2 0x154067800d0116)) (q (w 0x3601080270072 0x73c1e2859515c9 0x2e431f83d10132 0x235c54789d315b6) (w 0x235446e88d9119a 0x1a2c3d482a310be 0x1a14514825900b2 0x38c00e806280ab)))) (q (q (q (w 0x1cf408387e91736 0x1a0c39284570cc6 0x23e2031c055019e 0x3c02a806300de) (w 0x3401c8021004e 0xb0c19b838a801b 0x36097800c8043 0xf46fa81110c1d)) (q (w 0x22dc16282cb103a 0x19201cc8c9001e 0x9c15187111c6a 0x1c2ad4055801a) (w 0x156006802700aa 0x18e431d84910c85 0x1bec1dd8ae480c7 0x1f4c03184310886))) (q (q (w 0x22ec069832d1652 0x3c45b88bd10b6 0x173c01c88ea80c7 0x1fa403183d70fba) (w 0x3c45b86630e7a 0x9c46188c51192 0x3ec00c8055001a 0x66006885b1182)) (q (w 0x16d45a1805300d5 0x642b981ab15b6 0x1ea412586cb0b9e 0x34c59487950d16) (w 0x216c45e88c3001a 0x9c331873d0fd2 0x2324462800f116e 0xbf4034401980aa))))) (q (q (q (q (w 0x12c26080f5010e 0x2e6c0ad81210252 0x6400680fb1686 0x235c46c88d110be) (w 0x198c3c188cf11ba 0x154341872508ae 0x73a01cc00f004e 0x5c07f84f70776)) (q (w 0x23345548cf51486 0x234442f80190072 0x233c46e88d711b2 0x15433187bb0f06) (w 0x155a00bc00f004e 0x18b428684cb08fe 0x36c4b440018002 0x1f479681611022))) (q (q (w 0xf6408781a7002a 0x2540598453097a 0x1dc16281210a2e 0x2e6c07d80311686) (w 0x156c00683d7001e 0x249c496868308ae 0x1ec42889311102 0x15400c80170322)) (q (w 0x63c47e4015804e 0x15400680150073 0x5600b801917ba 0x2044224821101a5) (w 0x56c16380010982 0x64442880fb0062 0x34007813f00f6 0x220400a85730032)))) (q (q (q (w 0x198c39e87e90f76 0x2f7402a8931002e 0x640198019002e 0x292000c01700aa) (w 0x56007868308ae 0x12d446684bb07e1 0x2440b984770a96 0x48428485d50166)) (q (w 0x3400a80fb0d4a 0x92c59587650002 0xf5c00780270ab6 0x15141f84017801a) (w 0x2446af88cd08fe 0x1a940908509016e 0x217c00c801501f6 0x3446e88d711b2))) (q (q (w 0x9c34587a90002 0x15400b8573001e 0x13440b782ce801b 0x545ee8850802b) (w 0x34000801900f6 0x2f740c8400180aa 0x6400680550002 0x3c47588b68003)) (q (w 0xee407d8158801b 0x4fc20680a30976 0x22ec00788b70002 0x10ea00bc187002b) (w 0x5c030401980ba 0x15440738018802f 0x1ea453e86830d9a 0x28a412c80590d16)))))) (q (q (q (q (q (w 0x4ea00cc2c90d0a 0xb146f94017802e 0x12940d686530556 0x3d6429d8151042e) (w 0x9c00b80070b3a 0x400a86830e4a 0x34c197883c800f 0xb2c21d881d0202)) (q (w 0x22dc35688c1001a 0x9c007885b117a 0x1c33c80010c02 0x563428a2914fa) (w 0xbfa00bc8eb00c1 0x1c040f289b5041e 0xa2424a83ef0f9e 0x235c14d88d5151e))) (q (q (w 0x29f434186cd10be 0x37c3428a2900b2 0x19e400a8259002e 0x32a00ac00f004e) (w 0xa8c2ad80150a0e 0x1d200ac007004e 0x167433e836b011a 0x3c00380150cb6)) (q (w 0x1e0008f590546 0x1a0c22b807902ad 0xcec12d864c802b 0x1e9c2cd81b1018e) (w 0xcc459481970d7e 0x198c39e8361065a 0x19a00bc68514fa 0x2e6c23d80491406)))) (q (q (q (w 0x1a0c22b862901f6 0x202019c6851452 0xa940b3859b0092 0x5c019825b054e) (w 0x1e1c3fe87e9002a 0x115c331873d0c02 0x43428a7d0d06 0x22dc46188bd10b6)) (q (w 0x230401386ad001e 0x26a00ac0071192 0x1904070893707de 0xa6c46a8a8f11ba) (w 0x1a0c392845711ae 0x16434587a914fa 0x5e3428a2904b2 0x2f744408019124d))) (q (q (w 0x180400b80cf11d6 0x9c0008007002a 0x124c4314015801e 0x5e05e83d702be) (w 0xb1445b82cb103a 0x3c0008015001a 0x22e405786a4801b 0x54151800d1b8e)) (q (w 0x230400788b710b6 0xe1a006c0071192 0x484059883f00be 0x11407d8b4315de) (w 0x400788d107ae 0x1a0c22b80150ab6 0x660068027000e 0x2018c0310019))))) (q (q (q (q (w 0xb1401c8015002e 0x5400381910062 0x3200bc00d0032 0x6400b803197ba) (w 0x9c0a08000802f 0x15c4664019800e 0x3c42f88d50032 0x4044284015802a)) (q (w 0x403d80310322 0x5c0068015000e 0x124c43183868003 0x60978000800f) (w 0x1a043288121009d 0x11b43fd8cdd0006 0x170c2e585cd03c6 0x1eec458811707ba))) (q (q (w 0x444f88a70cc6 0x34a001c1310c66 0x6b41b2859701e2 0x71c0b4400d98ee) (w 0x137407c834107e6 0x1dc66e825f02ca 0x4940d383af001a 0x227c00788a10586)) (q (w 0x22bc45888a910ae 0x92c4c486cb0002 0x145c33c868b0f52 0xc00088ad18e2) (w 0x4cc1f780b0801b 0x3445a89ef0642 0x22a442b800f1142 0x1f7463888af1162)))) (q (q (q (w 0x444f88ad0cc6 0x1ea43428a2914fa 0xe09880030d16 0x235c46e8a8f15b5) (w 0xc09d400d91b2 0xe140924003825e 0x228418f84ce802b 0x3c000889f024e)) (q (w 0xc038883b0216 0x227a001c1310002 0x5e00788a1006a 0x10c39e8bc51169) (w 0x227c45080230cc6 0x103409d800f0002 0x229a001c1310006 0x400788a1003e))) (q (q (w 0x229a00cc1310006 0x400788a1027e 0xe00c80050006 0x5a007c3cf01a1) (w 0x600181310002 0x2001c3c11b85 0x137c13d401785ea 0x308450380c90033)) (q (w 0x77c000401f8002 0x2e1c4468194804f 0x333c1ee817901ae 0x18cc0028001194a) (w 0x1600083dd170e 0x23540a689f11695 0x233445088d9119e 0x53445240318002))))))) (q (q (q (q (q (q (w 0x644a140338002 0x1a6406e40198002 0x400c8bbd019a 0x1dc02d81528033) (w 0xd620a841d0816 0xd41cb8bad02c5 0x1cf437989e90066 0xc641a18121152a)) (q (w 0xc400c8311062e 0x172c0b683cf003e 0x32943198f4102ea 0x4c409d8001000a) (w 0x240c77989b4803f 0xce3f680008063 0x93c0148551008d 0x4d45c78a9b097e))) (q (q (w 0x1dc22940298002 0x22d45a18b9b0242 0xd63e88463079e 0x173c3ba842b0231) (w 0xd44938bad1092 0x9434184570052 0x40ef801f0c3e 0x10ac1e780b48073)) (q (w 0x24c43c087750fa2 0xe4426809d1246 0x7c30f80250052 0xe600081df0a2e) (w 0x48403b87ab0291 0x10e0008b431736 0x20ec27f84bf09b9 0x78c0198043116a)))) (q (q (q (w 0x198c3c181df0072 0x7c30f868308ae 0xa401240398002 0x20ca014c1e30c3e) (w 0x323421a8f5702ee 0x144090830b02ca 0x154427a8925079e 0x22d447e892719ea)) (q (w 0x1a0c22b86630f06 0x2122021c00103c6 0x11623188f50b06 0x102a021c1e30086) (w 0x24c44268775097e 0x9401380290086 0xa601c801f0c3e 0x1a94141833b0f95))) (q (q (w 0x144042812108ee 0x13d42478925079e 0x2aa467a80830aa2 0x22d444088fd124e) (w 0x1a0c22b86630f06 0x1a14514868d1316 0x3f2022c0450087 0x1eac18b86650c3a)) (q (w 0x12fc7ab40498002 0x3cc043404b91fa 0x6c41d8845009f 0x2294478804e80a7) (w 0x6e00d80530b06 0x2be422187751091 0x62402685cf0036 0x198c3dd8783008a))))) (q (q (q (q (w 0x23e45bc87908037 0x594352804b0036 0xcc01380490242 0x9430f80390052) (w 0x6e00f868308ae 0x10405d805b0305 0x25425d8d1b0ae2 0xf3429c88af01f6)) (q (w 0x2e6c26e40258002 0x3ac27a807719ba 0xb1c6e5402980a2 0xf0c06a86c5003a) (w 0x174c5a18b9b012a 0x24344248bad0ba2 0x1f442db845f115a 0x1a0c392845709aa))) (q (q (w 0xa200ec68d0f5a 0x741e780eb17c6 0x1a0c22b86630f06 0xe61e784528067) (w 0x2d0c00987d10242 0xcc458809d1246 0x78c3418457004a 0x2c44c8021002a)) (q (w 0x33e429c81cb0036 0xf3400f82c30bf2 0xf3c01440138002 0x24145a187d10242) (w 0x8400988a71206 0x1a0c22b86630f06 0x2aa009c1e3003e 0x354408f811d0746)))) (q (q (q (w 0xe04228803f02d6 0x18d4343846c8043 0x1eec3c1880b01a6 0x3a72012c8d70cc6) (w 0xfe40d380ed005e 0x15c41ec816b0042 0x1dc25d8d1b08a6 0x4d407d8b9b012a)) (q (w 0x22bc1e6868308ae 0x282406940218002 0x24b401280210053 0x16da010c8d71252) (w 0x2e6c2e780770072 0x115c01a88ad124e 0x9634687ad0d06 0x27449180a70225))) (q (q (w 0x4d401280338002 0x1a9201cc00103c6 0x9401a8121175a 0xd60f1868308ae) (w 0x23644988a031099 0x7c0108039006a 0x2412010c0130036 0x4c01080318062)) (q (w 0x2009c1e3003e 0x3294000402184d2 0xfe09b8000806b 0x2020c1350001) (w 0xc54000404b8622 0x13e1898000809b 0x2028c3490001 0xf340004053862e)))))) (q (q (q (q (q (w 0x15e0fc800080ab 0x202cc3450001 0x2bac000405b9462 0x17e332800080bb) (w 0x2030c14b0001 0x3b4000406399f2 0x19e666800080cb 0xdf2034cda70001)) (q (w 0x5c1c8406b802e 0x1be0818000802f 0x203ac8db0001 0x1fe400040798f3a) (w 0x1f67a0800080f7 0x2040c12d0001 0x250c00040838bf2 0x21e3058000810b))) (q (q (w 0x2045c1750001 0x1eac000408d9916 0x25610180008123 0x201dc03b0001) (w 0x53400040998272 0x23dc07789208003 0x1e0c482892910ea 0x2cac346898b0cc6)) (q (w 0x26e009801f0496 0x14404c85131801 0x65c16388ea80a3 0x57446688a510ca) (w 0x13d426084bd19ea 0x14e40e580d100da 0x17442e983cf00c6 0x26d449285cd0ace)))) (q (q (q (w 0x78c33187830aa2 0x13d4007801c8133 0x235447a87e919ea 0x1e0c39e8099115a) (w 0x1540f1801b0cc6 0x14400f80150136 0x2f64019400f8026 0x78c34184571162)) (q (w 0x12e423b80fc803b 0x2d0c07d83970242 0x3c453890311de 0x2cac3418457003a) (w 0x4c02b801f0496 0x13d4037400f8136 0x26f42db8cf5079e 0x1e0c02280430b9e))) (q (q (w 0x7634687ad0cc6 0x96c3a5806b0821 0x104037804709ea 0x1a0c22b8089027a) (w 0xcd449283d3079e 0x22c443c88f900fe 0xc4331873d003a 0x6c00f809b001e)) (q (w 0x54a007c01303c6 0x34c4504013828a 0x4c03b8b9b003b 0x20c03180790632) (w 0x21c34184570586 0x12f404788a48063 0x1b45a18bad0982 0x1a0c22b86630f06))))) (q (q (q (q (w 0x2cac34689531316 0x12409086a50496 0x2d0c45840338062 0x1a0c22b802b0066) (w 0xae01880490242 0x1dc0a783c90ccd 0x4c032809f03b2 0x187406280bf08aa)) (q (w 0x134029808500b2 0x4a018c0410122 0x1dc009c09100c2 0xce5a18b9b0242) (w 0x22bc41d84ff1e91 0xcc45088a7116a 0x115c33187dd0062 0x6c007802b0d06))) (q (q (w 0x3c0c29c400f803e 0x3e007813a8037 0x22d44508a031075 0x4c4007401f9686) (w 0x1e1c069818c801f 0x3a443181a68057 0x11a018c88d0926 0x233a021c9050942)) (q (w 0x2440b8402b8056 0x2a545a188a0808b 0x14a023c74508ae 0x1ea028c09102e2) (w 0x2022c035008a 0x12dc76c8a951276 0x12ec01184031b86 0x174033877b0cee)))) (q (q (q (w 0xd418c835d008e 0x100c6e180ac8003 0x12c48786770976 0xfc6db800100ea) (w 0x185402281210082 0x146fd89ab0102 0xf5c2ae8f59006a 0x3542000c00f0016)) (q (w 0xc42498143192a 0x2c6db80a31416 0x135446b4031881a 0x207a01fc31901a6) (w 0x3b142618ee71406 0x370c0c281551266 0x93c14880430236 0xdc016803f009e))) (q (q (w 0x18646a8838d1926 0x16c32a83cf0cee 0x3e7c0a185d908a6 0xe1450580731b6e) (w 0x1440f18031000e 0x2c1eb80011eb2 0x1e00787870a2e 0x7e3418457003d)) (q (w 0x103405180a10045 0x4840208db7003e 0x3c00583d7000e 0x1a47cf8010800f) (w 0x34c01d802a8023 0x446db8f9f0bb2 0x414066804f0632 0x3d6402f805101fa))))))))) (q (q (q (q (q (w 0x1c007800b07ae 0x1e1c4a840018002 0x3c00081210017 0x22d2000c131000e) (w 0x26f2003c8ad08c6 0x18cc045400f9d92 0x3542008c13b004e 0x7e1ac81a70746)) (q (w 0x8e6af8f4f028d 0x1c441d81091169 0x1c458402b9142 0x118c4044007915e) (w 0xb67ab880d1016 0x1a0c05087450055 0x1e641c1817e8057 0x1f426f8617028e))) (q (q (w 0x36dc6fd80410b96 0x1a9201bc0350f0e 0x484001c9510006 0x466db80108077) (w 0x16aa01fc36d01c9 0x67433b801f0702 0x14e415c828d0042 0x1dc01f8f03009e)) (q (w 0x37f40a0836b04be 0x407284a7004e 0x23400d402180aa 0x2eec016401b80aa) (w 0x6c0be80fb04be 0x9c6db8007001e 0x78c010824b0d96 0x6e02f80110002)))) (q (q (q (w 0x6c024803f0099 0x4609d80110002 0x4072817b13c9 0x200dc0110242) (w 0x4400d81210006 0x1f400c808a8007 0x4601a807b0b96 0x5600a850707e1)) (q (w 0x19dc08d81e10b55 0x382c0178631093a 0x25400f83810a06 0x15c40008dfd06d6) (w 0x94014401980aa 0x3400c80090037 0x2e6c03b8453079e 0x92c36581e3000e))) (q (q (w 0x446fe836b002a 0x66000803d0c66 0x13401983190039 0x1ea412586cb0032) (w 0x24a00cc003111e 0x116c08a81470036 0x446fe836b002a 0x4c0f180010c66)) (q (w 0xe406c882c8037 0x1c006801b02fe 0x4c22981e3079e 0x223c3d4816700ee) (w 0x1d1412586cb0006 0xdac00a810d0d06 0x370c31980111bfa 0x2482006c0010032))))) (q (q (q (w 0x35241cb801703b6 0x12e405480091db2 0x3ec3528167020a 0x1f0c79386cb1392) (w 0x1c27a8003111e 0x1240f18507001e 0x3f423b8c6d0046 0x4402f824b1656)) (q (w 0x1e000800d0c66 0x140a0803100a1 0x16942b540098002 0x13c02d86030ec6) (w 0x33429c8b2b18da 0x3e7c12584770902 0x11402880fd020a 0x1c7ac84c90012))) (q (q (w 0xaa003c00100be 0x146fe836b002a 0x1c09080030002 0xe00080070076) (w 0x2c0a08757012d 0x1c0908003006e 0x4c409d86330002 0x25e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h109 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3906,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1070,(R u98 Z1942 98),Z2859⟩,⟨⟨(R u15 Z309 15),Z4015,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1290 18),(R u109 Z2097 109),Z3192⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4134,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1470 u31 31) u61 61),(R Z2354 u45 45),Z3489⟩,⟨(R Z825 u79 79),(R u98 Z1736 98),Z2624,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R Z2005 u119 119),Z2932⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4035,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1337,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,Z1504,Z2375,Z3577⟩,⟨(R u82 Z907 82),Z1778,(R u124 Z2681 124),Z3793⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u88 Z1224 88),Z2027,Z2972⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1392 u95 95),(R u43 Z2228 43),Z3325⟩,⟨Z688,Z1532,Z2476,Z3616⟩,⟨Z961,(R u98 Z1828 98),Z2745,Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1260,Z2052,(R u127 Z3057 127)⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,(R u124 Z1429 124),(R u109 Z2313 109),Z3434⟩,⟨(R u15 Z735 15),(R (R Z1628 u24 24) u31 31),Z2541,Z3683⟩,⟨(R u82 Z1012 82),(R u109 Z1898 109),Z2776,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u98 Z1950 98),(R (R Z2881 u24 24) u55 55)⟩,⟨⟨Z329,(R Z4019 u23 23),Z329,Z329⟩,(R u18 Z1303 18),(R u34 Z2119 34),(R Z3198 u61 61)⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,Z1479,(R u109 Z2359 109),Z3498⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R Z2641 u119 119),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 Z1161 88),(R Z2010 u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,Z1355,Z2166,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u15 Z630 15),Z4158,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1509,(R u127 (R u109 Z2422 109) 127),Z3582⟩,⟨(R u82 Z914 82),(R (R Z1794 u97 97) u107 107),(R u124 Z2693 124),Z3803⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3955,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 Z1228 88),Z2031,(R u124 Z2994 124)⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1399,Z2262,Z3335⟩,⟨(R Z697 u16 16),Z1536,(R Z2485 u128 128),Z3632⟩,⟨Z967,(R u98 Z1840 98),(R Z2751 u125 125),Z3840⟩⟩,⟨⟨⟨Z249,Z3999,Z249,Z249⟩,Z1267,Z2056,(R u124 Z3105 124)⟩,⟨⟨(R u15 Z513 15),Z4095,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u124 Z1436 124),(R (R u109 Z2323 109) u125 125),Z3446⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u88 Z1643 88),(R u34 (R u18 Z2561 18) 34),Z3690⟩,⟨(R Z1044 u23 23),(R u34 Z1910 34),Z2783,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1100 u24 24),Z1962,(R Z2885 u24 24)⟩,⟨⟨Z336,(R Z4026 u23 23),Z336,Z336⟩,(R u82 Z1322 82),(R u34 Z2131 34),(R Z3202 u61 61)⟩,⟨⟨Z597,Z4143,Z597,Z597⟩,(R (R Z1495 u95 95) u125 125),(R u109 Z2364 109),Z3517⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R Z2646 u119 119),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 Z1212 88),Z2015,Z2958⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),(R u43 Z2185 43),(R u63 Z3272 63)⟩,⟨⟨(R u109 Z651 109),Z4164,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1515,(R (R Z2457 u16 16) u47 47),Z3589⟩,⟨Z937,(R u34 Z1800 34),Z2710,Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2041,(R u124 Z3003 124)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,Z1411,(R u124 Z2268 124),Z3352⟩,⟨Z715,Z1541,Z2499,Z3639⟩,⟨(R u18 Z985 18),Z1855,Z2756,Z3848⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,Z1274,Z2061,(R (R u124 Z3120 124) u128 128)⟩,⟨⟨(R u43 Z522 43),Z4106,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u124 Z1440 124),(R (R u109 Z2327 109) u125 125),Z3458⟩,⟨Z817,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3716⟩,⟨Z1053,(R u34 Z1918 34),Z2793,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3922 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u88 (R u82 Z1113 82) 88),(R (R Z1982 u47 47) u55 55),(R u88 Z2904 88)⟩,⟨⟨(R Z348 u79 79),(R Z4030 u23 23),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1329 82),(R u98 Z2148 98),Z3223⟩,⟨⟨Z614,Z4147,Z614,Z614⟩,Z1500,Z2369,Z3561⟩,⟨(R u82 Z901 82),(R u43 Z1764 43),(R Z2671 u60 60),Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3943 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 Z1216 88),Z2020,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4053,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1383,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3318⟩,⟨(R u109 Z664 109),Z1527,Z2466,Z3596⟩,⟨Z950,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1248,Z2045,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R Z484 u2 2),Z4075,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u124 Z1424 124),(R u109 Z2304 109),Z3399⟩,⟨Z720,Z1547,Z2525,Z3665⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u109 Z1880 109),Z2767,Z3866⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4009,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1283,(R u43 Z2067 43),Z3177⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4110,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1453,Z2342,Z3464⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨Z1063,(R u98 Z1932 98),Z2800,(R Z3900 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1071,(R u98 Z1943 98),Z2870⟩,⟨⟨(R u15 Z315 15),Z4016,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1297 18),(R u109 Z2109 109),Z3194⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4135,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2356 109),Z3493⟩,⟨(R Z827 u79 79),(R u98 Z1737 98),Z2635,Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R Z2007 u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u88 Z387 88),Z4036,(R u88 Z387 88),(R u88 Z387 88)⟩,Z1341,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨⟨(R u15 Z619 15),Z4154,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1506,Z2381,Z3578⟩,⟨(R u82 Z909 82),Z1779,(R u124 Z2682 124),Z3794⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3952,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u88 Z1225 88),Z2028,(R Z2989 u60 60)⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1393 u95 95),(R u43 Z2230 43),Z3327⟩,⟨(R Z693 u16 16),Z1533,Z2479,Z3617⟩,⟨Z962,(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1262,Z2053,(R u127 Z3062 127)⟩,⟨⟨(R Z509 u66 66),Z4088,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u124 Z1430 124),(R u109 Z2315 109),Z3437⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1629 u16 16) u31 31),(R u34 (R u18 Z2551 18) 34),Z3684⟩,⟨Z1023,(R Z1901 u97 97),Z2779,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z1955,(R (R Z2882 u24 24) u55 55)⟩,⟨⟨Z330,(R Z4020 u23 23),Z330,Z330⟩,(R u18 Z1306 18),(R u34 Z2122 34),(R Z3199 u61 61)⟩,⟨⟨(R Z587 u16 16),Z4140,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1481,(R u109 Z2361 109),Z3500⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2642 u119 119),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),Z2011,Z2941⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2172 43),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z632 15),Z4159,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1510,Z2435,Z3585⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1796 u97 97) u107 107),Z2696,Z3805⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1229 88),Z2034,(R u124 Z2995 124)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1400,(R u124 Z2265 124),Z3337⟩,⟨Z700,Z1538,(R Z2486 u128 128),Z3633⟩,⟨Z970,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,Z1268,Z2057,(R u124 Z3111 124)⟩,⟨⟨(R u43 Z516 43),Z4097,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1437,(R u109 Z2324 109),Z3452⟩,⟨Z814,Z1644,(R u98 (R u82 Z2577 82) 98),Z3697⟩,⟨(R Z1046 u23 23),(R u34 Z1911 34),Z2787,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3918,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 (R u82 Z1103 82) 88),Z1965,Z2897⟩,⟨⟨Z342,(R Z4027 u23 23),Z342,Z342⟩,(R u82 Z1323 82),(R u34 Z2134 34),Z3220⟩,⟨⟨Z598,Z4144,Z598,Z598⟩,(R (R Z1496 u95 95) u125 125),(R u109 Z2365 109),Z3524⟩,⟨(R u82 (R u65 Z864 65) 82),Z1753,Z2647,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1213 88),Z2016,(R Z2959 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1369,(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3273 63)⟩,⟨⟨(R u109 Z653 109),Z4166,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1516,(R (R Z2458 u16 16) u47 47),Z3591⟩,⟨(R Z938 u23 23),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3981 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2042,(R u124 Z3004 124)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R Z1420 u60 60),(R u124 Z2269 124),Z3385⟩,⟨Z716,Z1542,Z2511,Z3641⟩,⟨(R u88 (R u82 Z997 82) 88),Z1868,Z2757,Z3849⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1277,Z2062,(R u124 Z3121 124)⟩,⟨⟨(R u15 Z524 15),Z4107,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1441,(R (R u109 Z2328 109) u125 125),Z3460⟩,⟨Z818,(R u34 (R u1 Z1663 1) 34),Z2594,Z3718⟩,⟨Z1057,(R u34 Z1922 34),Z2794,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z1114 82) 88),(R (R Z1983 u47 47) u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4031 u23 23),Z353,Z353⟩,(R u82 Z1331 82),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,Z1501,Z2370,Z3572⟩,⟨(R u82 Z902 82),Z1765,(R Z2673 u60 60),Z3787⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3944,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u88 Z1217 88),Z2021,(R Z2964 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1388 u95 95),Z2223,Z3319⟩,⟨(R Z665 u79 79),Z1528,Z2468,Z3613⟩,⟨Z951,(R u34 Z1813 34),Z2732,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3985,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,Z2046,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,Z1425,(R u109 Z2306 109),Z3412⟩,⟨Z721,Z1548,(R Z2537 u97 97),Z3666⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u109 Z1886 109),Z2768,Z3868⟩⟩,⟨⟨⟨Z304,Z4010,Z304,Z304⟩,Z1285,(R u43 Z2080 43),Z3189⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4111,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1455,Z2343,Z3465⟩,⟨Z822,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨Z1064,(R u98 Z1936 98),Z2802,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3910,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1072,(R u98 Z1944 98),Z2871⟩,⟨⟨(R u15 Z318 15),(R Z4017 u23 23),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u18 Z1299 18),(R (R Z2114 u97 97) u107 107),Z3195⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4136,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R (R Z1473 u31 31) u61 61),(R u109 Z2357 109),Z3495⟩,⟨(R Z828 u79 79),(R u98 Z1739 98),Z2636,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 Z1156 88),(R Z2008 u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z388,Z4038,Z388,Z388⟩,Z1343,(R u98 Z2160 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z620 15),Z4155,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1507,(R u127 (R u109 Z2411 109) 127),Z3579⟩,⟨(R u82 Z910 82),Z1782,(R u124 Z2690 124),Z3799⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 Z1226 88),Z2029,(R Z2991 u60 60)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1394,(R u43 Z2232 43),Z3328⟩,⟨(R Z694 u16 16),Z1534,(R Z2482 u128 128),Z3619⟩,⟨Z963,(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,Z1264,Z2054,(R u124 Z3099 124)⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1432,(R u109 Z2317 109),Z3439⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u24 24) u31 31),(R u34 (R u18 Z2557 18) 34),Z3686⟩,⟨Z1032,Z1905,Z2781,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3914,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z1958,(R (R Z2883 u24 24) u55 55)⟩,⟨⟨Z332,(R Z4022 u23 23),Z332,Z332⟩,(R u82 Z1316 82),(R u34 Z2125 34),(R Z3200 u61 61)⟩,⟨⟨(R Z588 u16 16),Z4141,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1490,(R u109 Z2362 109),Z3505⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R Z2643 u119 119),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 Z1210 88),Z2013,Z2947⟩,⟨⟨(R u1 Z411 1),Z4044,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1364 u31 31) u59 59),(R u43 Z2174 43),(R u63 Z3267 63)⟩,⟨⟨(R Z643 u45 45),Z4161,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1513,Z2446,Z3586⟩,⟨Z917,(R (R Z1798 u97 97) u107 107),Z2700,Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1234 88),Z2039,Z2997⟩,⟨⟨(R u65 Z452 65),Z4067,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1402,(R u124 Z2266 124),Z3339⟩,⟨Z701,Z1539,(R Z2487 u128 128),Z3635⟩,⟨(R u18 Z972 18),Z1850,Z2753,Z3843⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z1271,Z2059,(R (R u124 Z3118 124) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4101,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u124 Z1438 124),(R (R u109 Z2325 109) u125 125),Z3454⟩,⟨Z815,(R u88 Z1646 88),(R u98 (R u82 Z2583 82) 98),Z3703⟩,⟨Z1051,(R u34 Z1916 34),Z2788,Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u82 Z1107 82),(R (R Z1979 u47 47) u55 55),(R u88 Z2898 88)⟩,⟨⟨Z345,(R Z4028 u23 23),Z345,Z345⟩,(R u82 Z1325 82),(R u34 Z2137 34),Z3221⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,(R (R Z1497 u95 95) u125 125),Z2367,Z3534⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z1754 43),Z2653,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1214 88),Z2017,(R Z2960 u125 125)⟩,⟨⟨(R u1 Z423 1),Z4049,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1370,(R (R (R u43 Z2193 43) u47 47) u59 59),(R u63 Z3274 63)⟩,⟨(R u109 Z654 109),Z1519,(R (R Z2459 u16 16) u47 47),Z3594⟩,⟨(R Z940 u23 23),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3811⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3982 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2043,(R u124 Z3007 124)⟩,⟨⟨Z471,Z4073,Z471,Z471⟩,Z1421,(R Z2271 u107 107),Z3392⟩,⟨Z718,Z1545,Z2512,Z3642⟩,⟨(R u82 Z998 82),(R Z1874 u45 45),Z2761,Z3854⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4007,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1280,Z2063,(R (R u124 Z3122 124) u128 128)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4108,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1447,Z2329,Z3462⟩,⟨Z819,(R u34 (R u1 Z1666 1) 34),Z2597,Z3719⟩,⟨Z1058,(R u34 Z1923 34),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 (R u82 Z1115 82) 88),(R (R Z1984 u47 47) u55 55),Z2912⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4033 u23 23),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u82 Z1332 82),(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z616,Z4151,Z616,Z616⟩,Z1502,Z2371,Z3574⟩,⟨(R u82 Z903 82),(R u43 Z1766 43),(R u124 Z2678 124),Z3789⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R u88 Z1218 88),Z2025,Z2965⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1389 u95 95),(R u43 Z2224 43),Z3321⟩,⟨Z671,Z1529,Z2472,Z3614⟩,⟨Z952,(R u98 Z1826 98),Z2733,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1254,Z2047,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R u124 Z1427 124),(R u109 Z2307 109),Z3417⟩,⟨Z722,Z1552,(R Z2538 u97 97),Z3670⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u109 Z1892 109),Z2769,Z3873⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4011,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1286,(R Z2089 u45 45),Z3190⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,Z1464,Z2344,Z3467⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z1065,(R u98 Z1937 98),Z2804,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3911,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,(R u98 Z1948 98),(R Z2880 u55 55)⟩,⟨⟨(R Z323 u23 23),(R Z4018 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1302 18),Z2117,Z3197⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4137,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1478,(R u109 Z2358 109),Z3496⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2640,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 Z1158 88),(R Z2009 u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,Z1344,(R u98 Z2161 98),(R u127 Z3258 127)⟩,⟨⟨(R u15 Z621 15),Z4157,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1508,(R u127 Z2416 127),Z3581⟩,⟨(R u82 Z912 82),Z1791,(R u124 Z2691 124),Z3800⟩⟩,⟨⟨⟨Z194,Z3954,Z194,Z194⟩,(R u88 Z1227 88),Z2030,(R u124 Z2992 124)⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1395,(R u124 Z2261 124),Z3333⟩,⟨(R Z695 u16 16),Z1535,(R Z2484 u128 128),Z3620⟩,⟨Z964,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,Z1265,Z2055,(R u124 Z3100 124)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R u124 Z1433 124),(R u109 Z2320 109),Z3445⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u24 24) u31 31),(R u34 (R u18 Z2560 18) 34),Z3688⟩,⟨Z1043,(R u34 Z1906 34),Z2782,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3915,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z1959,(R (R Z2884 u24 24) u55 55)⟩,⟨⟨Z333,(R Z4025 u23 23),Z333,Z333⟩,(R u82 Z1319 82),(R u34 Z2128 34),(R Z3201 u61 61)⟩,⟨⟨(R Z590 u16 16),Z4142,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1494 u95 95),(R u109 Z2363 109),Z3506⟩,⟨(R u82 (R u65 Z859 65) 82),(R u43 Z1751 43),(R Z2645 u119 119),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1211 88),Z2014,Z2948⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),(R u43 Z2179 43),(R u63 Z3268 63)⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,Z1514,(R Z2456 u47 47),Z3587⟩,⟨Z926,Z1799,Z2706,Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3958,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2040,Z2998⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,Z1406,Z2267,Z3341⟩,⟨Z713,Z1540,Z2488,Z3637⟩,⟨(R u18 Z974 18),Z1852,Z2755,Z3847⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,Z1273,Z2060,(R (R u124 Z3119 124) u128 128)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4105,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R u124 Z1439 124),(R (R u109 Z2326 109) u125 125),Z3456⟩,⟨Z816,(R u88 Z1649 88),(R u98 (R u82 Z2586 82) 98),Z3706⟩,⟨Z1052,(R u34 Z1917 34),Z2789,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),(R Z1980 u47 47),(R u88 Z2901 88)⟩,⟨⟨(R Z347 u79 79),(R Z4029 u23 23),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1328 82),(R u98 Z2145 98),Z3222⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,(R (R Z1499 u95 95) u125 125),Z2368,Z3560⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z1763 43),Z2654,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 Z1215 88),Z2019,(R Z2961 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4050,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3317⟩,⟨(R u109 Z663 109),Z1520,(R (R Z2460 u16 16) u47 47),Z3595⟩,⟨Z948,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,Z2044,Z3016⟩,⟨⟨(R Z483 u2 2),Z4074,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1423,(R u109 Z2303 109),Z3395⟩,⟨Z719,Z1546,Z2513,Z3661⟩,⟨(R u82 Z1000 82),(R Z1877 u45 45),Z2762,Z3861⟩⟩,⟨⟨⟨Z300,Z4008,Z300,Z300⟩,Z1282,Z2064,(R (R u124 Z3123 124) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4109,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1452,Z2341,Z3463⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),Z2598,Z3721⟩,⟨Z1059,(R u34 Z1924 34),Z2799,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),Z1997,Z2920⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4034,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u82 Z1334 82),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z617,Z4152,Z617,Z617⟩,Z1503,Z2374,Z3575⟩,⟨(R u82 Z906 82),Z1769,Z2679,Z3791⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,(R u88 Z1223 88),Z2026,Z2971⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1390 u95 95),(R u43 Z2227 43),Z3323⟩,⟨Z681,Z1530,Z2474,Z3615⟩,⟨Z960,(R u98 Z1827 98),Z2736,Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3987,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1259,Z2051,(R u127 Z3055 127)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,Z1428,(R u109 Z2311 109),Z3420⟩,⟨Z723,Z1606,(R Z2539 u97 97),Z3680⟩,⟨(R u82 Z1011 82),(R u109 Z1893 109),Z2773,Z3874⟩⟩,⟨⟨⟨Z307,Z4012,Z307,Z307⟩,Z1288,(R u109 Z2096 109),Z3191⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,(R (R Z1469 u31 31) u61 61),Z2345,Z3488⟩,⟨(R Z824 u79 79),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨Z1069,(R u98 Z1938 98),Z2805,Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
