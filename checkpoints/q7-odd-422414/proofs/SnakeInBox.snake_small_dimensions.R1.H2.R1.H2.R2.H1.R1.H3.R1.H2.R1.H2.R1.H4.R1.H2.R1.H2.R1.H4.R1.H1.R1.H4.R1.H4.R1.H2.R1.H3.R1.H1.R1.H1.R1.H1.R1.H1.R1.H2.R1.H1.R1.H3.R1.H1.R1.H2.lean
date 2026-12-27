import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1433647) (lf 66526426767385) (lf 3441009)) (node (lf 96216999387275) (lf 1396146674501730326) (lf 128108608643271) (lf 10940022812)) (node (lf 1269787) (lf 1876169) (lf 7852679221) (lf 12214640694)) (node (lf 1384611) (lf 936862535504150670) (lf 3440943) (lf 1384611))) (node (node (lf 10134610055) (lf 1450033) (lf 6241869853) (lf 3539321)) (node (lf 7674566190327676371080) (lf 3825541145) (lf 108807751456828358694338600) (lf 11677319198)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 16712106168) (lf 1876035)) (node (lf 100616656707719) (lf 101553901283135817486237712) (lf 3350935) (lf 100616656707719))) (node (node (lf 5033287691) (lf 132503030849681) (lf 6376087583) (lf 85771570872336)) (node (lf 86321931657363) (lf 11584825526706189451290) (lf 7584194637) (lf 12215148598)) (node (lf 18144022470673) (lf 50033081278475) (lf 3350935) (lf 933978)) (node (lf 11879653513) (lf 132506252353681) (lf 3293515) (lf 11879653513))) (node (node (lf 112710479126669) (lf 3825639475) (lf 1859683) (lf 10939990040)) (node (lf 10268893319) (lf 12685050028) (lf 132507057660081) (lf 11677417518)) (node (lf 6509830161) (lf 14832771277) (lf 3408159) (lf 15435972710)) (node (lf 1417261) (lf 14832804051) (lf 3408225) (lf 1417261)))) (node (node (node (lf 1204363) (lf 1360113478899417126) (lf 51133398212635) (lf 3359091)) (node (lf 113811198713999) (lf 101167352135846) (lf 127558852821158) (lf 10469531676)) (node (lf 50031738724379) (lf 56630151028807) (lf 136905641074869) (lf 136351656640566)) (node (lf 1482921) (lf 1712209) (lf 3211569) (lf 1482921))) (node (node (lf 13355901063) (lf 7583703087) (lf 53332555702301) (lf 3391869)) (node (lf 7674638256168252833928) (lf 101717107974297) (lf 136905372803273) (lf 13825064990)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 208914994790460) (lf 13825163342)) (node (lf 8486285992611741450374) (lf 123709085573321) (lf 3473729) (lf 8486285992611741450374))) (node (node (lf 10403029131) (lf 1080961228892078224) (lf 53332287299617) (lf 100065222246416)) (node (lf 954862087519248530) (lf 1414162721943142426) (lf 16175177901) (lf 737315)) (node (lf 2214846489) (lf 13893197963) (lf 3547567) (lf 126458870415456)) (node (lf 15637749897) (lf 8855446076609772716176) (lf 3490127) (lf 15637749897))) (node (node (lf 1171471) (lf 7852204085) (lf 827491) (lf 10201096216)) (node (lf 819738705199775878) (lf 3825606689) (lf 132506722107568) (lf 123156980039726)) (node (lf 123705863905425) (lf 8707854109071898132620) (lf 3522847) (lf 16643981426)) (node (lf 4094042157) (lf 16443416725) (lf 3539297) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 12765570287955624935450) (lf 3539315)) (node (lf 927820697673220230) (lf 1515577) (lf 66528037642343) (lf 10469810204)) (node (lf 50029859659787) (lf 113812943986823) (lf 66528305946681) (lf 15033172026)) (node (lf 1876149) (lf 62128917192783) (lf 3408183) (lf 1876149))) (node (node (lf 92919001391241) (lf 3288670225) (lf 123709890863261) (lf 3359103)) (node (lf 3422773267) (lf 136901614297241) (lf 9150634525732254580904) (lf 1875998)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 3162371) (lf 131955220676686)) (node (lf 3825606697) (lf 123709085573265) (lf 3178821) (lf 3825606697))) (node (node (lf 13624270987) (lf 32439284424723) (lf 12986944728738332016672) (lf 123154966773776)) (node (lf 30238650343447) (lf 4094124061) (lf 62129722695761) (lf 1876003)) (node (lf 6509830175) (lf 7315497035) (lf 3375377) (lf 15436914790)) (node (lf 32438747488267) (lf 12470404363979179180050) (lf 3342681) (lf 32438747488267))) (node (node (lf 43432789811215) (lf 12685090997) (lf 1876195) (lf 10201374744)) (node (lf 84122774184073) (lf 175925618933792) (lf 1666395641519816786) (lf 131953073193006)) (node (lf 352291) (lf 12322848423588720623686) (lf 3309861) (lf 352291)) (node (lf 11879686315) (lf 1720470) (lf 3457383) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 792729753094504590) (lf 53332555817037) (lf 3375481)) (node (lf 97317584773263) (lf 8120639543) (lf 66527500754985) (lf 10469916700)) (node (lf 10470252690) (lf 13893165191) (lf 1693419988130136120) (lf 16107044922)) (node (lf 56628540137479) (lf 53331750395921) (lf 3211577) (lf 56628540137479))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 6510338139) (lf 3473791)) (node (lf 14161207443) (lf 1116994424628740264) (lf 1859787) (lf 16643981342)) (node (lf 10551960966121102983182) (lf 15638012041) (lf 3227907) (lf 827482)) (node (lf 11879653543) (lf 132505178579089) (lf 3342661) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 92487031301390908245950482) (lf 15101296800) (lf 136349106503696)) (node (lf 10256632912558071889926) (lf 499765) (lf 1657386792527921232) (lf 933923)) (node (lf 6509830173) (lf 6241755149) (lf 3277079) (lf 1876082)) (node (lf 11745468587) (lf 5973385299) (lf 3490139) (lf 11745468587))) (node (node (lf 25840603750407) (lf 31339772796951) (lf 1892455) (lf 10201481240)) (node (lf 828750302635278484) (lf 811075) (lf 8121131123) (lf 12214362166)) (node (lf 1400995) (lf 114912858300615) (lf 3244331) (lf 1400995)) (node (lf 15906250925) (lf 66526426865689) (lf 3309933) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 26941189349415) (lf 12691792317210304249880) (lf 3457393)) (node (lf 113809185431691) (lf 1396146124410372118) (lf 128108608413863) (lf 95667980976156)) (node (lf 17044376608779) (lf 1745101) (lf 8121131093) (lf 15369420854)) (node (lf 1417379) (lf 114363102478478) (lf 3457327) (lf 1417379))) (node (node (lf 11208351879) (lf 3288719405) (lf 6510321749) (lf 3187075)) (node (lf 7674638247921714299016) (lf 8120639529) (lf 136905372803303) (lf 12214255646)) (node (lf 121506572181645) (lf 5973286983) (lf 16712007864) (lf 16107044931)) (node (lf 127005875314855) (lf 123709085573325) (lf 3375425) (lf 127005875314855))) (node (node (lf 2885902347) (lf 132503030833297) (lf 6375989279) (lf 9663922192)) (node (lf 99516339626131) (lf 1414163272303001642) (lf 7584194605) (lf 475171)) (node (lf 2214846493) (lf 12175202411205714526218) (lf 3449251) (lf 16643981402)) (node (lf 15637815465) (lf 8855446076609906966728) (lf 3342667) (lf 15637815465))) (node (node (lf 112711552966797) (lf 4094074931) (lf 13060754226330580041762) (lf 95667712540696)) (node (lf 12282175639) (lf 4094107697) (lf 132506990739664) (lf 11677491246)) (node (lf 88521223381137) (lf 15906513101) (lf 3440927) (lf 136354877866086)) (node (lf 3288703019) (lf 16443416787) (lf 3473761) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 1360113478899417102) (lf 50033349713947) (lf 3391859)) (node (lf 113811198697611) (lf 101167352135830) (lf 127558852591782) (lf 113260167282716)) (node (lf 32437673615379) (lf 12027628456416746422278) (lf 134705476960436) (lf 548922)) (node (lf 1876137) (lf 53331750412365) (lf 3162419) (lf 1876137))) (node (node (lf 13356032135) (lf 62125695688721) (lf 6510321693) (lf 3416479)) (node (lf 1204243) (lf 136901614297269) (lf 136905372803241) (lf 737310)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 208914994659388) (lf 123159127523406)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 3506497) (lf 8486322021408760414342))) (node (node (lf 13624254603) (lf 1466419) (lf 12986944728738600517712) (lf 9664151568)) (node (lf 1237015) (lf 1548349) (lf 132507057627309) (lf 1335386)) (node (lf 53328528793625) (lf 113263389532298) (lf 3383707) (lf 131956428636256)) (node (lf 8560118009301034123400) (lf 1728595) (lf 3244369) (lf 8560118009301034123400))) (node (node (lf 17043571204107) (lf 7852236853) (lf 860261) (lf 113259898847256)) (node (lf 1253401) (lf 175925887434800) (lf 1085497268139327664) (lf 11677769774)) (node (lf 88521156264080) (lf 1695823) (lf 3178789) (lf 88521156264080)) (node (lf 7315267629) (lf 14161600663) (lf 3309923) (lf 7315267629)))) (node (node (node (lf 1543577607) (lf 96218744414351) (lf 12765570287405265141786) (lf 3309941)) (node (lf 927837190347636870) (lf 3825655861) (lf 62129454243913) (lf 15369207836)) (node (lf 50031738740763) (lf 15503794375) (lf 66527500640313) (lf 827450)) (node (lf 1026919682631073954) (lf 53331750412305) (lf 3424567) (lf 1026919682631073954))) (node (node (lf 110511187435657) (lf 7583703081) (lf 123160135106764) (lf 3383707)) (node (lf 5570453523) (lf 136901614280857) (lf 9150666052578913616040) (lf 15435874334)) (node (lf 18144022454287) (lf 13490512009) (lf 3187075) (lf 13825359950)) (node (lf 7046832169) (lf 132505178595473) (lf 3195205) (lf 7046832169))) (node (node (lf 11476885643) (lf 63225878470707) (lf 123709890896033) (lf 15369109520)) (node (lf 30238650327059) (lf 499771) (lf 62129722695729) (lf 15436374118)) (node (lf 18143888220177) (lf 6241787981) (lf 3490065) (lf 16107044965)) (node (lf 10994466657705893576714) (lf 14295916691) (lf 3359067) (lf 10994466657705893576714))) (node (node (lf 43433863553039) (lf 12416622741) (lf 1908965) (lf 15369175064)) (node (lf 101715631349911) (lf 581699) (lf 1666395641519816754) (lf 11677876270)) (node (lf 417827) (lf 12322848423588720623630) (lf 3326245) (lf 417827)) (node (lf 12684992683) (lf 1622166) (lf 3211625) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 6510321755) (lf 3424633)) (node (lf 114908697043081) (lf 66524279136281) (lf 66528037642313) (lf 136349911810076)) (node (lf 10470252682) (lf 15503777927) (lf 1693419987324829752) (lf 933946)) (node (lf 88859811120682653817520134) (lf 62128917192777) (lf 3359035) (lf 88859811120682653817520134))) (node (node (lf 1138699) (lf 132503030849709) (lf 6510338127) (lf 3506559)) (node (lf 12013756563) (lf 1116994424494424216) (lf 1663147) (lf 11677319203)) (node (lf 10551960966121102950414) (lf 1044949476249747592) (lf 3260675) (lf 1876058)) (node (lf 12416524455) (lf 132506252353737) (lf 3211591) (lf 12416524455))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 123709823778976) (lf 85772107743256)) (node (lf 100615582834835) (lf 4094009373) (lf 1657386792527921200) (lf 1335410)) (node (lf 2214797329) (lf 14027432139) (lf 3162395) (lf 16643981413)) (node (lf 11611234443) (lf 6241853525) (lf 3539291) (lf 11611234443))) (node (node (lf 43432789794823) (lf 31339772698647) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 66528306159701) (lf 113261912113206)) (node (lf 1466531) (lf 114912858300559) (lf 3309867) (lf 1466531)) (node (lf 12684992653) (lf 66526963769417) (lf 3285391) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 26941189349391) (lf 12691900403601361141784) (lf 3482023)) (node (lf 96216999387271) (lf 101717107859607) (lf 127008828350631) (lf 100066027552796)) (node (lf 32437673631771) (lf 125358554317000) (lf 8121131061) (lf 131953610063926)) (node (lf 1482915) (lf 114363102445710) (lf 3522863) (lf 1482915))) (node (node (lf 13355835527) (lf 3288719401) (lf 53332555767837) (lf 3219847)) (node (lf 7674638256168252850316) (lf 8120639513) (lf 132506789404841) (lf 475166)) (node (lf 121508719730837) (lf 7047028807) (lf 136905574121656) (lf 933955)) (node (lf 100617059360903) (lf 132505178595533) (lf 3408193) (lf 100617059360903))) (node (node (lf 5033385995) (lf 132503030800529) (lf 1843297) (lf 10939924496)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 13429734148748914294828) (lf 1335354)) (node (lf 53328528793629) (lf 12175256454401242972170) (lf 3482023) (lf 15033213024)) (node (lf 12416524425) (lf 8265082710607389065360) (lf 3359055) (lf 12416524425))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 126459139874978) (lf 100065759117336)) (node (lf 12282159251) (lf 4094107681) (lf 132506990739632) (lf 113261375242286)) (node (lf 123705863938201) (lf 14027432077) (lf 3473695) (lf 16107061360)) (node (lf 4094009387) (lf 14295916693) (lf 3490145) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 1360113478899384334) (lf 12765570287955625001034) (lf 3424627)) (node (lf 113811198697607) (lf 101167352037526) (lf 127008761233574) (lf 10469720092)) (node (lf 50029859659795) (lf 12027736542807803314182) (lf 2039929) (lf 13825065018)) (node (lf 1482925) (lf 62127843434573) (lf 3277107) (lf 1482925))) (node (node (lf 84122371432583) (lf 3288702993) (lf 6241755165) (lf 3473789)) (node (lf 1812127763) (lf 101717107875993) (lf 132506789159081) (lf 15033171998)) (node (lf 8117414157133615939724) (lf 7047028745) (lf 208914457788476) (lf 13825253454)) (node (lf 3288670247) (lf 114912858284177) (lf 3522881) (lf 3288670247))) (node (node (lf 10403045515) (lf 32439284441139) (lf 12986944728738600517664) (lf 113259361976336)) (node (lf 17044108140563) (lf 4094124085) (lf 1080994217999302828) (lf 15033172003)) (node (lf 2214846481) (lf 5436448843) (lf 3211535) (lf 15033319520)) (node (lf 1400875) (lf 63228026200147) (lf 3162451) (lf 1400875))) (node (node (lf 17043571204103) (lf 12416622771) (lf 893029) (lf 10201284632)) (node (lf 48932092846103) (lf 175925887434784) (lf 64329148424243) (lf 15369355310)) (node (lf 123156108083344) (lf 44535523139599) (lf 3195173) (lf 123156108083344)) (node (lf 7315365933) (lf 1720518) (lf 3359079) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 1810525) (lf 3342709)) (node (lf 82209907429036952849072136) (lf 3825655849) (lf 62129454243881) (lf 126454307012636)) (node (lf 50031738707987) (lf 13490512007) (lf 1693419988130267224) (lf 1876026)) (node (lf 1368103) (lf 62127843434513) (lf 3473719) (lf 1368103))) (node (node (lf 110512261177481) (lf 7583703057) (lf 121510263619740) (lf 3408255)) (node (lf 12013707411) (lf 136901614182553) (lf 1941731) (lf 16107044894)) (node (lf 17044242358287) (lf 15638077641) (lf 3195139) (lf 136353267253326)) (node (lf 3825541129) (lf 132506252353741) (lf 3227973) (lf 3825541129))) (node (node (lf 13624369291) (lf 63225878437907) (lf 15101296848) (lf 131951059927056)) (node (lf 30238650327047) (lf 4094124061) (lf 62129722499121) (lf 16107044899)) (node (lf 2214830105) (lf 7315529805) (lf 3522833) (lf 16108003440)) (node (lf 10994520700901422022666) (lf 14228807826) (lf 3391835) (lf 10994520700901422022666))) (node (node (lf 25840603750411) (lf 16443187381) (lf 1941733) (lf 126454038577176)) (node (lf 6789122479188201341064) (lf 614467) (lf 1666395641519685682) (lf 136351119769646)) (node (lf 811043) (lf 12322848423588720590862) (lf 3211559) (lf 811043)) (node (lf 15906218155) (lf 66526963769429) (lf 3342697) (lf 15906218155)))) (node (node (node (lf 10134560903) (lf 96768768655502) (lf 53332555816989) (lf 3449251)) (node (lf 114909770817677) (lf 3825639449) (lf 66528037642281) (lf 286750)) (node (lf 10403070090) (lf 1035941177416278150) (lf 16712106216) (lf 16643981370)) (node (lf 100617059377319) (lf 53331750363153) (lf 3391803) (lf 100617059377319))) (node (node (lf 1812062219) (lf 97318524493969) (lf 6510338079) (lf 3539327)) (node (lf 14161240211) (lf 33539064422427) (lf 129757540335786) (lf 11678277678)) (node (lf 1318945) (lf 1663051) (lf 3293443) (lf 15435874394)) (node (lf 15637749927) (lf 123709085524113) (lf 3342663) (lf 15637749927))) (node (node (lf 112711552835723) (lf 98968060313746) (lf 15101198496) (lf 10200793112)) (node (lf 10268893331) (lf 499757) (lf 1657386792527724592) (lf 16643981347)) (node (lf 53328528744465) (lf 14832738507) (lf 3391773) (lf 16644874360)) (node (lf 11745452171) (lf 7852466261) (lf 3318163) (lf 11745452171))) (node (node (lf 43433863667727) (lf 1396146674501828646) (lf 1612345848116297766) (lf 10469228572)) (node (lf 828750302635278472) (lf 1679561) (lf 66528306159669) (lf 12214550582)) (node (lf 1859747) (lf 114912858267791) (lf 3326251) (lf 1859747)) (node (lf 15906349229) (lf 53332287234073) (lf 3375473) (lf 15906349229))))) (node (node (node (node (lf 1335431) (lf 26941189316623) (lf 51133398278171) (lf 3539313)) (node (lf 113809185431687) (lf 828762948696850582) (lf 127558852821190) (lf 10469457948)) (node (lf 50029859676187) (lf 1630279) (lf 112434528969722038816768052) (lf 12214747190)) (node (lf 1417385) (lf 113813011087502) (lf 3178801) (lf 1417385))) (node (node (lf 11208417415) (lf 3288719377) (lf 6510321741) (lf 3375485)) (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 136904835915945) (lf 548894)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 208914994790492) (lf 16643981379)) (node (lf 127005875364007) (lf 114912858316945) (lf 3440961) (lf 127005875364007))) (node (node (lf 9597722763) (lf 1080961229026328744) (lf 53332555800609) (lf 95667175669776)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 16175177933) (lf 13825064995)) (node (lf 18144022437905) (lf 13893214411) (lf 3514795) (lf 15369764960)) (node (lf 15637881001) (lf 8855378520966094717072) (lf 3457359) (lf 15637881001))) (node (node (lf 918828892453707914) (lf 4094107701) (lf 1876069) (lf 10201022488)) (node (lf 12282159239) (lf 4094042145) (lf 132506990543024) (lf 11677679662)) (node (lf 123705863938193) (lf 15906611405) (lf 3490079) (lf 136355548954736)) (node (lf 7315234859) (lf 16443482325) (lf 3514795) (lf 7315234859)))) (node (node (node (lf 89070240874630) (lf 1360112928808026126) (lf 12765570287955625000986) (lf 3473779)) (node (lf 783705509597364358) (lf 100617260679318) (lf 1908841) (lf 123155772080156)) (node (lf 32437673615371) (lf 13893181639) (lf 66528306077753) (lf 737338)) (node (lf 1876141) (lf 53331750412361) (lf 3359031) (lf 1876141))) (node (node (lf 110511187370119) (lf 7583703085) (lf 123709890928797) (lf 3539325)) (node (lf 5570224147) (lf 136901614297257) (lf 8855486620552901755048) (lf 827422)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 3129438) (lf 15369617486)) (node (lf 3825541159) (lf 132506252353743) (lf 3547567) (lf 3825541159))) (node (node (lf 11476787339) (lf 63225878454323) (lf 12986944728738600452128) (lf 9664413712)) (node (lf 17044108140551) (lf 4094124077) (lf 1974385) (lf 15033720928)) (node (lf 53328528793617) (lf 6241755211) (lf 3244303) (lf 136354475212896)) (node (lf 32438747504683) (lf 63228026183699) (lf 3211609) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 16443154611) (lf 958565) (lf 123155503644696)) (node (lf 48932092846089) (lf 175925887369248) (lf 63228563054643) (lf 126455514972206)) (node (lf 319523) (lf 44535523106831) (lf 3227941) (lf 319523)) (node (lf 7315234829) (lf 14094483606) (lf 3424615) (lf 7315234829)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 53332555817045) (lf 3252619)) (node (lf 82209907429036952849055752) (lf 3825655833) (lf 66527500755017) (lf 131951865233436)) (node (lf 85232590831888008332066826) (lf 15503843527) (lf 1693419988130267192) (lf 15435874362)) (node (lf 56628540203047) (lf 62128917192781) (lf 3522871) (lf 56628540203047))) (node (node (lf 900812294115631238) (lf 91882494582086001678942224) (lf 53332690034767) (lf 3441023)) (node (lf 12013723795) (lf 833265998702641304) (lf 15906463915) (lf 933918)) (node (lf 10551960966121102983190) (lf 14027399305) (lf 3219847) (lf 15033172058)) (node (lf 7046897705) (lf 123709085556881) (lf 3293509) (lf 7046897705))) (node (node (lf 13624500363) (lf 92484965266054652776169490) (lf 123709823778976) (lf 9664610320)) (node (lf 10256524826167014998022) (lf 4094074909) (lf 62129454063665) (lf 16107462768)) (node (lf 2214830097) (lf 7315628109) (lf 3211543) (lf 933989)) (node (lf 96218878664843) (lf 1744981) (lf 3473755) (lf 96218878664843))) (node (node (lf 43432789794827) (lf 1499191) (lf 2007269) (lf 131951596797976)) (node (lf 720660063086346376) (lf 680003) (lf 2007157) (lf 12214288438)) (node (lf 1368227) (lf 12322848423038629232654) (lf 3162411) (lf 1368227)) (node (lf 12685025453) (lf 53332287332377) (lf 3244397) (lf 12685025453)))) (node (node (node (lf 13355786375) (lf 96218677297294) (lf 6241869901) (lf 3473785)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 108807456308923179341512744) (lf 1335326)) (node (lf 1286173) (lf 1646665) (lf 136905574121656) (lf 737347)) (node (lf 127005338443943) (lf 62128917192721) (lf 3522875) (lf 127005338443943))) (node (node (lf 2885804043) (lf 132503030849705) (lf 6376087631) (lf 83572547584016)) (node (lf 14161436819) (lf 32439015923739) (lf 1941613) (lf 12214255651)) (node (lf 18144022470681) (lf 50033081294923) (lf 3326211) (lf 16107044954)) (node (lf 12416589993) (lf 132505178546321) (lf 3195211) (lf 12416589993))) (node (node (lf 95118293082253) (lf 1482805) (lf 123709823778976) (lf 10200834072)) (node (lf 100615582834823) (lf 499741) (lf 1657386792259289136) (lf 16644333688)) (node (lf 6509830169) (lf 15906480331) (lf 3359007) (lf 131956831289446)) (node (lf 783720904639398026) (lf 7852499029) (lf 3375457) (lf 783720904639398026))) (node (node (lf 81605370723237347941498886) (lf 1396146674501828630) (lf 1612345848116068390) (lf 10469269532)) (node (lf 828750302635262088) (lf 1745097) (lf 7852679253) (lf 123157516910646)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3359023) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 66526963769369) (lf 3408241) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dae11a82290c8d 0x1cd421b839106e1 0x10de3b3874f0e86 0x1db617982f908f5) (w 0x11f60b7817508f9 0x157a3b7c76b09bd 0x1dc62d1855f8c66 0x1d3a2c0c61d0b01)) (q (w 0x19d23b9c7490922 0x18cc2d1477587fe 0x1d2c1ff86768eef 0x44c09b47798ece) (w 0x1c7421c81510ef7 0x23a3bec7430d72 0xe9c1c1477f809e 0x16b23c1c0890f03))) (q (q (w 0x1dd43a445ad8a92 0x151c2d547758ec6 0x186a3c2c56705e2 0x169e2d3861b8c3a) (w 0x15fa3c3c1130e21 0x10f4228457f8c66 0x124428a478982a2 0x1e362af85de8f17)) (q (w 0x152e2a586310a5d 0x18c23c7c6330c31 0x14bc2ef87918c66 0x166a3cac4510f27) (w 0x17742b8459b8c66 0x1e5e17d817f0b6e 0xa2a3ccc5450be1 0x1e4430c479b8376)))) (q (q (q (w 0x163a3cec52f0f23 0x6f4259478f8f1e 0x1e8601083848f3f 0xc123d1c6330bf9) (w 0x15a21d3c3a7075a 0x179c2a945698a92 0x1e960cb82088aa7 0x14ba3d3c22905e1)) (q (w 0x1ea62a3863b8c76 0xb4434b47ab8ace 0xbb4168868c8f5b 0x1ec607083f28f5f) (w 0x5443d9c1130271 0x1dbe248876e8f6b 0x1ede21c843d0d55 0x1edc39b84410d59))) (q (q (w 0x5440a686508f6f 0x1eee28984de8f73 0x177c2fe82f108a2 0x188c2c547bd8b46) (w 0x9660bf82590ad6 0x12c22c5c29904f9 0xbaa3dfc3310906 0xcbc1f947c185a6)) (q (w 0x17b63d185ec8f87 0xcbc18e83a50609 0x1f162cd85a28f47 0x12223e3c3af09c5) (w 0x128c29147c9834e 0x1f361d7845c8f97 0x14de29b85cf0809 0x16ac2f2c5e70bc9))))) (q (q (q (q (w 0x171a3e8c44f0f9f 0xeec22e45c78c0a 0x17262f385c88fa7 0x113a3eac5430b25) (w 0x18ac2d247d78f1a 0x1f6e17787d98c52 0x177c2e9c6330ba5 0x1676315859c8fbb)) (q (w 0x1b2c00747df8ac2 0x1b3e367800e8d97 0xdfa362c6c5001d 0x18dc29747e1862e) (w 0x160a2a1c5430c6f 0x2408c47e38a8a 0xe8c18241198236 0x168c319858e8237))) (q (q (w 0x158e3ea85628b1f 0x18e2360c6c1001d 0x160e29785830c0a 0x15242c247e5841a) (w 0x1f9e0d3828e8b0b 0x159a3f4c62b0c51 0xa643a745478a8e 0x18942b645678dfe)) (q (w 0xbea2ccc17f0b32 0x15042b947eb8b62 0x1f3c177454182fe 0x5dc0bd828e8ae7) (w 0x16462ce85908fdb 0x177c2e2c6330b89 0x1fc631585d48fdf 0x15923f9c30f0709)))) (q (q (q (w 0x1fd61ba85658b8e 0x16ca2c0c5810b25 0x4ea29bc2fb0a6e 0x1fde35086e50fea) (w 0xe141bf8051011d 0x1b9422186a08ff3 0x1ff60d3848a8ff7 0x18c23ffc1a7043d)) (q (w 0x1dde29782ef0eee 0x1d0a400c2df0d05 0x11fa401c6b90882 0x1e1409d48058922) (w 0x1d6c2cc82a68f0b 0x166635e800e854f 0x13a235ec7ed001d 0xf4c1f847a38f46))) (q (q (w 0x6a60bb81a88fdb 0x147a403c7ab0275 0x180a404c47308ee 0x108439b480b8a8a) (w 0xd8c266480d8d1e 0xc0c1e4480f88ea 0x89c17843c985fe 0x183630e860c9023)) (q (w 0xbb2304c6330c11 0x205629588138fb2 0xb1240bc5a305d9 0x14c240cc2ed0f8a) (w 0x42b5881b8c46 0x13e435c481d82fe 0x182e315860a903f 0xa1a410c22109cd)))))) (q (q (q (q (q (w 0x2411c1950496 0xe12298c5330a62 0x13e427a45338052 0xa5c14c867a904b) (w 0x20a61d58304904f 0x11922a4c5490b3d 0x189a232c17d08e2 0x15142ca459f8b36)) (q (w 0x20b614c82f09057 0x151630185450b51 0x9fa2c8c59104f9 0xcea2c7c2ed0b1e) (w 0x6e410d482f891e 0x17c641585f08373 0xb0a415c2530589 0x12fc27148318a92))) (q (q (w 0x173631185cc9067 0x195241ac3af08a9 0x8a441bc6f1044e 0x1dac41b48398402) (w 0x20ee18783f2906f 0x6a22f7c61d0bdd 0xc5c1c3461d8f36 0x20f6187837e8f37)) (q (w 0x92241fc02b07e5 0x70c2584249831a 0x822258c4e309ce 0x20822c0c2810b02) (w 0xf841824821897e 0x148c13a850a9083 0x17c414048438a3a 0x71c25745f188fe)))) (q (q (q (w 0x11fa422c51d0a42 0x46a2f6c4df0bda 0x1874147411b8752 0x1986330800e8c3b) (w 0xbec000881b0b61 0x934128881c8b63 0xfc41f08458849b 0x6060c0800e84a3)) (q (w 0x210a40dc3bb0609 0x1162423c51d08ee 0xa22424c45d06c2 0xd4182484b8522) (w 0x15cc22640358316 0x21361cf84508ae7 0xa2a242c48508c9 0x18ac2b0484f84b6))) (q (q (w 0xb143ef813890a3 0x14623efc2d3029a 0x13e428cc52f0f22 0x214e3c9844c8f23) (w 0x103442ac7f10c69 0x215e21c841b0a5e 0xcfe19f83410b61 0xf1a2d8c2df05d9)) (q (w 0xbfc22a845902ce 0x128c27448598606 0x175642885d490b7 0x214608984110ef6) (w 0x146c110848f09d1 0x206a42ec2a505e2 0x41409b481b876a 0x18fc0a0865a90bf))))) (q (q (q (q (w 0x218620d84108283 0x170a0dcc1b9043d 0x41a1853f0b42 0x9fc2a1859290c7) (w 0x164e3d581368a87 0x1142432c39109b1 0x18d42974867871e 0x21ae20d885290d3)) (q (w 0x14bc314862b0c69 0xbea31ac5270c53 0x1f6429645b98b72 0x21be2a4863c90db) (w 0xfb2164c52f0592 0x16bc2cb4871863a 0xfb401483f08b2f 0x21d61c4837e90e7))) (q (q (w 0xb1243bc2910a2d 0x21cc438487985aa 0x21ee157852290e3 0x1e2a43ec7930895) (w 0x9c0d4487f8f3a 0x14ba440c2890516 0x180c30286398c72 0xd9c1b184548c07)) (q (w 0x1e763ce851a8c0b 0x11ea441c1690cc5 0x2e414548858922 0x12240dd8522910f) (w 0x68c2444889894e 0x16d62da82fa9117 0x1e7e243879f0919 0x113a446c4a30a39)))) (q (q (q (w 0x18c431985df02a2 0x12ba318c41b0a5e 0x44c2084633837a 0x16de2db82fa911f) (w 0x2246152815505d9 0x1762449c1510d41 0x21bc29745e78bce 0x1e4c227486f858a)) (q (w 0x14bc42a840e8f27 0x225618b83ec90ab 0x138a2cfc59f0a55 0x1ea42ec48978946) (w 0xd741ad84548bb3 0x226603881388f53 0x1fd603887f50271 0x1dba44dc0710c8d))) (q (q (w 0x9723b7c3890762 0x11dc285425d82f6 0x77e0bc81de8a17 0x1efa0d5c1770355) (w 0x11cc25747bf88e6 0x12ce23984b2895f 0x74a266c4750999 0x11ac24f41d382e2)) (q (w 0xc36179830c893f 0xd0a1a2c2f50689 0x5c40ea434385ea 0x128623584a083ab) (w 0x95a283c46f0a0d 0x11b4262425782e6 0xf4617b83d0898b 0xc2a0cdc16f0335))))))) (q (q (q (q (q (q (w 0x5d4231430b85e6 0x227606e87ec88c7 0x21823bdc4410ef5 0x10f43da48618872) (w 0x9660b982588f6b 0x2162153c6dd054d 0xbd44314859885e 0xcfe17a833e90c7)) (q (w 0x1fd2435c43910d5 0x1fec3fb47f58886 0x1fee0a3877a8fef 0x229ec53d0001) (w 0x14d4000453f8a7e 0x14e629c80008a6b 0x5fa000c53b0001 0x15b40bf453b8ad6))) (q (q (w 0x15b62b7817e8ad7 0xbea0bfc57102fd 0x18f429742fb8b66 0x1576315855c8a5f) (w 0x156a2aac5af0aa9 0x188c2bb455b8c46 0x15c631285be8adf 0x15aa29ac6250a69)) (q (w 0x189417d456b8c4a 0x14e630b853885f7 0x16d22b6c6170ad9 0x17ec00045778c2e) (w 0x16be2ee85c08003 0x16da29ec5dd0a79 0x16842be45b38bba 0x14fe2d0853e8afb)))) (q (q (q (w 0x3a0bbc177001d 0x5f40074185830a 0x5e60bc800e82fb 0x3a0bdc17b001d) (w 0x1a7c00741838306 0x16d6369800e8b43 0x3a2dbc6db001d 0x1a0400745bf8dae)) (q (w 0x177636f800e8b83 0x64a007c645001d 0x2c0c94007800e 0x3600681928017) (w 0x64e23482f908c5 0x2142231c1bd0f7d 0x42443c45fb8882 0x188e22086a08c2f))) (q (q (w 0x1896169883705dd 0x16c2315c2d105d9 0xd9c273463d854a 0x1a0619387968c8b) (w 0x1e5a34fc2a505e1 0x187224bc4970932 0x168a24cc0050172 0x32c1f846d38a96)) (q (w 0x1b6e16e85408daf 0x1b7e3b5880105dd 0x1efe169854505dd 0x116a428c86d05dd) (w 0x116e21883b702ce 0x1662436c6d305e1 0x1666005800d000e 0x13a425f822110a1))))) (q (q (q (q (w 0x1b9a428c4a309c6 0xf3c19f48798c46 0x227e36982ec879f 0x145a450c6290a55) (w 0x171c1bb429b8536 0x185c276840e9147 0x16743f886178a56 0xb542a588690c4e)) (q (w 0x229e37088a58212 0x14aa454c6830de6 0x105445448ab89da 0x1bb418286e7085e) (w 0x14aa311c6e70c46 0x13e421082df0fb6 0x16b431e86628fb7 0x14ac3b5862f02d2))) (q (q (w 0x13e421082df0fb6 0x32c1f9463d827a 0x13142d985f89153 0x17cc24f48ad83da) (w 0x18f434145f38ad6 0x59c44d87f6915f 0x1a842c981070d06 0xc1c06586e5027a)) (q (w 0x1dba3fbc3ed07e2 0x1bc444a86ef0c06 0xe2422c87f7106a 0x216445746ef88aa) (w 0x12fc25e476f8de2 0x14a40e6833d08c2 0x1fa4163841309e2 0x15842ce87f10c16)))) (q (q (q (w 0x1dbc1e086471132 0x1b8427c811305a6 0x116435086e5027a 0x1bd437783cb08aa) (w 0x1bcc37683050c46 0x3341a888628edf 0x104c294806b00da 0x174c3f481390ef6)) (q (w 0x168c2d286630abe 0xb4c34182ef02ca 0x1b8427c863d0226 0x1164350813d0d76) (w 0xec43b5864706d6 0x1dbc41a86f108aa 0x1bcc37a86ef0796 0x1e5a377c6e70c46))) (q (q (w 0x1bba3b7c4c30982 0xf8c43846ef90f2 0x226e1e583f08fef 0x1a0c453c421114d) (w 0x1bb418286f310b2 0x148425187f6915f 0xb4c17682910a46 0x116409e854b0b46)) (q (w 0x1bbc31186ed060a 0x14823fbc6e1115e 0x22be295829109ee 0x1dac458c2d30eed) (w 0x42430b48b3827a 0x22cc37846178842 0x137a459c3b10dc2 0x22ca2a2c2f10a8a)))))) (q (q (q (q (q (w 0x115422c87f7106a 0x188e43c86e70c46 0x1fde0838421081d 0x1262459c8490c45) (w 0x1a7c3314499817e 0x59c09e81650ed6 0x14bc34185ad0d3f 0x8843ed463d8c7a)) (q (w 0x10c427386830fb7 0x1bc41da845506ce 0x188c459813d0c7a 0x18f637986f50dce) (w 0xc322ccc6ed0b31 0xe4443e430d802e 0x22ce449844e90fb 0xbb245ac2430b31))) (q (q (w 0x6c428b48b782be 0x64a45cc49d09be 0x99c27985170922 0x17ac45c817f04c6) (w 0x14ac26184c10b66 0x202c1fd83f50a4e 0x21f4306861b0fd2 0x13e431b88690c72)) (q (w 0x1aec37a841b0722 0xf5235dc6eb0dc6 0x21f61f983ed0172 0x7b426248b98626) (w 0x17dc27c85270a56 0x224c227838b0aee 0x21a43f486e30dd6 0x1b8e37a83f507f6)))) (q (q (q (w 0x1b8a2fbc5f70989 0x1b8e31d85e50d76 0x1454293848f1065 0x1fa431b861b09f2) (w 0x1794225838910d2 0x1bc437a86e30c76 0x118427946bb8d76 0x1aee20d86ba8dc7)) (q (w 0x1bae198832f09c5 0xdc235dc6bb0de5 0xfca186c373061a 0x5429f483381c6) (w 0x22ee1ba83710082 0xf42371c24b0dc5 0x2ce27984f10166 0xdd41b880410689))) (q (q (w 0x22f6169852887a3 0x17d245fc30707e5 0x1aec37348c18a82 0x72e01881ca8d77) (w 0x230e24683310911 0x4da18dc31b07e5 0x168c17847d78fae 0x8cc15187c0918b)) (q (w 0x231e25f84ea8f83 0x2242464c5110a55 0x1b7a448c6831002 0x1b7e323868302ae) (w 0x1b7e36f88911105 0x1dbc151823305d5 0x14b429585050a06 0x141634f86de8a07))))) (q (q (q (q (w 0xe361c684c109b1 0x11541dd83b50c45 0x1bc428284588777 0x1ba429785ad0776) (w 0x21f21ddc6f50d76 0x18f234fc2ff065e 0xbfc45c46df8fa6 0x88424788c69107)) (q (w 0x1fa417885170a4e 0x18dc43485ad0c36 0x59433182a50a5e 0x18f417e82ff086a) (w 0x1ba436f813d08a6 0x1bd437984f90d76 0x1a7c22e463d882a 0x14ac40084310dde))) (q (q (w 0x21a42d687e90a0a 0x105431e86f10a5e 0x1bd437984f90776 0x226a1ddc6bb0dd2) (w 0xf2c27a45058196 0xe5411a84de8c7b 0x1aee27b851e8cc7 0x1fa4176852b0522)) (q (w 0x113c2f485e10b5a 0x74a36fc8510712 0x1b7a2bcc56d0af2 0x95427a46df8946) (w 0xa34136825c8ddf 0x22d41e24801851e 0x214627284e3037e 0x210a448c4a90609)))) (q (q (q (w 0x128c44688b587ce 0xbfc25488429173 0x232e16982ec918f 0x23361f984830519) (w 0x233e15880e30a46 0x28a468c2d305dd 0xcd4421406780ce 0x183427848d385fe)) (q (w 0x1c43c248d58c6e 0x2366247847e91af 0x12d426488890b31 0x148c284830310a2) (w 0x1bb4251888d1086 0x214631886a08b33 0x220c2cc86f10722 0x1ba437383bb06d6))) (q (q (w 0x1bc446388708b33 0x18c420783910796 0x18ec2f386a10226 0x1bb420d86e10b32) (w 0x1ba437383bb06d6 0x18c62ef88b28b33 0x1bc617f83030c45 0x21c418e800507a9)) (q (w 0x222619886f10946 0x1a8437081130fe9 0x11541c483b70c8e 0x191e424813d082a) (w 0x2294341845b0c49 0x1bcc2a585a30dc2 0xdac4448849027a 0x210c19886230c8e)))))))) (q (q (q (q (q (q (q (w 0x1bc443e83070dda 0xeee37385990776 0x142a22dc7bf09bd 0x166642284af0312) (w 0x21aa1e7c3cd079d 0xb4c36f462582be 0x27e02f809e8c8f 0x185a301c60309bd)) (q (w 0xc5c243461785aa 0x1efe449886a890f 0x1fd643081130d41 0xe0c03487b30d41) (w 0x1fd2350c3bb0dca 0x112442847f5867a 0x151c37087f50d42 0x1a863df863b0bce))) (q (q (w 0x1622370c5090a41 0xfca2b5c2370ad6 0xbc22c4c3190f42 0x20c1c347a189ae) (w 0x1fd61f183048f7f 0x1a841c4854b0c61 0x128c0d446318dd2 0x18c437346a18956)) (q (w 0xbfc187887c8c63 0x2226027838290a3 0x16ea449c4f90a55 0x8cc2a045bb85f6) (w 0x98412c48a5845e 0x22ce19e838284b3 0xf742d986130a0d 0xcc41bf43dd84d6)))) (q (q (q (w 0x14b41ee85268c27 0x1e061a3878087bb 0x20f2414c3a51051 0x6fc27443ab8756) (w 0x21061ae8840907b 0x1b9a12bc58d04ad 0x163637486310836 0xc5c1f980b91129)) (q (w 0x1ba630c85148c63 0x168c22887a10a35 0x18dc2a585e50c36 0x46c22e451b8c76) (w 0xeec37286f10f43 0x236e2c681670dda 0x115246ec0dd01ed 0x1b942c686f10236))) (q (q (w 0x1fe246fc6ed0776 0x10c4311830f0b12 0x1634378811b11be 0x236c37683bb0dca) (w 0x1a0c45386e68777 0x21c21ddc6f30776 0x1524163458d87c2 0x1a0e084840e8c47)) (q (w 0x1b9601380b902ed 0x752373c31907e5 0x1c222b7c53b0ade 0x1f4446846ed854a) (w 0x12743b746f18836 0x43c29f47d18936 0xb6417648a78216 0x9a429548db853e))))) (q (q (q (q (w 0x14ea134c2d905da 0xc1246fc223044a 0x1154218c431085e 0xb3414e82ec91c3) (w 0x88c112817e91c7 0x1e0e1a3878291cb 0x1c0c006800b0d81 0x90410d48e7800e)) (q (w 0x1386270821a91d3 0xe1a475c23b0435 0x6ac10f48ed8116 0x10443141b98372) (w 0x23be015821e90c7 0x6aa473c70311cd 0x7ec03248f1837a 0x4e2032c1290256))) (q (q (w 0xe12479c1070882 0x832043c319010e 0x22d428e48f5832a 0x16662cc8842916b) (w 0x1372421c58511e9 0x1b941f948f5897e 0xa5c2c748f787da 0x23e605b817a8b1f)) (q (w 0xa3247dc1e51039 0x5dc10f48fd834e 0x63403348ff82f2 0xc5c02b81b880cf) (w 0xb12480c3850706 0xc5c24645918b22 0x163e169858e9207 0x6240dd825d0515)))) (q (q (q (w 0x822482c8010352 0x20243ae49078452 0xbcc2dd830a9213 0xc2e30584f485e7) (w 0x1d422ddc25304f9 0x242e2388473090e 0x2072486c31707e5 0xa0217cc2f908d2)) (q (w 0xcc41f9481d852e 0x163e129858e921f 0x2002488c31d07e5 0x145a489c9050046) (w 0x2fc1f8491589f2 0x22ce1c488b2922f 0x46a48cc4a30911 0x1d0248dc45d085e))) (q (q (w 0x11643db491d89f2 0x1cc03e8642923f 0x1aa4037864c80e7 0x160c107407380e6) (w 0x1f44034583832e 0x1f960cb87e49243 0x1c3435481050d15 0x1ad408286969247)) (q (w 0x20c429749258e32 0x1c2db483185a6 0x1b12493c7590016 0x24a638a800b000e) (w 0x1c0bc8177042d 0x34494492b8016 0x24ae006892a9253 0x1682496c3e107a9)))))) (q (q (q (q (q (w 0x3435880070016 0x106c346492f8d62 0xffc336442b8856 0x206c27449318e86) (w 0x24d620d844e9267 0x103418388a30bad 0x228e0d2828e8baf 0x10d249bc3d30609)) (q (w 0x203217ec2fd05fe 0x105422c442b8856 0x21404085a0901b 0xedc1de83049273) (w 0x84013821c876f 0x24f623284bc9277 0x142c17f86330a45 0xd4c340493f8a42))) (q (q (w 0x13640f481b104ce 0x1a0626d85290a4e 0x113a1e2c3030789 0x124426d49418722) (w 0x91449749438452 0xcc07b49458486 0x252625184e4928f 0xc124a5c81b08a9)) (q (w 0x1418e494d877e 0x1aaa4a7c3d510fa 0x129c24449518836 0x255629186b892a7) (w 0x255e0af829710d9 0xfc413780bf04b9 0x256e137828892b3 0x25761f6833110e1)))) (q (q (q (w 0x9724afc04f042d 0x25861468289016e 0x872480c08b1201 0xf04039495f92be) (w 0x6f410e4963875e 0xccc01b41bd8386 0x190c0b086ac8387 0xe4437d41618f72)) (q (w 0x31407f47b98e0a 0x18ce239863292cb 0x23aa447c441111d 0x39c45148eb83b2) (w 0x1fde22087f69147 0x1eca44cc4431131 0xc0446347b38882 0x5d60ba82f8918f))) (q (q (w 0x1dba17cc0031201 0x10e4378476f88da 0x1f4623587d08de3 0x250224bc46b092d) (w 0xb443bb49018876 0x14e42a7807e9283 0x24a638a892892cf 0x115a4b4c1a51001)) (q (w 0x12ec10f4457876e 0x23c24b6c38312d7 0x872015c02b0906 0x12ec10d4483832a) (w 0x97400281a88977 0x11cc23a84e492df 0x122446184b292e3 0x230e07281788967))))) (q (q (q (q (w 0xc0c1f083c708a9 0x2241c2497385fe 0x128646084a092eb 0x1682460c4a30a3d) (w 0xa2a4bbc08d0116 0x224a4bcc51f04de 0x38c32e497b85aa 0x1d84248876892fb)) (q (w 0x260600688fe92ff 0x1c005800d0bb9 0x202c47a49838eba 0x257c010809091eb) (w 0x76410b4985843a 0xe619c8038930f 0x1d6219cc0e30515 0x249a4c4c75d09f2))) (q (q (w 0x2c00685dd09f2 0x5f24c4c989000e 0x11c4003800b001a 0x263600681769317) (w 0x1d924c7c3e30a15 0xf9c2cc499189f2 0x12bc19a86129327 0x184e2488516866b)) (q (w 0xa2a4cac0cf0a7d 0x22942dc499781ca 0x266e11586429333 0x224a4cec1a70511) (w 0x94c13f46298c52 0x19b4220865c933f 0x3400381789343 0x2696082868c9347)))) (q (q (q (w 0x26924d3c1390f66 0x65c2f849a58226 0x26a61ff88528be3 0x26ae3db87110cce) (w 0x1edc3a689a90cf1 0x424089867c9353 0x10fc22086a8935b 0x26c60838686935f)) (q (w 0x26ce0a3814b0ca1 0x16d24dac00b001d 0x1d44005800d000e 0x249e0068926936f) (w 0xbb24dcc22905dd 0x74a4ddc2970292 0x26f616182c50086 0x4ac09380610865))) (q (q (w 0x89c0378784937f 0x11dc239851c9383 0x2840e082469387 0xa6443641c1814a) (w 0x271620a812c90db 0x16ca262c5f90989 0x111c29545f98846 0x1b6e16c86da938f)) (q (w 0x16e24e4c03f03a9 0x14a24e5c4270846 0x272410649cd8db6 0xfec43349c98412) (w 0x17e621385f890cf 0x143e26d850f0a51 0x8724e7c1dd0435 0x14c2046c08d034a))))))) (q (q (q (q (q (q (w 0x67c4a949d1821e 0x17de2b685f6833f 0x2086296882105dd 0x227a311c6230a5d) (w 0x11724a9c43d02a2 0x10bc1db49d38762 0x141a4eac45d08b2 0x1a410e49d78c2a)) (q (w 0x24d61cf893493b3 0x1f5a4edc0d50a61 0x277621e81130836 0x23c24efc3971331) (w 0x107434148f18046 0x18f627b863c8d07 0x2262499c4a91265 0x10743c949e18f56))) (q (q (w 0x274608589d093c7 0x34c4ed49e58a76 0x279e20d852a93b7 0x13ca4f4c3c108b9) (w 0x17ac0bf819309fa 0x1e403a853c89fb 0x73e0e7820893d7 0x2242104c3af09d1)) (q (w 0x224627384e90996 0x22444a6c3b91299 0xb0c05882589123 0xe3c1b840b1858e) (w 0x170c2dc83450612 0xc2612789bc84b3 0xa244af893b11f1 0x222a47cc1a711fa)))) (q (q (q (w 0x8a445841c7838e 0x26f603e87b29117 0x11624f6c19d12c1 0x13e434c49ef82d2) (w 0x27ce20d874293e3 0x14b24fac2271059 0xa4c47285b306aa 0x81c10e83ba93ef)) (q (w 0x81e1108069032a 0x14ea4fcc23105e1 0x7dc4a449fb8526 0x6fc10e41fd83fa) (w 0x106c45041bb8376 0x12ac12284e89143 0x8e410d49fd8766 0x209c37686648473))) (q (q (w 0x209e03e813a8ddb 0x67611e819d0439 0x268a11ec2290eed 0x1d6449349a38016) (w 0x196414c8648924f 0xa260bb828893ff 0x2042500c41b0c9d 0x10942dc4a038da6)) (q (w 0x210c14644258852 0x210e08985928853 0x201c29780cb0851 0x28160d189608853) (w 0x188c2a382050f65 0x44c169863b1162 0x11bc2358514940f 0xaf615e820a9413))))) (q (q (q (q (w 0xa44505c24b0671 0x14c40da853a941b 0x14ac1aa88ac836b 0xd3420843558a4e) (w 0x106443487930fe2 0x1c00689b4869b 0x26d608986f6915b 0x3d2507c0610251)) (q (w 0x5ec14440f5818a 0xad425585228513 0x3662ab80d8856b 0x2822abc0c501f1) (w 0x94c4374a1180b6 0x10441e7840e9427 0x239c14c8982879f 0x25060ac8940942b))) (q (q (w 0x1ce4364871f0f2d 0xb840fd8128942f 0x7c60f889a283f7 0x1c5c38c86130e39) (w 0x266e4cd86b49433 0x286e386807d0d49 0x122a3d5c7ab134d 0x19724d3c48f032a)) (q (w 0x1e5250ec15102be 0xffc38e4a1f8722 0x22b632988ac9443 0x1972510ca210ccd) (w 0x18fa0a7c14f02ba 0x52e0a786430296 0x53e49089230b25 0x57614283eb0919)))) (q (q (q (w 0x1bc32781130c95 0x5f2246c13b026e 0x195a491c0e501ce 0x1d92511c7330726) (w 0x1e2c34a4a258f22 0xd243df478b93e2 0x242c441879e8f7f 0x28123cfc479062e)) (q (w 0x28943b3490b8312 0x22541f1887c940b 0x1c4c64a25862e 0x44c394498d8016) (w 0x4ec09b807d1436 0x28a6248879c944f 0x28ae34381070e1d 0x18a2427c0db109d))) (q (q (w 0x24fc4b04a2d8836 0x1244301493f9012 0x22044b789608c07 0x217c3bd868c92df) (w 0x10a60378428945f 0xe2518c4f910fd 0x10e434140398392 0x1a0e15589788393)) (q (w 0x24d2433c43b10cd 0xc0446949358872 0x128623584a091a7 0x24ca2fbc46d0bed) (w 0x58c4ea493385fe 0x27060a689c092f3 0x1f5a3d1c9710f45 0x5cc126443d887a)))))) (q (q (q (q (q (w 0x1f5e0c78890849b 0x2782448c4431241 0x90c3eb49218886 0x10e621c88a08faf) (w 0x9621e7c43f079d 0xbfc1e242598876 0x7d60fa89a2878b 0x10ee2ed85490589)) (q (w 0x10fe38784210d0d 0x19720a3c1470c81 0x4fc0a341418282 0x69c259413f8282) (w 0x95e0008256828f 0x12ce3ce879112fd 0x14b4294842113e1 0x28122edc529123a))) (q (q (w 0xc1c45444b38966 0x125424987969143 0x86c0e682c68927 0x24f410883828f2f) (w 0x145c07687fa8423 0x196c34686410cfa 0x224a3c5c78b13e2 0x6244f647fb887e)) (q (w 0x1a063b78680923b 0xb120d4c83f0351 0xeda41fc2d5020a 0x1bc479425184a2) (w 0xede38786870c96 0x190a02ec05d06d1 0x4fc0a0867d02a6 0x26b44d286aa827f)))) (q (q (q (w 0x54e1db86a48283 0x1c6438b8a310e35 0xede04089ce86d3 0x186433c84911229) (w 0x152c1ff87750ef2 0x28c433c47758966 0x1dd415286770cea 0x7e44074775888a)) (q (w 0x22c10d893d0706 0x10e23bcc1dd0692 0x24c433c82d309f2 0x1dd63ba83ff1442) (w 0x5443598a310d6d 0x23ce0a886b4901f 0x14a235ec0e30d79 0xb4c45884f909aa))) (q (q (w 0xb3c3bb49158ec2 0x16cc2dc817f114a 0x1db423e887f07be 0xe6c50489150922) (w 0x17bc151829f072e 0x1e5442986190c4e 0x203c2a586370966 0x23cc3bb476d86d2)) (q (w 0x1454294849703d6 0x189c14f84270846 0x152c25986290c32 0x26443af87230daa) (w 0xda43b682d30eca 0xbb4169871a86d3 0x1d7e28884f90967 0x1c6c50c8a0d09e9))))) (q (q (q (q (w 0x14ac2138a1689eb 0x1f04169822f0872 0x236c3af84f51162 0xfc41e583fb07ea) (w 0x189c30c85a301c6 0x13d6434860b0a96 0x1d7e14780bf1001 0x13d416984f9138d)) (q (w 0x17bc40287170ec2 0xc1c2a586370c4e 0xfc43af819507e6 0xda61b4877501c6) (w 0x264416984390e7d 0x19e21b4c3690e32 0x210c39444f5854a 0xd241c1476d8e1a))) (q (q (w 0x1dec49847758106 0x32c071865d1442 0x32c2c9897c8f83 0x1af635e8660901f) (w 0x6040c280eb0575 0x19f215dc6bd0512 0x1aa20acc15902a2 0x54435946bd82a2)) (q (w 0x25fe0a885a0922b 0x1bd23cbc5490f2d 0xda438e87671116 0xf6413089989323) (w 0x214c1a6886f0736 0x4244f181c905da 0x168c168841d1282 0x72631d85e70a96)))) (q (q (q (w 0x137c0768495054d 0x17f42ef839f109a 0xcf40578412892b 0x16c2a780590a72) (w 0x73424a865900fe 0x54145824b0592 0x1df408987b30196 0x9dc1b5808b0d72)) (q (w 0x151c01d89910402 0x72434d863b0bce 0x1b74393875b0e86 0xa443bb82cd059e) (w 0x1d8c2a585a305e2 0x1661b4871d0ece 0x137c20c84170925 0x16439a83911202))) (q (q (w 0x1b743bb82cf059a 0x17f42ef875b0e4e 0x1c743b387630a96 0x260a02cc3690e86) (w 0x153c0eb856d04be 0xdac03f819d0436 0xec100875b0dba 0x28a0ebc6590102)) (q (w 0xfcc18e87c30666 0x1ecc065801503ae 0x20402d86b90efa 0x8d411782330cb2) (w 0x72434d80590442 0x1d6c39386dd0e86 0x1c7431d85471322 0x103a02cc3690ece))))))))) (q (q (q (q (q (q (q (q (w 0x20631d85e71136 0xfc41e588630825 0x151c2f387b3002a 0x1b7431d8843069a) (w 0x1d0c08980e50156 0xcfa051c36b0d72 0xdd421b831f00f6 0x21f4183831d0d72)) (q (w 0x24041e983db0e86 0x1cd41f88391143e 0x18ec2ef85c90146 0x177405580e50a96) (w 0x1b74222871d00b2 0x1661b487670eb6 0x1ae42c980cb0101 0xda43a180590202))) (q (q (w 0x1661b487430836 0x164040c1510d71 0xbfc488405986d2 0x2222051c3f107aa) (w 0xa4421441c980ae 0x1e8a0ebc2271406 0xc7e36982f10442 0x203c33381130cb9)) (q (w 0x18dc30d80e310ba 0x1e541c4854b0b46 0xcce0048059120a 0xccc1ff87c11209) (w 0xcce004863b0a8e 0x12f21a6c2a313f1 0xd24045838309c2 0xb4c516436983ba)))) (q (q (q (w 0x21ac51083ff0cf2 0xccc1b480a301c6 0xcce004805908ca 0xc7a214c33d10e9) (w 0x1d7c4cb84630522 0xfc41f983d3017e 0x16419982bb01ca 0x14a40f584968577)) (q (w 0xb4c45888db0a2a 0x18642d1842309f2 0x214c1a9854b0c4e 0xa8c50b431f8f2a) (w 0x7ac1fa83fb084e 0x236c31482ed0a52 0x13e416988b1063e 0x189c2d186c90e3e))) (q (q (w 0x1c3c3a0873d0a96 0x2fc44342bb8576 0x12b401a833a863f 0xcce1bd834a806b) (w 0x1a9440f82d30871 0xaec0a886ab0d6e 0xd2e1d987748577 0x1ac21a9c241076d)) (q (w 0x32c413443782a2 0x19641a587350146 0x1ae40a8805903ae 0xaec2ee863b0a8e) (w 0x17720ebc2bb0dea 0x19621b4c46506d2 0x18ec2a3889906a6 0x1c7408983690e6a))))) (q (q (q (q (w 0x177435c81510e86 0x75e15d805903ae 0xa444a982d30e39 0x1ae407283f1063e) (w 0x1ca20ebc2bb03ae 0xc7e4d786ab0886 0xd4e07383f30632 0x1a1a1b4c0e70dcd)) (q (w 0x1aca221c2d305be 0x1cea231c73d0882 0x24f2249c6b10882 0xb4c1624495899a) (w 0x168422086ca895b 0x1cfc22086b489c3 0x153e02883848a73 0x15b624882a50a89))) (q (q (w 0x1b4e41d893707e1 0x250a37ac4410c9d 0x18b6293862d1016 0x1ada393c3e501ed) (w 0x1a2a3b1c7410882 0x86c41b468b85aa 0x186c43b477d8442 0x6340c3860112de)) (q (w 0x24f425f84cd09b2 0xd243bc83870efe 0xe24231849106a6 0x14e422a83a30762) (w 0x1d8c27c87b7063e 0x13341f58904899b 0x46c1e984e10ef2 0xd4c3db831f08aa)))) (q (q (q (w 0x1bd44cd44cd8926 0x15b437ac5390456 0xe24231877910f2 0x4f418f84550762) (w 0x39427087b708b2 0xfc407189a106a6 0x24f2266c539099a 0x1264302875f0426)) (q (w 0xf541c1830501ca 0x84e3db884107c2 0x24f443c84bf0c59 0x13840e483490ef2) (w 0x13e410983f101ca 0x21441a984cd082a 0xc7c29c84930ec6 0xb543c5449988c6))) (q (q (w 0x1fa430d81531126 0x181c2ff86010ad2 0x1de443c86f509be 0x39407184e1027e) (w 0x46c1f0842f07e2 0x105424c83890762 0x14e42318491099a 0x1edc18f87630926)) (q (w 0x23d449e413f86a6 0x1e9c0ed85a902a7 0xabc43c876b0016 0x14e449f87790522) (w 0x4f41d883890a12 0x11541f68379123e 0xfc407284e107ce 0x2144422859907c6)))))) (q (q (q (q (q (w 0x4fc4018493063e 0x11fa09fc3530f6e 0x1dfa0edc491117e 0x5aa24cc4e70132) (w 0x39407184e10696 0x2144470821307e2 0xd4c24987cd106a 0x4fe09f87b7075e)) (q (w 0x84e239847509c5 0xc7a266c4550f6d 0xcc418e413f827e 0x23dc0be890289c7) (w 0x1440bec3170c62 0xd4c3f08317070a 0xc7a2b6c31f027e 0x16a62b687b7075e))) (q (q (w 0x22543cf815d0a41 0x8344d384de82bb 0x184430785851016 0x17fe2b68389027e) (w 0x148424782910a89 0x13c427c88030a3a 0x1a443c86f50bfe 0x118425c879b11da)) (q (w 0xfcc1e5813d02ba 0x2254512817d08b2 0xd4c18b85390ec6 0xec409f85a90712) (w 0x5763db856d063e 0x4fc318892d1129 0x242a09fc15d063e 0x204c294415d838e)))) (q (q (q (w 0x1a8c22086fc838f 0x16240be4353827e 0x1a922a2c7e10692 0x20b2220c70f0882) (w 0x840be808b0ed6 0xc7c18b83f306a6 0x123c14d456d827a 0x23dc3d8848b1342)) (q (w 0x18c418b835309c2 0x15b422c429b863e 0x186414d83490f36 0x13c430886090b5a) (w 0x1e7c44a84610796 0xc7c40187630f6e 0xa641a9429b8a72 0xa041be84828917))) (q (q (w 0x1b4c1e980cb07da 0x120e3db811b0746 0x120c0bc893b0dcd 0x1edc1d7893d0ef2) (w 0x120c1bd84ba8907 0x12fc11086f510f2 0x165c40584d909be 0x122c28b86210c3e)) (q (w 0x118c24883530926 0x13e41c483b10536 0xebc29c88030ec6 0xa6e18f87b7099a) (w 0x148401380f301d1 0x2894318890307e6 0x9e18f813f062e 0x3a401084b90f35))))) (q (q (q (q (w 0x9c1f9852101e6 0x4fc18b8a250c62 0x1bd42f64027863e 0xcd40de8879032e) (w 0x14e41a9831f091e 0x7340a941bd88c6 0x1bd414085810b2a 0x118c29c8353032e)) (q (w 0x7640dd89a282a7 0xa440a988790372 0x124c09f81bd0a46 0x32c183837d06f2) (w 0x14241f883ed10e6 0x46c013884507c6 0x116441a83890762 0x1edc14d845511a6))) (q (q (w 0x12c2013c493063e 0x54e1ae83670fc2 0x18bc2cb899f0881 0x12c406584bf0a4e) (w 0xf842a283f10916 0x10541d78153060a 0x9c24984f906a6 0x54e18f88030f6e)) (q (w 0x182413f85051049 0x145c31086190b2e 0xd4c22082530916 0x14e4231849109f2) (w 0x21440a988030a8a 0x267a0ddc763063e 0x110424585170f1e 0x225406584630922)))) (q (q (q (w 0x6ec08d83e107e2 0x214427c81530a72 0x124c18f80270f6e 0x54e3b1880306a6) (w 0x77a0ddc9931089 0xd741b384bd0392 0xf9c2858305031a 0xe0c24c84bc831b)) (q (w 0x17c20dec35d06ce 0xfc41f680cb060e 0xa440de830507c2 0xd4c43c818d0a42) (w 0x1194231858908ba 0x22d4247831f0a8a 0x1edc013849302a6 0xd9c10884e6831b))) (q (q (w 0x90403341bd86ba 0x240b582b70112 0x148407980e90072 0xc141f083e707e2) (w 0x22d4255818d037a 0x2384013845d027e 0xc7c2c485450926 0x15140dd87b702a6)) (q (w 0x54c249831f004e 0x211201cc31f10a2 0x46c1f083e7112a 0x54c01c83af0752) (w 0x1edc013831f0926 0xe609e845c804f 0x1162033c31507dd 0xcbc1f6413f8862))))))) (q (q (q (q (q (q (w 0x3f413980c882a7 0x9c2a540c981ee 0x9c169889e81fb 0x6f601388b0831b) (w 0x726012802107e5 0x77e0a681430c81 0x210c40380710c9d 0x9ce013876d004e)) (q (w 0xa6e0138113081d 0x8d4068829711ad 0x5940b386670c96 0xa6a15bc027027a) (w 0x1ab218fc77b0baa 0x52e0a5866f1366 0x1aaa19ac6bd0e55 0x8840de435382a2))) (q (q (w 0xdf601385d886f3 0xfbe35581430d19 0x214a220c1490cb5 0x1fa44644463804e) (w 0x9c434885312a6 0x120e013858288cb 0x26f21a9c3530e6d 0x1912245c5a30abe)) (q (w 0x12ac43d449386c2 0x12ee15883388933 0x1e4a266c9c31089 0x50c22044d9804e) (w 0x1ca41c8873e8883 0x13c60b4845c89c3 0xc543d843bd877a 0x1a3c0a186ac862b)))) (q (q (q (w 0x90410e415982b2 0x149e06088dc8a17 0x14e635483910d69 0xbc22a5c9ad0589) (w 0x9c3bb456d8dda 0x19740aa867c8b03 0x9c43444418882 0x1656152866c8b07)) (q (w 0x16a629082910b61 0x175a18dc93b0635 0x9c1f883f30796 0x1c440a886a48b63) (w 0x17660a688988baf 0x18da2f6c1dd1245 0x9c43645f1804e 0x19f40ab86428bff))) (q (q (w 0x206040874e82af 0x180637f81510d45 0x55a302c02710a9 0x16344a7415783be) (w 0x65410c41df90e2 0x4ec140822100d2 0x16b42b4859705e2 0x228c4614219804e)) (q (w 0x92c40c4607851e 0x69c47e828f0522 0x4de0138136851f 0x114209dc0270275) (w 0x9c2264451804e 0x4e60138138889b 0x103a208c0270821 0x9c206440f804e))))) (q (q (q (q (w 0x113e013844e881b 0x104a225c0270895 0x9c3de4413804e 0xdce01383728c13) (w 0xdc21bac02706e9 0x9c1bb4371804e 0x183e013880686ef 0x15ca308c0270f09)) (q (w 0x9c3ef4573804e 0x188601387908c3f 0x150a316c02710bd 0x9c28c4543804e) (w 0x14be013852e8a33 0x18e2318c0270c75 0x9c1e84637804e 0xc36013830c87a3))) (q (q (w 0xb2231cc0271175 0x9c2c942c9804e 0x185e01386168b27 0x1b7a31dc0270c8d) (w 0x9c1dd4645804e 0x191e01387948777 0x2352346c0271061 0x9c4ab46bd804e)) (q (w 0x1b7e013887e8da7 0x18a231ac0270c69 0x9c4374629804e 0x1d8e013888a8deb) (w 0x81a3b5c0270fc9 0x9c3114207804e 0x1db601389c08c47 0x8f23bbc027140d)))) (q (q (q (w 0x9c509423d804e 0x1e160138a288eff 0x28ba3c5c0270f55 0x9c246478f804e) (w 0x1e46013879c891b 0x289a0a7c027029d 0x9c15d4793804e 0x1e560138a028577)) (q (w 0x287a02cc02700b1 0x9c28d479d804e 0x180e01386028a37 0x209a3cfc0271085) (w 0x9c0eb47a3804e 0x8e01181aa804f 0x75e10b88f10435 0x1e9e09b877b1361))) (q (q (w 0x1eae4a584930869 0x5f23dbc0710275 0x25e434c41c98392 0x1f0645083748f7b) (w 0x263a3c6c78d089d 0x1f0e44687cb04ea 0x16e23efc05b0251 0x229c3f2c3f707fa)) (q (w 0x1f3e3e784509007 0x201e3d987711195 0x884407c8f90775 0xbbc4dc82ed0522) (w 0x168c2e283749027 0x209e04183849033 0x1fb212dc25b132d 0xd5c26e47ed81ca)))))) (q (q (q (q (q (w 0xe5c2ef85fd089e 0x148425487f4905b 0x1f41ba47f58a46 0x176265805c9063) (w 0x132e1c58419089d 0x12ba16fc2df0d31 0x8d432b4837921e 0x210e08281389077)) (q (w 0x2136155895b1181 0x23ea0dac0130369 0x2b40218019035e 0x4ec09c820d0416) (w 0x214e13385690b0a 0x2b400c80430a7d 0x1e8c09c820d0416 0x82e03e855f0afe))) (q (q (w 0x68c25282ad0395 0x225c0fc885a8347 0x7e63e788108397 0x12822bfc4c91291) (w 0x214c17747a3836e 0xa323e7c5ad05e2 0xfcc29183310c66 0x54435b43318562)) (q (w 0x214e2b4852e8c67 0x3f42d686270a05 0x1ada281c2d30a5e 0x284242ac657029a) (w 0x50c3de485d8106 0x18cc3a687590d6e 0x3f42d1463390aa 0x21563f485828f7b)))) (q (q (q (w 0x1ada42fc1cd0c45 0x18ce31986790292 0xe4422887ef06e9 0xcce1ad83328fdf) (w 0x104a1adc1e90a81 0x1c4c045d58baa 0x218e475800b8016 0x13a22c8c2530b21)) (q (w 0x17543d948698952 0x3f4462486d8226 0x21d6037813890df 0x1c3a40bc0fd102d) (w 0x205a3c7c78f0f4e 0x56c3ca48778596 0x21ee07188fc90f3 0x1eea43fc80b0c6d))) (q (q (w 0x1eee31b886f1016 0x160a11cc1d90471 0xecc273430b8616 0x4fe3e9813e910f) (w 0x13a2444c1eb0a59 0xee405444a5894a 0x30409443b980c2 0x86c01182169117)) (q (w 0x6ce0d985f28047 0x18c209fc165027d 0x215429645f38b92 0x13e431a485585a6) (w 0x226e0ef8454912f 0x1ad244fc1430c55 0x16fa450c6970286 0x183a451c0e501ce))))) (q (q (q (q (w 0xa6438e48b180d2 0x60c0c082469177 0x1c3c1f787ae848f 0x1cfc08987188f5f) (w 0x23061ab85f6917f 0x215429483df0a0d 0x141e07e862705a6 0x44c2fd84290879)) (q (w 0xb3c4f281388853 0x15a406a8293052a 0x14bc307886f0b02 0xb14166853a9187) (w 0x27ea462c13513b6 0x23142c9854313a2 0x9362978549049a 0x932460c1eb1181))) (q (q (w 0xb3c14a807700f6 0x168c17782f11186 0x58c4a348c381fa 0x232642c83c2918b) (w 0xdda199c0510665 0x92c37a48d580fa 0x524356428b8516 0x279a46bca1d0cde)) (q (w 0x11623ecc2ef0fb2 0x1bca46ec43102ce 0x23ae3198765047a 0x23c629083e307a9) (w 0x1d1a47ac9510d59 0xd243cd4437886e 0x23de114886e8f37 0x23ee03488531085)))) (q (q (q (w 0xa2a480c8530f65 0x1e8437d428b8196 0x242e0b389d2920b 0x4a2487c2b10a45) (w 0x13b44f349118202 0x1fa416284ed8536 0x44c2b0859d0fe2 0x164a48fc41b0f66)) (q (w 0x12ac274428b8516 0x68415682869247 0x11d40fa41a181be 0xa1e41387f883eb) (w 0x213a156c3011265 0x9140d143018552 0x213e0b489d28347 0x22d2258c2130961))) (q (q (w 0xbfc2c648b59386 0x15e60b885788b1b 0xa1a0d9c46b0365 0xbfc01a42878006) (w 0x232617f88c8806b 0x1662482c7031209 0x270c0dd45999386 0x24b617189f68377)) (q (w 0x245a15dc50d0575 0xefc01a40b7816e 0xefe18188c8806b 0xeea198c0e30661) (w 0xa6435148c980fa 0x24ce11089d8922f 0x104c20681011389 0x24ee14b8816926f)))))))) (q (q (q (q (q (q (q (w 0x1bf2207c3cb081d 0x4c24a0c66d01a2 0x12608e81190092 0x1c7208cc1fb0255) (w 0x1c320fdc667054a 0x250e35487290226 0x472011c1d90045 0x240484947809a)) (q (w 0x214c09c4091800a 0x255e47a84d890a7 0x1bda48bc9170d71 0x184c35c48bb9176) (w 0xa64465495b8d66 0x2606148881692df 0x260e35a82350c85 0x1ab24c7c5a31375))) (q (q (w 0x1f4398495792ae 0xacc29049918d6a 0x126024812a9327 0x6ca4ccc41b0e51) (w 0xa84178499b892e 0x16cc2dc817f114a 0xe4438c49a18a6e 0x248e11f8922934f)) (q (w 0x1134228838f1395 0x272c444823688a3 0x14ea11bc38f0722 0x6c4296826903d6) (w 0x15e2444c2ef05da 0xb14161804303c6 0x197415286b8935b 0x20a42a783aa935f)))) (q (q (q (w 0xac4466430f861e 0x185c352454f81c6 0x189c35b85830fe2 0x14bc2a486ab01fa) (w 0x233635884310cfa 0x16a629785ad0b51 0x19224d2c9a51455 0x26d437e49b1829a)) (q (w 0x19540a687ce9367 0x1b543a987231072 0x26d611484dc8e47 0x188a4dcc1510eed) (w 0x196a4dec10905a2 0x73c29d49c1854a 0x73e149829511be 0x20a6182882910d1))) (q (q (w 0x7522cfc59f058d 0xc8c22541d58af6 0x171c2f2813306ea 0xe3c31b863109b2) (w 0xec41d788388267 0x19540a686b490d3 0x26c64d886a2938b 0x53431f8653027d)) (q (w 0xd2447646538292 0xc5e0be831711db 0x137a4e3c1130825 0x1bc3e749cf90fe) (w 0x1c9435b865713a7 0x274e11389d293b3 0x1dca4adc81f12b5 0x8a44e78603122a))))) (q (q (q (q (w 0x5443a546038102 0x14ba301c6030d6a 0x1d8c3a549e193a6 0x1dc43bd49e38e22) (w 0x144b447719196 0x279e0b389d492d3 0x164c2a389a5091a 0x8429949ed8c62)) (q (w 0x1acc3bb873c8a67 0x3d615480f493e3 0x18c0ff83670259 0xc44017833a80c7) (w 0x7fe0a18692805f 0x117422c8251119a 0x11040ab813d077a 0x7fc358431182b2))) (q (q (w 0x1104071831083ff 0x136426a88548677 0x62412443bd837a 0x8a43dd86468313) (w 0x118c28884388493 0x110c40b4511902e 0xa8c28986808d27 0x37c4b44513853e)) (q (w 0x112c26888968d03 0x2732225c0fd0bbe 0x6dc33f869109a2 0x1374133835a89a3) (w 0x98427e435b8a52 0x13441ad84c30fa2 0x6dc24d89cb0bf2 0x19fc34886df0a2a)))) (q (q (q (w 0x17f421184f90d12 0x183407e86270c32 0xfec28941b78be2 0x3f42fe8627036e) (w 0x13e4344867f0d22 0x188434d41b78846 0x18340c980b286b7 0x3f430c86130be2)) (q (w 0x17e43f585eb0b9a 0x109c0db835b07f6 0x1a24348841b0846 0x2ce347869b09f2) (w 0x12743e8826309f9 0x130c27c85170c26 0x183426085b30a26 0x18a444b85fd0c4e))) (q (q (w 0x19fc34880fd0be2 0x3f430c84f90d12 0x1a3c34d83f507f6 0x112c37441b78166) (w 0x1a3c05981b701fa 0x18a2059c69b09f2 0x1a1a0dbc69b0886 0x5a43208235037a)) (q (w 0x2cc0db880d027a 0x116409e869286b7 0x2cc34d835b1382 0x2462059c1b7082a) (w 0x148a0dbc98d1316 0x21c21adc4ab107a 0x1f74206415382a6 0x13fc0c986bc8897)))))) (q (q (q (q (q (w 0xd0429e833f0bd6 0xd0620d84d88327 0x141a24ec4e307e5 0x2742255c8a50c2a) (w 0x130609d813700da 0x130e0a6823510dd 0x2792268c1671075 0xe2c4cd44dd91c6)) (q (w 0x9ac0f483df0652 0x21bc28c87910c8e 0x1c9436c88171352 0xffc152815f088a) (w 0xb8c058426b8cf2 0x65c131827c8163 0x216c2dc87610a82 0xe2c1108223044a))) (q (q (w 0xfdc1fe87d50712 0x136436988170ed2 0x1b6413584630be2 0x23dc3b287570e4a) (w 0x19e40af86f3052e 0x18d416c89d684c7 0x89444384bf0db6 0x1b4c40b83f70442)) (q (w 0x1d5c36c89a908c6 0xa5c47b8765088a 0x98c399815f0de6 0x98e33c87410836) (w 0x1c6a135c6250e81 0x20b44d08329859e 0x8f407e829d0b46 0x1c9436c822911ee)))) (q (q (q (w 0xfdc0af86f30eae 0x9721efc3ff07fa 0x220429080b704de 0x1ef4259426f8f96) (w 0xecc1ad826f0522 0xffc3b483df0eca 0x1c1c33c815f04d6 0xe3c2dc426384c6)) (q (w 0x1f942318647082e 0x9ae31885e50996 0x1bcc11183290b01 0xa7436d88b684df) (w 0x3f42d186d90a82 0x9bc392875704d6 0x57c13187330e82 0xa8443742638cf2))) (q (q (w 0x1bcc1318329844a 0x25a131c67902be 0x191c07787e506b2 0x25e318855309b2) (w 0x1f942d9842308c5 0x5fc04b8399073a 0x1e5414e826f0a82 0x57c3ab87250db2)) (q (w 0x25e3798657044e 0x57c15283ff03f1 0x98c04b867881df 0x57c3ca8656812f) (w 0x19e413180970542 0x11743a640978de6 0xa7416b881682bf 0x1a64081853111be))))) (q (q (q (q (w 0x4e406680cf13ce 0x1d6403e88910f9e 0x1adc4e986570ad2 0x14bc36c87250eae) (w 0x19e404b874d0c66 0x32c4f641038de6 0xda427486a1051a 0xa9438382210ed2)) (q (w 0x26ec47585810522 0xec42d6875905da 0x274c32b81030e66 0x1b6439287570d6e) (w 0x1bcc33c86330a5e 0xb7a081c0970e9a 0x274c32b810313ce 0x1d34319852f0d6e))) (q (q (w 0x1d5c39286d9012e 0x13c204bc6f30eb2 0x89c3b286570782 0x40e04b86f30452) (w 0x1f3c03e884f0e65 0x1b6408186b713b2 0x25c37987570e4a 0x104a081c6330a5e)) (q (w 0x1620fcc593015e 0x1c1c373890d0662 0x4342c980cb01a6 0x25c08186330e9a) (w 0x30412342638e82 0xcc07f80a7005e 0x18402d83d7060a 0xe6c24781c10b72)))) (q (q (q (w 0x1a644da84db02c6 0x1c940f082db03da 0x133c04b87590eae 0x20b431b880b047a) (w 0xa443a6822901fa 0x40c31986f311ee 0x6bc4dc89c8805f 0x18dc3f1802f02fe)) (q (w 0x23dc11e82670e9a 0x1e403a853f0e82 0x1ccc13189eb0af6 0x1f3c267806900fa) (w 0x18cc11487250a5e 0x1b6437987570206 0xf5c19587ea805f 0xe241d389cf0c8e))) (q (q (w 0x1ccc1318531005e 0x1f3c03e807500f2 0x8a407e852f105a 0x1d5c39286d9099e) (w 0x18cc3a686f30eb2 0x4340fc402f8206 0x1d3207fc6310bce 0x1c6a0d7c1030836)) (q (w 0xcf43a081af111e 0xecc31885e70706 0x1c6a0d7c02f0eca 0x18c42a3874d0f6a) (w 0x1d0408181af00d2 0x4ac1488876835f 0xd4493412b81f2 0x2a4182802500be))))))) (q (q (q (q (q (q (w 0x1d6401683b9014e 0x49402e402582c6 0xc4182892700c6 0x2a402780510066) (w 0x942db805b014a 0x30406380c5129a 0x16e2012c1630eb2 0xe2c36d89bf07ae)) (q (w 0x205c26c81330596 0x3e40958291082a 0x1d3404b8163004a 0x2244065802f0eca) (w 0x1c943e782250442 0x4043ab86d90a5e 0x6bc399807d0272 0x151c08186330de6))) (q (q (w 0x41c3a040258c62 0x1f409c80250d32 0x18c42a381af0e66 0x2782012c6330de6) (w 0x18cc3ab87250db2 0x9637980250cae 0x6d2017c33d10c1 0x9a416e80ad0222)) (q (w 0xbbc09d8139012a 0x15a42aa87e91022 0x113c2f485e10b5a 0xd603782270836) (w 0x146a012c0250d6d 0x183c35b404f87fe 0x23e4383405d80d2 0x205c11082910532)))) (q (q (q (w 0x1c6c1698025037a 0x9442f821a80c7 0x1a6435b810505aa 0x4f41bc40978e36) (w 0x1adc47d871b012e 0x25e38d8699027a 0x73438d82d30c45 0x40e13687e6814f)) (q (w 0xa64083c6330965 0x136420d8740824b 0x234438d412b8c66 0x4ce31980fd0b46) (w 0xe7c39989750cad 0x6be1c480250722 0x5fc2fc83dd08c5 0x195c116839d0732))) (q (q (w 0x8740fa808904be 0x1b640ca81ad042e 0x189c31987570e4a 0x12fc491850d01fa) (w 0x4cc110802509ce 0xbca0dac12b0712 0x6c32b83d70732 0xd7c02e80891052)) (q (w 0xc1c190837f070a 0x1d5c1b581b508fe 0x17c42f786330eb2 0x123c42d876109ce) (w 0x4ac1c4802509d2 0x183a02ec1330442 0xdbc31986b71152 0x4ac02e8733060e))))) (q (q (q (q (w 0x7a42c38236836b 0x640ba85310a7e 0x2ac09c860f008a 0x21412f85b70d6e) (w 0x257c10e837703ea 0x6540d68207042e 0xe4c0da847f08f6 0x123c02e87331446)) (q (w 0x216c27384e90ec2 0x1d5c39286d91246 0x17c42f786330402 0x18dc2e380fd0c4e) (w 0x4ac1c486310a8e 0x11601281330442 0x49438380630575 0x168c3198025010a))) (q (q (w 0x176022876901fa 0x17e42d983f508c5 0x8b41ce839902fe 0x3f42d188db069a) (w 0x6940d382ba82eb 0x1c1c14c84b2834b 0x88402e821d034a 0x195c07e85a3004a)) (q (w 0x4cc022876902ea 0x1c943ab86330256 0x168c09240458db2 0x18c255405d81fa) (w 0x41c38382930e36 0x65423f8761034e 0x195c1838089043a 0x135426b81af0e66)))) (q (q (q (w 0x1143b28391073e 0x1d5c36c81330442 0x17c42f78633004a 0x11609580fd0b46) (w 0x13a410e802b0709 0x94053821a8057 0x1c1c43d867880c7 0xa440128299054a)) (q (w 0x4ac3e587688257 0x1c4403412b8522 0x88431981bc82eb 0x5d435b41af8e36) (w 0x18cc38d87410256 0xf0432b88350e66 0x4ae022874d08aa 0x176c31785ad0249))) (q (q (w 0x121425e8707097e 0x18c10b8333034e 0x42416a845d014e 0x1a641f6871b012e) (w 0xc143b4843107c2 0x124c45c87411106 0x1143a687590256 0x1ada031c1af004a)) (q (w 0x9442a380cb0f1e 0x220c21883c70c62 0xd84229831b062e 0x1d3431980250eb2) (w 0x29e03181af008a 0x29c092c04502bd 0x25c44188e08257 0x1143a687590256)))))) (q (q (q (q (q (w 0x25c22c40a7814e 0x4ae05380450e9a 0x1c6c0de84d108b1 0x1d94022874d0c66) (w 0x18e09580a700c6 0x29e04b84d10379 0x1d343ac843105bd 0x1054410812b808a)) (q (w 0x29c38d415f8c66 0x1d94022874d0c66 0x19e44c786b6814f 0x25c09f80fd05a6) (w 0x1143a687590e36 0x1a7c09240a7814e 0x7340eb40a7814e 0xf9c4de82210a4a))) (q (q (w 0xc143a086990b02 0x116442484310256 0x18c31980250eb2 0x25a031c0450e9a) (w 0x19e438d806302ca 0x1143a68291052e 0x1743b480a704ee 0x17607e85a3020e)) (q (w 0x18e3db80710f81 0x14bc2b486330d6e 0x1ccc1c486310b92 0x1d341e08657075e) (w 0x4fc27a40a7808a 0x1d6438d80971196 0x117407e85a30c66 0x1da4022874d014e)))) (q (q (q (w 0x189c2d1815f118e 0x1d34053845501fa 0x1ecc3a04045808a 0x73410d80690d6e) (w 0x8cc38d88cb0162 0x1d5c0998221045e 0x18c42a38633004a 0x14bc2a480fd0b46)) (q (w 0x9602e80450eca 0x18a2022c1fd05c1 0x278432e405d85aa 0x19c4334865f027a) (w 0x29e17f830e812f 0xb4c33d86290049 0x14a2058c4150cce 0x107c313829f0bee))) (q (q (w 0x160440b822d0462 0x19b427c80fd0c52 0x4f41e080250c7e 0xb4c058845908aa) (w 0x133c32f867b0cce 0x16b446586668163 0x4f43fa82910a5e 0x115422c83b502a6)) (q (w 0x77a083c0b10ce6 0x41e0588107118e 0x1ea41c1809902d5 0x16a204cc3050f56) (w 0x1f3409e883507ce 0x231c218865b0132 0x41c41a87cd075e 0x151204cc6730162))))) (q (q (q (q (w 0xf8443e40b1875e 0x225a083c45507da 0x4f43ed4125897e 0x4ac09284e68257) (w 0x19b401288b90cf6 0x41c18984310cb6 0x19cc22a845d082a 0x92c4ce41078132)) (q (w 0xa44376861f024b 0xeec333811302ea 0x4f432e8071012e 0x18fc04c80b10cd6) (w 0x199a04bc1070782 0x10bc32d862905aa 0x19ec04b8459082a 0x9408386731036))) (q (q (w 0x19740ba8666812f 0x18fc04c80b10cd6 0x116409e81070782 0x25c3e588b90522) (w 0x25e33680990ce6 0xa2c4f381050cb5 0x19cc17782350c7e 0x26632e80970cee)) (q (w 0x2c611a814d0379 0xa443bf80990cc9 0x196c220889f020a 0x168c058863f13ce) (w 0x19dc33982d301fa 0x25e012865d012e 0x137a04cc29111f1 0x199a083c51705d2)))) (q (q (q (w 0x22bc4654097812e 0x101c185412b85a6 0x13e412986290efe 0x105c20c87ea8267) (w 0x16ec10182c282a7 0x1c437d415f84a6 0x191c35641758c92 0x6d60688096835f)) (q (w 0x70648b898310dd 0x1c643d688a10b01 0x181431388aa83af 0x143a0f4c0fd0dea) (w 0xbac14f82a30ede 0x27ba0f6c5b9114a 0x214a0fac7d3119a 0x1ddc38641f980fa))) (q (q (w 0x17da0fec1f90e52 0x52431f420783d6 0x53432e42318c86 0x12b20a6c23102b6) (w 0xa4c4d6415b8226 0x261a118c1b104a6 0x236429142378476 0xb040f182ee848f)) (q (w 0xa4c13c853b059e 0x9462a485ad052a 0x256212fc7ad0e31 0xac429084bb01c6) (w 0x99e168881684c7 0x211a136c97307a9 0xb061f8826f87a6 0x113411087970bd1)))))))))) (q (q (q (q (w 0x94c2a142d58ae6 0xb6e27c88bc85af 0x277a16fc75f07e1 0x50c35142eb8736) (w 0x48c22b42f38d0a 0x1c0c4ea4123818e 0xb82179c2f3027a 0xbcc30041f783ee)) (q (w 0x10c404d845e85c3 0xb844d8409b8066 0x48e09180f685c3 0x21f2179c70313cd) (w 0x5d41ca8375060e 0x1924217891b120a 0x1a8c38182f308b2 0x246c22c41758e0a))) (q (q (w 0x18c42e48174861f 0x192405886f682eb 0x1c14351817502ce 0x11541c4806282eb) (w 0x1bec31885470b92 0x192435182e1106a 0x1c448086f68627 0xeac37d431785c2)) (q (w 0x1bda18bc6a3062e 0xc5c37e833d111e 0x192435186310bce 0xc4c20a84310dfa) (w 0x5d60ba82f30e06 0x1daa179c6eb10f9 0x169c176431380de 0x170218bc2990a2e)))) (q (q (q (w 0x24a20a2c6cf028a 0x9d40db431b8566 0x8fc11d87cb111a 0xc8647b874a847f) (w 0x4aa198c29905d9 0xf0445643338c4e 0x644110822709d6 0x11d4239818f0316)) (q (w 0x1f1a1a6c2290eaa 0x84a1acc47508e6 0x1cbc2ec88ad0782 0x63c0c8818b06b2) (w 0x7b419188848427 0x107c36f83cd09de 0xcf44c484130822 0x1b4423a8467127a))) (q (q (w 0x62c0c789b70e42 0x84c3aa875d0322 0x1fa43f885f10bde 0x168c31b880b0b06) (w 0x93c318854701fa 0x188c0e680250dea 0x1cec38a811305a6 0x62c0c789c3125e)) (w 0x1ed8322 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(17,8486322025807343886504),(18,114),(19,1117019163707097185),(21,72845455409661261185933454),(23,1558357078010716186),(26,16617317566372270724842119358006419473),(28,15101198369),(34,1121528813870096564),(36,8117414157133615890578),(39,4464621025925676662809),(44,9150666050926625734753),(46,544998783004925981),(49,100955857835763100998164497),(50,544755278406032920444406988938),(51,115462211027079),(57,113259361722383),(64,136354475212833),(67,114363102011527),(70,932345739992227975),(72,113259563843727),(75,15100739608),(76,1040432131049119801),(77,564568665895151981096003018889),(79,53199119357155448965939336),(81,1035941174060400774),(83,1085492868415037579),(88,62126366646289),(89,1116978477213294620),(91,1466515),(100,64078972100324597892792456),(108,14462490561363849658374),(119,4464548958985185861649),(122,55315034689386229911437448),(126,413),(127,409868250168680467),(129,8523229028602338467990),(131,931042135182645058132087799841),(140,8117378128336596975764),(141,1026944424327389391),(145,4624946511013085029141205778276488),(146,1040432681274695731),(149,14020966784795389943840),(153,4464630029826665177143),(155,1288047087694594070),(156,1288047087694594062),(157,1288047087694561294),(159,1085492869622636697),(160,10469466139),(162,67705601940171652054917151),(163,74962256293718160435437736),(165,123155504037921),(166,10201727009),(167,7600761145750876053526),(169,117269494288334069109948482),(171,10470162465),(172,15033663521),(173,1414180314733232159),(174,127008761110697),(175,6369444173129812637842476311650351),(176,15033565217),(186,123707273224246),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,127007485673606),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(196,131953543487632),(198,3959881760),(201,1282431700738410423162823065898940926821285894),(205,10847144912192706764806),(206,824254950418817166),(207,1121523315976298665),(208,824256599686324359),(209,8892371075658583056529),(210,824254950284402785),(212,1035923583082487958),(213,1035927981128999046),(215,1008854700411584542),(217,277330306866150144393750085666),(218,1013393482733314071),(219,75264524642111064458494120),(220,8486322025257252274310),(221,1121528264047435976),(222,3959816224),(224,9150666024535728586782),(225,896308694488260742),(227,522476934429868064),(228,127007485714570),(229,1121528813870252205),(231,7870322672225898957079418149060642),(233,1342097980676988938),(234,1819486138248028170),(235,131951865233456),(237,13208544363248182157350),(239,126458669940936),(244,4243165518150721036314),(246,15436914913),(248,1026919682966642856),(250,8892344041415361306654),(251,12685050033),(252,355810211233259546),(253,136349642866745),(254,927767363909312538),(255,15369207841),(259,33853944681719847845167138),(260,1085495068646301872),(261,8377647825138995449960361045000223),(264,71335109796399563205386415),(268,1072108970797892674968132771862),(280,6368961371981019515980956003868718),(283,132502896615590),(284,96218878451854),(286,62126433886240),(287,9187564043226448273583),(291,13208990254245236752422),(292,4464621025927287398432),(294,1115127104275570395223909618900013957127421958),(296,71952335094390630085134960507564015639),(299,1338782651207984607975840436797446),(300,555396320173131399113672140928788847935498),(301,101167352160403),(302,12081062034),(303,131951865233469),(305,16711606425),(307,32439351377949),(308,1711543786435682336),(309,1010189298781438891347935494169),(310,8855450581309045489808),(311,136904768643219),(313,7600707109152417374230),(323,936862535235518603),(324,828762946549137542),(325,55617339480852335115362330),(327,571983612963129055019895357466),(333,12765561280206010277919),(339,614054529363309102598229131288),(342,1121528813467541680),(346,136905372278937),(347,557121682735447201866181959711),(349,1035928528602734689),(350,91276150149420264703877134),(352,136904768143507),(356,32438948806682),(362,3549773284930045095102916887576602),(363,517946396499173398),(365,1711434386572673083),(367,12282282134),(368,12214255649),(373,2292159902540046377448017102250018),(377,132506990575817),(380,936862534161784971),(381,14499591248083033849922),(382,14832705692),(384,100617461899411),(388,777516413887801487880154890284),(389,63779392602162),(390,100957333674368742474727496),(391,1026944423991443613),(392,10470211617),(393,3800277003555106447377),(394,13490135175),(395,4464634540573118095392),(397,9187311809207695777850),(399,27808651527885493341773846),(400,8855446014477432381472),(404,25841274978329),(408,1441218405239021600),(409,15201558405512801247264),(410,123159127375905),(412,101167352135833),(413,12282200097),(415,2028466290842674116885172300431366),(416,53332421509152),(417,1486230763086635018),(418,1486237360156401674),(421,132505043869835),(422,125909181276207),(425,15033122849),(426,7707602885330361681725441530462274),(429,136905372598441),(436,13893034119),(440,1504246261309063238),(441,1504246261309063182),(442,1504246261309030414),(446,347),(454,1657386792259280973),(467,1026937277300465809),(475,96768768483467),(477,1425454),(478,508960090381312032),(479,1080981022584717469),(482,1008923428546789520),(484,1080987070167130256),(487,57491443542417847953778846112267059206),(488,100957481194278136622710854),(503,10469720097),(518,1558296054712647754),(519,1558361475721682970),(520,1558296054712582170),(521,1558295504352788506),(530,123314123386407213708361757),(532,4198949041531298524770264944992278),(533,15033663581),(536,1026944424931295389),(539,15369764897),(540,63778184716348),(541,1562782060006227994),(542,29319845686869884500394006),(543,10469744698),(544,10470228001),(545,1278013),(549,1589821252104241226),(551,1585320401323032608),(552,1010265461218782103974638534688),(557,4169432579004030124064),(561,53332488683552),(562,4464548965583128100895),(574,196819561537571),(577,463901001343385614),(579,127558852821199),(581,97019654687312215718232095),(582,10552186154348875866134),(586,8855473095458623422634),(587,2454431560583041301546289728946210),(588,136905372393641),(590,1049465170840174726),(591,13282160193960348811304),(592,297137347494716228791800496162),(594,1085494517749383337),(599,1080992019110232232),(600,9150670557827942711496),(608,7890565457472423925014783756255249),(609,62126165319697),(610,1819515829424324652),(613,12986944727088460570656),(614,1121530463741853896),(620,53332488618016),(622,3568255355678995814374085643310471410817900550),(624,1080977166776877137),(625,1049465170840576134),(630,63145347798261896322271409214503411743),(638,67133518578307852587661242631723483170),(641,299615645351229325294250188834),(642,679959),(645,1085463728604979342),(648,4464548965585208705056),(649,4237642503471852493875556038549682849250222114),(659,720662262310920328),(663,432),(664,14351864145614343323654),(665,114363102060679),(666,14499438098204019736582),(667,297135835857880420980431011864),(668,1080977166776803358),(669,14315123789751604543522),(670,14942159955973048975366),(671,15089733908562725388294),(672,15089887040847405711394),(673,30790016974870),(674,15503851727),(675,3514655),(676,3547451),(677,11585257889863274291250),(679,1121524415823536281),(683,6789217058629136621718),(685,3186971),(686,3416349),(687,3383583),(689,2547999),(690,2744607),(691,1117015865104793657),(692,3547423),(693,2271877479334687806636249575604240),(694,11807033199947459985440),(695,247605539200120032794440384522),(696,3219787),(699,14647165200672710262850),(700,30225064158939170161885194),(702,3350827),(703,1121528813869990061),(704,4026925088),(705,416),(706,3547439),(708,13960339591),(709,1396182408629731366),(710,126458669998286),(711,4243016879569929183254),(712,34758831188952601950732314),(713,17594266632214),(714,83571004620857),(715,3547447),(716,1121528264047362248),(717,3383611),(718,3416379),(719,4280058989255642660890),(720,80273610948638),(726,3547457),(727,3318091),(728,5534437603311664840718),(730,1035908187906162790),(732,15052993570294320398402),(733,11437499272096421175334),(735,1080944184179867760),(738,3383631),(739,3481935),(740,3514703),(745,3383643),(746,1292583126337929242),(747,15032860705),(750,1116972981198831736),(754,3514721),(755,3514715),(758,1022417732472496279),(759,3449191),(760,420),(761,335),(763,33853944681719847509622818),(764,14942313113000029519938),(765,27808651491856696322809878),(767,66524144861216),(769,74962256289213454383177761),(770,50583642456090),(771,6752310067930112245898),(772,124523824041332732282142752),(773,3416435),(774,3449203),(775,17594266599438),(776,2066251526631850164238),(777,13872496542763753201720),(779,114860719424482289627127837),(781,3449209),(782,8486326530506415587462),(784,66528171720760),(785,32989308600346),(788,66528171753532),(789,1441184320109936669),(790,10551803340134145040406),(792,428),(795,424),(796,8296332496021207130562548075782162),(797,75264524642039040540368928),(798,1666466566462398514),(802,75264524642039040540377120),(803,53332220182560),(809,8892344039765488967711),(816,684627416971264024),(817,1657386792259280913),(832,100617059246215),(833,1121523862846480534),(837,927827290380279867),(838,3959832618),(847,1712329),(861,136904768422005),(864,819735405792378934),(866,80273610948666),(869,80273610948698),(871,1008886590141939808),(875,1720343),(877,1842027227269890082),(879,544999334170386520),(880,136903493353653),(881,1666456668710273139),(882,116009685147786),(886,136351656902713),(887,13651113095329265180691),(888,3579078221850168655904),(890,32989308665882),(913,130875075059018910893596686),(915,7859263322892843270280),(943,116010759012502),(945,62126366777376),(949,463901001410535438),(950,252227419736555537),(952,3357573164581626568726),(953,9150621011627119288416),(954,114363102011531),(955,409860004838113311),(956,1080990368299081867),(957,10551947470165694996502),(958,1080957378722119729),(959,517946946456313882),(960,113813211979918),(961,113813212225681),(962,544997684231733304),(963,1008859099196284955),(964,1585320401054597151),(965,702593979610554382),(966,1292586425543950368),(967,1288115257482666006),(968,66527433523256),(969,10552465377525772836886),(970,30789479956497),(972,3481959),(973,127007485706379),(974,508960090113040416),(975,409860003831472150),(976,1026944424327372960),(977,297137347494716231541116469282),(978,11142297321521979711530),(979,10552240221733660123158),(982,1080949679992578107),(983,175932330164280),(984,13288808583),(985,10551947470165694996494),(987,10551893412126692392977),(988,8855364996965891448886),(991,113812742217867),(993,136905372786899),(994,2629947),(996,1044962122311065775),(997,136905372786872),(998,132506252337312),(999,8782530966338077492384473463119886),(1003,1121528812594897041),(1004,4280081524296276901920),(1007,66496823744058005491163275),(1008,127007553347786),(1009,3481903),(1010,123314123386405014953541657),(1011,1040432131183337622),(1012,3416445),(1013,14315123807345938333762),(1014,14295687315),(1015,34155733468823776454246414),(1016,3416411),(1017,114363102470286),(1018,9187564041576040202424),(1019,1558295504352436253),(1020,7674777888649368436870),(1021,14020228124089300516922),(1022,1044962120432017583),(1023,1040432130981970062),(1024,100616455241874),(1025,136129065463146919050731739747913897811974),(1026,13208413754460270542886),(1027,3357573164581626568718),(1028,16711983288),(1029,3481969),(1031,1040432681274703918),(1033,11806956639300933353504),(1034,522468138336845856),(1035,4026990624),(1036,1445699466153213966),(1037,1085492869623087313),(1038,1396146123604959254),(1039,136347294523422),(1041,828762946816860199),(1042,1666398390298755122),(1043,936862535235281035),(1045,11585073225236054728730),(1046,15200626076826045120544),(1047,936859236700323945),(1048,12322785372643577421855),(1049,13289054361),(1050,132506252443855),(1051,1080992019109970070),(1052,131951059410991),(1055,1414162721943052317),(1056,1026942225236975816),(1057,10551803340134145040398),(1058,9187577558973267345608),(1059,16712007892),(1061,100617260679225),(1062,9187564043223428407462),(1063,123708950913169),(1064,1695945),(1066,7248511035),(1067,53332421525578),(1068,1080987619922919581),(1069,1121528813870252208),(1070,62871780292669494613074056),(1073,8892357563210836279438),(1074,13577312604388730871887),(1075,12987052816778052313120),(1076,1013424829015400495),(1077,53332421574688),(1078,27506087995559712257204238),(1079,3758489632),(1080,126457931743432),(1081,1720455),(1082,10551749296938616569873),(1084,30789479899153),(1086,1736902),(1087,369),(1089,1892553),(1091,1085497266461343889),(1092,960756330244685100811729256480),(1093,66496823744058005826723980),(1094,136905574195431),(1096,355810211233259542),(1097,1711434386572542012),(1098,15503868111),(1099,66528171884636),(1100,10551893412126692425745),(1101,1035951623313670344),(1102,14295441555),(1104,131951865233441),(1105,1080964526017429616),(1106,15089945614031377539106),(1107,123615100291544634567647238),(1112,78617229123606),(1113,113808983597131),(1114,16712007901),(1116,1121528813870416093),(1117,136351656132665),(1119,131948911779867),(1120,33853944758281041510465570),(1121,2028436574840827119644608366379039),(1122,7416298266895443984529),(1123,16712081609),(1124,95662813470735),(1125,175925820325920),(1126,123709890822174),(1127,136904701304985),(1128,175925820260384),(1129,16711819465),(1130,12322780866295170981919),(1131,15033630753),(1133,175929981050912),(1134,1026944423521656977),(1135,14315123789751940145186),(1136,1026944424058880157),(1137,1441184319908610073),(1138,14905419600110645796898),(1139,819754099772031030),(1140,1085463728873414798),(1142,113812742463627),(1143,896312544523829383),(1144,136903359135890),(1145,131948912320545),(1146,15033147422),(1147,62126165450784),(1148,1040432681274704047),(1150,1040432681274695830),(1151,788210208669253766),(1152,409860003831472142),(1153,127008761307302),(1155,1360149213027319846),(1156,15369437304),(1157,123708950945937),(1158,15503843478),(1159,136904768413849),(1160,8117288054694178029595),(1161,8486326528305781686415),(1162,126450683093025),(1163,136351656124446),(1166,101167352111273),(1167,284755528844340787814806577166),(1168,355801964828901393),(1169,1121528812326477993),(1170,131951865233435),(1172,98967590600762),(1173,8412526042313250930856),(1174,4237277715955412646778460564567175162835099682),(1175,98967590600734),(1176,1116976276981891161),(1177,96218407903247),(1178,12987016787981838319633),(1179,856711332602670283501880361034),(1180,788210208870621214),(1181,32989040082969),(1183,9187559539074112348340),(1184,819738701105192983),(1185,13825064987),(1186,1085466478122246174),(1187,10403070095),(1188,1121528814205984944),(1189,1085492869623152852),(1190,1085492868750647441),(1191,1035944476689416392),(1192,6510321694),(1193,53330340937759),(1194,127555697836062),(1195,123150671282206),(1197,113648177664726846157553694),(1198,128108541395150),(1199,96768768655499),(1200,101167352152230),(1201,1085491219280551951),(1202,6789217058629136621704),(1203,1582191371073917348503010435743750),(1204,100617059221639),(1205,111612175630478),(1206,936862533691949198),(1207,1441218405171912736),(1208,16175112368),(1211,932341339932188702),(1212,1026944420635943057),(1213,14020070494802264154141),(1214,100615447625752),(1215,657601420891791393),(1216,12415631392),(1217,131951059410974),(1218,7600851288121161212048),(1220,1116991675178483829),(1221,124806650757288),(1224,1080977167783157775),(1225,136905573703833),(1226,1012654900665982928595003260938),(1227,101167352135827),(1228,113256207982670),(1231,11437499272096421175318),(1233,1026919682631098536),(1234,10469236763),(1235,1080917242319331386),(1237,8264825958691867410464),(1238,6368924221690545833409223779008552),(1239,136349642858526),(1241,100059182260251),(1249,2040037),(1250,131951059927073),(1251,12765556771658043711519),(1253,15052993577442286829634),(1255,62129386946608),(1256,117570471193471488694116358),(1257,1072086299601811589398001868817),(1258,1026944420837302417),(1261,117570471175457090184601610),(1262,29319808793396580555415574),(1264,30225580672271335360290833),(1265,1080987062314065952),(1267,125359426347153),(1268,132506251952273),(1271,123709823328401),(1272,1035883993348038688),(1273,136347495702621),(1274,11806461172968749006865),(1278,1121528812259319953),(1279,1116992772810154000),(1280,79171347521552),(1285,101167351930931),(1287,66498483964537087903039633),(1290,9150404814659709632569),(1293,113253590360079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a109c22112e1 0x24bc09e81ff13d2 0x7fe0c8818f0316 0x1f410681950911) (w 0x1cba1acc47308e2 0x18dc3f18359090e 0x7b43e483bb069a 0x62c2398471125e)) (q (w 0x16420f6c18f0322 0x1c5401282d30226 0x202450a434d8e76 0x63c0c581910522) (w 0x84c0ff85fe86b3 0x7fe4e1875d0e06 0x7b438183590699 0x184c24487508427))) (q (q (w 0xd6423984711312 0x6540c781910316 0x1d742f8861b0426 0x7b40ff87551386) (w 0xa4414541ed8d62 0x84e148890883ff 0x8840f684370379 0x25a2145c71512e2)) (q (w 0xd3602c80e781ce 0x1d1c23984710f92 0x10da1acc28b03da 0x24fc1ac435f83da) (w 0x1d8c46583bb0522 0x1d5438a80fd0b46 0x7b421b81910516 0x232c198821286b3)))) (q (q (q (w 0xb4c1ac870306be 0x84e38a80fd0b46 0x1d8a1acc41b03d1 0x1d540f683bb086e) (w 0x28520f6c7150516 0x165c13e82910a3e 0x63c0c584770a5e 0x11cc24481950322)) (q (w 0x1c0c129870308e2 0x11cc23881ed0f92 0x62e01282130e2a 0x1b3a0c7c22b0625) (w 0xa44478419192fe 0xeec4be864310f2 0x2e44bb82bb0d72 0xf241ea41ed8042))) (q (q (w 0x3bc35c84450f86 0x1f841c4864312fa 0x841dd85a100a2 0x3be05c897703da) (w 0x4f407e85a30665 0x7b622a841508ba 0x1a9c35784150a05 0x1e1420084550d3a)) (q (w 0x23344a542138d6a 0x84a053c18b014e 0x1a940f686b9135e 0x1514359897d01c6) (w 0xda42d080a70236 0x26ba053c18b0172 0x260c43782910a42 0x20d422a83b1029a))))) (q (q (q (q (w 0x38c05383e307c2 0x7b63cd84cc814f 0x26bc02742138106 0x3bc0f6404f8d72) (w 0x25f435a804f0426 0xf8c07188d70d5a 0xda42d080a705fe 0x112c227404f8172)) (q (w 0x4a433e841d03db 0xcf402580550712 0x3bc0b68387070a 0xda42d083eb0796) (w 0x29c46b86ad0172 0x1aac1f083e501c6 0x84c1d988268427 0x2e41b485a107d6))) (q (q (w 0xd242d0404f809e 0xe1a109c0b906d2 0x84c05386ad01de 0xe9c1c040a787d6) (w 0x13c10980a70106 0x2e41b483eb0b42 0x524307404f8316 0xe1c03480830cc2)) (q (w 0x38c1b480b90196 0x4f43d08160814f 0x29c065860f0316 0x183a077c069009e) (w 0x84e034804f0196 0x84c09e812902ad 0x13c053804d008e 0x11e07783e107ca)))) (q (q (q (w 0x85c14882210c21 0x23c0a6804d8512 0x1a402386e502f2 0x38c1b480b90196) (w 0x183a023c04f014e 0x11c1c340a780de 0x3be08985d4808f 0x5340538349001d)) (q (w 0x13c1b480e3008e 0x1dea053c0cb0172 0x193c32580ef81de 0x5b41f2811a8253) (w 0x269420a8937025e 0x62c1e58413081a 0x1b426e421386fa 0xbc409d81370542))) (q (q (w 0xb3c29785ad0ad2 0x1b2439c866d0e1e 0x53416582130e3e 0x1b40a6858080db) (w 0x88409483850096 0x23fc02b80550436 0x29c1dd80b906d2 0x11c19e80e3029a)) (q (w 0x12e06583cb009e 0x1b940bc804d011d 0x534025806900a2 0xda402780b90196) (w 0x228a025c04701c6 0x23fc1d983bb11ee 0x2e41b48291070a 0x32c33081491162)))))) (q (q (q (q (q (w 0x38c1b4804f0172 0x23dc38c404d8096 0x13340138320809f 0x1e6c1dd88d707c6) (w 0xec41d383b3075a 0x38c1b48385043e 0x12c04182850522 0x13402b818b009a)) (q (w 0xd240234027808e 0x2e41b480270512 0x1cdc0778710804f 0x183c0348386808f) (w 0x1360b187de8097 0x21ba013c3eb004d 0xec4434806f13fe 0x1944500844e80a3))) (q (q (w 0xe2419e81ec80ab 0x840148533070e 0x10f202bc41b0053 0x1a92036c047134a) (w 0x1b4351865d0b1e 0x4740b680650856 0xc0a583cb0196 0x19605c833d01d2)) (q (w 0x1ab435589510051 0xe1c1c480648053 0x9c07480210b12 0xf841f283030172) (w 0x1961f5802510fa 0x159c22789f513e5 0x1b60c582910fea 0x1afc37c80350dfd)))) (q (q (q (w 0x89c308806d0e02 0xe242af85a30bbe 0x80403787f90276 0x157c1c485df00aa) (w 0xd6100848d0ff2 0x1b3c362841b0851 0xc0c01a83bb11da 0xd24025403590fa)) (q (w 0xe1201ac0350d96 0x21f401a83c91162 0xdfc1c48340806b 0x1ab435585a10692) (w 0x1940708161006a 0xfac05c80270196 0x106c18f86c4806b 0x3842d086cf0d96))) (q (q (w 0x12e05c83cb0196 0x1ce433688030e1d 0x15c213871f0d92 0x32c2c984d90c8e) (w 0xe2406580470022 0xe1c19e8035010e 0x3a401483eb0042 0xf2c05c80270096)) (q (w 0xa6c165843a8053 0x1b14024811304a6 0x1b3c36581450836 0xf941e580e10b42) (w 0xf8401482e1027a 0x9c01283eb10fa 0x1efc01488d70172 0x3a014c3eb006a))))) (q (q (q (q (w 0x1b042df85b5031e 0x21b4362400f8b42 0x1b2c19e845d027a 0x1a41f583cb06fe) (w 0x2e401480210b42 0xe8c1bd8494806b 0x5e40c18035075e 0xa405c80210392)) (q (w 0x285409e82188043 0x133422c852f0776 0x6140be86c1001e 0x16840bc81810306) (w 0xec401380b90196 0xe1c1d48841075e 0xa41c2811b07c6 0x3e0c583eb0042))) (q (q (w 0x240a01ac96b070d 0x5342b640478972 0x3f42d183b110d2 0xd41dd8047108a) (w 0xebc1f1800f01c2 0xe141c383a90236 0xfac01386e50042 0x183a007c18b0052)) (q (w 0xec41dd81c100a2 0xf8422c813d075e 0x32c143818b0236 0xa4013800f07d6) (w 0x3c1f582868043 0x23c40798458806b 0x8401a811b07c2 0x3c00180e90052)))) (q (q (q (w 0x23b40c580b9004e 0x2092001c3eb001e 0x62c470400f84a6 0x9e0c589e68043) (w 0xc12014c30307a9 0x62c40d40358316 0x360c5800c808f 0x22e2003c18b000d)) (q (w 0x62c495404b8316 0x1560c5897880a3 0x10c202bc18b1345 0x62c43140658316) (w 0x1be0c5894c80db 0x1fd2005c18b0015 0x62c09f40838316 0x29e0c581f0811f))) (q (q (w 0x237205cc18b074d 0x62c4ea40e98316 0x3ce0c581b681df 0x48a04dc18b0135) (w 0x62c187411b8316 0x48e0c5823e823b 0x21ba094c98305dd 0xc486413f84f6)) (q (w 0x8c44684145912a 0x271a0a5c2d31196 0x15ba0b6c2f705ea 0xdf40b6417983ca) (w 0x5b6353870b0e3e 0x15a417889330275 0x44409c417d8b5a 0x3344ca411180ee))))))) (q (q (q (q (q (q (w 0x9c0a6418182da 0x61646b81838882 0xfc2043c3b3010d 0x8a0c5c43307c2) (w 0x5543154023830e 0x4fc38087ce82ab 0x224403e820d02de 0x5b431b87e30a5e)) (q (w 0x9ac1948540827f 0x7fc40b418782da 0x6de1e28846831f 0x70613f8563026d) (w 0x1d2a0e4c3cb10ad 0x1ad44e2815100aa 0x7962f9883080ab 0x59429381c501f1))) (q (q (w 0x14f426241c58182 0x541a8804103de 0x1044090852d015e 0x15743f481370fee) (w 0x168c2d2855f0ba6 0x210a020c16d0842 0x75c3118547040a 0x1a5c38c86b50c62)) (q (w 0x19da090c8a104be 0x46a0ebc0550292 0x59408e409b8136 0xdc19b845c8237) (w 0xe8201bc527038a 0x276c2e5811100d6 0x5b420b81530aee 0x60b68000823b)))) (q (q (q (w 0x14fa0e2c16d0a79 0x5b43f541ed82da 0x7c60b685b883df 0x14c20ffc16d05f5) (w 0x5b429a420d82da 0x8660b686388427 0x125a10dc16d114d 0x5b42fc422b82da)) (q (w 0x97e0b689ca847f 0x276a12cc16d04b1 0x5b44e8426b82da 0x9fe0b6842484fb) (w 0xd52142c16d1259 0x5b43e7428782da 0xa2e0b687e48513 0x82a14dc16d0a05))) (q (q (w 0x5b4126420b82da 0xa860b688c2849b 0x259a17ac16d0a6d 0x5b417542f782da) (w 0xbee0b6845085d7 0x144a182c16d13c1 0x5b44e9430f82da 0xc7e0b684dc8627)) (q (w 0x95a0c9c16d0325 0x5b4260425782da 0x54e0b681528643 0xbba0b6c55f0271) (w 0x161409c82bd857a 0x18c429785470b5a 0xcce08286228653 0x1604176823513fd))))) (q (q (q (q (w 0x213219bc52f0b5a 0x2142854351834e 0x4864928120810b 0xb0e16180430589) (w 0x75e35a81d71141 0x3e2162c03f0af1 0x3ca1aac0e30562 0xad644682b50a12)) (q (w 0xd7e20d878d0f65 0x1824148848f12a9 0xdbe07e886f139e 0xdde3e582751119) (w 0xcc2081c10311f9 0x145a1bcc82b0f8a 0xd3c26c437b8366 0x18c42e4838b06e6))) (q (q (w 0x1e7c03d825686fb 0x18c42a381110c1e 0x91612284a484af 0xdfe09c807b079d) (w 0x4762c98139023a 0x5c191820d02a5 0x434204837106e6 0x84c06c40178222)) (q (w 0xe3c1c8811c81b3 0x18c42f385470716 0xb3c0d6856a823b 0xcc42ff858b059a) (w 0x6b6038890082a7 0x2021b8c2890a5d 0x108405943818c52 0x1921ccc50d0c52)))) (q (q (q (w 0x2cc34b439d8d3e 0x32439383f08167 0x42ac80d68193 0x35e48a87488003) (w 0x7600f801d07e5 0x87410f81bf014d 0x1941ea8066803f 0x3dc00280c708b2)) (q (w 0x7409e818301c2 0x4f40c180e10192 0xd2033c01d000a 0x1418a88730052) (w 0x4f407080f7018e 0x19c0ac88d7003a 0x137c183882e803b 0x2a4034822106ea))) (q (q (w 0x3140fb40298142 0x19e02d804d025a 0x1162053c2d30efd 0x159441840c5873a) (w 0x38601384408193 0x1a9207bc1410efd 0xb8407b86870286 0x9c01284430676)) (q (w 0x1dfc17282d6825b 0x55c09e80c48283 0x222c1ea40c5825a 0x4b6181836106ca) (w 0x1fb4063804d0321 0x4f409680350316 0x38c0b08159003a 0x79447a418391ae)))))) (q (q (q (q (q (w 0xeec3e180810c52 0x14c18187ff0786 0x2f40c883d5128e 0xe2416980250306) (w 0xc7418383350bae 0xfc4062832f003a 0x14e06288d701c6 0x175c01282d30265)) (q (w 0xad2099c2e106a6 0xd8c01a83c30992 0x1240fb89488307 0x147406383bf04ea) (w 0x4f44238523116a 0x62e062815911ae 0x1544e782e905ad 0x940c5848f0946))) (q (q (w 0x60c1c480cb01ba 0x14c17081330102 0xcbc00e831d0bae 0x15606288d702b2) (w 0xc0c09680bd07a9 0x1541f887c30786 0x235c09e81330102 0xcbc00e831d02b2)) (q (w 0x502029c0c500a6 0xfb406583e11222 0x31c012813d07e6 0x154029887c80ab) (w 0x56400e819100b6 0x20cc17085d702c2 0x15606288d700a6 0x14c02a80dd07e5)))) (q (q (q (w 0xa6a029c0c511ae 0x12443c8844707f6 0x1abc0408059122e 0x35c47981510d3a) (w 0x10e427b84cc80ab 0xd4c00e805505a6 0xd541704055828a 0x4f416980250efe)) (q (w 0x235c0898159018e 0x100c1918804818b 0x229410a85d1032a 0x188c3c88265039a) (w 0x88417382e90dea 0xeec26f81070112 0x31404086030ee6 0x17c42fe86190bde))) (q (q (w 0x1ab43a5811301fa 0x35c02a86cd0e8a 0xeb405c83d7028a 0x175c1a980eb0766) (w 0x14c1c488d702c2 0x53408d815680ab 0x14e02980550762 0x55c22f885100c9)) (q (w 0x2ca02ac13d02c2 0x233403280250286 0x4f422f87cd10a2 0xce42b3406580a6) (w 0x2241dd40c58522 0x12c425b88e8820f 0x2244b6411b8112 0x20140ca805300aa))))) (q (q (q (q (w 0xe14183811b03ae 0x17c42f780890706 0x35c040805300aa 0x2dc30e411b80ca) (w 0x65c2dd8024816f 0x2dc07c82e10522 0x7409e80dd0182 0x1dd40c8412d8776)) (q (w 0x165c08d812d0267 0x14c02a801d0a5e 0x19406b85d702b2 0x217429381908237) (w 0x1940ac811b0066 0x14c02a801d027a 0x19407088d680cb 0xe202ac05300aa))) (q (q (w 0xbfc179403980a6 0x112401440658962 0x64412e805b018a 0x4f4019852712ca) (w 0x5840ac8053003a 0x3c17040298522 0xc7443888330796 0x75c36f86130052)) (q (w 0x614029801d00ca 0x18c42e486190bfa 0x12fc27c85830c16 0x35c07e862705b6) (w 0x175c0408055066a 0x15040f8400f8072 0x2844a380668053 0x3c01240558152)))) (q (q (q (w 0x1f5c159800c801f 0x374060889d01f2 0x19e284899280cb 0x6ec4fe80650265) (w 0x5840ac801d10a2 0x19609e845d11ae 0x38c14882d705c1 0x138c05185230196)) (q (w 0x1634019887d0a4e 0x74012806503be 0x117446b816102b2 0x25742914033827a) (w 0xb8416b829111e2 0x7405180cb01c6 0xfc4462894e80cb 0x19406e80c1113a))) (q (q (w 0x19646b816102b2 0xfc401a80bd141d 0x28606e80c1113a 0x7403288510266) (w 0xcc46b816102b2 0x3c09e845d0bae 0x251c052400f80a6 0x16c024804d03ee)) (q (w 0x3e00780248067 0xb0202ac05b00a9 0x1f9c15c84bd0902 0x7dc0f980a50126) (w 0x2fc0938271001a 0xfcc07c8031017a 0x7409e852707e2 0x374004800f00a6)))))))) (q (q (q (q (q (q (q (w 0xd9c1ae81450182 0x3c44e803500c2 0xc63bf82e08013 0x4f446280090141) (w 0x582004c0c101ba 0x7409e8009006e 0x2606e831101ba 0xe0445a854f0061)) (q (w 0xb4c20a83530226 0xe400780250bae 0x8a411985788063 0x273c34681e70a02) (w 0xb8412988550872 0x105445a848f0a9e 0x23cc29c86af05a6 0x1ab431480810096))) (q (q (w 0xd4c2eb82d30062 0x7400481910076 0x3c0a28025082a 0x31c1ea40318072) (w 0xb2c065813107e2 0xde09e877f0282 0xf5402a80f107e1 0xdc080804d018e)) (q (w 0x14c09e88cf05c2 0x240c8805b0bae 0xc40b08159003a 0x2007c00f0072) (w 0x44c08a816f0032 0xa6401b858b133e 0x175c07582e104a6 0x240c8805b0076)))) (q (q (q (w 0xc40b08159003a 0xe41a9852f0b2e 0x12413880328003 0xfc41ea80c701f2) (w 0x564029813d01c6 0x2401c819102c2 0x202004c031003a 0x2401c800f0002)) (q (w 0x2612083ba8003 0x60c280010049 0x1812007c22906e1 0x86a00ec5930a0a) (w 0xc1c123403180f6 0xc14083ed0522 0x8ec1dd40038196 0xde49183ba8067))) (q (q (w 0x8c201cc7870e6d 0xacc2ab403b85c6 0x14e0ae8146809b 0x1c6435a81ad0ca9) (w 0x2c438740558e7e 0x52a02dc6ab0c9e 0x160c2ce80fd0b46 0x83a032c76300c3)) (q (w 0x23f2040c17102de 0x23d41de401f803e 0x29615888f88127 0x7e0d38103003d) (w 0x2a626c836d0821 0x7a05ec2a502a9 0x164c09c80cb00d2 0xb7a05fc6310a8e))))) (q (q (q (q (w 0x1c7420d89ab01c6 0x2fc01c81a70226 0x232c1108098818b 0x16b4062870f037a) (w 0xb741bd40998a5e 0x13e446d886f10ce 0x1b0c45d871d0662 0x179401c81131366)) (q (w 0x186429785ad0c62 0x106c05440c581fa 0x2a631885470272 0x1c443a7896f0dfd) (w 0x133c23c80c50152 0x14bc2d685830fe2 0xe4c03140c58132 0x1d0c37e825302a6))) (q (q (w 0x1b2439c87370e1e 0x151c2678099018a 0x165c2d686310b92 0x26600082010a5e) (w 0x1b6c062c3f503e1 0x89420d886b0a22 0x1c7426588670512 0x7e43d980390e26)) (q (w 0x20431885e50a8e 0x161404c83bb00fa 0x66a063c0010a5e 0x127c27d82cd062e) (w 0x17d40f888df0aea 0x640f6820d0426 0x6c46a4019844a 0x13f42d781c5068a)))) (q (q (q (w 0x88c00c820f057e 0xaf4087810b044a 0x219c1be81f90f26 0x1cdc1a9870f0e86) (w 0x1f404080c70e72 0x16b42c280990776 0x182c2a385c90bca 0x11e42c186310a5e)) (q (w 0x66012836b099e 0x145c16e84010365 0x7ec40b886f0c42 0x3f430c86c30cce) (w 0x1fea00dc71d09f2 0x236c00d808f0886 0x14bc2c185ad0fd2 0x6426784790e3a))) (q (q (w 0x1c24169882a8037 0x5d404781b48133 0x95415280d8818f 0x152c07b881702e6) (w 0x1dc3cf80c70886 0x160c2ce890100f6 0x16741dd801f0132 0x160c0fc80cb00d2)) (q (w 0x6c089879f1202 0xa3a00dc0010032 0x6c01240998196 0x1ebc04789408037) (w 0x1bf412982990a86 0x31e29785ad0e1e 0x269404785951195 0x14bc2d6870f017e)))))) (q (q (q (q (q (w 0xf040b3845c81af 0x1f4182878b0c9e 0x1ce436480d70776 0x23c33640d78e1e) (w 0x31a070c3ef0292 0x1d0c01280e101ae 0x200200cc0190036 0xa44092401b8122)) (q (w 0x15842ce877102b6 0xb4c1bc40918ef6 0xb4c04c8090818f 0x7f41dd40918226) (w 0x51400c8943017e 0x1cd44b786fa8133 0x14bc2d681450e1a 0xeea00cc0190132))) (q (q (w 0x400c40998122 0xeec00b80be8033 0x92426c85470b92 0x1c641c8879d0c62) (w 0x1b0c386871d0e22 0xeea00bc70f0e26 0x17b43ff40d7817e 0x7e406b40e1803e)) (q (w 0x38c0d382de81d7 0x1e7412489310776 0x1d0c39f87370722 0x44c0fe40f18e52) (w 0x26641de40998132 0x26407840f98e62 0xd0200bc019002e 0x1c3438887190722)))) (q (q (q (w 0x8cc135853a8133 0x1e7c16782cd007e 0x1bd416482a11202 0x1b74384876704a6) (w 0x122078c1130eb6 0x220c05083d507ca 0x2a2024c16307e2 0x28608986310bce)) (q (w 0x2a639a80c70df5 0x5c04c81130142 0x8cc12641038032 0x35448085ff00ee) (w 0x94c1bc81c1059e 0x1b343a2874f0e96 0x40c39586ff0ace 0x5c00c80990226))) (q (q (w 0x32c16580488133 0x205c3d7864f082a 0x8d426c89310a86 0x1e7412982990b5a) (w 0x1bf429785ff0722 0x1c3c3a1873f0e6e 0x6400b80990e52 0xcb42058192802f)) (q (w 0x1edc33183730026 0x1c411a8395012a 0x4e08680fd0bfa 0xeec279846100a5) (w 0x43413b889104ae 0x1b8c3f3404981d6 0x4d400783bb00a6 0x13e446d80490196))))) (q (q (q (q (w 0x160c2d6860b01d6 0x1c3438e87190a5e 0x12600c87130d86 0x1ca029c11301d5) (w 0x2fc1dd8095804e 0x24042d688130d16 0x14c39881130a5e 0x12600b80190092)) (q (w 0xc3444b84090b25 0x126c26b84d304d6 0x1b6c28b853b0b7a 0x186408884f905b2) (w 0x151c2e4822f0466 0x18c42ff80fd102e 0x1c7437b88bb0e32 0x14e38986c30e1a))) (q (q (w 0x14c08980c70e09 0x26623c80190092 0xb4c3bf81750731 0x14c08980f10132) (w 0x11e400c80170092 0x12402981130152 0x204a00bc01908f2 0x16b439f870f05a6)) (q (w 0x25bc37e40498a5e 0x1d0c29785ad0092 0x51400c80170e1e 0x136a00bc0250002) (w 0x7a00cc46b08da 0x113a00dc1a70036 0xbea00fc38b084e 0x7c14e85410516)))) (q (q (q (w 0x74c0e2857a8093 0x15a42e4806280a7 0x2661c9852f0c62 0x164c05784fb0ddd) (w 0x150413e820d03e2 0x1d4167860b0a76 0xa8c1cb839b00f2 0x3c11e8583053e)) (q (w 0x922054c8f70492 0x1ec12640af8722 0x183c117823300ee 0x27bc37640bf8542) (w 0x1c141688337102e 0x1cc2075c1750d0a 0x2a639686c70152 0x3c6235846d10c9))) (q (q (w 0xeec03e82290511 0x45606a813a8207 0x46e0b789070da9 0xc630780310b25) (w 0x1d9c092c07d001d 0x4b63ad86dd0e6a 0x1b0c38c8a1b001d 0x2540a741318e26)) (q (w 0x25631885470276 0xaf4040827d11bd 0xb4419940818272 0x5061b482ba8267) (w 0x2be4a180af117d 0x2a605781f90151 0xfc43af819503b5 0x15342b88342815f))))))) (q (q (q (q (q (q (w 0x1fe17b807f01fe 0x44c13e87390a75 0x9f403b813881ff 0x205c166853b04d6) (w 0xec117823301aa 0xd3438482a1017e 0x1d6c39a812d0776 0x151c3b3871d0dba)) (q (w 0xee29785490c62 0x14ac29482a31181 0xb4c46581bd11b6 0x1c44366874f09f2) (w 0x27cc08981e8825b 0x50e38e82d30e86 0x21ac1fa83fb050d 0x3f4313841b0682))) (q (q (w 0x51e38984f90e1e 0x109c0f586c90bed 0x119429484390546 0xb4c0de88cb11b6) (w 0x3f431385a309f2 0x189c0968143028e 0x4b626780fd0b46 0x174c3f484ed02b5)) (q (w 0xb4c2d185a50b36 0x236c15185788287 0x2054380803f03c6 0x1f64063859f0286) (w 0x13e4089841b123e 0x145a063c77705a6 0x189c1fa83fb061e 0x3f436f85fd0c32)))) (q (q (q (w 0x1c6438b849109f2 0x51e38986c30e3a 0x88401d808d00b1 0x1940de83bb0e12) (w 0xee3ad87670ec6 0xd341b480a90775 0x1bf202cc0170576 0x31c39c873f00ca)) (q (w 0x51c00b803b00b2 0x19ba01dc12d002e 0xa7c15289ad1416 0x1bfc2a482330522) (w 0xc5c29781bd102e 0x278c27c849105a6 0x1d143a787490e96 0x5c096803b0e22))) (q (q (w 0x16612589968077 0x19634a808f0ce9 0xc7c0e2806b0271 0x15ac19080cf019a) (w 0x210a035c17f0a76 0x18c42a38133058a 0x5412a8052811b 0x5c410281e3007e)) (q (w 0x4cc3168843107e 0x14bc2a486310a8e 0xb1c0f1806a80a7 0x18c42a381130eee) (w 0x6c4169852f0a92 0x168c47188cb037a 0x19ec3a180a981fa 0x6f4029869b011e))))) (q (q (q (q (w 0x133c3ad86dd0e3a 0x225c1a78372818f 0xe2438684bf00e2 0x13a410484e50c96) (w 0xfe4247822b004e 0x145c22182dd0442 0x199c40b886f0c42 0x172430c803b03f6)) (q (w 0x168c46d84f90c62 0x5c38b86c301fa 0xa8c216820680e3 0x205c2c086290a52) (w 0x1c404784430d0e 0x13e431384cf0d86 0x168c01d80c711b6 0x123c23e407181fa))) (q (q (w 0xd5c03284e50bee 0x14c15284bf03d6 0x18a429482210362 0x1c416981bd1196) (w 0x17bc06384f911b6 0x3f42f885a30c4e 0x19601d84cf002e 0x1aa038c4bf038d)) (q (w 0x26b2035c1b1053a 0x1c743ad829d00b2 0xa440d8852f0a92 0x8841db85dd102e) (w 0x244202cc3bb01ce 0x9a404d86f5082a 0xa9c06d80c1049e 0xedc2ee80590cf6)))) (q (q (q (w 0x2cc384816701ce 0xeec3ad805300c2 0x168c05886590ec6 0x6c411080fd0c4e) (w 0x6f411782d3102e 0x209202cc7670e3a 0xc1c1e588051046 0x7ec071883307e2)) (q (w 0x183428b82911176 0x17c424886190bde 0x13e438b871901fa 0x1d8c50589ac8137) (w 0x2c436a85f68163 0x152402980b302ea 0xa6414881b10a5e 0xd5c2368817053e))) (q (q (w 0x189c29481eb0c52 0x16427c82d301fa 0x205c1528097037a 0xec02c809b05a6) (w 0xd200bc01700ca 0x93201dc0b90fe6 0xa8403b8233045e 0x196065813680b3)) (q (w 0x63a00bc0170049 0x106c00e409b85a6 0x11bc2368528803b 0x168c020816c8163) (w 0x1b0c221868705da 0x277445985fa8083 0x400b40b38836 0x2e625181b6802f)))))) (q (q (q (q (q (w 0x88443782910a45 0x5c25180b910b6 0x9141bb80f28173 0x27409740c18396) (w 0x1e3c02281010232 0x32c13a83e90b26 0x1f0c1f887cb111a 0x12c03786310a8e)) (q (w 0x5c05c80c1002e 0x1b543a9811c808b 0x1be27088bf0e62 0x2fc480801500b1) (w 0x1cac39b874b0dfe 0x5638886cd0e8a 0x3c202cc1d900ad 0x232448f409d90fe))) (q (q (w 0xe4438c82d30122 0xb4c0a188128173 0x306398870d1332 0xeea05cc4e10172) (w 0xb4c04888130916 0x1c4439587370e96 0x2941458666818f 0x137c1c68221114a)) (q (w 0xbc2052c6c30e26 0x1e8c25080cd8466 0x11e428680a50656 0x29640982dd0d86) (w 0x23e410b82ab00b1 0x123c25384df0442 0x1a43f74059834e 0x1f243fe830701c2)))) (q (q (q (w 0x9a408180a500b2 0x17842d6880b0fd2 0x106c22785e90bc6 0x1c4c361870f0e32) (w 0xd7c04888c880b3 0x8a437840a58e7e 0x4ea048c0910776 0x43c10d818100f6)) (q (w 0x33c032828e819f 0x1b24467866d0516 0xc9412f40658e72 0x8a4105883108b6) (w 0x113c00f80650776 0x157c2e285e50f12 0xb4c40985a30b56 0x29404886c90e72))) (q (q (w 0x304394405980b2 0x16606380b900b2 0x1524386825302b5 0x1384037852f0722) (w 0x29c38240658f72 0x1c3a037c8bf0e32 0x174c20740918682 0x113c06585df07e2)) (q (w 0x296089841b13ba 0x8bc06a829301fd 0xa8405f88170466 0x29436486fd0efe) (w 0x276048809d05a6 0x24404e80a50e51 0x54032c06500de 0x56022801700b2))))) (q (q (q (q (w 0xf42022c9a70e19 0x15c40ff80598646 0x11405080f8813b 0xa5406640a189c2) (w 0x1ee03d8114814b 0x92050c0a10681 0x72443840a7802a 0x2e61a0860f06da)) (q (w 0xc741eb8011067d 0x21c41f985b1129e 0x43405c80cb026a 0x179c1c7837f118e) (w 0x106c31883410a8e 0x2e638986c30e1a 0xd6205fc2ab04b5 0x5c05c811305a6))) (q (q (w 0x19b2060c0a7004a 0x133c100806b04c6 0x1ae39c86c90e1e 0x784365825b00a1) (w 0x247403580e7076e 0x1272028c2910442 0x19b406c890f0022 0x43c08580cb0092)) (q (w 0xeec0fc88910446 0x9dc04c864f00a2 0x177c39487390d92 0x6f40d886310a8e) (w 0x3f42d1870f1196 0x4606080a7002e 0x282028c1130039 0x864018406b8022)))) (q (q (q (w 0x12420282590646 0x8bc2e7810f0216 0x7c04e818f0466 0x143416981bd1196) (w 0x13641ed87390d92 0x168c31885c90c8e 0x1ca439f80fd0bbe 0x1ac387873d09c2)) (q (w 0x460088017014e 0x2e11c819d0015 0x4401c809b0e21 0x7e05c870e8023) (w 0x232c03e82930101 0x1ca437e806100f6 0x151c07e85a30e72 0x14429785850c62))) (q (q (w 0x114048401f803e 0x5c00f80648063 0x7e0128011014e 0x1dc13582511195) (w 0x14bc3cf89010b46 0x1cdc01c86ff01fa 0x1c4436687450e56 0x1f2a008c011003e)) (q (w 0x247200fc8cb0522 0x1c44a44045855e 0x48c169829109ee 0x7a024c7cb111a) (w 0x6e200fc0fd0b46 0xaa028c38711de 0xe0a015c3b30112 0x1a41d986fd005e))))))))) (q (q (q (q (q (q (q (w 0x21d409c86fb0c92 0x151c2f389b303f2 0x7140ea402f8c62 0x120c3b5804303c6) (w 0x10e06980d5026a 0x7e2032c42103d1 0x1ae37d8685020a 0x1c3c32589350e31)) (q (w 0x1de0ee83ba80e3 0xeea03dc1d90775 0x8741dd407d842e 0x2260d383ba8103) (w 0xeea045c08b0775 0xbe41dd40998f06 0x28647f83ba813b 0xeea053c2011225))) (q (q (w 0x25dc1dd40b992be 0x31e3e483ba8183 0xeea066c2110775 0x67c1dd40cf8ef2) (w 0x35630383ba81a7 0xeea036c06d0775 0x1a041dd40d99272 0x38610081a881b7)) (q (w 0xeea078c2370775 0xb541dd40f9834a 0x40609183ba81ff 0xeea081c17d0775) (w 0xd441dd40238046 0x21604283ba8217 0xeea05bc201016d 0xac1dd40e781ce)))) (q (q (q (w 0x6e00d83ba8057 0xeea005c00b0775 0x26141dd4045808a 0x14602883ba821b) (w 0x205a024c0490775 0x1a9448b82d30002 0x2572087c01704ee 0x44e29185210c7a)) (q (w 0x1dac3d2803f02f1 0x13ca01fc6c30e2e 0xfa08ac46f08d2 0x8a411e80a50526) (w 0x168c3898719009e 0xfe297858501fa 0xbaa027c2910225 0x41c048803b07ae))) (q (q (w 0x130c16c864b0132 0x1c4c361895310de 0xe7c1cb807e814b 0x164c01e80910e1e) (w 0x1b0c13d81990c1e 0x1aea01ec36b0e2e 0xf2c23f830b091e 0x32c1f983f1060e)) (q (w 0x17bc29785970506 0xf5c17a407f8be2 0xe5c04c803b10d6 0x244038870f0736) (w 0x1fc13c860f00d2 0x2941488297007a 0x1c4c28686a50022 0x43c31885e50e22))))) (q (q (q (q (w 0x18201dc7190e2e 0x94c2f8860d022a 0x1ad201dc03b007b 0x18613b876300de) (w 0x1d8c35a403f807e 0x401f803a80df 0x59414b80968077 0x32c32587a70986)) (q (w 0x116422a83f10762 0x13342cc81bb07c6 0x1c64318854710a2 0x1fe087803b0e1e) (w 0x117422c88d30375 0x8d40b4864a8133 0x110c49d85810cce 0x1c3404c80a5856e))) (q (q (w 0xec38c86a500fe 0xfc000803d021e 0x24c356403b8002 0x1d8c3bb873e807f) (w 0x24e03786a480ff 0x13201dc03b0049 0x344081404d81ba 0x58c0e14099852e)) (q (w 0x374026887d01f6 0x264333889d0566 0x3c436289290186 0x26942c481ab013a) (w 0xdc387852f003a 0x9dc35280910712 0x13601d810f0e22 0xf4c03487810069)))) (q (q (q (w 0x10c1f886c50c1e 0x214400e8003010e 0x17c42f7852f0b2e 0xd2c38b81970d86) (w 0x192c087803b0e1e 0x1c44352804d0626 0xe29786c30e26 0x10e419384ff0509)) (q (w 0x1ab44a8895710d6 0x47c2ad826b022e 0x5c4141853b015a 0xa4c3bf80f70586) (w 0x1a340cb8223044a 0x27c40de88cb05a6 0xc1298115007a 0x165c07e86270b46))) (q (q (w 0x17c4306852f0a92 0x168c20d812a8007 0x9200ec0fd0c4e 0xc643d840038006) (w 0x22c03b80508087 0x334273404d8692 0x14626383a5068e 0x1b3c1698069123d)) (q (w 0x10c05085a10d96 0xcc0114043913a 0xae004802a8047 0x1c3a001c0010005) (w 0x702019c9a50082 0xa4401982530dae 0x26941f383e10a42 0x231c4668021006a)))))) (q (q (q (q (q (w 0x117409e8835099e 0xec00183af00a2 0x199a010c025021e 0x165c42781b5103a) (w 0x65c182852f0c96 0x1b0c38987170d4a 0x9ac07486428067 0x73c14180f7055a)) (q (w 0x5c40e882030162 0xb4c110822702be 0x189c2c285970a92 0x3f429781bd0d1a) (w 0xec001803304a6 0x940008021021e 0x8600886a48007 0x1ab400ec01d0d55))) (q (q (w 0x43c00180210022 0x10602788ca8067 0x1a92019c0010065 0xe241e0864b00c6) (w 0x13e38688c71136 0x15a401980030076 0x43c31885c90a5e 0x3f42d180408067)) (q (w 0xcc12985f10c1a 0x40128003021e 0x52019c1450007 0x8200ac003028a) (w 0xc4388403b8bae 0x40198031807a 0x18400a86a48083 0x10602080158002)))) (q (q (q (w 0x401e80330075 0x1f2c18d86668077 0xb741c4818706b6 0x106c32284d905b2) (w 0x1c4c388870f0e1a 0xc019801f0d86 0x401d8041021e 0x170c02c81f08077)) (q (w 0xcc00a80308083 0x15fc12181b6802b 0xcc00a84a30396 0x401d8003021e) (w 0x4e0098920802b 0x10fc3c7826b1111 0x4c32580ef0886 0x189c2b485c90222))) (q (q (w 0x18c405285a30aa2 0x1c3435280fd0a5e 0x1b0c38987190e1e 0xcc00a800308f2) (w 0x4a018c03d0027 0x34a009c03100c2 0x15fc4a480f3096a 0x89c09f40318202)) (q (w 0x1c34352864b0062 0xf040198277003e 0x1f2c13a88b508aa 0x43c00a888d0946) (w 0x9400080030026 0x4e00b881e8007 0x46a00ac2d30251 0xfc352401f82e2))))) (q (q (q (q (w 0x106c1de40318d6a 0x1bdc38286ff0dfa 0x5c01840338006 0x41c05f800a8077) (w 0x177c1b480710d8a 0x1df4437403d81fa 0x2c006829100f6 0x28407286830a46)) (q (w 0x16c39f400d86d2 0xfe03481071202 0x33c42884af0019 0x114018803d007e) (w 0x36019803b019e 0x1c4435680390135 0x40a28033001a 0xb440298580801b))) (q (q (w 0x232019c0030dee 0x205c0f1823304c2 0xb4409985810dea 0x4240324039820a) (w 0x1a1416880250dfa 0x3400186f702ea 0x2c18089ae801b 0x33c00a895b0142)) (q (w 0x14bc2d686b501ce 0x5c35280fd0c32 0x41c00a400b801a 0x1a9429785ad0016) (w 0x1fb42cc400b802e 0x39c050803b90a2 0xf6006800b019e 0x302029c03b0d89)))) (q (q (q (w 0xf4029803b007e 0x34073800b019e 0x201a005c001004a 0x514005400d9096) (w 0x199407688ca8017 0x106c021814301fe 0x1bf44d980350166 0x1a8c00b82d3118e)) (q (w 0xc37f86f70016 0xee026800b00a2 0xec034891f0df9 0x1bfc37b86a305a6) (w 0x10d201dc0250006 0xdc01188e700ce 0xebc22e816b08aa 0x1a8c00b802b00a2))) (q (q (w 0xc01d81750016 0x1ae40a08023828a 0x23c17e402b802e 0x10544668815135e) (w 0xebc00982d308aa 0x5c352802b0d5a 0x1b8401a402b8016 0x14403682ab118e)) (q (w 0x8c0058045006f 0x231c3f680348077 0xec04586c5006b 0x2c015805106d2) (w 0x34365403b8046 0xd4060817b02ee 0x2c045806906d2 0x11401b80510046))))))) (q (q (q (q (q (q (w 0xec00580230056 0x2e0008145004a 0x1bdc17087630e09 0x24a006c00b0006) (w 0x8e000800b002e 0x26bc3ca80270c85 0x190a015c017011e 0xbbc32e8227109e)) (q (w 0xac33e82d1017a 0x168c35286b90016 0x1ae2015c01701fa 0x1ab400186a30282) (w 0x400b80230056 0xbc0054023828a 0x92015c00305c2 0x5d434282e10066))) (q (q (w 0x34001802b0dfe 0x7ba006c0030d46 0x2ac42b820d07b2 0x1dd41c186c5067a) (w 0x21ac1a083270712 0x1e403a87130d86 0x3c416864b00d2 0x1c3c11480fd060a)) (q (w 0x1c4c38c86a50e22 0x2c00683690d86 0xae03f800a801f 0x110a007c00f0062) (w 0xc4c2c0864b1216 0x1c6435282290a5e 0xbe00586c30e26 0xbc037800f0056)))) (q (q (q (w 0x3e000800f0016 0x1b141b480e5016d 0x1c4c182864b0696 0x2c00683690d86) (w 0x131c01a402b801e 0x193c1a588870d96 0x6f43bb8221044e 0x3c005800d06d2)) (q (w 0x2e0a2802b0046 0x1ab4352801d0045 0x2144466400d8016 0x3c1d7800b08aa) (w 0xc22005c001001a 0x8bc02085410afa 0x16741ed84270466 0x13640de83410b8e))) (q (q (w 0xe4431b85830c8e 0x1aa435a86ad05a6 0x84008869d0d5e 0xdba006c0250016) (w 0x1ab435483910452 0x2c00680110d6a 0x3e070828c801b 0x1a14313841512f5)) (q (w 0x5d438480fd01d6 0x8600680030dee 0x8431b8799015d 0x5c35a86b30d72) (w 0x2f4013867c8047 0x198c321802312fa 0x3f424885a30bfa 0x1ae435286a90d6a))))) (q (q (q (q (w 0x5c005800d0d66 0xe434240218042 0x1c04011c6a302ea 0x28a015c0030dee) (w 0x1141f8883704de 0x2c010802b01ce 0x185c355402f801a 0xc63c786a50cfa)) (q (w 0x2164136895d108d 0x2c0068031004e 0x179c01780cb01ca 0x18c431385690a92) (w 0x8401580fd0a5e 0x9c3d64021801a 0x1cc445f8055031e 0x8438287190d6a))) (q (q (w 0x86005800d0006 0x92015c9af0319 0x4c435240218042 0xca400a402f8016) (w 0x9c41c8073005e 0x3f42d18021001a 0x49433e40158016 0x8f400c868b05a2)) (q (w 0x48400f802f0452 0x18dc40587e3002a 0x1c1200ac0210016 0xc37b87010046) (w 0x9c2214019801a 0xa444b0401f801a 0x434110818910de 0x64044800b0036)))) (q (q (q (w 0x168c409801f002a 0x7e00a801901fa 0x6400a88bf01ad 0xba00ac01f0d6a) (w 0x6600a8229037a 0x264409080270e45 0x64005852f0d6a 0x36000800d002a)) (q (w 0x27a00ac0f90109 0x25140d08007014e 0x3d4002825d001a 0xc351802d01be) (w 0x224c11f88e4800b 0x1e0de88db05a6 0x1a8c15d80050029 0x3404786ad0006))) (q (q (w 0x49a002c0170d72 0x36402f80bb016a 0xaa402b81f301aa 0x203c03e80810172) (w 0x68c35c80f90012 0x3400180170d46 0x189c43380068033 0x18c407e85e50b46)) (q (w 0x1a7435286b90032 0x1ab400586a90d5e 0x3400b8005011e 0x1a92002c0170d6e) (w 0x1400b80078056 0x140b1802a800b 0xaea002c0170d4a 0xc35186ad01b6)))))) (q (q (q (q (q (w 0x3404780170d72 0x644d788ca8033 0x5c35280fd0b46 0xfec1fa80288033) (w 0x7e14f82a3059e 0x1e541be8581035e 0x89c357869d0d72 0x1cc35486ad0726)) (q (w 0x5c352800b0c86 0x8e4d787948043 0x3400c8021011e 0x6600b80050c86) (w 0x1a8c00580e30035 0x5c002801b8006 0x1e00b80070032 0x21bc1be801f0b01))) (q (q (w 0x1abc34e86b9035e 0x23c35683930d5a 0x1cc35486a5001a 0x190c00382270016) (w 0x1c0118017000a 0x1600b80050c86 0x7d2003c0150575 0x1c356801582d2)) (q (w 0x14a421685f6800f 0x1fa4267801300ba 0x1c321822d0b06 0x3400186a3135e) (w 0xa8c34e829f0b02 0x1ae435282d1102e 0x203a003c025002e 0x6c00680091302)))) (q (q (q (w 0x1a9416880030d46 0x5c002867d000e 0x1c4d78266800f 0x5c002867d0d4a) (w 0x118c1c580c4800f 0x1ab4433827f09b2 0x88c3218541002a 0x179414f82a3044e)) (q (w 0x3431888170b02 0xb44357869d0d72 0x2c00b86a90d4a 0x19f41688817135e) (w 0x5c00386a5000a 0x2c00840058002 0x98444c856a800f 0x1bd42b481e30362))) (q (q (w 0x14bc09988170b02 0x1bec342810505a2 0xc37b86bf0e02 0x2600684cf0016) (w 0x1c006808f04c6 0x38c0074011800a 0x1bda007c2b10932 0x23c005800300d6)) (q (w 0x44003800f001a 0x22007c00d000a 0x26003800302ea 0x1b1c39680a90e51) (w 0x34267800b0e1a 0x226c25488b48023 0x4e006800b08aa 0x192c13980cb0145))))) (q (q (q (q (w 0x11c03187ed01ce 0x2c01380130712 0x171c2978569001a 0x2c02740158c6e) (w 0x5e0038005001a 0x5c4d28443031d 0x18dc2e3852f0ad2 0x3c04b8011002a)) (q (w 0x2600280070012 0x440f283890025 0xfcc183800f012e 0x2400580950196) (w 0x1a92004c005000e 0x3e0048005003a 0x21c414883b50105 0x3446388cb1136))) (q (q (w 0x168c00786ad0d4a 0x14005800901fa 0x114078898a8013 0x3e063810b0112) (w 0x3400180490ded 0xe00684a3001e 0x1db409d80c90c99 0xfc41f680cb060e)) (q (w 0xe241e089630522 0x12c22a87cb0f86 0x2400380030016 0x18ea003c00d000a) (w 0x2062007c6ad11ea 0xa441f688cb060e 0x1f2c3e1838912c6 0xc025800f08aa)))) (w 0x1a940028009001a 0x400580070d52 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1129,Z2243,Z3828⟩,⟨Z329,(R (R Z1366 u31 31) u59 59),Z2623,Z3942⟩,⟨Z618,(R u98 Z1737 98),(R u62 Z2972 62),Z4042⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),Z3539,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u62 Z2339 62),Z3864⟩,⟨Z401,(R u32 Z1411 32),Z2671,(R Z3963 u79 79)⟩,⟨Z695,(R u34 Z1800 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4088⟩,⟨Z951,Z2034,Z3613,Z951⟩⟩,⟨⟨(R u1 Z207 1),Z1218,(R u63 Z2398 63),Z3896⟩,⟨Z486,(R Z1468 u31 31),(R u62 Z2767 62),Z3984⟩,⟨Z779,Z1867,Z3328,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u82 Z1008 82),Z2057,Z3668,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2488,Z3921⟩,⟨(R u107 Z547 107),(R (R (R Z1548 u93 93) u96 96) u126 126),Z2901,(R Z4018 u93 93)⟩,⟨(R u32 Z797 32),(R u98 Z1942 98),Z3462,(R Z4155 u121 121)⟩,⟨Z1076,(R u98 Z2148 98),Z3759,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u55 55),Z2285,Z3833⟩,⟨Z336,(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨Z628,Z1752,Z3007,Z4048⟩,⟨(R u82 Z907 82),Z2011,Z3546,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1191 32),Z2344,Z3874⟩,⟨Z405,Z1423,Z2690,(R Z3969 u79 79)⟩,⟨Z719,(R u34 Z1811 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4104 u109 109)⟩,⟨Z966,Z2042,Z3617,Z966⟩⟩,⟨⟨(R u65 Z225 65),(R Z1234 u96 96),Z2453,Z3901⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u61 61),(R u117 Z2783 117),(R Z3997 u109 109)⟩,⟨(R u32 Z783 32),(R u117 Z1894 117),Z3339,Z4135⟩,⟨(R u82 Z1012 82),Z2063,Z3686,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨(R Z559 u79 79),(R u32 Z1623 32),(R (R Z2910 u119 119) u128 128),Z4025⟩,⟨Z821,Z1955,Z3467,(R Z4165 u121 121)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3764,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,Z1158,(R Z2300 u61 61),Z3841⟩,⟨(R Z348 u79 79),Z1394,Z2652,Z3953⟩,⟨Z633,Z1779,Z3087,(R Z4056 u93 93)⟩,⟨(R u82 Z914 82),Z2019,Z3574,(R u82 Z914 82)⟩⟩,⟨⟨Z184,(R u32 Z1199 32),Z2370,Z3880⟩,⟨(R u1 Z423 1),Z1430,Z2697,(R Z3974 u79 79)⟩,⟨Z723,(R u98 Z1828 98),Z3317,Z4110⟩,⟨(R u18 Z981 18),Z2046,Z3632,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R Z2460 u64 64),Z3909⟩,⟨Z518,(R u32 Z1503 32),Z2871,Z4002⟩,⟨(R u32 Z787 32),(R u34 Z1911 34),Z3392,Z4142⟩,⟨Z1037,(R Z2086 u43 43),Z3732,Z1037⟩⟩,⟨⟨Z309,(R u82 Z1325 82),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z593,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2933 u59 59) u61 61),Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),Z3495,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3789,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1178 u119 119),Z2331,Z3858⟩,⟨Z387,(R u32 Z1401 32),Z2656,(R Z3958 u121 121)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u107 Z1790 107),(R (R Z3094 u59 59) u64 64),(R Z4061 u93 93)⟩,⟨Z937,Z2026,Z3582,Z937⟩⟩,⟨⟨(R Z191 u66 66),Z1211,(R u63 Z2385 63),Z3884⟩,⟨(R u65 Z447 65),(R Z1442 u96 96),(R u125 (R u117 Z2743 117) 125),(R Z3979 u79 79)⟩,⟨(R Z748 u31 31),(R u98 Z1841 98),Z3321,(R Z4125 u109 109)⟩,⟨(R u82 Z997 82),Z2053,Z3641,(R u82 Z997 82)⟩⟩,⟨⟨Z244,Z1259,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3916⟩,⟨(R Z536 u43 43),(R u62 (R u32 Z1513 32) 62),(R (R Z2880 u55 55) u64 64),(R Z4011 u121 121)⟩,⟨(R u32 Z793 32),(R u34 Z1923 34),Z3427,(R Z4148 u121 121)⟩,⟨(R u117 Z1053 117),(R u34 Z2119 34),Z3739,(R u117 Z1053 117)⟩⟩,⟨⟨Z317,Z1344,Z2594,(R Z3937 u121 121)⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1669 1) 34),(R u62 Z2966 62),Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,Z3521,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),Z2239,Z3816,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1130,(R Z2245 u43 43),Z3829⟩,⟨Z330,(R (R Z1367 u31 31) u59 59),Z2630,Z3943⟩,⟨Z620,(R u98 Z1739 98),(R u62 Z2977 62),Z4043⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),Z3540,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1184 32),(R u62 Z2341 62),Z3866⟩,⟨Z402,(R u32 Z1412 32),Z2678,(R Z3964 u79 79)⟩,⟨Z715,(R u34 Z1801 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4095⟩,⟨Z952,Z2039,Z3614,Z952⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u63 Z2402 63),(R Z3897 u79 79)⟩,⟨Z491,(R (R Z1469 u31 31) u61 61),(R u62 Z2768 62),(R Z3985 u93 93)⟩,⟨(R u32 Z780 32),(R Z1875 u53 53),Z3333,(R Z4131 u109 109)⟩,⟨(R u82 Z1009 82),Z2058,Z3670,(R u82 Z1009 82)⟩⟩,⟨⟨Z293,(R u18 Z1293 18),(R Z2511 u53 53),Z3922⟩,⟨(R u107 Z548 107),(R u32 Z1617 32),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z814,(R u98 Z1943 98),Z3463,Z4156⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3761,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u31 31) u55 55),Z2294,Z3835⟩,⟨Z342,(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨Z630,(R Z1768 u43 43),(R (R Z3016 u121 121) u126 126),(R Z4051 u93 93)⟩,⟨(R u82 Z909 82),Z2013,Z3553,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1192,(R u62 Z2345 62),Z3875⟩,⟨Z406,Z1424,Z2691,(R (R Z3971 u79 79) u109 109)⟩,⟨Z720,(R u34 Z1813 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4105⟩,⟨Z967,Z2043,Z3618,Z967⟩⟩,⟨⟨(R u65 Z227 65),Z1235,(R Z2456 u64 64),(R Z3902 u93 93)⟩,⟨Z512,Z1500,Z2795,(R Z3998 u109 109)⟩,⟨Z784,(R (R Z1900 u97 97) u109 109),Z3341,Z4137⟩,⟨Z1021,Z2064,Z3691,Z1021⟩⟩,⟨⟨Z302,(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z565,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2911 u128 128),Z4026⟩,⟨(R (R Z824 u79 79) u96 96),Z1958,Z3488,(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1089 18),(R u107 Z2211 107),Z3773,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1167,(R Z2302 u61 61),Z3848⟩,⟨(R Z352 u79 79),(R u32 Z1395 32),Z2653,Z3954⟩,⟨Z634,(R u107 Z1780 107),Z3091,(R Z4057 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2020,Z3575,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z185,(R u32 Z1200 32),(R (R Z2376 u109 109) u126 126),Z3881⟩,⟨(R u1 Z426 1),Z1436,Z2699,(R Z3975 u79 79)⟩,⟨Z726,(R u98 Z1829 98),Z3318,(R Z4111 u121 121)⟩,⟨(R u18 Z983 18),Z2047,Z3633,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2476,Z3911⟩,⟨Z524,(R u62 (R u32 Z1504 32) 62),Z2872,Z4006⟩,⟨Z788,(R u34 Z1916 34),Z3397,Z4145⟩,⟨(R Z1046 u53 53),(R u107 Z2094 107),Z3733,(R Z1046 u53 53)⟩⟩,⟨⟨Z310,(R u82 Z1328 82),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u55 55),Z3496,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1107 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3794,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R u62 Z2332 62),Z3860⟩,⟨Z392,Z1404,Z2664,Z3959⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u107 Z1792 107),(R (R Z3096 u59 59) u64 64),(R (R Z4062 u93 93) u121 121)⟩,⟨Z941,Z2028,Z3589,Z941⟩⟩,⟨⟨Z194,Z1212,(R u63 Z2390 63),Z3885⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),(R u125 (R u117 Z2746 117) 125),Z3981⟩,⟨(R Z749 u31 31),(R Z1850 u108 108),Z3323,(R Z4126 u109 109)⟩,⟨(R u82 Z998 82),Z2054,Z3644,(R u82 Z998 82)⟩⟩,⟨⟨Z275,Z1264,(R (R Z2485 u111 111) u128 128),Z3918⟩,⟨Z541,(R u32 Z1514 32),(R (R Z2881 u55 55) u64 64),(R Z4012 u121 121)⟩,⟨(R u32 Z794 32),(R u98 Z1932 98),Z3441,Z4149⟩,⟨(R u117 Z1059 117),(R u34 Z2128 34),Z3741,(R u117 Z1059 117)⟩⟩,⟨⟨Z318,Z1349,(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨(R Z615 u108 108),(R u34 (R Z1729 u2 2) 34),Z2968,Z4038⟩,⟨(R u82 (R u65 Z864 65) 82),Z1988,Z3524,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1119 82),Z2240,Z3823,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1132,(R Z2247 u43 43),Z3830⟩,⟨Z332,Z1375,Z2636,Z3944⟩,⟨Z621,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2978 62),Z4046⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),Z3543,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1187 32),Z2342,Z3868⟩,⟨Z403,(R u32 Z1413 32),Z2680,(R (R Z3965 u79 79) u93 93)⟩,⟨Z716,(R u34 Z1802 34),(R (R Z3123 u108 108) u128 128),(R Z4097 u121 121)⟩,⟨Z960,Z2040,Z3615,Z960⟩⟩,⟨⟨(R u1 Z212 1),Z1227,Z2435,Z3899⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),(R Z2776 u53 53),(R Z3986 u93 93)⟩,⟨Z781,(R Z1877 u53 53),Z3335,Z4133⟩,⟨(R u82 Z1010 82),Z2059,Z3680,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),(R (R Z2538 u97 97) u121 121),Z3923⟩,⟨(R u107 Z554 107),(R u32 Z1618 32),(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z816,(R u98 Z1944 98),Z3464,(R Z4162 u121 121)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3762,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1154 u31 31) u55 55),(R Z2297 u61 61),Z3837⟩,⟨Z345,(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨Z631,(R Z1770 u43 43),Z3071,(R Z4053 u93 93)⟩,⟨(R u82 Z910 82),Z2014,Z3559,(R u82 Z910 82)⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R u62 Z2349 62),Z3877⟩,⟨(R u1 Z417 1),Z1428,Z2692,(R Z3972 u79 79)⟩,⟨Z721,(R u34 Z1815 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4106⟩,⟨(R u18 Z971 18),Z2044,Z3619,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R Z2458 u64 64),Z3906⟩,⟨Z513,(R u32 Z1501 32),(R Z2805 u126 126),Z3999⟩,⟨(R u32 Z785 32),(R u34 Z1906 34),Z3384,(R Z4138 u121 121)⟩,⟨Z1023,Z2070,Z3697,Z1023⟩⟩,⟨⟨Z305,(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨Z575,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2922,Z4027⟩,⟨(R (R Z828 u79 79) u96 96),Z1962,Z3489,(R (R Z828 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3784,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),Z2329,Z3849⟩,⟨Z378,(R u32 Z1399 32),Z2654,Z3955⟩,⟨Z637,(R u107 Z1781 107),(R (R Z3092 u59 59) u64 64),(R Z4058 u93 93)⟩,⟨Z917,Z2021,Z3577,Z917⟩⟩,⟨⟨Z186,(R u32 Z1202 32),(R (R Z2380 u109 109) u126 126),Z3882⟩,⟨(R u65 Z440 65),Z1440,(R u125 (R u117 Z2731 117) 125),(R Z3977 u79 79)⟩,⟨Z735,(R u98 Z1837 98),Z3319,Z4112⟩,⟨(R u18 Z984 18),Z2051,Z3635,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1254,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3914⟩,⟨Z529,(R u62 Z1510 62),Z2875,Z4009⟩,⟨(R u32 Z789 32),(R u34 Z1917 34),Z3399,Z4146⟩,⟨(R Z1048 u53 53),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3735,(R Z1048 u53 53)⟩⟩,⟨⟨Z314,(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z4032⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u55 55),Z3500,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2235,Z3800,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1180 u95 95) u119 119),Z2333,Z3861⟩,⟨Z394,(R u32 Z1406 32),Z2665,(R Z3961 u79 79)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z1795 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4063 u93 93)⟩,⟨Z948,Z2029,Z3591,Z948⟩⟩,⟨⟨(R u1 Z205 1),Z1214,(R u63 Z2392 63),Z3886⟩,⟨(R u65 Z450 65),Z1455,(R (R u117 Z2749 117) u119 119),Z3982⟩,⟨Z777,Z1852,Z3325,(R Z4127 u109 109)⟩,⟨(R u82 Z1000 82),Z2055,Z3651,(R u82 Z1000 82)⟩⟩,⟨⟨Z283,(R (R Z1286 u93 93) u121 121),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3919 u79 79)⟩,⟨(R u107 Z542 107),(R u62 (R u32 Z1515 32) 62),(R (R Z2883 u55 55) u64 64),Z4013⟩,⟨Z795,(R u98 Z1936 98),Z3452,Z4150⟩,⟨(R u117 Z1065 117),(R u34 Z2131 34),Z3756,(R u117 Z1065 117)⟩⟩,⟨⟨Z320,(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R Z616 u108 108),(R u98 Z1735 98),Z2969,(R Z4040 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1991,Z3525,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1120 82),Z2241,Z3826,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1135,Z2283,Z3832⟩,⟨Z333,(R Z1388 u95 95),(R (R Z2641 u119 119) u123 123),(R Z3945 u93 93)⟩,⟨Z622,Z1746,Z2989,(R Z4047 u121 121)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3545,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1190 32),(R u62 Z2343 62),Z3873⟩,⟨Z404,Z1418,Z2682,(R Z3967 u79 79)⟩,⟨Z718,(R u34 Z1810 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4099⟩,⟨Z961,Z2041,Z3616,Z961⟩⟩,⟨⟨(R u65 Z221 65),(R Z1230 u96 96),Z2448,Z3900⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),(R u117 Z2782 117),Z3993⟩,⟨Z782,(R u117 Z1881 117),Z3337,Z4134⟩,⟨(R u82 Z1011 82),Z2060,Z3684,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1299 18),Z2541,(R Z3924 u93 93)⟩,⟨(R u107 Z558 107),(R u32 Z1620 32),(R (R Z2909 u119 119) u128 128),(R Z4024 u109 109)⟩,⟨Z818,(R u98 Z1948 98),Z3465,Z4163⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3763,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1155 u31 31) u55 55),(R Z2299 u61 61),Z3839⟩,⟨(R Z347 u79 79),(R (R Z1393 u95 95) u123 123),Z2647,Z3952⟩,⟨Z632,(R u107 Z1777 107),Z3086,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z912 82),Z2016,Z3572,(R u82 Z912 82)⟩⟩,⟨⟨Z176,(R u32 Z1197 32),Z2368,Z3879⟩,⟨(R u1 Z421 1),Z1429,Z2696,(R Z3973 u79 79)⟩,⟨Z722,(R u98 Z1826 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4107⟩,⟨(R u18 Z972 18),Z2045,Z3620,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1242,(R Z2459 u64 64),(R Z3908 u109 109)⟩,⟨Z517,(R u32 Z1502 32),Z2859,Z4000⟩,⟨Z786,(R u34 Z1910 34),Z3385,Z4139⟩,⟨Z1025,Z2083,Z3726,Z1025⟩⟩,⟨⟨Z308,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z585,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2932,Z4028⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,Z3491,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1095 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3787,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),Z2330,Z3854⟩,⟨Z379,(R u32 Z1400 32),Z2655,Z3957⟩,⟨Z640,(R u107 Z1789 107),(R (R Z3093 u59 59) u64 64),(R Z4059 u93 93)⟩,⟨Z935,Z2025,Z3579,Z935⟩⟩,⟨⟨(R Z190 u66 66),Z1205,Z2384,Z3883⟩,⟨(R u65 Z446 65),(R Z1441 u96 96),(R u117 Z2736 117),(R (R Z3978 u79 79) u121 121)⟩,⟨(R Z747 u31 31),(R u98 Z1838 98),Z3320,(R Z4124 u109 109)⟩,⟨(R u18 Z985 18),Z2052,Z3639,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1256,(R (R Z2483 u108 108) u111 111),(R Z3915 u121 121)⟩,⟨(R Z534 u43 43),(R u32 Z1512 32),Z2878,Z4010⟩,⟨(R u32 Z791 32),(R u34 Z1922 34),Z3424,(R Z4147 u121 121)⟩,⟨Z1052,Z2117,Z3738,Z1052⟩⟩,⟨⟨Z315,Z1341,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1668 1) 34),Z2965,(R Z4034 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),Z3517,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),Z2236,Z3813,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1181 u95 95) u119 119),(R u62 Z2337 62),Z3862⟩,⟨Z400,(R u32 Z1407 32),Z2670,(R Z3962 u79 79)⟩,⟨Z671,Z1799,(R (R Z3119 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨Z950,Z2031,Z3596,Z950⟩⟩,⟨⟨(R u1 Z206 1),Z1215,(R u63 Z2396 63),Z3895⟩,⟨(R u65 Z452 65),Z1464,Z2753,Z3983⟩,⟨Z778,Z1854,Z3327,(R Z4129 u109 109)⟩,⟨(R u82 Z1007 82),Z2056,Z3663,(R u82 Z1007 82)⟩⟩,⟨⟨Z287,Z1288,(R (R Z2487 u108 108) u128 128),Z3920⟩,⟨Z546,(R u62 (R u32 Z1516 32) 62),(R (R Z2884 u55 55) u64 64),Z4014⟩,⟨(R u32 Z796 32),(R u98 Z1937 98),Z3460,Z4154⟩,⟨(R Z1070 u93 93),(R u34 Z2134 34),Z3758,(R Z1070 u93 93)⟩⟩,⟨⟨Z323,(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3941⟩,⟨(R Z617 u108 108),(R u98 Z1736 98),(R u62 Z2971 62),Z4041⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3536,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,Z2242,Z3827,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
