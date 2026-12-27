import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2541302 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225878437907) (lf 1612345848116297766) (lf 3539313)) (node (lf 6493974569610265067656) (lf 102816351084699) (lf 1925295) (lf 138548935098396)) (node (lf 1286173) (lf 5436448843) (lf 136905573990584) (lf 15435874405)) (node (lf 15637749897) (lf 66526426865689) (lf 3506479) (lf 15637749897))) (node (node (lf 11208417415) (lf 7852204085) (lf 66528037642313) (lf 3383707)) (node (lf 12013723795) (lf 1450145) (lf 132507057856721) (lf 16643981347)) (node (lf 1319057) (lf 183623811153990) (lf 8658067577) (lf 136355548954736)) (node (lf 129205167022219) (lf 120410684874907) (lf 3506491) (lf 129205167022219))) (node (node (lf 11476885643) (lf 101717107957911) (lf 59930564976683) (lf 128652524994576)) (node (lf 12282159239) (lf 13490512007) (lf 133605831098546) (lf 12214362166)) (node (lf 1368103) (lf 1728595) (lf 3391755) (lf 1368103)) (node (lf 1360113478899417102) (lf 139103053766869) (lf 3162451) (lf 1360113478899417102))) (node (node (lf 3154255887) (lf 12416639157) (lf 68727060930637) (lf 16107044888)) (node (lf 50031738724379) (lf 14564270217) (lf 1117027414004367540) (lf 136351925076026)) (node (lf 6715398561535624495238) (lf 7852499029) (lf 3522847) (lf 6715398561535624495238)) (node (lf 11879702673) (lf 120960776274080) (lf 3178857) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 15638257863) (lf 3539315)) (node (lf 7674638256168252833928) (lf 1532061) (lf 62129722695761) (lf 12215148598)) (node (lf 10805813403) (lf 7315628109) (lf 68727329366109) (lf 16643981413)) (node (lf 58827026571307) (lf 1777865) (lf 3277107) (lf 58827026571307))) (node (node (lf 40133852274697) (lf 16443154611) (lf 136905372803303) (lf 3506559)) (node (lf 14161436819) (lf 614467) (lf 64329148424243) (lf 100067235512366)) (node (lf 811043) (lf 1712209) (lf 3162371) (lf 138555109113976)) (node (lf 1417261) (lf 120410617757850) (lf 3178821) (lf 1417261))) (node (node (lf 1155085) (lf 101167352135830) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 31337759301641) (lf 5973286983) (lf 66528306159669) (lf 128655075131446)) (node (lf 30239724199943) (lf 12470512450370236071954) (lf 3391763) (lf 30239724199943)) (node (lf 11745452175) (lf 16980353229) (lf 3440987) (lf 11745452175))) (node (node (lf 122887) (lf 136901614297257) (lf 139104396091627) (lf 10469269532)) (node (lf 6107127819) (lf 7181279307) (lf 66528306077753) (lf 15704342595)) (node (lf 3825541159) (lf 14832836821) (lf 3260709) (lf 3825541159)) (node (lf 11879653521) (lf 106994141370980030466244642) (lf 3391851) (lf 11879653521)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 15504007335) (lf 3449251)) (node (lf 3422740499) (lf 1482909) (lf 70926083956785) (lf 14631067738)) (node (lf 157231907782670) (lf 14832771277) (lf 1711438235534458972) (lf 133056342933606)) (node (lf 58827026554891) (lf 16711885001) (lf 3424567) (lf 58827026554891))) (node (node (lf 1138699) (lf 1499191) (lf 136905372803241) (lf 9663873040)) (node (lf 116560313360530) (lf 1679561) (lf 1666395090623021106) (lf 11677769774)) (node (lf 1859747) (lf 62127843418129) (lf 3326211) (lf 1859747)) (node (lf 1417387) (lf 51133398229021) (lf 3342661) (lf 1417387))) (node (node (lf 112710479093899) (lf 31339772813337) (lf 15772442827) (lf 11677319192)) (node (lf 10330573028832560988168) (lf 14027399367) (lf 68727597867061) (lf 138550679928886)) (node (lf 88858040197222780681601030) (lf 16309248211) (lf 3391773) (lf 88858040197222780681601030)) (node (lf 62125695688749) (lf 14832836817) (lf 3318163) (lf 62125695688749))) (node (node (lf 79174434898054) (lf 1531963) (lf 132507057627309) (lf 102265050841116)) (node (lf 120407060603019) (lf 99740291233316286277107722) (lf 13872528070710125199416) (lf 16912449603)) (node (lf 7046897705) (lf 14564253847) (lf 3309863) (lf 7046897705)) (node (lf 1466419) (lf 133056612294818) (lf 3244397) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 8929043885775664726162) (lf 62129454243913) (lf 3391869)) (node (lf 5570453523) (lf 2072733) (lf 13577380161132188794928) (lf 16107044899)) (node (lf 157231907782670) (lf 8707854109071898132620) (lf 16980549853) (lf 133056611369066)) (node (lf 102816082665643) (lf 1558296054712582170) (lf 3359035) (lf 102816082665643))) (node (node (lf 80396297311661228071944203) (lf 1396146674501828646) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 3691192343) (lf 1630279) (lf 134156727894226) (lf 133052584837166)) (node (lf 1417385) (lf 16174948553) (lf 3514795) (lf 1417385)) (node (lf 1433647) (lf 14832853205) (lf 3408207) (lf 1433647))) (node (node (lf 1171471) (lf 66524279136281) (lf 68727060930667) (lf 14630469656)) (node (lf 1946378251) (lf 14564335817) (lf 139104664576213) (lf 126456320278586)) (node (lf 100616656707719) (lf 1089990970819895442) (lf 3408159) (lf 100616656707719)) (node (lf 11215841098488869093392) (lf 14765719760) (lf 3342691) (lf 11215841098488869093392))) (node (node (lf 44531361882121) (lf 1414162721943142426) (lf 1974507) (lf 128653330300956)) (node (lf 837755303000948874) (lf 128657491853515) (lf 136905641238713) (lf 131956025983066)) (node (lf 12416589993) (lf 118761350283414) (lf 3359023) (lf 12416589993)) (node (lf 63225878454323) (lf 958565) (lf 3408241) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 92484965266054652776169490) (lf 1612345848116068390) (lf 3391859)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 1892527) (lf 11677319203)) (node (lf 1279038238836817932) (lf 6241755211) (lf 136904768684216) (lf 15704342629)) (node (lf 8560118009301034123400) (lf 66526426767385) (lf 3522863) (lf 8560118009301034123400))) (node (node (lf 13355901063) (lf 11363716797751741530132) (lf 66528037642281) (lf 3408255)) (node (lf 14161207443) (lf 12416589985) (lf 1085497268139327664) (lf 16644333688)) (node (lf 319523) (lf 183623811153934) (lf 8658067569) (lf 138554572243056)) (node (lf 6862972516324592599178) (lf 120960977617098) (lf 3522875) (lf 6862972516324592599178))) (node (node (lf 13624369291) (lf 101717107859607) (lf 58830516477995) (lf 131951059927056)) (node (lf 100065692762246) (lf 15503777927) (lf 2007157) (lf 119858981978166)) (node (lf 30239724216359) (lf 63228026200147) (lf 3375377) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 139103053766861) (lf 3277145) (lf 1360113478899384334))) (node (node (lf 3154239499) (lf 136901614297269) (lf 68727060930605) (lf 16241279000)) (node (lf 3959644179) (lf 15638012041) (lf 1135041812513849524) (lf 138550948364346)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3178789) (lf 8486285992611741450374)) (node (lf 16174686383) (lf 1859683) (lf 3228009) (lf 16174686383)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 15638257831) (lf 3252619)) (node (lf 3422724115) (lf 2072763) (lf 70926084186161) (lf 12482723875)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 14020102025498824900700) (lf 16912449637)) (node (lf 58827831877675) (lf 2040025) (lf 3309875) (lf 58827831877675))) (node (node (lf 92918464454791) (lf 1515701) (lf 136904835915977) (lf 3539327)) (node (lf 15944596496403) (lf 680003) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 1368227) (lf 5436448785) (lf 3187075) (lf 1368227)) (node (lf 3288703019) (lf 1810525) (lf 3227973) (lf 3288703019))) (node (node (lf 15944059559947) (lf 101167352037526) (lf 1630361895557480490) (lf 10469212184)) (node (lf 48929945346057) (lf 7047028807) (lf 68727329415253) (lf 131953610063926)) (node (lf 56628540203047) (lf 14698586323) (lf 3424531) (lf 56628540203047)) (node (lf 792729753094504590) (lf 14832738461) (lf 3473755) (lf 792729753094504590))) (node (node (lf 385039) (lf 16711622837) (lf 139104127639757) (lf 10940022812)) (node (lf 6107389979) (lf 7181393995) (lf 70926621024345) (lf 16107044931)) (node (lf 7046766631) (lf 16443449557) (lf 3309861) (lf 7046766631)) (node (lf 16174686377) (lf 133606435250403) (lf 3457387) (lf 16174686377)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 1044962122311188646) (lf 3187075)) (node (lf 5570224147) (lf 2072757) (lf 13577380161132188991568) (lf 15435874339)) (node (lf 19193348118) (lf 15906513101) (lf 1711436585663037532) (lf 136354877866086)) (node (lf 58827831861259) (lf 1794139) (lf 3506487) (lf 58827831861259))) (node (node (lf 2885902347) (lf 31339772796967) (lf 132506789159081) (lf 85771570872336)) (node (lf 1237015) (lf 1745097) (lf 134706483716307) (lf 126455514972206)) (node (lf 10773348927599370633250) (lf 62127843385361) (lf 3350935) (lf 10773348927599370633250)) (node (lf 1450157) (lf 68725718605853) (lf 3244363) (lf 1450157))) (node (node (lf 918828891648401546) (lf 66524279136309) (lf 15772442795) (lf 12214255640)) (node (lf 10330573028832560971784) (lf 14564270279) (lf 139104933028083) (lf 12482797626)) (node (lf 88859811120682653817520134) (lf 14698569875) (lf 3490077) (lf 88859811120682653817520134)) (node (lf 26941189333009) (lf 14832836769) (lf 3514795) (lf 26941189333009))) (node (node (lf 95667176464522) (lf 172627285393450) (lf 1080994218401956012) (lf 10469531676)) (node (lf 120409073885339) (lf 129207314784459) (lf 13872528070710125068344) (lf 14630559834)) (node (lf 11879653543) (lf 14161600663) (lf 3326247) (lf 11879653543)) (node (lf 32439284441139) (lf 827491) (lf 3309933) (lf 32439284441139)))) (node (node (node (lf 10134560903) (lf 8929061900174174208146) (lf 62129454243881) (lf 3416479)) (node (lf 82814444134824463330082835) (lf 1135009372759752860) (lf 13577380161131920359472) (lf 16107462768)) (node (lf 10805813393) (lf 5436432455) (lf 16980484317) (lf 136355146301546)) (node (lf 129205167038635) (lf 1558295504352788506) (lf 3391803) (lf 129205167038635))) (node (node (lf 9597722763) (lf 1396146674501828630) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 3691175955) (lf 6912811079) (lf 134156727894194) (lf 136351119769646)) (node (lf 1482921) (lf 14027399313) (lf 3547567) (lf 1482921)) (node (lf 26941189349415) (lf 14832853197) (lf 3457359) (lf 26941189349415))) (node (node (lf 1140973575) (lf 66524279119897) (lf 62129722712109) (lf 827416)) (node (lf 3959660571) (lf 15638077641) (lf 139104664576181) (lf 128655343566906)) (node (lf 127005875314855) (lf 1744981) (lf 3440927) (lf 127005875314855)) (node (lf 11879702701) (lf 14765719712) (lf 3408231) (lf 11879702701))) (node (node (lf 44533509398537) (lf 12550824107) (lf 1974503) (lf 131951865233436)) (node (lf 981870491076804746) (lf 119860459298954) (lf 136904835801273) (lf 133055537627226)) (node (lf 15637815465) (lf 14497136790) (lf 3408175) (lf 15637815465)) (node (lf 32439284424723) (lf 1892455) (lf 3441009) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 1612345298024710182) (lf 3424627)) (node (lf 7674638256168252850316) (lf 1532085) (lf 131957100691630) (lf 11678277678)) (node (lf 1279072873654468628) (lf 6241787981) (lf 2072701) (lf 16107044965)) (node (lf 1400875) (lf 1549304248486494280) (lf 3244337) (lf 1400875))) (node (node (lf 13356032135) (lf 12416622771) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 12013756563) (lf 12349472928) (lf 1990771) (lf 16912449571)) (node (lf 352291) (lf 183623811121166) (lf 8658034801) (lf 136355683172466)) (node (lf 8633913991695816810658) (lf 120960977617050) (lf 3350935) (lf 8633913991695816810658))) (node (node (lf 13624500363) (lf 100617327796375) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 31337759301653) (lf 126457260597382) (lf 68727597867123) (lf 12214640694)) (node (lf 56628003282983) (lf 63228026183699) (lf 3457297) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 16980353237) (lf 3359067) (lf 1360112928808026126))) (node (node (lf 122891) (lf 12416639145) (lf 110016824868412175078228012) (lf 16643981336)) (node (lf 6107127827) (lf 1663051) (lf 1135043461982617780) (lf 14630469699)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3195173) (lf 8486322021408760414342)) (node (lf 11879686289) (lf 63229100089443) (lf 3309929) (lf 11879686289)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 128108608413863) (lf 3375481)) (node (lf 5570207763) (lf 16980074669) (lf 70926084153425) (lf 12483584058)) (node (lf 1812127759) (lf 14832738507) (lf 1711438235534524524) (lf 128658296356966)) (node (lf 32438747488267) (lf 16711885001) (lf 3522869) (lf 32438747488267))) (node (node (lf 110512261177481) (lf 16443187381) (lf 136904835915945) (lf 3277185)) (node (lf 29139004497941) (lf 811075) (lf 1666395641519816754) (lf 11677491246)) (node (lf 1400995) (lf 5436416017) (lf 3260675) (lf 1400995)) (node (lf 7315234859) (lf 68725718605909) (lf 3260741) (lf 7315234859))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 15906726115) (lf 286744)) (node (lf 10330573011789929414664) (lf 7047094345) (lf 68727329415221) (lf 133053121708086)) (node (lf 56628003266567) (lf 16309199059) (lf 3375385) (lf 56628003266567)) (node (lf 1450033) (lf 16980353181) (lf 3490139) (lf 1450033))) (node (node (lf 96216999387275) (lf 16711622825) (lf 139104127639725) (lf 95667980976156)) (node (lf 50031738707987) (lf 6107521035) (lf 70926621024313) (lf 16241279043)) (node (lf 3825606697) (lf 16443482325) (lf 3326245) (lf 3825606697)) (node (lf 16174686353) (lf 128658297348258) (lf 3506539) (lf 16174686353)))) (node (node (node (lf 4765048839) (lf 6863008549520194945170) (lf 1908841) (lf 3219847)) (node (lf 3422773267) (lf 1417373) (lf 13577380161132188991536) (lf 15436374118)) (node (lf 19193348110) (lf 14027432077) (lf 139104664527069) (lf 138553901154406)) (node (lf 90067113590792198824411146) (lf 1558296054712647754) (lf 3522871) (lf 90067113590792198824411146))) (node (node (lf 5033385995) (lf 31339772698647) (lf 136904835670185) (lf 10939924496)) (node (lf 1677910035) (lf 1745101) (lf 134706483585203) (lf 128654538260526)) (node (lf 1384611) (lf 16174948557) (lf 3449251) (lf 1384611)) (node (lf 1417357) (lf 68725718556701) (lf 3293515) (lf 1417357))) (node (node (lf 918828892453707914) (lf 31339772715033) (lf 1062978719843958954) (lf 12482723864)) (node (lf 1269787) (lf 15638012103) (lf 136905641320661) (lf 119859250413626)) (node (lf 100617059377319) (lf 16309182611) (lf 3522845) (lf 100617059377319)) (node (lf 62125695688745) (lf 14832771233) (lf 3162467) (lf 62125695688745))) (node (node (lf 95667176464518) (lf 172627285393434) (lf 1135037413930401964) (lf 119857237147676)) (node (lf 120409073868947) (lf 120410282221707) (lf 13872528070709319761976) (lf 126458467762266)) (node (lf 12416524455) (lf 14497235142) (lf 3244331) (lf 12416524455)) (node (lf 63225610018867) (lf 860261) (lf 3285391) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 66527500755017) (lf 3539325)) (node (lf 12013707411) (lf 1515697) (lf 16175177937) (lf 16241279011)) (node (lf 10805813393) (lf 5436399631) (lf 139104597410012) (lf 138554169589866)) (node (lf 102816082649227) (lf 121510733439179) (lf 3440955) (lf 102816082649227))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 1925227) (lf 119856431841296)) (node (lf 3691175943) (lf 6912794631) (lf 134156727763122) (lf 138550143057966)) (node (lf 1482925) (lf 16174948497) (lf 3383707) (lf 1482925)) (node (lf 25841409253391) (lf 16980353243) (lf 3490127) (lf 25841409253391))) (node (node (lf 3154255887) (lf 66524279021593) (lf 68726792478797) (lf 15435874328)) (node (lf 6107144219) (lf 14027399305) (lf 139104933028053) (lf 131953878499386)) (node (lf 100617059360903) (lf 5973385299) (lf 3473695) (lf 100617059360903)) (node (lf 11879702697) (lf 14765654176) (lf 3424615) (lf 11879702697))) (node (node (lf 10035389090457605750796) (lf 12550824091) (lf 1974447) (lf 133051376877596)) (node (lf 981886983818403986) (lf 128656552321162) (lf 136905574121688) (lf 136354072559706)) (node (lf 12416524425) (lf 14094483606) (lf 3440943) (lf 12416524425)) (node (lf 63225878470707) (lf 57731273252903) (lf 3457393) (lf 63225878470707))))) (node (node (node (node (lf 1335431) (lf 102816619602099) (lf 128108608643271) (lf 3506547)) (node (lf 7674638256168252850312) (lf 1532077) (lf 1974385) (lf 12214255651)) (node (lf 1279072873654468620) (lf 7315529805) (lf 70926889492573) (lf 16241279077)) (node (lf 32438747504683) (lf 1777877) (lf 3162419) (lf 32438747504683))) (node (node (lf 13745036271623) (lf 1482931) (lf 108807751488355205353373736) (lf 3473791)) (node (lf 14161240211) (lf 581699) (lf 64329148555347) (lf 16912769148)) (node (lf 417827) (lf 183623408467982) (lf 1729453183732744304) (lf 138554706460786)) (node (lf 8633859947400709554314) (lf 120960977551514) (lf 3547567) (lf 8633859947400709554314))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 48929945346069) (lf 1646665) (lf 66528306159701) (lf 126456051843126)) (node (lf 56628540153895) (lf 12470404363979179180050) (lf 3522833) (lf 56628540153895)) (node (lf 11879702699) (lf 14832803997) (lf 3391835) (lf 11879702699))) (node (node (lf 3154239495) (lf 16711622839) (lf 110016824881924623227781164) (lf 16912449560)) (node (lf 3959644171) (lf 6107537483) (lf 2039929) (lf 15435874371)) (node (lf 1384489) (lf 16443416787) (lf 3227941) (lf 1384489)) (node (lf 16174686381) (lf 106994141352965631956762658) (lf 3342697) (lf 16174686381)))) (node (node (node (lf 89070240874630) (lf 133603213631667) (lf 15504007367) (lf 3424633)) (node (lf 1812127763) (lf 16980074653) (lf 70926084153393) (lf 14630469667)) (node (lf 157231907782670) (lf 15906480331) (lf 1711438235534524508) (lf 131956831289446)) (node (lf 58827831894059) (lf 16711885013) (lf 3408183) (lf 58827831894059))) (node (node (lf 109962438189190) (lf 2007221) (lf 136905372803273) (lf 3309953)) (node (lf 46731190542357) (lf 11953940565911115726914) (lf 1666395641519685682) (lf 119858445107246)) (node (lf 1466531) (lf 7583965201) (lf 3293443) (lf 1466531)) (node (lf 11879686315) (lf 51133398294557) (lf 3293509) (lf 11879686315))) (node (node (lf 42333143965709) (lf 1515577) (lf 130307900137643) (lf 1335320)) (node (lf 10330573028832560988180) (lf 7047159881) (lf 68727597867093) (lf 136351656640566)) (node (lf 56628540137479) (lf 133605361361107) (lf 3424537) (lf 56628540137479)) (node (lf 26941189365777) (lf 9298154428528259072156) (lf 3539291) (lf 26941189365777))) (node (node (lf 96216999387271) (lf 1116994424628740264) (lf 139104396091597) (lf 100066027552796)) (node (lf 102814874558603) (lf 7181262859) (lf 13872528070710125199448) (lf 16643981379)) (node (lf 7046832169) (lf 14564352151) (lf 3162407) (lf 7046832169)) (node (lf 8855234388183685070992) (lf 133056343859362) (lf 3178861) (lf 8855234388183685070992)))) (node (node (node (lf 79187223900077411688054791) (lf 8929061901273753084066) (lf 66528037642343) (lf 3375485)) (node (lf 5570256915) (lf 2072749) (lf 13577312604388730732592) (lf 15704809578)) (node (lf 19193315342) (lf 15906611405) (lf 16980549869) (lf 131957099724906)) (node (lf 90068884532266470469812234) (lf 1558296054712647706) (lf 3211577) (lf 90068884532266470469812234))) (node (node (lf 5033517067) (lf 30239992635415) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 1677910023) (lf 14228750536) (lf 133605898215603) (lf 131953073193006)) (node (lf 1482915) (lf 14027432081) (lf 3482023) (lf 1482915)) (node (lf 1941677) (lf 68725718491165) (lf 3359055) (lf 1941677))) (node (node (lf 918828892453732493) (lf 66524279136297) (lf 1941613) (lf 548888)) (node (lf 1946378259) (lf 13490512009) (lf 136905641320629) (lf 12483076154)) (node (lf 96218610196615) (lf 133605361344659) (lf 3359007) (lf 96218610196615)) (node (lf 62125695688721) (lf 14564335777) (lf 3309923) (lf 62125695688721))) (node (node (lf 95667109314694) (lf 172627285327898) (lf 1135039063399170220) (lf 126454307012636)) (node (lf 120409073868939) (lf 129207314768011) (lf 136905641238745) (lf 128657491050586)) (node (lf 15637749927) (lf 14497235094) (lf 3309867) (lf 15637749927)) (node (lf 32439150206995) (lf 893029) (lf 3375473) (lf 32439150206995)))) (node (node (node (lf 13355835527) (lf 7852171315) (lf 66527500754985) (lf 3359103)) (node (lf 10403111059) (lf 1515681) (lf 16175145169) (lf 16241680498)) (node (lf 1319069) (lf 5033746447) (lf 3129472) (lf 133057014022256)) (node (lf 129205167055019) (lf 121510733439131) (lf 3473723) (lf 129205167055019))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 59930565173291) (lf 126453501706256)) (node (lf 12282159251) (lf 15503794375) (lf 1099011914909499570) (lf 102266795671606)) (node (lf 98967590600866) (lf 1080978823225868432) (lf 3424519) (lf 98967590600866)) (node (lf 1360113478899417126) (lf 14832853149) (lf 3539279) (lf 1360113478899417126))) (node (node (lf 139279) (lf 11511025036863824265240) (lf 68726792478765) (lf 15704342552)) (node (lf 50029725442067) (lf 15638143177) (lf 139104933028021) (lf 133053390143546)) (node (lf 127005875364007) (lf 6241820755) (lf 3490079) (lf 127005875364007)) (node (lf 97318524493969) (lf 14497218720) (lf 3457383) (lf 97318524493969))) (node (node (lf 10035389090457605750792) (lf 12550758555) (lf 1925351) (lf 136349911810076)) (node (lf 981886983818403978) (lf 1679437) (lf 136905574121656) (lf 138553095848026)) (node (lf 15637881001) (lf 1777753) (lf 3457327) (lf 15637881001)) (node (lf 63225610002451) (lf 1612345848116297798) (lf 3482023) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1192395c35106e9 0xab41ff446587ee 0x4a4200472d854e 0xb6415b472f8246) (w 0x1cce02e81c08e63 0x15f22abc6210aad 0x44a39ac5dd0c22 0x1844307473781d6)) (q (w 0x15e631085788c1f 0x1ce608b85570c19 0x147a39dc41709dd 0x187a39ec53d0c3e) (w 0x18842cc473f8c42 0x1d0629b85de8b33 0x1cfc3064743880a 0x1cec3a2c51f0e7f))) (q (q (w 0x1cc618587308e8f 0x187c3a4c6210bed 0x15823a5c51f0936 0x1d3e08a874d8a76) (w 0x17da3a8c14b037d 0x18a428f47538af2 0x1d5e2af85390eab 0x1d662bf85ff0ab9)) (q (w 0x9323adc0b30491 0x3ac08a475d8282 0x1d860c781c08ebf 0x1d8e0978213001d) (w 0x8142b186130b0d 0x8b427242058266 0x1484268850c8b0f 0x75421184948ecb)))) (q (q (q (w 0xb4416c837a8ecf 0x1dae3ac81148ed3 0x8523b6c0b9022d 0xd8c398476f844a) (w 0xe9c1d283db07ba 0x14f629e86168ee3 0xa923b9c5ff0b75 0xce41ef477583d6)) (q (w 0x16f62e985bc8eef 0x14d42c847798b02 0x17122c8c23d0a6b 0x14e42d045c58c42) (w 0x1df630d859a8ef7 0x1dec2e6477f8ab2 0x1a46348800e8ef7 0x3a2e2c5c50c2d))) (q (q (w 0x1a3400747818d4e 0xa940d9829a8d1b 0x1e1629985b08f07 0x147a3c3c56d055e) (w 0xf1415b47898c4a 0xef43b8478b8792 0x1e3e29b857e8f1b 0x3f607f800901f9)) (q (w 0x164a07fc1f104e9 0x164e2af823d0a72 0xef41ee87310745 0x1e4629a855a8e63) (w 0x1e4e24d853b0c01 0x189a344c689001d 0x1e5628f857f0bfe 0x14ec2c147978386))))) (q (q (q (q (w 0x1e6e1e182b68f33 0x157a3cec61b0c31 0x5dc09f479f8a72 0x1af40ed813e8f43) (w 0x14e42c047a38d4e 0x1af229cc55f0386 0xaba3d1c7a303ba 0x1a9c09f47a58b52)) (q (w 0x4cc299856c8d4f 0x15b605183a48a67 0x1e823d3c4d30a01 0x4ac280850309ae) (w 0x9d43be858e8f43 0x134c25d458f847e 0x14f629e85b68f53 0x1c8a3d5c61b0b8d))) (q (q (w 0x13f23d6c6bd03c6 0x1dcc2ae47af89a6 0x43a3d9c3250f63 0x148c330410f8a72) (w 0x157408b45398cce 0x100a2bfc57f0a6e 0x1a1400747b5882e 0x15fe2bf81c28f6f)) (q (w 0x19da3dcc12b02c5 0x18a23ddc6d901b6 0x45a2afc55f0ba6 0x14dc2fe47bd8eae) (w 0x1efe0c782768a6f 0x9be09c813d04dd 0x1674302c6110c09 0xea418682fc8b3b)))) (q (q (q (w 0x52c37a47c1874a 0x8ac14d47c38d86 0x1f1e30684f48f8b 0x158c3e4c6130a51) (w 0x6443e5c1330002 0x186c30147cd8312 0x14ac29480008c07 0x14ae3ce85f88a53)) (q (w 0x15ea2c8c2590b21 0x1f3e2cd85f98c36 0x1f4609c813b0535 0x1f4e370818f0d75) (w 0x143a29dc53b0b45 0x4c41f747d5898a 0x16662cc861687df 0x70a3ebc4570a19))) (q (q (w 0x105c3e347d98ea6 0x1f6e20b84f48f8f 0x14722dbc7490b6d 0xf043cd47498986) (w 0x12ac22b87488783 0x1e6e07a83a48e93 0x167c3eec5ff0bd5 0x1f86117851c8fbf)) (q (w 0x11223f1c1fd04e9 0x1f7c13b47e5831e 0x17a23efc18f0892 0x14ec13947e78c36) (w 0x1d4e3a981c08fd3 0x17022f4c5f90bd1 0x17e62d485c18c26 0x1442170c2e10111)))))) (q (q (q (q (q (w 0xb4c16247eb88b2 0xea23f6c37d06ee 0x116424c47ef86a2 0x1fce1e983768fe3) (w 0xada3fac6110bb9 0xeec1d147f78776 0x1fee1b482b68ff3 0xe923f9c7f30749)) (q (w 0xe2415b47fd861a 0xb4415b47ff870e 0x20061ec837b0616 0x932401c391056d) (w 0x11fc1f7480583e2 0xd9415b480788aa 0x140c11684e29013 0xee43fb422d89fa))) (q (q (w 0x1d263a484449017 0x13f4280817f086d 0x203e0bd8502901b 0x160a408c7dd0891) (w 0x5d43dc45838f26 0x3a3c9c24d0492 0x8ac152464f8c9e 0x4ec09e81ef1027)) (q (w 0x43e485a8827b 0xa401385a9855e 0x33c06880af0156 0x120c24083ec819f) (w 0x7cc0fd87ca81a3 0x146411784e48f93 0xa2c14483ce902b 0xddc1b283da902f)))) (q (q (q (w 0x4d609a800e9033 0xf6a40dc339056d 0x13fa40ec3df0622 0x83c141481f882a) (w 0x9840b182469043 0x1e1c09941638276 0x208e0d982a48f0f 0x20961ee82d907b5)) (q (w 0xadc413c36b0a39 0x147224ec335093a 0x14ec13a482989a6 0xb601682b69057) (w 0xe9a416c35106ed 0x12e2417c3c305e6 0xe3427e483186da 0x5fc2804833886a))) (q (q (w 0xb4c1bb483589fa 0x17431c483786fa 0x1ff41d448398d52 0x29413e80f88ffb) (w 0x20f630d85589077 0x9d441fc77f0229 0x48419b83dc9083 0x147c39f84f29087)) (q (w 0x188a422c4c50e7f 0x147c423c3950f56 0xb9c17685a89093 0x21363bf82769097) (w 0xbf2427c38b06ed 0x21461d283a30086 0x214e11d8791022d 0x215611484b509c1))))) (q (q (q (q (w 0xf641ed811d067d 0x11d242bc2b50566 0x11642224475862e 0x20f641e85c690b3) (w 0x17fc42dc6270a3d 0x200a2efc5df10bb 0xcd440d4803871e 0xbac06e83989037)) (q (w 0x17ac2ff85ca90bf 0xbac22583950bd7 0x218e06d811290c3 0x2240428019005d) (w 0x147c2af81148033 0x181a432c06b0abf 0x181e2e684ab0ba6 0x1af23c8c7910475))) (q (q (w 0x149429086b708d2 0x21a63ab811290cf 0xa92435c1a11041 0x188c28f486d83d2) (w 0x1864438c61b10df 0x21a243ac50d10e7 0x1643de487781d6 0xde6162837890f3)) (q (w 0x18da43dc28f0cd9 0x186c31140838106 0x21cc28546198c32 0x16c62d882ae90fb) (w 0xffa43fc17d0549 0x177e35b84170bbe 0x13f2440c32907b1 0x96432848838942)))) (q (q (q (w 0x113425c48858d52 0xdd4444c36b110f 0x147c30c85109117 0x222e162888a8c33) (w 0x1652446c3290641 0x8ec31585958b4e 0x8c1bb488f8a3e 0x2226444802386ea)) (q (w 0x222a448c44d0981 0x5fc15248899112 0x17f642e85fc9117 0x11fc44448938926) (w 0x8c16283749113 0x9a61348502912b 0xf6244bc38b1019 0x8a427288998716))) (q (q (w 0x11ac18b8313110e 0x1ee2443c889056e 0x222612382490042 0xf62443c8871121) (w 0xadc448c3170626 0x147a44dc34d0716 0x221a314c6290a46 0x1d1427a489b9136)) (q (w 0x18da44fc259113b 0x17dc249832f1086 0x105c28f861f0c42 0x219c22b88a18d76) (w 0x226c35b83170d76 0xd3415b48678d66 0x11e444388671137 0x221e20b83fe90cf))))))) (q (q (q (q (q (q (w 0x922451c265048d 0x82425d48a58146 0x16ac15748a789ae 0x166e438859a8b57) (w 0x11fc433487184ee 0x22a621484fc90cf 0x2252455c36709f9 0x3ac13c48ad8716)) (q (w 0x1af43c58828915f 0xbcc3fc48298a46 0x22c60bb84368ff3 0xf74459c11d0c6d) (w 0xe6245ac329065e 0x22cc1f048b781d6 0xaba459c329065e 0xf8c25c48b98b5e))) (q (q (w 0x1cec1ff84c31177 0x1884308860d0bba 0x105c292861f0c4a 0x130411484e4917b) (w 0x22f428f48bf8972 0x1acc35b86bb0a4a 0xabc3c28572917b 0x1004267825d02a2)) (q (w 0x18342ee873b09ea 0x187c31286210c22 0x1a0c356889f0a3e 0x1aec20b85250d62) (w 0xaf428288bf07c6 0x1acc35b88bd0576 0xbfc44a837f0ca2 0x13ba2b9c8ad056e)))) (q (q (q (w 0x130c44a837f0e8a 0x1494433878b0a3a 0x1adc45686bb082e 0x15ce2b986bd0d66) (w 0xffc202816b084d 0x37443d86aa82d7 0x11e42b9473b81d6 0x17fc2ae81148ae7)) (q (w 0x17c19287458b76 0x17e62fc82ae8f0b 0xea22e6c5d30b99 0x1d1c35b487b81ee) (w 0x177e2ef86b2917b 0xcfa45ec8bd0d65 0xf6415a88c18242 0xdac44a48c387b6))) (q (q (w 0x22541c38572918b 0x231e2cd82748ae7 0x232635988870d6d 0x16ea465c3c50a39) (w 0x1e2c28e485d90ba 0x15ce23f8572919b 0x3741cb48cf869a 0x147c311861b0b8e)) (q (w 0x234e0a0840091a3 0xe5c26780df1095 0x185c2e3850f072a 0x187c31186210c36) (w 0x177c28f82bb057a 0x148c35886830d5a 0x1abc33686b30d6e 0xd041d583bb0796))))) (q (q (q (q (w 0x12cc46686bd07c6 0xadc23c88670ae6 0x42407d40df919e 0x158439b45c78506) (w 0x18ac1bd85a70166 0x1aac2ef851f0572 0x1adc29183db0b8e 0x15c40a845c78d5e)) (q (w 0x10042e8825d04b2 0x18342ee85af09ea 0x133c3108611055e 0x22f415d861f0c4a) (w 0xdfc32885df0a3e 0x1ab400780110b8e 0x105c35886850d06 0x37c15b82ff0d66))) (q (q (w 0x1af429188cf06aa 0x1adc43384b3119a 0xf8c25b845308f2 0x17c3de41518ae6) (w 0xcdc05986370ae3 0x16be29183d906f6 0x93c12c82490d51 0x187c310860d09ea)) (q (w 0xdfc1b786510a3e 0x54400182c50b5e 0x233435e8523096e 0x105c43385730966) (w 0xadc35984790d6e 0x15cc1a880df119e 0x37c44b86ba81bf 0x37e23c85730966)))) (q (q (q (w 0x211a0a8c37f1179 0x228445e851f0a12 0x1adc35d837f0682 0x130c45e45098d66) (w 0xdfc28486bd119a 0xc2c44c83d90d76 0x219c22a82e5061a 0xadc35780df08f2)) (q (w 0x18da284c573069a 0x45402f85af8242 0xeac1a088d08b8f 0xd3415b83cb0cda) (w 0x4522eec5730d5e 0x188e06e85df80be 0x169c2b0811f0cda 0x158628f86370c56))) (q (q (w 0x18961ec83db066e 0x1aa410782730d55 0x18342d184f504b2 0x187c31586210b4e) (w 0x18941bf86510a3e 0x12d444b86bb082e 0x1abc35b86b303e2 0x168e0c2834d056e)) (q (w 0xdec2dd82b90649 0x1ef431380b30bfe 0x18dc2ddc05f0a3e 0x188619483370c3f) (w 0x22f435d462787b2 0x130c313837f0716 0x14242ee85a30976 0x11e42b9834d056e)))))) (q (q (q (q (q (w 0x37e2b9835101be 0x142641485250d75 0x219c23c86b701be 0x168e133850081bf) (w 0x86a1f6c13107d9 0x4ac0b0421b825e 0xfc609883f082c3 0x68a10cc12f0431)) (q (w 0x4b40d241a3825a 0x69e09681a6834b 0x85a0b2c12b02c9 0x4bc10a4217825e) (w 0x1776097876e842b 0x2052068c13101a1 0xfd4212468586da 0xbc615482f0884b))) (q (q (w 0x109a0cbc125032d 0x49c101442787ea 0x119e1fb84668407 0xd221a3c2ab068d) (w 0x4940ca43498556 0x54e0918152832b 0xfa21f3c12907cd 0x14943b343e98252)) (q (w 0x81609382048ecf 0x215a09bc13702c5 0x4943e64163878e 0x1f36154884a8edf) (w 0x224ec3d10939 0x14c4000452f8a5e 0x629680008a63 0xe200bc53f002d)))) (q (q (q (w 0x152404d40398a82 0x26e2a5809a8a5b 0x4ca29fc5630265 0x159c09945418aca) (w 0x152e2b481328a93 0x88a099c56b0265 0x16b415742238b1a 0x147e315851e855f)) (q (w 0x149a2b1c62d0a4d 0x186c2a845278c5e 0xe630d80388aa3 0x153a296c61b0a59) (w 0x184400b454f8c22 0x26e308809a802f 0x154a2a2c5ff0a89 0x169c2a345538ba6))) (q (q (w 0x15562d385548a8f 0x1752111c5a70445 0x184c2b745658c26 0x150630a85408acf) (w 0x15222b4c60b0bc5 0x182c2d545498c16 0x62fa80008ad7 0xaba2a5c5f50a95)) (q (w 0x17442da42af8bea 0x14be2e8852e8adf 0x14c22c6c5d11171 0x4ac00745318b4a) (w 0x4c6098800e8257 0x3a096c12d001d 0x1a54007412f825e 0x169e34f800e8b4b))))) (q (q (q (q (w 0x3a2d5c69b001d 0x1a8c00745ad8cd6 0x174634b800e8b6b 0x4fa007c635001d) (w 0x2c09f4007800e 0x36006813e8017 0xfa209fc2ad07cd 0xfcc09f43e7855a)) (q (w 0xf9e1f983e6827f 0x12721f4c36710a9 0x11fc06f449d8672 0xfb446284b881bf) (w 0x127c27e45d381be 0xadc44d85d28bab 0x16e63d585b88ba7 0x12e22f1c0e104e9))) (q (q (w 0x4ba2fac0df07da 0x223a2ffc00b000e 0x182e35482590172 0x184607582eb0735) (w 0x1734305820f0d56 0x12ec32881f10eaa 0x1abc06f86b507da 0x182e35d85f50682)) (q (w 0x2122309c7ab10dd 0xf641d5861585d6 0x174c4068341066a 0x17d41c580df0d6a) (w 0x23322fac6af0c16 0x149435e86b708de 0x17c429460b8a42 0x18dc32886a90172)))) (q (q (q (w 0x20740f8812104ce 0x182c35d8501049e 0x17d406f83ed0976 0x182c35d838b0ba6) (w 0x18922fac5d30bea 0xfb415a88bf0792 0x1212305c0df0ba6 0xcd445e461b866a)) (q (w 0x105415084a28c4b 0x11bc39e860d09de 0xf2431283dd02a2 0x174c15a83ed117e) (w 0xdfc35d84c301be 0x54635785f50c16 0x182e20e841f0f0d 0xeac312c8730a1d))) (q (q (w 0x54645681508c57 0x1e4a316c3ab0a1d 0x69a317c0050146 0x18ac35e41a78362) (w 0xf6231ac4c30f16 0x17d406f86350c36 0x17f424c461b8ba6 0x22141b782488c6b)) (q (w 0x1cf430684f3049e 0x12d426186bb06fe 0xe2c30d85f502a2 0x17c42041518c36) (w 0x7c414586ab01d6 0xf2442184c10c6e 0xfb435d85210d7a 0x186e45680df0ba6)))))))) (q (q (q (q (q (q (q (w 0xe6c335c83d0229 0x1aac07582eb00be 0xf2442186370516 0x1a5635d85210d7a) (w 0x18dc06e805f0cd5 0xf2c09083950cda 0x2264175881d0756 0xd0435a86af0716)) (q (w 0x1af429186b7066a 0x186c1a0869509a6 0x37c35a85f502a2 0x3e20a8c6af0ba6) (w 0x1304052827d0212 0xe8c17a830b07ba 0xd441dd83ed0ffa 0x4262e9815101be))) (q (q (w 0xc4c19a85090d6d 0x174e02f811682a3 0xe9c14182f5034d 0x17d61b28830834f) (w 0x186e25d83670981 0x135435e85210d75 0x1d14193469589b2 0x1a6e23d86b68d2f)) (q (w 0x216c3ee869f90b2 0x1abc1f186bd05d6 0xee41e285f50d6a 0x232c34f86bc8d47) (w 0x216c3ee844508ae 0x230a34fc2eb07c6 0x20561b5810908f6 0x1ad442886af0d3e)))) (q (q (q (w 0x37c08482b70d46 0x21643ee885a8d3f 0x2052414c6b50d6e 0x42434f84b90d46) (w 0xe6a34fc0df056e 0x6dc23946a3907a 0xd3434f44739196 0x17141cc469f856e)) (q (w 0x20561d980e10a22 0x217a418c4d51151 0xd0445d48418766 0x21260758274908f) (w 0x1762425c8b30cd9 0x2d442ac13f0a62 0x44c42c806900ca 0x172c3a687dd022a))) (q (q (w 0xecc06e885f0b9e 0x2174191485785d6 0xf72433c05f10bb 0x21ce1e58337023a) (w 0x22d443988670c6d 0x194442b866d0796 0x1adc25286830d5a 0x4241fd86b505d6)) (q (w 0x9da42bc0df0d3e 0x1c3db483f907e 0x12f2433c00b001a 0x1d3408b48a18682) (w 0x42423d88569167 0x1d163a2832290af 0xbac39d88b580be 0xca419b873b8c6e))))) (q (q (q (q (w 0x215c35e80df0d6a 0xcbc3a248b98d3e 0x230e34d88bb80be 0x47c31b866d01ba) (w 0xf241ee82eb1086 0x42406f86b51172 0x215e34f88570d7a 0x186245cc29f0a01)) (q (w 0x116431a461988b2 0x23161a883a28c6b 0xb9446148cb8616 0xd443fe83a301aa) (w 0xeec08488430c6e 0x1a7e34f88570d5e 0x215e1dd88cb1131 0x1adc35d838f1061))) (q (q (w 0x11ca461c5230a42 0x1a5446186bd08f6 0x1a7c08480df056e 0xc5c284869a81bf) (w 0x142634f80df0212 0x1aea34ac5250d35 0x42434a869b8716 0x37c0a8850907b2)) (q (w 0xda444a40df8d3e 0x54615b810986ca 0x16e02d82bd0649 0xe64284c3450f99) (w 0xae41904695872e 0x17162e283968d3f 0xbac285853d0641 0x11fc35a453d88b2)))) (q (q (q (w 0x14f61ba82b90a7a 0x1adc19486bd0756 0x1aec35e84c502a2 0xf141b283b90d5e) (w 0x37c35c82b706d2 0x14f419786369187 0x1af426283df0242 0x37c35c86bb0756)) (q (w 0xd941b488c30d6e 0xadc1e283b90d5e 0x5460a8847b02a2 0xadc1b683691019) (w 0x10241ba453d82a2 0xd941b4853d09fa 0x14f60a882b706da 0x14f445483651159))) (q (q (w 0x54415b836d06d2 0x9ac136886682a3 0x17162e2850e8a7b 0x143c2f184a9072d) (w 0x230e26286248953 0x5441ed88c107b1 0x232e34f83749183 0xdea467c15107b5)) (q (w 0x7c43ad48d18166 0x23041c382b691ab 0x235e30184aa9183 0x233e15b8387119d) (w 0x157a46cc47b1129 0x237606e88db80be 0x158246fc11f0cda 0xe1c0a883d9067a)))))) (q (q (q (q (q (w 0x158615b88c1119e 0x1fa460c34b1129 0x93c06482a5039a 0x8c04f87b6919f) (w 0xe8c1d2804306ee 0xadc470c34b0f6f 0x5462b086af02a2 0x1586262847f1179)) (q (w 0x54615b838702a1 0x1e1a45ec0db0bbd 0x126a230c46308c2 0x93c27482a5039a) (w 0xa940d981ee88c7 0x183423184f483df 0x118e30684ef0bee 0x13a6428849f1155))) (q (q (w 0x1474236822b10cd 0x11b626e88350a02 0xb94455c0d5074d 0x239626e851c91c7) (w 0x12a2473c34106ed 0xe5a254c3b301c2 0x542474c0dd0766 0x2a431748eb903a)) (q (w 0x1d3431186368c5f 0x47c336851f0242 0x23b611784e08c47 0x23ae357862311d5) (w 0xdf2303c6070729 0x7c1be48ef8572 0x23ce1d588c291e3 0x1ad447ac4590a19)))) (q (q (q (w 0x1adc437879d0ac2 0x13141bf83dd066a 0x37c35c815111e6 0x23b428e45618d76) (w 0xf2418983dc91db 0x37c15a88ed02a2 0x158435e81510792 0x17e41a4456191d6)) (q (w 0x17e61b488268693 0x28c1ac482791da 0x12e2479c37b06ea 0x12ea47bc4d9069a) (w 0xc3c17e44db89b6 0x23ee0f682a491f3 0x111247ec2b906f5 0x1eda181c3090606))) (q (q (w 0x15a42f847b786a2 0x17c615f83748ad3 0x23fe07b82f7074d 0xa0c480c2270431) (w 0x241640d83dc9207 0xe9425e80d501fd 0x24141c383da920f 0xce419a81509213)) (q (w 0xb44479490b87b2 0xe243bb490d8566 0xafc479490f8ac2 0x24341ef49118566) (w 0x239e05988e69227 0xf8c15c82bf1191 0x1aec1a888bf06ea 0xeec48548c98566))))) (q (q (q (q (w 0x12ba48ac15111d6 0x7c41d289178682 0x22142ef824901aa 0x18143cf80b3049e) (w 0x1e243aa87bd108a 0x1aec35e86b9098a 0x237c357488580be 0x24244218637110a)) (q (w 0x221648a837f02a2 0x22141dd83d3121d 0x245a442c151122a 0x18ac485490f83e2) (w 0x1ae426288850712 0xc8a315c6bb0d7a 0x1e7c02f85df11c6 0x1adc19787550b7a))) (q (q (w 0x237c2b0462b8c56 0x210c31b862b0d5e 0xf4c475488582a2 0x54444283bb0ac2) (w 0x18ac06e86ae8ac3 0x48433686370bbe 0x1d543cf8825023e 0x21bc3ce862d0ac2)) (q (w 0x1af435c86bb098a 0x118c1c086508ac3 0x1a0c35880ed0f9a 0x3b440b86aa81db) (w 0x16f41cb839500b6 0x21bc3aa873d0f56 0x3b635783ab082e 0x1acc23f86150d69)))) (q (q (q (w 0xd041a886af01da 0xcec168863706ea 0xf7c1d586b70652 0xac435d83db0eee) (w 0x37c1c482c70566 0x23a2231c56101db 0xd04315c5590f56 0xb4406e83750bbe)) (q (w 0xe243db83d90d5e 0x11e4464481781be 0xfb408b855b0fea 0xdd41bb82bf0166) (w 0x205c1e78351117e 0x484336863700be 0xacc1c48463023e 0x1af42b080df0562))) (q (q (w 0xc4c15a88ec88c7 0x158641283dd02a2 0x1e2c1de83891225 0x171a2b0c4630ac2) (w 0xe9c3aa80d50f3e 0x158423188ed061e 0x11bc47645c7856a 0x171c31186ae902f)) (q (w 0x16ea2b0c56102a2 0xf6419d86370652 0x15862b083890b8f 0xd0c1a280b70f99) (w 0x3741cb83990226 0x188e34186b10ca2 0x1abc3aa879f0b9a 0xf341de82c70cda))))))) (q (q (q (q (q (q (w 0x118c2b083ab0f16 0x3b607685618d72 0x37a442c20f048d 0xc8a2e3c5610b8e) (w 0xe242e348c98f62 0xe5a2b0c56101be 0x1eac06e886911ce 0x19b41e983ab10de)) (q (w 0x15841de86af079a 0x1d22076c46301da 0xe941d3834105ca 0x92c112821a88c7) (w 0x1040d14561849a 0x171e1b6822c8347 0x1d26159842f0459 0x232a46fc42b0459))) (q (q (w 0x45a1cec2e5073a 0x582465c07f0196 0x104c01081750486 0x98c27f416186f6) (w 0x9fc22a48e389be 0x20be179882f08d6 0x105421784930d6d 0x17c02a808291cf)) (q (w 0x45c0cd81a100b2 0x126c0598455039a 0x239c35b837b08ae 0x10bc16a82e305b6) (w 0x8b2041c0ed082a 0x242e15988eb85b6 0x242c31b833702a1 0x3b41ec83290b76)))) (q (q (q (w 0x24563a685de9227 0x1aaa2d7c32f0b5d 0xe74059808310c6 0xb5435b85af06f6) (w 0x242c116874907be 0x17dc1f783bf0cda 0x1d542de879f0e7a 0xee41dd815111be)) (q (w 0x20e07686af1226 0x1adc2d7845911cd 0x242c116874907be 0x1cf42fb86bd0d6a) (w 0x244c1dc83bb02a2 0x20e04180ed0d5e 0x1abc04183bd0c4d 0x54419d861e873b))) (q (q (w 0xef41ec8329073a 0x12aa041c6af0106 0x20a1cec7890c0a 0x138a041c0ed0716) (w 0x10b413445af845e 0xacc15a81508c3f 0xc2c18688988c4f 0x10dc09d84e291bf)) (q (w 0x11e423f889711cf 0xe4c11688f305aa 0x244e31380ed0106 0x5443c586211131) (w 0xe4c479891305aa 0x188607686270106 0x5460a8829f1039 0xeac1e686230cd9))))) (q (q (q (q (w 0x544163890d1132 0xe4c3aa879f0b9a 0x3b428186b90106 0x1a7a0a8c9130c42) (w 0xecc42546218652 0x129c28546238756 0x185c24986230c2a 0x1ae439e88290bee)) (q (w 0x1adc22c808305d6 0x105421481510d6a 0x1af431380ed045a 0x142e15c88f2894f) (w 0x142c1ff84150459 0x1acc1f287890fea 0x1ad435c8393094e 0x189c076808302a2))) (q (q (w 0x226431088f2894f 0xe4c07687550b7a 0x20c0a886b505d6 0x10ac253878b0c4e) (w 0x223444c462181da 0x24440b0878b0572 0xfc41c987550b7a 0x20c0a886b505d6)) (q (w 0x3b43108503094e 0x5ac2b484668c43 0xb341838489035a 0xc841ff84450896) (w 0x21bc2de87f50fce 0xf9428587550f12 0x129c28286210d66 0x54435a82eb0c4e)))) (q (q (q (w 0xe4c07684e70d62 0x1422041c6b90106 0xe2c07641518686 0xb541ba40838106) (w 0xd5c260416b8ae6 0x129e05c8112859b 0xf3a284c0b306f9 0xe4c44c83df023e)) (q (w 0xe4416d82b10c4e 0x15a6076808301be 0xb542b4872b0d5d 0x3b404180df0722) (w 0x13f426186248ad3 0x20c06f83910ad2 0xf6a2b4c6bd01da 0x3b41c88573823e))) (q (q (w 0x37c1d9866d0756 0x15a435e86af0106 0xe442b483ab0f6e 0x15a6076808301be) (w 0xe442b484d30b45 0x1886076808301be 0x38435584530505 0x7c41cb84bb01aa)) (q (w 0x1aa43aa888f0b9a 0xdec1a080b30c42 0x140412782d502d6 0xef435783cd0cda) (w 0x134c27e82db07b2 0x3b404180df0722 0x10ac21784850ad2 0xe442b484d309fa)))))) (q (q (q (q (q (w 0xeac076808301be 0x134c27e82db07b2 0x20c06f83910ad2 0x5ec21b408381da) (w 0x114e1f283fe81db 0x15a615984dd1019 0xada310c2db09f9 0x23b2311c3c111ca)) (q (w 0x219a313c2b708d6 0x100234fc2970526 0x1fea355c41f028e 0x2fc1bb47b7861a) (w 0x90425f47fb86aa 0x212e11382149053 0x462446c2130505 0x3ac1cc88e5907a))) (q (q (w 0x245e18688089227 0x80a48cc66b072d 0xd8c1ac45898b12 0x205e15a88169237) (w 0x1f1a48ec13f0895 0x1dec13b47c78e7a 0x189e3c586268ef7 0x205a48fc1f1048d)) (q (w 0x137c27f49218f16 0x79c0f5853d10ce 0xaec3d586948a7b 0x177c3c28559057a) (w 0x47c33683b301ba 0x22ea341c6830d62 0x19b431b869581ba 0x1e2a358c11f0242)))) (q (q (q (w 0x248e1ef83dd0722 0x13dc1e9846b0a39 0x5ac28544f79006 0xeac1e283970682) (w 0x248c35784f707b2 0x13de05c885282d7 0x13741e284a10a39 0x16f42f649259036)) (q (w 0x137449284fc8bdb 0x148434d49259036 0x24a63358840924f 0x24b602f892b81ba) (w 0x48408f86370cda 0x11e435a892707be 0x24be04185230d6e 0xe243ff80df102d))) (q (q (w 0x20c35d85250d6e 0x24ce1c4878a9263 0x24bc35e838b1262 0x5ac27e49318d5e) (w 0x156428587ab09a6 0x17c06e81150f0a 0x48435a8637065e 0xf141ef86b105d6)) (q (w 0x24c41ec83cd0cda 0x5ae357892f0d7a 0x13f428a853d0945 0x1e2c0b586b7085e) (w 0x24bc35e893107b2 0x19ac42f416b8d5e 0x19ae02f853d81ba 0x48423c86370d6a))))) (q (q (q (q (w 0x5ac35d85250d6e 0xf641d583cd0cda 0x24bc35e893107be 0xf6a0b5c0830d5e) (w 0x13f435c836d0d06 0xd6c1c7863701be 0xcf419c849f0d66 0x1adc35d847b1036)) (q (w 0xca404185230a42 0x1adc292869a86b7 0xd6c35e8083093a 0x37c2698620893b) (w 0x1ad4236850a8c43 0xbac31b80dd0f0a 0x47c35881210cda 0x249435b832907b6))) (q (q (w 0xd6c35e849d0c42 0x13f2236c16b0d5e 0x11b43c582db0a32 0x5ac24e835b0d7a) (w 0x1cec35a446d8d5e 0x149435b8479067a 0xd6c35e846d0d76 0x1abc041816b0652)) (q (w 0xadc1b1885082d7 0x20aa1adc46f08d2 0xd6c413446d83fa 0x1adc1c483bd01be) (w 0x1af41c586bb0a4a 0xd6e0b58083124e 0x45c2ac879d0a25 0x1aa425180b908ae)))) (q (q (q (w 0x140c26182670546 0x18dc328805f09fa 0x1adc35d842f0242 0x1af415b85230a42) (w 0xeac1de83b90776 0x5ac04183d907be 0xee447042a386b6 0x1af429186b71036)) (q (w 0xa8c1ad816b0106 0x142e1368502893b 0xfbc242804108a9 0xa2c1a9842d01f2) (w 0xc2c1d383a30d3e 0x47c16d833f1122 0x18841de83db0242 0x188414f85028c43))) (q (q (w 0x12741de83db0546 0x188a310c35b02d6 0xcd419c84dd1106 0x5ac24e86211036) (w 0x206a24ec2a306b6 0x1af435b83bd11c2 0x127435d85210a4a 0xd6c0b580830546)) (q (w 0x14041b685ae8107 0xa8e1b584e282d7 0x133c230435b89fe 0x3841cb449d89a2) (w 0x188e0cf82828c43 0x1186210842308c1 0x1a0e07280e90a5d 0x1a6e1e583c7056d))))))))) (q (q (q (q (q (q (q (q (w 0x89c141469f87b2 0x3400586888d63 0xd8c25c46b5800e 0xda43fb473b86d6) (w 0xe9c05383a28fef 0xa5414886b49057 0x60417180189107 0x1d8c16642e38112)) (q (w 0x135c25d48e18d12 0x211c42c420b8416 0x42c0da8052908f 0x249606e811480a7) (w 0x249e3df85990fd5 0x70a497c3c10749 0x180c23149318282 0x171c27e44638fce))) (q (q (w 0x8b4473880c8b8f 0x24c63cc893091cf 0x70a1b4c3690749 0x63c3a945838b06) (w 0xda415b47538fe2 0xddc16983698ffa 0x914141493586fa 0x246e48d837a926f)) (q (w 0x85249cc0a1025d 0x24ee26084b90452 0x1fb249ec45f0a19 0xd44260493f86a6) (w 0x12e411484c09283 0x854260494386a2 0x240a4a2c3511286 0x1f3c13b4947833a)))) (q (q (q (w 0x1f3e3e782729293 0xada4a5c5e90891 0x86c124494d857e 0x15843dc813b02ea) (w 0x25460eb863a929f 0x6fa4a9c603095d 0x7f411c49558f32 0xab41f987ca92af)) (q (w 0xb7c16a837a92b3 0x257628c85ae92b7 0xda23e7c7cf0389 0xda61be8377057e) (w 0x6fc1398141123d 0x9ca0dfc7990a76 0x504402491f83e6 0x12c02687ca900b))) (q (q (w 0x25861f284ac92bf 0x89c22a827b0429 0x200c235851d061a 0x134c25d84b90152) (w 0x89414685fe861b 0xc3428088350bba 0x134c25d84b90152 0xc361978784851b)) (q (w 0xe9a4b1c0b90f79 0xcbc24d49658776 0x1e563ca81c492cf 0x2e44b4c06b0f79) (w 0x25b60a5879692d7 0x1a4b2c2f312c9 0x36c33d496f84da 0xa1c2ee49718dba))))) (q (q (q (q (w 0x20d428082250bfe 0xe2c25d84b90152 0x1fa63f4851e844b 0x6560ca852f0aed) (w 0x169a4b9c1e10c89 0x1a4bac00b000e 0x17fa4bbc1dd03b6 0x1a324bcc1dd03b6)) (q (w 0x5924bdc00b000e 0xc8a0b2c1cb0906 0x344bd45b98b72 0x16de2db832292f7) (w 0x25f619782eb0fe2 0x25fe25d861b0b0d 0x72a4c0c1b70a39 0x12ea4c1c17902ea))) (q (q (w 0x1ebc1e7498581a2 0x120c3f649879132 0x14cc2ec813e9313 0x262e1758320827f) (w 0x1fb24c6c2eb0645 0x260c0b2498f86aa 0x25be135896e82cb 0x19124c1c30f0ffd)) (q (w 0xfb24c8c649098a 0xf3a4c9c47908f6 0x1b1a4cac3db103a 0xc5402a499787ca) (w 0x228218ac081010e 0xacc1e748a18986 0x266e41289998562 0x30a4cec26d0549)))) (q (q (q (w 0x72a4cfc3770046 0x55e0ef815700de 0x77e19b833b056d 0x13fc28082df1161) (w 0xacc45885029343 0x268e4d084e306d6 0x269617b80f1074d 0x21724d3c4170929)) (q (w 0x10c07c485d85d6 0x128c23d84389353 0x26b640d83d89357 0xb124d7c2eb0731) (w 0x26c61ac88f3000a 0x224e29184591125 0x13ec0bf82df0875 0x26ce0c7844689f7))) (q (q (w 0x91a4dac42b056d 0x1d0c42d49b784ce 0xb6c21d474387ca 0x26e613385028877) (w 0x7744ddc2650549 0x26fe054821a937b 0x259a4e0c229096a 0xad419f49c38a6e)) (q (w 0xbac38e49c58566 0xddc4e08248938f 0x118a4e0c2670b46 0xb5444a4463877a) (w 0x176c20049c986ea 0x91c050821a8bb7 0xb5428149cb8496 0xff40e149cd86ea)))))) (q (q (q (q (q (w 0x7ac0f386b487fb 0x274606d866e939f 0x274e0f281e90d69 0x1fda4eac7ff07bd) (w 0xdb44ae47f78712 0x1fc629187f092bb 0x1f522ffc00d0bfd 0x148c3f547d58a42)) (q (w 0x243616c890c8fd7 0x27324acc12912b1 0xaac1a4438d871a 0x249e29189268693) (w 0x1d1a0cac1250329 0x148442247478a4a 0x11861fa8460908b 0x182a1fbc3f70939))) (q (q (w 0xc03a449d87ea 0x244a3407380e6 0x182e291875280eb 0x12ea3a9c38b130d) (w 0x23c2272c61b09ca 0x1407c461b803a 0x2e432a48f18006 0xf9420049478d7e)) (q (w 0x86c00287b8930f 0x27360af89a08f73 0x165c12f49d78496 0x105c394425f8a82) (w 0xcfc1ec45418e2a 0x165e15982b506ca 0x13fa208c4110975 0x8a412449d9845e)))) (q (q (q (w 0x105c39249db89fe 0x342d249dd8e22 0x7740ed89770016 0x2c00685b492ef) (w 0xbac22549df800e 0x278e04f80c293c3 0x44608882eb1191 0x112a464c20f12fd)) (q (w 0xf5c25145eb8bd6 0x13940ad83ec93cb 0x96c056822293cf 0x27a61e587fe8447) (w 0xbdc4b2847708a9 0x1e04262897488ef 0x1c005800d0b6a 0x2c006813093d7))) (q (q (w 0x81c2ff49ed800e 0x27c6006812a93df 0xd9c27149f38016 0x27de197864493eb) (w 0x27e639184c50e3d 0x27ee33f83b30df9 0x239a4fec4c50d9d 0x8bc28049ff86da)) (q (w 0x2ac056895e9403 0x12e2501c107020a 0xd440114a0586a2 0xd40258106940f) (w 0x282e2618a049413 0x1fc243dc2f710f5 0x922295c7eb0a56 0x283610788850042))))) (q (q (q (q (w 0x840ac89ef0491 0xb6c16c85028043 0x83c10384e2941f 0x284605f824889c7) (w 0x27ba509c15f048d 0x2856124824b02b6 0x143a461c5211185 0x185c450c3971142)) (q (w 0x285e3aa873d0b9a 0x10c450cc35b1371 0x564060824a9437 0x13fc151850282b3) (w 0x8ea151c26d085a 0x9ac4f64a1d83fa 0x2c006864e943f 0x1c2e8464f800e))) (q (q (w 0x4b2510c00d0016 0x1392511c00d000e 0x2896133826513da 0x1d7c513c0db0ce9) (w 0x252c3b04a29822a 0xc7c225494b831e 0x1d043ee81c5080a 0x63c139859f0f1e)) (q (w 0x169451083e50296 0x11f423d847910ce 0x25d4145897b03fa 0x1c4f685ff0f52) (w 0xa4c14b800d0016 0xc7c12386b4863f 0x17fc00680070256 0xc7e14982970016)))) (q (q (q (w 0x9d40c780db0cf1 0x28a42ac877d04e6 0x28ae26984fe90cf 0x2792513c0eb144d) (w 0x267427f85030a2e 0xc7e18f81eb0862 0x279627e83d10a39 0x128c4f284dd1035)) (q (w 0x13e421788cc93cb 0x13e618f829d13ca 0x13f426e85151359 0x145627c846f1006) (w 0x1e2c4f2c29f07c1 0x200c28a842f0942 0xc7e18f84f908de 0x1b22250c47d0105))) (q (q (w 0x19c227cc6bf031e 0x2e432e451581ba 0x28be4c686c8945b 0x28c60e087590ebd) (w 0x1692007c00b001d 0x1696005800d000e 0x15fa4bac00d12e9 0x1de41914a338296)) (q (w 0x17432047798382 0x28de02e8a30946b 0x1c4a4aac9550a3d 0x24d251cc6cf0296) (w 0xb7c395493586a2 0xb643954a3b85aa 0x101c4e44a3d85a2 0xadc3db85f50e56))))))) (q (q (q (q (q (q (w 0xe943fe87ef1476 0x148c42d47b786a2 0xc9e0358326947f 0x142a520c0db094d) (w 0x1ac2bf4a43885a 0x291e0358116948b 0x26ca031c0630a5d 0x12040d14a4988b2)) (q (w 0xdda0d1c455105e 0xcbc31a482f8142 0x1dec1cc4a4b8a46 0x293602e81148ef7) (w 0x134409f4a4f81d6 0x10842d8413f898a 0x95c129853294a3 0x29563ee844694a7))) (q (q (w 0x1ef2073c0e70a51 0x295451f4a578166 0x12742004a5588b2 0x296e18d83fe94b3) (w 0xe6252ec141047d 0x1712220c5110882 0x22822e2c3410986 0x1dc2450c79d0f56)) (q (w 0x4623b8c3bf023e 0x298613b8a5f8efe 0x1402531c537147d 0x217a532c4d704d6) (w 0xcf41f04a67907a 0x24141c783da87c3 0x29ae0fe88c694d3 0x236a536c2e51175)))) (q (q (q (w 0x1df43f14a6f81b6 0x29c605e81168fc7 0x109a3efc2eb0fbd 0xb2e20084050596) (w 0x39a171c2e30945 0xeec40140e381c6 0x5240a187c881cf 0x1fa2213c187031a)) (q (w 0x7541fb47e9831e 0x9be13787c494e7 0x200a53ac8030eed 0x29de1ee83df0796) (w 0x462031c06700c5 0x1e2c1ed4a798eae 0x11fc1f8841294f7 0x29fe3ac81c094fb))) (q (q (w 0x2952540c2091111 0x8a44d14a5587ca 0x235413a49a19342 0x268e261874691ab) (w 0x1e9c51582df01d9 0x10dc16f850081db 0x136a16fc8e309be 0x105c3a544db8412)) (q (w 0x21bc3f3844a89bf 0x238e2f382ca8e97 0x2a0e113822b048d 0x1fa542c06b0ebd) (w 0xbac3f240298052 0x2a1e0aa89ca8fcb 0x2a12544c33b0f15 0x25243b04a8b8e9a))))) (q (q (q (q (w 0x13143404949831e 0x1d640e24a8d8cfa 0x22842ac4759822e 0x2a4621a8502951f) (w 0xdb42714a93856e 0x2a564ae850089c7 0x23e2511c00b1445 0x91a022c045089e)) (q (w 0xf407d444f8256 0x19ec06e86f881f7 0x24c6498824a91f3 0x147c54bc74d1249) (w 0x147c05989309533 0x1d6c43149318f7a 0x2a6e0f888c68eb7 0x21c254ec15b1395))) (q (q (w 0x27bc4444a9f831e 0x10b4218870e9543 0x2a8e0a0814b0306 0x3e003800d001d) (w 0x1afa114c2290bfd 0x13742804aa581d6 0x113e097844e89bb 0x1a5a3e9c7d30e35)) (q (w 0x126a553c2a70552 0x5044aa4aa988c2 0xe640a8839692ab 0x1c00685ac9557) (w 0x342d545ad8016 0x1e1a2d5c00b000e 0x1a3e379868f0dca 0x1a6438286eb0f0d)))) (q (q (q (w 0x15a62b48a928dcb 0x9e2379c4d709fd 0x22ba2cec4b10b3a 0x17ac45b48af831e) (w 0x6bc51145eb831e 0x22de0a58986835f 0x173a549c0db0229 0xbac34a4a97952e)) (q (w 0x1b6c52786408d2b 0x2ab60358a92949f 0x27b2557c06b1451 0x277a558c2970526) (w 0x1efa559c2970526 0x1b8433f8ab581b6 0x1b740c78716956f 0x2aee3af86e29573))) (q (q (w 0x1b723e7c18f0f9d 0x1f8c2ac495192a2 0x27464e886be8fc7 0x2af631d80db0c65) (w 0x167255fc97103ae 0x293c37b459d87ca 0x2b0602e8930949f 0x1a42561c26113bd)) (q (w 0x1a46006800b000e 0x734562c06b1261 0x1d342a388ca958f 0x7940f685aa9197) (w 0x31e06381049593 0x5cc0bd88851431 0x2492565c2650276 0x1dd2566c68100d6)))))) (q (q (q (q (q (w 0x18431e477584ca 0x2b3c0eb81c2959f 0x25d2567c6f90c7a 0x2a0c4e54ad1908a) (w 0x45441e89ae95a7 0xa54148897495ab 0xa54148869095af 0x2b6e2ff87a895b3)) (q (w 0x92c1be80250fd9 0x2b7e22883a295bb 0x103c2c3836b0e55 0xdae1a8897f097a) (w 0x161c15a836d10a1 0x25fe55d86fe8b0f 0x2aee13085ff1449 0x17431e80eb0c75))) (q (q (w 0x228a570c1170226 0x28924f3c13b13ce 0x3040984a2584c2 0x2b444ef4ae3817e) (w 0x2cc4b44ad18d4e 0x2ade55b871a95cb 0x276e13389db1431 0x286639188450e3d)) (q (w 0x2b9e371818f0e39 0x18bc2b08025129d 0x2a72012c37706f6 0xa1c55045618276) (w 0x13ec209494f84ce 0x286650c872089f7 0x286e132813b1435 0x1e4e2ff80070f25)))) (q (q (q (w 0x27c6005800713e1 0x134c3d3836f0971 0x13ee1b884fa953b 0x25c4321805d1291) (w 0x2552574c6dd0e2e 0x37436a4955831e 0x2aa424c4aeb8ce2 0x166e2cd8ab69553)) (q (w 0x259a55bc457100d 0x22222fec1d70bfa 0x1745494aed844e 0x2bc62fb849a95df) (w 0x208c0f48a810535 0x1ee44e54a81854a 0x11644d347b99112 0x2bce32486410c86))) (q (q (w 0x82451087e912f5 0x2bd60dc888903e2 0x1c7c38b89f912c1 0x1c3426288f492c3) (w 0x2bde38787150e22 0x219204cc0990691 0x1cdc33a4af981b6 0x116443e4afb90c6)) (q (w 0x2bfe23d866095fb 0x75c3b5c76b0381 0x2c0e3f586f89603 0x19e2582c4c50e8d) (w 0xba3f2c6750fca 0xbe040808505ba 0x2b22040c0610c89 0x4ec15142dd83d2))))) (q (q (q (q (w 0x269e29289a68547 0x165a50dc31f1435 0x4a409f459786c6 0x4fe09384268253) (w 0x2aa2213c1270f91 0x136423947c98a42 0x136616c890a88e7 0x18d2094c3f90251)) (q (w 0x11ac0d146358a46 0x1c844b0870e8347 0x186c00f891a9217 0x186e0f489ba803f) (w 0x246e12489bf15b9 0x27141ec4961853e 0xe8c10889a89377 0x270a4dfc4c1074a))) (q (q (w 0x20f431049c383ae 0x22061d588809553 0x2ae4564c1d70c81 0x1df413b8b07831e) (w 0x1e3c3b04b098ab2 0x1c9c38f8719147e 0x1fc436d4b0b8dbe 0xbee17d8806961b)) (q (w 0x19c2587c0e10d01 0x206a588c6d50766 0x21142a04b138772 0x1744924b15913a) (w 0x192437f8681162f 0x2c6e14a89de9633 0x3ac4a44b1d8522 0xa1c14289de963f)))) (q (q (q (w 0xa1c14289749643 0x2c9614889de9647 0x26da593cb1d0cfd 0x1c005800d0256) (w 0xa145658b298bfe 0x1e7c5144acb8366 0x209c1ed4b2b8eaa 0x11644d34b2d877a)) (q (w 0x182e197860a965f 0x82411784111505 0x2541f982048823 0x63c13b8a490eca) (w 0x6204ac4590fd2 0x163200cc3df05c2 0x8162888133076e 0x1212170c06b0649))) (q (q (w 0xef41ee43f38372 0x1fa60ee80828ecb 0x1622524c20d025d 0x2c544ee40018002) (w 0x236c31f4589913a 0x1f543334b318f76 0x12040414b338cc6 0x18c4537864a966b)) (q (w 0x2ce62418082966f 0x139259dc5891431 0x22043f54b3d850a 0x2cfe1bf88819126) (w 0x2c925a0c3330b19 0x2c9615281dd03b6 0x7740ed82910b55 0x279c4444b43854a)))))))) (q (q (q (q (q (q (q (w 0xfb410788c908fa 0x28d449848c988f2 0x1cf42fb849508b2 0x28d65608646892b) (w 0x18fa5a2cac10c85 0x2b045794b479582 0x1cf42fb8a35168e 0x234c1234af38242)) (q (w 0x73416e8b4491a7 0xefc48682b6968b 0x20741ef83db078e 0x264447a8640968f) (w 0x2d2e0eb86491693 0x7c402e8a570491 0x4845a5890b0c86 0x180c39e861715e6))) (q (q (w 0x75c3234b4b90de 0x2bcc5a587210242 0x2d2e0eb8a4a95e7 0x13d25a6c1210c8e) (w 0x183c08b807f0192 0x17ec3a685471196 0x32619789670c02 0x17ee331864513ba)) (q (w 0xd6423b8021089d 0x35413d820d0b2e 0x454125824915ba 0x1d543de879f0166) (w 0xa94090806b07de 0x862428ac7050e 0x45c05982870f25 0x11de03587550f3e)))) (q (q (q (w 0x183e46183ab07b5 0x99423b479386fe 0x86041802104c2 0x11de10783ed1679) (w 0x176a465c06b14f1 0x1acc1d984171142 0x1abc35b86bb0d7a 0x35407b88cb0cda)) (q (w 0x139443580ef07c6 0x4dc09581410166 0x28344428a110492 0x83c23b8287144a) (w 0x37408840218042 0x288459785aa81df 0x4460ee81cd12ee 0xa1c39e85f7050a))) (q (q (w 0x4de43c81ca8257 0x91c125827b0166 0x16ac4f588f488ef 0xa1423b81551442) (w 0xa1c39e86170256 0x4bc0ce81368257 0x81c4bc80b30182 0x504123824b041a)) (q (w 0x1c542a083e50802 0x1fd439387230e3a 0x9f41d3412f8f12 0x5541d589fb048e) (w 0xb941448b210fd6 0x1c4c38d83e510b2 0x4bc09587250e42 0x1f9c39e86170042))))) (q (q (q (q (w 0x76c088412b90de 0x13c420b85a48223 0x2342097c5ab13d6 0xa1c09741378572) (w 0x984127873d0c1a 0x994590812b04ca 0x83c59e412b8256 0x8424083ed0256)) (q (w 0xa9457980828043 0x272c0b987b88257 0x11dc09d8aec88ef 0x298c088412b8256) (w 0x7740dc87a30b56 0x23bc201411183b6 0x86c0a082450152 0x19e210dc2271396))) (q (q (w 0x1b6c5108863052a 0xc7618e88928bb7 0x176c43182910cf1 0x100c3de831d0db6) (w 0x91c059814102aa 0x1d3420b821b0492 0xc763c487f50a3e 0x91c1af814114b1)) (q (w 0xf940f881f9073a 0x230c286845d08be 0x27e438b890b0dba 0xc7438f86990dd6) (w 0x185c30187f515ee 0xc7639e886f0f12 0x1e243fa821b11a5 0x1c7438a854107ca)))) (q (q (q (w 0x1e1a2edc7270e46 0x504200841b0832 0x132c181818b15a6 0x14342888447099a) (w 0xf9430b87410fba 0x1c6c39e8a3f08b2 0x1c2439087130dc2 0xc7439286a10dde)) (q (w 0x4ae010812b0bb6 0x1c6218ec11f168d 0xdfc30b84c51102 0x1cf430684f11676) (w 0xdec05988628997 0x221c18e82b9151a 0x1c9c38e86e307ca 0x1d3420b84f10996))) (q (q (w 0x1fd439e860d0a3e 0x8459d837f0f12 0x2bda265c12b049e 0x21f22edc73d0c2e) (w 0x127433d845d076e 0x13c41c081f9063a 0x1c5c330890b0dba 0x1a64375872313f2)) (q (w 0x6a42ed84cb0e3e 0x1834301837f025e 0x8439e886f1676 0x4ac1328261049e) (w 0xd842668786863b 0x1064288850d0606 0x1c2437786a10836 0x185c0d483e508b2)))))) (q (q (q (q (q (w 0xc0e51f87dd0e7a 0x11141818a5b1125 0x11641f287410fba 0x1c4c38d89df147e) (w 0xc7439287290e42 0x4ae095826104ca 0x14442618a051621 0x46c4a843038a1a)) (q (w 0x74415280950606 0x11644d38767039a 0x4843244095894a 0x6fc0e681d7054a) (w 0x12520e8c6e315ce 0xf2c14d43038242 0xf7c1ee81b30ffe 0x73424d83290606))) (q (q (w 0x4845648302863b 0xc7409d8af48607 0x25418182a50366 0x105c1f6823103a2) (w 0x185c2fb851f0a76 0x25643787e70e7a 0x16142c6833303b1 0x1f1c0b685490266)) (q (w 0xa6c0d4888106fe 0xd8420b8893060a 0x143426883f90fd6 0x22020b6c11f08b2) (w 0x82412484bf06de 0xa9428684c302da 0x105c22c89a7039a 0x746059873682db)))) (q (q (q (w 0x8244a182490dfe 0x76637183ed0222 0x1d3443180db11a9 0x1a02181c51f0a76) (w 0x7641528303023e 0x76628f874d0dc6 0x250c12481d10ded 0x1b6c1f681110412)) (q (w 0xc0c08f8678860b 0x5b436d8305054a 0x1cbc04a808303b2 0x17dc30b87f50e5a) (w 0x147c39e87890e9a 0x4ac01083ed082e 0x5b60c781be812b 0x250c12481d10de9))) (q (q (w 0x5b404189770412 0x19da0dfc74d039a 0x281437a83b3023e 0xa943f5850d0986) (w 0x147c39e8617037e 0x1c5436c870d08b2 0x4ac01083ed012a 0x143450586f4812b)) (q (w 0x20a0dfc5110766 0x235443141d982da 0x19dc36c87bb060b 0x9240e886f8863b) (w 0xfb408882091286 0x47c33d41118dba 0x73408881d883a3 0x1b7428f874d0e2e))))) (q (q (q (q (w 0x19ec4b883048223 0x1b7428f853b0e9a 0x25408882a5023e 0x250204ac12b0042) (w 0x20a41bb411183e2 0xc161988b408413 0x1cf43e38617167d 0xcc620b8095049e)) (q (w 0x3ac57d83b3018d 0x31e37b811f0cf2 0xd342f181f1097d 0xf6c14a83cf0cf2) (w 0x281437b80c7103a 0x18341bf84f10986 0x1f1c3a685550a76 0x197c510851f0e7a))) (q (q (w 0x841f683310db6 0x994130824f0256 0x1922063c417012a 0x4844bf833180be) (w 0xf3c1a682088667 0xccc40e83db052a 0xdfc27884c3140a 0x1cf43e3874d0c1a)) (q (w 0x105c06386a70a3e 0x93c095802107da 0x31e04a826504c2 0x19dc104c2950b49) (w 0x116439e8617037e 0xfb406387150e1a 0x25413282610256 0x28141a88586818f)))) (q (q (q (w 0x3842208870837f 0x1c8c0df86f90766 0x1eac39e86170e2e 0xa5433d41bf90de) (w 0x31c36e85ab037e 0xfb404a826104ca 0x27ea04ac12b0042 0x31e288850d1416)) (q (w 0xa9459281cd03b1 0x6fe370851f023e 0x76613082651635 0x1cf430b80c7037e) (w 0x1ca4390871b08b2 0x841f6812b012a 0x20c4a88ac0812b 0x120444440c78c76))) (q (q (w 0x6cc0b9829b044e 0x2222095c2a515a6 0x105c240821b0fa2 0x14ec18e8a3f0e82) (w 0x8404a851f0e9a 0xc7619f83de837f 0x4ae010812b0129 0x4844b885df0c85)) (q (w 0xd8628f874d0667 0x4ae010812b037e 0x2a04411813d0535 0x2afc08a41bf8902) (w 0x147c3a6806b1262 0x20c0df83b78242 0x254010812b0902 0x1fd410d875a8257))))))) (q (q (q (q (q (q (w 0x1a0428f87890e9a 0x157210dc6e30e2a 0x48408a86491386 0x20c1fcc06b01b6) (w 0x1a0410d8481037e 0x4ac39185410dc6 0x17ea095c0950042 0x13144c881d700ba)) (q (w 0x1eec526863e837f 0x4840df84f1082e 0x1cf4306851f0e9a 0x841278095166a) (w 0x6fe01083610256 0x13c424d8a730925 0x86e20b872d0e5e 0xe0c10d88c30e21))) (q (q (w 0xf6c19483ab1666 0x93c59d837f07be 0x14dc39e86170c1a 0x4ac0df8a3f0e82) (w 0x1c7a1b0c095166a 0x2cec1bf83610c1e 0x6fe0df812b049e 0xd8609088bd0c91)) (q (w 0x218c08a80b500c5 0x20c0ea813301b6 0x1a0438586f10d4a 0xca424d84810dc6) (w 0x13c4264836107be 0x17dc306837f0e9a 0x6a439e8b150a3e 0x1a0435386670e4e)))) (q (q (q (w 0x6fc39185410dc6 0x98412780950042 0x18ea031c12b04ca 0x1b6420b81210bfa) (w 0xd4406a87f2837f 0x1ef451481150166 0x6fc28f874d00d6 0xb1c44d8894837f)) (q (w 0xf7c40e83290436 0x1cf430687c706fe 0x13441fb82048437 0x1cfc2118421099e) (w 0x81639e8617113a 0x13441fb81d50f91 0xca41d5850f0a22 0xe0c1c083df07b6))) (q (q (w 0x19740d4820506fe 0x1b9c38086770b4a 0x1d0430b821b0d26 0x75651f873d0a6e) (w 0xf7a102c34d1129 0xd861c4899b147a 0xd443fc87ff1129 0x93c0df81d48703)) (q (w 0x20c095826504c2 0x8404a80630902 0x285c0f885e2837f 0xe0437c83b301c2) (w 0x1d3429d833306c2 0x6fc36e867b0a3e 0x6fe010809500c6 0x1f1c1bf82051329))))) (q (q (q (q (w 0x1a041fc83610702 0x1c8c38a85410dc6 0x18c2408083037e 0x254010812b049e) (w 0x4ae09d8a8680c7 0x27ac2d287930e8d 0xa4423b81dd12ea 0x18c08f82a5052a)) (q (w 0xdfc5a341bf8042 0x18c08f858903ab 0x11da0dfc1bf049e 0xa945a182058522) (w 0x16aa1c1c021023e 0x98413283f7852a 0x6fe03181bf0706 0xa4423b81dd0d4d))) (q (q (w 0xe0e08f82a5052a 0x9841328295025d 0x1cf43068383049e 0x4be0318021037e) (w 0x2cc4b388b30c01 0x7a4125863b037f 0x25ec035841702e6 0xf721c1c1cd0db2)) (q (w 0x126c19483df13d2 0x73420b8a3f0a6e 0xb9402343f9854a 0xc8c0c280d50092) (w 0x1dcc139827500fa 0x15642ae877d0a8a 0x30449c832f022e 0x18fc03981f10166)))) (q (q (q (w 0x5cc0f482470496 0xe0c1fc85a500d6 0xa940e682910106 0xa944118291168a) (w 0x86a03ec083023e 0x82451f85370e82 0x994130824f0106 0x9941fb811f0902)) (q (w 0x1204031807d04c2 0x1f60108095025e 0x7a412581bf0c91 0x73403586a702e6) (w 0x47c15288230522 0x99414a8aba837f 0x1c8c2a081bf0413 0x4bc240808300fa))) (q (q (w 0x20a031c09500c6 0x25433f8481155a 0x84370851f0e9a 0x814152407d80c6) (w 0x47c0ec812f964a 0x86031802100fa 0x7344ef81e91469 0x47c15288230522)) (q (w 0x1204041807d0412 0x8604a80630042 0x25a405982871429 0x120c14f80830042) (w 0xedc04140638042 0x197a04ac06300fb 0x292c422807f0196 0x2afc5a48b0b065e)))))) (q (q (q (q (q (w 0x1d342a38617022a 0x1fe035851f0e7a 0x25a2065c1d70c15 0x29bc324407f80fe) (w 0x1fe03f86e30d02 0x254127812108fe 0x25603180210106 0x2520dfc2650ac1)) (q (w 0x157a04ac0210906 0x4844b8864300ba 0x18c04a84830106 0xa1c4f640638042) (w 0x83c4f3828509ca 0xecc450409588fe 0x219c3df81f10dee 0x28a42ac877d01b6))) (q (q (w 0x19e422c87e483b3 0x28a42ac87e703b2 0x81606d827483b3 0x84031809500f9) (w 0x190c3cf8a4c80fb 0x25c43df81210b42 0x1daa104c6dd0e2e 0x19240eb821b80ba)) (q (w 0x1a0457380db0242 0x1b6a1c1c7230dc6 0x18ec4a8847f1496 0x103c1be43b78106) (w 0xdac2c382410972 0x1ac0ec836b86a2 0x1f409083b708fe 0x8403180950106)))) (q (q (q (w 0x254041847f0412 0x20c1c1802100c6 0x84031809508fe 0xc72031c0210906) (w 0x104c15f8371103a 0x7bc0ad817b142a 0x20a03ec2a50366 0x18c15281cd158a)) (q (w 0x2b443c989748413 0xcfa18ec24f050e 0x2cc40e83df0ed2 0xe0e50c896906fe) (w 0x98418e82870d4d 0xc76031820904ca 0x252203fc07f0705 0x28844bd80db00d6))) (q (q (w 0x7960e681e50b5a 0xcdc0ef87ff1031 0x19f407786fa8707 0xf41d488c30e32) (w 0x16403b803f0756 0x104c01783db06e6 0x2cc12180c109f6 0x64194843b0706)) (q (w 0x9840f287c5036a 0xfe1f8808304ca 0x1a0457380db10e1 0x8403f803f0dc6) (w 0x20c104824f00c6 0xfe010847f063a 0xa940d984110535 0x1b6c525863a80ff))))) (q (q (q (q (w 0x7660358ae903b2 0x254455f8b091451 0x76603581d90413 0x1a0432486950dfd) (w 0x7660ec87230e3a 0x1b52121c47f06d5 0xc7633886db01de 0xc743d98a270231)) (q (w 0x1ffc1a683750572 0x304017805903be 0xca419b83830166 0x7943e281b50032) (w 0xbe041826504c2 0x20c03f824303b2 0x8401f847f012a 0xfe010848300c6))) (q (q (w 0xfa031c1d515a1 0x47c01f41d58512 0x25ec4aa8a2083b3 0xa941488ad3039a) (w 0x93c130806283cb 0x840ec81bf03ca 0xfc14a81d50106 0x22fa031c02108fe)) (q (w 0x104c1b8837302c6 0x14dc13a8b0c863b 0x4642ac855d0efa 0xf74085832901aa) (w 0x1ffc05883cb00a2 0x103c25b8375070e 0x14605981f1063a 0x1b8c5738a310dfd)))) (w 0x2ae451886f88163 0x14605880510dba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,810742502202146832),(11,127242025229758921382625287),(12,7674638260567306018956),(15,8929205998867360899207),(16,9298276037814033768576),(17,14497235079),(18,73148498561838757839224982),(20,82209907541635740163252238),(22,954875282531164297),(23,343045005903301583324217094076120408752273),(28,126033247002113479417102347),(31,76171477301746724296982649),(34,15906463915),(40,56998266272874703214612712967745459059629227527142069337977296170671266979854),(41,544755278406032920444406988938),(45,1504258905759424519),(49,623996742129952861760974225529),(57,11678122127),(58,8929066404873044705419),(62,4868350301485759466707407875604624),(63,623995230566606780023377756316),(64,1089950282311655439),(65,1425454),(74,9298276039463368351927),(76,34458075586179676921987123),(77,127242468005662085500534803),(88,623992510003897268196876869646),(99,594267440696820685732303601722),(100,316949224232533254316272787470),(101,37783101309035418944151566),(103,3122240455364105195389349438561857214248787978),(104,1859759),(111,133604085973038),(113,14351864159359312551942),(115,136904030511321),(118,76473745663680668939780273),(119,3948013103322346209294),(125,981870491076804751),(126,119859250954395),(127,172635338530842),(132,126458669998280),(135,1771099121151069306894),(136,133605831172147),(148,37783396502000237560561704),(149,8929061902373466005673),(150,94018043199622),(151,5030636814204726034591514482679928),(152,124804368777350),(153,14905419600110310195234),(154,92918531571846),(155,14496096279),(158,1080963428049485968),(159,247607957310063223079140941863),(168,284756435538809090376894529542),(169,10847144912192706764806),(171,788223404620783751),(172,101167352062087),(176,70126220951342822276407470),(177,131955892592797),(178,55919534564749182701256838),(181,9298280542512569057464),(182,130873009199320292917641263),(202,163425616307353245215308726278),(203,10994736881380184383498),(209,626468692609219500911581560987),(210,1053944579064430763),(211,579422437386234018282077536410),(215,98967926169768),(223,1089998115900416169),(232,131952200777756),(234,76171477301748925132177529),(236,76171477301746724632526969),(239,14228791441),(242,329432214871328944950199459169166139850799),(247,8855265913380808163472),(257,11289668611578937106450),(258,172627285393437),(260,4868357726708106520149413069185038),(261,1121529913046163637),(266,837769598330101906),(267,1089973376620331187),(268,1089971177462849682),(269,216198623455821841),(273,130870684607796143062229017),(274,1121530463943147702),(276,134702188298408),(278,9298280542513307254996),(289,76171477315283915686486199),(303,247605237042488134778759692312),(308,1121523865061089449),(311,9298276008124199911580),(326,9335174031210683580598),(337,1135044011537260713),(343,14794739153262386675778),(357,891425031574052344718489354278),(358,1094498968963268755),(366,98967925956720),(367,626472924366146514227314466984),(368,183623811121199),(369,72846488431829688939323532),(376,12175328519691929477130),(381,73148720008353628869181578),(385,828762945340530717),(386,122407908650548009959440401),(390,62127104802833),(394,435806883542358030672054009992),(399,16980582641),(403,183623408468015),(408,138548129792015),(409,10552618576337819631728),(419,1522266157712302098),(420,34458075586179676921987090),(429,76171514204269013099806900),(432,1135040710250332316),(436,1040451924539949206),(444,8486475166888049688710),(448,1094503917504127176),(449,114909703749777),(454,136903292166328),(462,576524531696156754),(480,139103053766856),(496,1085488470972170385),(499,194621209395299),(500,136355885244595),(502,15705358563),(503,16242229475),(504,16242262243),(505,131957100691503),(507,1080962877890994288),(510,91277773661069779199713294),(530,13282160193960348811304),(531,2028404386284037923462673126735878),(551,828762946549137542),(553,13208386729564038815814),(560,2535600816102142132265419658395682),(561,126039851733699377004109922),(562,13429788191944845393964),(563,13429788193594314162220),(566,1950121864529895450),(569,9335147007963584700620),(570,1135037413930541228),(571,599232499111769452597506089134),(590,2454431560583041301546289728946210),(592,1974318),(595,157233853972505),(596,7708172398800220013494626989596701),(620,1135044011537080521),(621,1139544311555612853),(622,1139547609419653304),(623,4722911480553876881456),(625,9298262516566905512115),(626,9298276039463032750258),(628,5050916749138479490110685816955084),(635,252231819058159630),(636,8633913996085943459883),(644,14094483479),(645,136904768684201),(650,837755298705260571),(655,3539072),(659,1819525176280154224),(660,14351864145614343323654),(661,4612194984015327526960),(662,126033542186047456325828627),(663,14942159955973048975366),(664,15089733908562725388294),(665,15089887040847405711394),(666,3449143),(667,3481969),(668,138554572283928),(669,3547451),(670,481935743770664974),(671,14315123789751604543522),(674,3481873),(676,14647165183078376472610),(677,14794739135668052885538),(679,3449113),(680,3416349),(681,3514653),(683,3383583),(687,8590147598),(689,1801510777770672240),(690,3187043),(691,3186983),(692,626472924366146531820909822121),(693,14647165200672710262850),(694,990912324880752787),(695,3318091),(696,8590114833),(697,14765719709),(700,3383599),(703,216198623187353614),(705,316946806048744545341571121166),(710,14942313105852063088706),(711,2176963526167573512214),(712,15532703475857474396182),(713,1292563883072208918),(714,3547447),(715,131955691249808),(716,3121467),(717,74962034730088806090735663),(718,284758551601710761349782781978),(721,136905573990583),(722,1035926881885814886),(723,1089951383434608754),(724,2028448957264014187361744988487686),(725,1080962878159519856),(726,810742502202245148),(727,138554908754132),(728,15052993570294320398402),(730,1116972981198831736),(731,202865264640014),(732,190770636734478),(733,118755846389777),(734,3514703),(736,3187027),(738,74054491553924620336455706),(739,9298280542513307295960),(742,3514715),(744,1053922586415644778),(745,19193315345),(746,1121530463808848081),(750,837771247731761298),(751,19193348113),(753,1414180314733232157),(756,2973999),(757,32342381650910975959195695),(758,2974031),(760,127008090243273),(762,133605831188693),(764,139104060383445),(767,98968060395688),(769,3416435),(770,3449203),(771,35063091961364546388115530),(776,1558304301049856059),(777,2842752),(778,576519582350270546),(780,576529479364337756),(781,100616656650385),(783,1121523315305275561),(784,12765561280206010277917),(785,1058448728716075162),(786,70377133736028),(787,9335169527061300281544),(788,28723617905),(789,1292601818639646749),(790,1711489363026616436),(791,1035943925054292115),(794,563012083009585200),(807,98967590600728),(821,481935743770664977),(833,14942272563556993163270),(834,16645005533),(836,819735405792378934),(838,837749804301860922),(839,539769061058762446553242501160),(840,981883686357368922),(842,508965587872096273),(843,40686628061198),(845,14832697501),(847,118761216082077),(849,1292583126337929242),(851,1135006073687965820),(853,13208413748962376736809),(856,102816485294234),(858,819754099772031030),(882,594245071879327059109264850984),(889,1121529913448792245),(917,133605361385670),(920,9335038908926667669664),(921,1360113478899417105),(922,2941231),(923,157236270161942),(924,25300221966),(925,133605831155925),(926,3383424),(927,576527280542253112),(928,3481959),(929,4722884455657577693222),(930,43985431379982),(931,544999334170386520),(932,9298280542513911234761),(933,576519582752784426),(934,3547423),(935,29058351118),(936,11142297321521979711530),(937,616567590367932117104318840988),(938,3506304),(939,2351232),(940,211692274780913678),(942,100617260548135),(943,157236270161934),(944,11142315338119512449038),(945,1094477525801844870),(946,139102919458976),(947,13577348635934796931113),(948,14027399318),(949,216198623455821838),(950,157233853964302),(951,2170465435547780508135207559380998),(952,14698127514),(953,3481935),(954,132503433453728),(955,132505648308384),(956,2951812344557387202574),(957,3394610777814538207258),(958,3416379),(959,2580767),(960,1134987379708313724),(961,9297996783847455588508),(962,43985162944529),(964,3440768),(965,16980353224),(966,139102919065754),(967,3481903),(968,1292563883072307222),(970,576486593645559822),(971,576487143736918030),(972,3547439),(973,990912328639144083),(974,3416445),(975,3514655),(976,9187573042176412975271),(978,14315123807345938333762),(979,1139547611231617208),(980,1139547611231699122),(981,3416411),(982,1135004421198839854),(983,1139547611231748312),(984,2744607),(985,157785287868430),(986,13208413754460270542886),(987,133606300934298),(988,599232499111769452597506064552),(989,1035930179346415643),(990,8590114830),(991,1414189110826229786),(992,1053962723422060682),(993,8486484158686758821927),(994,1135009373095297180),(995,4722911480553876947000),(997,2028404384168011861222355525255174),(998,247615514018863101733507317766),(999,3947868971642804027406),(1000,138550948733084),(1001,9150639005139001606187),(1002,1711436585998639196),(1003,1711498159119638644),(1004,1661854653933207566),(1005,113643749955255696299327544),(1006,3481963),(1007,3984978655113130663962),(1008,139104060407989),(1009,1292596318933803034),(1010,896339318646545811890508259356),(1011,3416427),(1012,11879653422),(1013,1711436585461702748),(1014,126457931284614),(1015,133605361270938),(1016,13577366650333239574576),(1017,986403777920843926),(1018,3449191),(1019,14832853209),(1020,129207314825421),(1021,133605159788691),(1022,120410617782426),(1023,1777868),(1024,990910679506051222),(1025,16711885004),(1026,100615380688935),(1027,1090000867967975594),(1028,121510196510920),(1029,14832853192),(1030,9187577558973267247304),(1031,1121515066820534441),(1032,1914089222441615402),(1033,12148146336),(1034,38690238400125353480118301),(1035,9335169527061703000269),(1037,16174973137),(1038,14497194144),(1039,136905573728361),(1040,1094477526070542490),(1041,12349448352),(1042,14765596832),(1043,9335169527061367455961),(1045,120960977551507),(1046,133605361385622),(1047,118761350127763),(1048,9187573055923462799573),(1049,136905573867689),(1050,136905573990569),(1051,14094508182),(1052,819750799357165583),(1053,98416760938634),(1054,2842911),(1055,32438411804686),(1056,1558314197728321565),(1057,14765629585),(1058,563016481593032760),(1059,896342341883292443312474710090),(1060,172629432950834),(1061,102266796662930),(1062,157783878352922),(1063,16711827606),(1064,1053963273782313164),(1065,252231819058135054),(1066,282281160218219458583758716934),(1067,136905506906317),(1068,13356005721448725102666),(1069,3473536),(1070,576519582283071502),(1071,1558304301117038621),(1072,3948044635120968810538),(1073,157234122432534),(1074,8590319642),(1075,70730203930465924903460878),(1076,8590147606),(1078,101166412464273),(1079,3408000),(1080,70372703944730),(1081,13758603409),(1082,70377133736044),(1083,70374851567638),(1085,1058466323049701515),(1086,576529479565672540),(1087,96768365953161),(1089,100066833702966),(1091,13208413754460270772294),(1092,8486331036855090659496),(1093,128104917180576),(1094,1094477525197996179),(1095,576491542320398358),(1096,15906570445),(1097,563012083009781840),(1098,126458334429384),(1099,1121530463741853896),(1100,16711909584),(1102,576527279736946744),(1103,4722911475605067718681),(1105,100617260703910),(1106,950360688727310483),(1107,1121529913046130869),(1108,1121530463808970968),(1109,120960977551387),(1110,136904634417352),(1111,11585037213481465954351),(1112,1080992019110232231),(1114,43985431379985),(1115,108203104088588605979025455),(1116,136905573990561),(1117,62127373238289),(1118,157234122432529),(1119,9298276039463033012434),(1120,1035948325315715272),(1121,68727597850716),(1122,133605428519114),(1123,70372704010266),(1124,76171477315289413982838967),(1125,70371898507286),(1126,139104597409992),(1127,673487741355767225429839192078),(1128,14497136663),(1131,1878064824006230098),(1132,132505648382152),(1133,8590147601),(1134,70374851321873),(1135,16711786699),(1136,601707171482019217629267410998),(1137,1010267275345448851108805279782),(1138,190767012429838),(1139,623997044361407791259610415304),(1140,1558314196654506013),(1141,76171514204260216671445193),(1142,9335169527061367455956),(1144,102265051635847),(1145,1089990971088339142),(1147,139104530219221),(1148,1080983767806246939),(1149,132503500488849),(1150,14496743495),(1151,1058466873409495179),(1152,133053122240658),(1153,8929066404872709161106),(1154,132505916833952),(1155,94909679945352030904270907),(1156,16175038624),(1158,133055538405577),(1159,1666447872617250931),(1160,1089998118048170185),(1161,3394610777814538043406),(1162,29058351121),(1163,121510196502728),(1164,414381199000289294),(1165,73148498426729669506531478),(1166,109420847483397314911485994),(1167,1414162722278776874),(1168,9335169527061702877384),(1169,139104932724896),(1170,157236269916174),(1171,37783101309053561691562010),(1172,4612167953617241980942),(1173,563008783400542222),(1174,563008783400542225),(1175,1139531116342476954),(1176,6789226048228889583630),(1177,16980353241),(1178,133605360877718),(1179,6899906535768877908119),(1180,98416425255046),(1181,8966135548799832473746),(1182,14020102025498824892461),(1183,1035948320885989510),(1184,133605831172274),(1185,133605831172277),(1186,8966135553747634798738),(1187,102266795671575),(1188,3947868970543292301326),(1189,32644945066125572801159182),(1190,127007821758663),(1191,9187514479438271463592),(1192,8855274904080005603375),(1193,1878064824006098994),(1195,11437499272096421175334),(1196,29922832695026112912244742),(1197,15638012054),(1198,16443654365),(1199,16616688715103144019930474951534026758),(1200,73148498426729119549235350),(1201,70372435369998),(1202,129207314784410),(1203,13577380161131920097297),(1204,8590319638),(1205,70372435550233),(1206,4722830383871055749134),(1207,136901614207111),(1208,1080966175620202523),(1209,1089968428347703312),(1210,1089970077414260850),(1212,810746351097077906),(1213,837768498281513018),(1214,316950433158366403385373106190),(1216,139104597278893),(1217,15906578635),(1218,134156727500975),(1219,13208386729564038815782),(1220,115460466196614),(1221,1504261105521393734),(1222,1504261105521393678),(1223,1094501163355758726),(1225,1974499),(1226,9298140916629864972444),(1227,8486321992267675230262),(1228,1135028616763613340),(1229,1135026966354985116),(1230,136901010202784),(1231,118761350152338),(1232,623997044361407791257462661287),(1233,1103448436743397464),(1234,1058466873409249419),(1235,13577348635934797389872),(1236,914332989407846546),(1237,74962293209714411527602344),(1238,132505916866772),(1239,1558304301117038618),(1240,73148498570862451714842824),(1241,13355929156955920621615),(1242,1121524415823773900),(1243,136901480038566),(1244,136904768684215),(1245,1080984871345234064),(1246,100617059377312),(1247,601707171519056836361146785948),(1248,1121515066954801302),(1250,131955691233424),(1251,1135035757280059467),(1252,128108541444306),(1253,8929061902373466046630),(1254,75264635363083714307678375),(1255,1085467577835462710),(1256,837769596718465051),(1257,819754100107386934),(1258,13960315040),(1259,75264635363083714307678358),(1260,136904768422069),(1261,9298280542513306984598),(1263,1116991675178483832),(1264,1630361895557619754),(1265,100065961238662),(1266,120960776274105),(1268,14832836765),(1269,76171477310752275358351477),(1270,124806650757288),(1271,842273747646120104),(1272,98967590600871),(1273,810742502202335366),(1274,1135041812513841332),(1275,1089950282312196177),(1277,9150566931049000927325),(1278,9150404784419448447030),(1279,5111783788315420822729688700616904),(1280,136903694680245),(1281,386577386038278509654456906192164514570246),(1282,134156727894235),(1283,133605361385607),(1284,10478165006266375741451),(1287,136903225057464),(1289,1040432681274720431),(1291,73448811159008440918695962),(1293,1121529364296949929),(1294,11437499272096421175318),(1295,1121521114201555112),(1296,1053941280395296874),(1297,98967590625448),(1299,119857236893723),(1300,1288149350664855566),(1301,1139547611231748280),(1302,126450682748951),(1303,100953939833753197487767566),(1305,3800277003555106373646),(1307,3357573160184586780689),(1308,9150620988537844391975),(1309,133606300934345),(1310,133605361328329),(1312,1288061932712206361),(1313,136904701575337),(1314,26391433494550),(1315,19193520150),(1316,842273747645841542),(1318,157233317101585),(1319,86446830160559465074343983),(1320,1010195646232350740450671951938),(1321,123617129618052973334986786),(1322,4612203994514123972650),(1323,10134487054),(1326,1396207697397170198),(1327,173174826385422),(1328,265735469504053262),(1330,136905506881717),(1331,1292591923102179357),(1332,136905372696736),(1333,576523978181894170),(1334,111608013733905),(1335,70372703838225),(1336,157233853874183),(1338,1121528812058255520),(1339,136903157612701),(1340,70370489188366),(1341,139102718066848),(1342,1089998668676251814),(1343,1292559484488859662),(1345,12282405030),(1346,157236270161967),(1348,139103053684881),(1349,238050374803503),(1351,710651031360967286233016000538),(1352,1121515067961442473),(1353,157234122432526),(1354,1121529362955043000),(1355,190771374563342),(1356,70374851321870),(1357,98414881103898),(1358,9335174031210079256727),(1359,576519580135317530),(1360,69520134538887693346373800),(1361,5050775606442694630595751628365863),(1362,837769592356388891),(1363,4496506894),(1364,10588845479508283187229),(1365,7017998479299053705291418459914246),(1366,157234122579997),(1367,1288149350664855599),(1368,16980402344),(1369,139104865288312),(1370,1414189110826229789),(1371,1090000315997306989),(1372,8855491099955487432747),(1374,837755302261776400),(1375,72542412068313880431288347),(1377,9150418327107859185784),(1379,828762948629430319),(1381,1135044007845879985),(1382,10552672603038190100527),(1383,91282754799923772919242790),(1384,623996742129682639735615062072),(1385,1089973376754573478),(1386,481935743770640398),(1387,133052182536306),(1388,119858043002970),(1389,76473745663672969002844328),(1390,1035943375365660822),(1391,1058470721767563474),(1392,10552519497144875737110),(1393,124806851911818),(1394,10134487087),(1395,9298212957725321977899),(1397,981886983817609243),(1399,1288061932175335441),(1400,15200693639618360901680),(1404,70372703985693),(1405,1288149350664855574),(1406,4722929496602325114972),(1407,15503065112),(1408,4169175852932334231566),(1409,114856808282398597606768730),(1410,4612231017211802476632),(1411,594281947880267333963476230187),(1415,9297861642867312123931),(1417,132505984000209),(1419,1288079524361379857),(1420,86447494243329625943932975),(1422,136350717419640),(1423,3948013091778749390862),(1424,136351992578168),(1425,133053457694834),(1427,136350717116444),(1428,1121496924610199720),(1429,981870489264152590),(1430,9335169527061367447712),(1432,8486340029208656347238),(1434,1925166),(1435,702640715297415192),(1436,1892398),(1437,5111781311528574055189794104475704),(1445,563012083009314833),(1446,74959341230714675010560047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541302,get4 s2541302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4407883bf0749 0x304227806b00a2 0x228c0bd824b0422 0x7bc14881cd02b6) (w 0x146041847f054a 0x1b6c31d897d0da9 0x2b6458f8a2081e3 0x17c415b410b852a)) (q (w 0x98408580f082b7 0x144132824300d6 0x3c6041802108fe 0xc7622c80eb0fbd) (w 0x25440eb86410c7a 0x11fc028824301e2 0x2c2078c0830042 0x1ac078864903ae))) (q (q (w 0x8423f80510486 0x98413283f70106 0x22aa028c02100a2 0x42c4a482e5077e) (w 0x288422c806b1296 0x73416e897b0d4e 0x2c614a82a50522 0x1a9c510831d0d21)) (q (w 0x984121897b0b56 0x14430d82950162 0x20c0ec806308fe 0x120c01f802103aa) (w 0x994590403f8042 0x11fc38d8b4d00fa 0x2c82028c6bb0e42 0x1c6c5a680510c36)))) (q (q (q (w 0x1aec390847f07e2 0x1dac23f87d280a3 0x191c06d81d700ba 0x1c8408f81210cfe) (w 0x1ca435d80510dc2 0xf72031c03f0042 0x29841d580b30706 0x191c59380db124e)) (q (w 0x1c6c3e9806b0196 0x1b840df86bb0e42 0x18c23f872900a2 0x32a028c03f0042) (w 0x90c017406380ba 0x18c323812100fe 0x1c8423f871b0dc2 0x25401f86bb0e52))) (q (q (w 0x186c58e802100a2 0x1b8403186470242 0x14423f80950e36 0x1c8439480210d76) (w 0x860108483007e 0x2cc124890f15b9 0x21bc301806b0f7a 0x1344111402f898a)) (q (w 0xfc0e9876e807f 0x19f438c8645016e 0xbc37687070cc6 0x92c0f88141038a) (w 0x454059808f0492 0x1e7c03589310f7a 0x20c28f87990eaa 0xbe14f802108f2))))) (q (q (q (q (w 0x12c41ce84c90405 0x14bc3f9858b0682 0x23c05b80d501b2 0x1743de81150166) (w 0x199c3248b1907ca 0x1c7438a86810e4e 0x180c01786a50de2 0x20c3aa886f0f3e)) (q (w 0x8423c82710462 0x2252017c121023e 0xf941ce87770682 0x25d44f585a506fe) (w 0x93c1308ad11442 0x1dd41438aa1007f 0xbe0108479005e 0x1f4444482270f71))) (q (q (w 0x291c059802480a3 0x1d543cf884506fe 0x2ad438c40258106 0x9403ec67d0dbe) (w 0x147c29d8051049e 0x14608f80258106 0x1b8c3408aef0c91 0x1e7c08f812100a2)) (q (w 0x8423c80830eaa 0x11e40124051805e 0x1a02012c02f0042 0x1e7c01286e3155a) (w 0x9601780830eaa 0xa543ba803f03c9 0xbc04184790042 0x960108051004a)))) (q (q (q (w 0x12c41ce84cd0405 0x1fcc38d834107ca 0x1bf429784790b16 0x2dc06a80db01b2) (w 0x45449280b3016a 0x1743cf86030f7a 0x1994323875510de 0x8c408f81210cfe)) (q (w 0x1ca437786a10042 0xfe3ba8b20805f 0x4ba028c4790b35 0xfc02882951586) (w 0x1aec392802f0eea 0x9601080250e26 0xbe3718a930d01 0x9201fc3b30fa9))) (q (q (w 0x18ea012c02108f6 0x14636a8671162e 0x4843aa879f155e 0x23e2fa88be80ff) (w 0x1fc04ac351137e 0x2324041847907da 0x1fe08f80250042 0x144514810d0f7d)) (q (w 0x1e7c29d8a4f15c2 0x1f12058c7550a3e 0xcf415289ab036e 0x20c1b080b103da) (w 0xfb403f8775012a 0x9401088c908f2 0x2c60f884e4812b 0x32e28f853b115e)))))) (q (q (q (q (q (w 0x32c34885ff1281 0xa54148897b1442 0x20c03f8775012a 0x9423c88c907da) (w 0x1df43df40258042 0x9203fc0eb0ab2 0x91a012c02108f6 0x11f4012409582aa)) (q (w 0x99409540218042 0x32e1458020804b 0x5b40c78abf10e1 0x20c572896081e3) (w 0x84085c2930196 0x4be23b82a48257 0x5b64bd8af90b59 0xa4c095812f04ca))) (q (q (w 0x20c01082970532 0xef44df412b8196 0x7560f888ae825f 0x293a097c351025d) (w 0x1d5428f879f01e2 0x4840978083018e 0x105c06440c787da 0x1b6432a89510c76)) (q (w 0x32603586e10dba 0xd441de8adf025d 0x7660358b2a81e3 0x31c09080c901e2) (w 0x32c0418299053e 0xa92063c0210256 0x31e04180c7158e 0x32614c829702d9)))) (q (q (q (w 0x20c14980c704ca 0x15c2063c0cb0042 0x201420240f18166 0xdec1a082b90962) (w 0x60c2ff412b86ee 0xa5c51d82d712f2 0xddc1208245058a 0xd444a08a070e56)) (q (w 0x191a0b6c7fb09b6 0xa5c4bd418380be 0x25d40a0898683cb 0xa4c101c9cb1442) (w 0x1f1c3fa824f052e 0x120401284170f12 0x48408f8b310042 0x191a111c0cb018e))) (q (q (w 0x88c370867f14de 0x88e090811f0196 0x19c431d86950da9 0x289c46342438db6) (w 0x130c25d824583e2 0x1bd216bc2430e8e 0x1c3433b863f0d2a 0x191c34a86fc85bb)) (q (w 0xb5c18ec71b0cfe 0x32c111812f05ba 0x84063848107da 0x118a111c121023e) (w 0x236c43786d501aa 0x19c431d83e50d2a 0x48408f86df0db6 0x32c01080c70902))))) (q (q (q (q (w 0x1ed4054875c85af 0xdec2cb82b906b2 0xcde57d80b306ee 0x2714249845711d9) (w 0xcdc1de83d90652 0x216c3cf87f50a6e 0x105c16b87550f12 0x88c1bf8121023e)) (q (w 0x2cc09542d78042 0x1e2443486030fea 0x19fc1f280db10de 0xb5c392871b0dc2) (w 0x31c24080cb1662 0x88c1bf8121023e 0x50414f824a8257 0x2cc1bd82b90f6a))) (q (q (w 0x1e243cf87f515f6 0x12041bf82430eaa 0x4ac09782dd063a 0x32c08f81210446) (w 0x84063848107da 0xef41e283588257 0xdec1ba83db017e 0x221c44e82b906fe)) (q (w 0x25d410183e5049e 0x1e243fa84171442 0x281414c82448407 0x88e3a384c30976) (w 0x1a442d680e1135d 0xf6c0b683ab079a 0x1734101822306fe 0x28844bd89df0eaa)))) (q (q (q (w 0xa4c14b89bd0b4a 0x12041f680cb0256 0xcca095c021018e 0xa5c2d5416d823e) (w 0x16aa101c0250526 0x136c0b68297137a 0x4ac3aa879f0406 0x84063848107da)) (q (w 0x28a402840c78196 0x1ac08f87550f3e 0x47c085812f0242 0x31c010847907da) (w 0x1a42085c0cb0106 0x112c22b8b2d05d6 0x16944ba83e51366 0x4ae23c8a21031e))) (q (q (w 0xa6413b812f144d 0x21bc29d87e70256 0x28844bd818f0a3e 0x42c3ba8293052e) (w 0x84041847907da 0x31c23e80c70196 0x42e03f8a84818f 0x1e6408a8abf0381)) (q (w 0x63c3aa851f0f3e 0x1902095c08300d6 0x794095867914de 0x47c063847f037e) (w 0x32c01081210526 0xe8c06a8a6c8257 0x1b541a883bd074a 0x1b6c338863b0d2a))))))) (q (q (q (q (q (q (w 0x2c0431e42038dba 0x2b8c1be4223944e 0xe941d1840f0086 0x4be1a883bd025e) (w 0x63c08582230df1 0x88e090806b023e 0x108c0a985670bdd 0x12640e1801508ca)) (q (w 0x1e140c382e712ce 0x5645d85370f1e 0x15740eb832f146e 0x1c5c38d864101d6) (w 0x4bc11186f7149e 0x20c095806b0406 0x8c408f81210196 0x31c23f83fb0a0a))) (q (q (w 0x6fc06440cb8042 0x31c14580830526 0x186c0f240c98042 0xa4c23f82990406) (w 0x824513876a8257 0x15720a9c06b031e 0x289c1978a37002a 0x190437b8a4f0412)) (q (w 0x4bc0a987170e36 0x4ac1fd85050462 0x32c145808300d6 0x8406480c708fe) (w 0x1ac03f8a28802b 0x186c14b8a210d22 0x4ac14c812f002a 0xa4c14580830192)))) (q (q (q (w 0x84063847f0196 0x31c23d80c70906 0x1fe10882cc802b 0x2292063c62f0fd9) (w 0x29c26040c98152 0xf944f040a7814a 0x4ae23c871a8197 0x7a097c2ff019d)) (q (w 0x11ac466401f800a 0x266445841538562 0x79608f89b9136e 0xcfa101c4d5112d) (w 0x2fc49f420989b2 0xbd407b83a68423 0x90e1a9879a8447 0xe2c3ff8313104d))) (q (q (w 0xb3604f899e848b 0x203216bc3890c4d 0xd443fc42dd93fe 0xbd61c386270ffe) (w 0x33a18ec30f104d 0x253439543338a9e 0xd861a688d8866f 0xe2c418834d1159)) (q (w 0xdc626988b886d7 0xa921b9c2d106e9 0x1484391426f84de 0x26bc37f43838a4a) (w 0x2c3c37f439d8e3a 0xfc658186f6876f 0xdea1fbc6950c91 0x1ac04143f98186))))) (q (q (q (q (w 0x148429187208823 0x1ef402f863c8827 0x3ac1cb441990ee 0x10861a086148837) (w 0x1cdc211c83d0835 0x10ee1ba80b30682 0x110640d811f07bd 0x184c20d445d878e)) (q (w 0xcbc2db87f088c7 0x11de05c857088cb 0x19ba249c0e10ef5 0x125633f864b113e) (w 0x1be224cc2eb0925 0x186225bc4130c32 0x2e443b44bf8a46 0x132e02f876c8993))) (q (q (w 0x2a3a266ca9b142d 0x1ac4338a8503e2 0x1efc3bf8a2889f7 0x173a2a0ca2700d6) (w 0x22541a083971516 0xeac4cc80eb08f6 0x1bda2a3c47d0106 0x20c2a385558a82)) (q (w 0x151e22e847908fa 0x1e522b0c1eb1339 0xd0423145678296 0xd042118a8488c7) (w 0x118e23188948847 0x177400280a106f1 0xdb425e85a30a02 0x12fc33c437986ca)))) (q (q (q (w 0x38426644bf8cf6 0xdd41a0841a899b 0x77c19f858585a2 0xf1c1e5811f07be) (w 0x21bc3d584cd097e 0x161e2a384130756 0x1626437879d07e1 0x161c37b83ab096d)) (q (w 0xcec1ef45878a8e 0x266423f84628b17 0x161c2a384130756 0x166e1aa821488c7) (w 0x21bc3d585850d35 0xeac231811f07be 0x1962231c5470826 0x2cd22c2c6751482))) (q (q (w 0xca431e849b03ae 0x47c34d83df0676 0x105c00a86c30b0a 0x1d3437e847f0dea) (w 0x1be439e85f70a3e 0x151c20985870a8e 0x26d427e446388c6 0x126224dc3c70796)) (q (w 0x9c438b867b1572 0x22b42e2880c8b0b 0x161e1d5899901d6 0xafc50784b302c1) (w 0xde44ca45b78856 0x13ec04143799332 0x11fc07583ab0906 0x56c2db83de89f7)))))) (q (q (q (q (q (w 0xf2c08f869b0936 0x120c27d85b7878e 0x101c25c44fb88c6 0x75425d440789fa) (w 0x17ac2e783e30a76 0x75607582eb135e 0x12e425d826b0b35 0x25ba2e2c5a30a02)) (q (w 0x176e1aa80c3052a 0xb6c2f5c11f14ed 0x17be44b84fd1332 0x161a2f8c0b90cdd) (w 0x13ee2a3846309f6 0x1da413385db06e9 0x1a6c1ef8a0f05a2 0x13ee23184fb023e))) (q (q (w 0x161e136880f1339 0x16122dbc4830b6d 0x120c04185b708fe 0x13ec29184630756) (w 0xd0455445858a8e 0xde433d88ad02da 0x151c13883ab1332 0xb4421d87688bb7)) (q (w 0x176c08f869b07be 0xeac27d85230b0a 0x101c1ba443b88c6 0x20a27dc36506da) (w 0x16dc241847f0aaa 0x24522aac4630876 0x143c31e861d144e 0x9c41d583790242)))) (q (q (q (w 0x8f40a58b3486f3 0x147c57e85950dee 0x26e4059824f0d86 0xf7c16d8769141e) (w 0x130c1bc811f0d36 0xeac2aa86f50bde 0x151c21d86f90a46 0x11fc38e437988c6)) (q (w 0x120c0b0443b8c2a 0x48458c41618a06 0x112c1f185f5132a 0x173c2e5874d0fba) (w 0x1c741ce8ae705d6 0x1bfc1d5847f076e 0x112e13884830106 0x1ca41a085250875))) (q (q (w 0xf1c1e585b702b6 0x1c8c37f83ab0896 0x192221dc3790a8e 0x173c090874d0bbe) (w 0xd041b28621132a 0x266434083b7112a 0x1ca2225c6ff0756 0x239420d44638706)) (q (w 0x2cc1a080eb00be 0xb443b4864906ea 0x47c34d83df03be 0x1bfc1d5844b078e) (w 0x12fa1bcc43b06f2 0x10ee23d8413099a 0x10ec37b847b096d 0xde41c583ab08fe))))) (q (q (q (q (w 0x19e422f87e48877 0x11f423c849d0106 0x13cc33d84d1099e 0x1f9c3068259082e) (w 0x19cc325866f092a 0x1cf433f86770cd2 0x112e00a84cd10de 0x1f4c33f84990e35)) (q (w 0x104c290847d08f2 0x1bda225c2710896 0x1be4347847908be 0x1344267841f083a) (w 0x144428784f50f8e 0x1b0c3ce860d04b2 0x148400a886f0e7a 0x112c37e86590dea))) (q (q (w 0x27a43ff843b05fe 0xde41bf83ab0716 0x10ee0ee899c883f 0x2162225c06112d9) (w 0x2b9c13b449585d6 0xedc138847d0106 0x12641c1886e8933 0xe742e787ab0a76)) (q (w 0x1b421cec3b70e52 0x1c8c00a87c704b2 0x11fc23c87150706 0x27a43948667073a) (w 0xde41bf83ab0716 0x108445f4379883e 0x107e38e83ed073b 0xddc49d80a10981)))) (q (q (q (w 0x12662c981128843 0x12de37c81d50e2d 0x9e225fc78b06f1 0x1d3429d8a4f031e) (w 0x9c407583970b9e 0x28a43bf8278899b 0x133437b818f144e 0x12fc3bb812100d6)) (q (w 0x12ec25c81f10682 0x11f4041847b07da 0x63c43042798756 0x1c6c2928716899b) (w 0x1bf429286f8899f 0x26142cd84b889a3 0x30a279c48307da 0x8c288c4bd0142))) (q (q (w 0x289c465454786ee 0x133c0ea86fc8aab 0xdec05985550a4a 0x85425d83ed057e) (w 0x20c25b854706aa 0x756149827109e6 0x12e410ac15b07d9 0x20a25bc2b30562)) (q (w 0x12ec4c283e3099a 0x106c2e7853b01fe 0x12dc1a084d101d6 0x12fc0ea8015099e) (w 0xf341bc83ab04f2 0x246207fc68506f2 0x2e43ac41d581d6 0x85610a842084f3)))))))) (q (q (q (q (q (q (q (w 0x162a25bc1e70945 0x149438744bf8242 0x123436544cd8e26 0xc9420283ff0296) (w 0x156c2ae87f50ee6 0x2cc15c83e30232 0x9c41bb83750842 0xf8c1a081d487c7)) (q (w 0x76426880eb099a 0x20c1d5847f00d6 0xf3407f84790902 0x13ac06741d586f2) (w 0x51450141d989da 0x190c0ec8403029a 0x1c1434c867b0cc2 0xcbc32343e38e42))) (q (q (w 0xc941f184218a4a 0x15442a787f50ee6 0x156c2ae82e705da 0x4644898aa70ab2) (w 0x2cc15c80eb00d6 0x12fc211837706ea 0x134426683cd0f16 0x75400a847f08f2)) (q (w 0xeac07f84810106 0x2ac42e240ff86f2 0x9c407f84d3106a 0x3fe1bc893306f2) (w 0x99c1f68a9d13ad 0xc7c14984f30906 0x17c4325411989a6 0x1c745338acc83ab)))) (q (q (q (w 0x185433c43798d02 0x1f9c261884687c7 0xbac4378afd0c2a 0x1eac47483e28847) (w 0x2a5c47443e390de 0x1ac1f185210cfe 0x222c251448d86f2 0xd0424644eb9356)) (q (w 0x264c06f8109117e 0x26641d5847d08f6 0xdd4207808e891b 0x118a047c365070e) (w 0x217c38e44638826 0x14244b444ed8d02 0xf8c1a088bf081e 0x118c43787ab09da))) (q (q (w 0xeac24180df011e 0xf8c20f408f9332 0xfb408488bf0682 0xeac2468463011e) (w 0x258c32c408f9332 0x1b0c23e80df00d6 0x1bfc37e85210042 0x14842c48999011e)) (q (w 0xeac04786ff0dfa 0x1ef449281d4811f 0x118c28f874d00d6 0x123606e84a6883f) (w 0x13b6332867f0d9e 0x12044cc841f01bd 0x23c23c84630042 0xcbc0eb8af0883f))))) (q (q (q (q (w 0x1be4567863d0af2 0x2e439c84f489e7 0x26541bf865904b2 0x52c03584f30242) (w 0x1b0c240841701be 0x107c37e86f50df2 0x11e408484630042 0x864cc808f08fe)) (q (w 0x1b8c338862b00a1 0x10c44a7408f8daa 0x23a433c441f9372 0x45a279c39505d6) (w 0x173c3a6892503aa 0x1a4227ac37909e6 0x7342518431050e 0x19640a580b90afe))) (q (q (w 0x107c27a86f50d86 0x37c035808f0416 0xfb41a0847d0242 0x265423d8317115a) (w 0xeac1b5881b079e 0x841c5899901fe 0x18cc17584648417 0x80a1b5c6790cf6)) (q (w 0x24a220fc38b09f6 0x14f2232c71711f2 0xd0427944f580d6 0x156415c87ab06ea) (w 0xcbc06e81150f0a 0x1ac23284f50c82 0x18cc0eb836a89e7 0xde403584f30cf6)))) (q (q (q (w 0xcbc0eb852a86d7 0x1bfc37b86f90c7a 0xe2c24180df06d6 0x17c232436b8242) (w 0xf8c291867b0c86 0x1c741fb872286f3 0x21f21bcc3790d02 0x1be41f1c4590a46)) (q (w 0xd041bc86ff0dee 0xdac40688ad0986 0x82c20f89950242 0x841c589990756) (w 0xdae03585668417 0x18e21bcc4790415 0x9e21fbc63f0296 0x107e33086cb1546))) (q (q (w 0x2c02279c5230c49 0x1bfc340864901ba 0x140c0c0841f09e6 0x4b4511896f0542) (w 0x1ac04781a10336 0x61406f812103ca 0x12d425984550902 0xde440684c309ae)) (q (w 0x245c1e78995062e 0x22b4084834106aa 0x841c5820b08fe 0x8607f83ab1332) (w 0x1172047c82f133d 0x17d41ce41818716 0x1b84290847b07da 0x3fc1d586db0dc6)))))) (q (q (q (q (q (w 0x11020f2c0210512 0x6040f2420b8716 0xa2436a41818042 0x60601080ff0302) (w 0x1a6c21582bf02c1 0xe2c24d815b0966 0x291a0adc3c70796 0x1b2c33081618172)) (q (w 0x1b6c1d5842283cb 0xafe37186dd0a46 0x4b2047c08f0981 0xa2415f4379833a) (w 0xafe07f80210302 0x1be429183ab0b11 0x60615f86ff0302 0x112c36c42bf8902))) (q (q (w 0x11fc35f863b12a2 0x47c00a84bf0eee 0x60401089e90d36 0x3fc37186e10a42) (w 0x8414482bf0106 0x9b414a897a8303 0x29dc2f78a0f09ae 0xf1c07f811f0416)) (q (w 0x841c5869b02b6 0x860c080210512 0x56e387814b0d95 0x606387836b0d95) (w 0x11f436e85250c29 0x1460288082857f 0x14408c82bf0dc1 0xe542e7874d097e)))) (q (q (q (w 0x85436d834105d6 0xf141e486d50756 0x146499878b079a 0x149420b87d912cd) (w 0x1b8423c86dd12a2 0x20c07f863b00c2 0xa5c50f41198902 0x134c14687a71066)) (q (w 0x11fc36c814b0232 0x14424084bf0106 0x1afc010878b1266 0x1842c1405181fe) (w 0xa2c0284119865e 0x5e407640518042 0x8564f68ada81db 0x11f433884f50105))) (q (q (w 0x5429286dd079a 0x1b7215fc6e10756 0x1b8423c80150a4a 0x3fc36a82bf0db6) (w 0x8414580510042 0x134c49985a281ff 0x86010805101fe 0x8444a81091361)) (q (w 0xfc2cc85e280a3 0xafe405805081ff 0x142a1b5c56115ad 0x1df403e439d8862) (w 0x52c0c781c50af6 0x99c14386cd0dbe 0xdac2b082a512ea 0x1c4423c87191026))))) (q (q (q (q (w 0x11f435c806b08f6 0x16843cf85de879f 0x19f436f807d01b6 0x9b41ad839c883f) (w 0xd6e18f813b0862 0x7b4322439d9646 0x11e41b583cf083e 0xdae1ce847d0d72)) (q (w 0x48408f841f0c89 0x1ae423c839d06d6 0x11c425b436b88fa 0xf3e1c589ac873b) (w 0xe3c26a89e50a01 0xe3c26a85d5079e 0x128a1e7c36b079e 0x5e609c817908ea))) (q (q (w 0x1d4c1a88993011d 0xce415982b10416 0x82e1b5842f1372 0x1b5436d853d0ce1) (w 0x82c4058020883f 0x82e1c5836b079e 0xc7c07387491015 0x13a21b5c20b094a)) (q (w 0x11e44d683d9056a 0xf621b5c36b0716 0x1cdc28a43cf952a 0x1444d644238226) (w 0x1404214836700a3 0xe2c18f87490a06 0xd9424f88988853 0x27d445484fd00a2)))) (q (q (q (w 0xddc3a4842904d6 0x12941b5831f0716 0x175444c40518416 0x28c1ac836506ce) (w 0x82c252836b06de 0x11ec162405180a2 0xc7c01183750e92 0x1441c5820b094a)) (q (w 0x16ac29186a680a3 0x10a6136826b06d7 0x1562217c28b0c91 0x1a5438e443191ae) (w 0x7e00e801e8883 0xc9222ec74d0ba5 0xef44864137826e 0xbac0c7877888e3))) (q (q (w 0x127e05985d28937 0x67407b89370395 0x17453f8116896f 0xd7c04b85a889d3) (w 0x31e00280c6812f 0x70a279c13f0479 0xe2c18e44f5827e 0xe2c16b431d8ffe)) (q (w 0x75c39942d7870e 0x142605c866289f7 0x1f02285c5b90735 0xb8207ac0f50146) (w 0xf9438d42e18572 0x14ae02f86428a2b 0x14f602f87b30ba5 0x151e255874f0c11))))))) (q (q (q (q (q (q (w 0x16fa2aac3c9102d 0x200419180b308ba 0x29ea22ec05f05ca 0x3543a245618eee) (w 0x15e61d1892f05ca 0x160e07586a30ebd 0xf642c2c3290645 0x2b542ae83ab0ee6)) (q (w 0x1b522c4c2eb022a 0x21ba2c5cafb0846 0x204442d459392a6 0x166e11589d88b33) (w 0x21d22d4c26b0de5 0x8622dbc4590a46 0xbac2cc45c58152 0x173e06e85888b33))) (q (q (w 0x47c31c88bd0cdd 0x2c1c4a845d58242 0x209a2edc1c3038a 0x1f6c36345e39266) (w 0x8622f7c6cf0a4a 0x14aa10cc35306a2 0x6d42d5452b8242 0x21c409808502fa)) (q (w 0x190c35b81e1054a 0x14ac02c805f00d6 0xe4423140858652 0x118a0bec3bd1016) (w 0xf741ef838b1266 0x23e41cc452b8652 0x17c61d583bd0df2 0xf6417ac38905e9)))) (q (q (q (w 0xbbc37c84cf077a 0xe4231832905da 0x36402581150ab2 0x47c09086430cf6) (w 0xe9a01cc52b010a 0x17ee06a88f9077a 0x1df414582770db9 0xb942fd81150ab2)) (q (w 0xa2c36e45fb823e 0x40a300ca610bfb 0x2d4301c0cd00f2 0x15342ac85510156) (w 0x1802305c1150aae 0x17ec231460f816e 0x40a2fdc52b010a 0x97412d80c512be))) (q (q (w 0x2bc19687a4818b 0x1c14375807b01a6 0x34e026810280f7 0x11243d28467015e) (w 0x1bac2408717065a 0x1ec3b5425d8e0a 0x1804062825d0d6e 0x14bc29485f30656)) (q (w 0xf641bf860b0c1e 0x1eac3f3854f0be2 0x4542ac855b0aa2 0xca438286990dd6) (w 0x1c8420984630cf6 0x47c09086430cc2 0xa2c4b8407b810a 0xe42fd807a818b))))) (q (q (q (q (w 0x14ac08f8463018a 0xe8c4d483a48073 0x97623587fe80f7 0xaf421380950d95) (w 0x1c3c38b86970316 0x1c1437584830902 0x26204ac1f102ce 0x1be45018583075e)) (q (w 0x1a5c25282f5057a 0x1c3c413832d0656 0x1adc55c847f04ba 0x16ac13a8167012a) (w 0xa4c14582970dba 0x1bac2f883d9053e 0x19ec19487050d32 0x15643d5877d0aa2))) (q (q (w 0x190c33080c5022a 0x100a04ac11f0242 0x91c059814103b2 0x52c24c40998492) (w 0x26436582590172 0x2ae423f870f0636 0xc0438286990dd6 0x1b2c05c81d884bb)) (q (w 0xc6c221809907fe 0x120c240870f0e2e 0x9d40f8825d0d6e 0x1bac14f828b0dba) (w 0x26618087050d32 0x25212ec7ff07b1 0x15643be867b0132 0x4542ad87f50a9e)))) (q (q (q (w 0x190c3308721018a 0x21408f84630242 0x133a04ac0390a56 0x6340c986b70902) (w 0xe404a828b0dba 0x17c444c403988c6 0x2661948898812b 0xe404c83ab020d)) (q (w 0x12c08a85590aa2 0x36404281210c86 0x12e295811f0cf6 0x47c19480950e45) (w 0x4542ac87ab0072 0x41204ac52b010a 0x19ec04cc3b5015e 0x15642a88661023e))) (q (q (w 0x1c3a057c085022a 0x2ac2158531057a 0x93c40580cd0a06 0x41c06786f900f2) (w 0xdec1d580b30732 0x1a641c288990716 0x19ec09086430652 0x12c2738661023e)) (q (w 0x153c2ac87ab0aa2 0x170c2d881150ab6 0x2bc34b82b9055e 0x1c143758039012a) (w 0x1be2025c0850a56 0x22641d5880b0732 0x15643d58329058e 0xcac0254079822a)))))) (q (q (q (q (q (w 0x484321808500f2 0x16aa025c0390a56 0xa1c14f82851522 0x226403cc38b1016) (w 0xca402588f912e2 0x12e01c852b023e 0x23e44b88079074d 0xe4295811f01aa)) (q (w 0x23a03cc04b05ca 0xcdc51d83ed1372 0xbc421e87ef073e 0xac418082e50726) (w 0xdc44cc408f8566 0xf640478391023e 0x1c3a047c3910652 0xc6c20a842b08a6))) (q (q (w 0xe4c1de82f1045a 0x1c7c1c882b30602 0xd0c1578562812b 0x1be44cc83970a0a) (w 0x1bac047871f012a 0xc04273811f0e0a 0x1fd42ac87ab0096 0x21403c81150ab6)) (q (w 0xf641d582c70a56 0x23e01c83910652 0x1340b480ad0dc9 0xe1408380cf019a) (w 0x9c00b82af0b86 0x1c7c5558343016e 0x202c37c8021072e 0xcb418d88990756)))) (q (q (q (w 0x1c1434c86eb011e 0x19ec09086430652 0xe42738661023e 0x1eac2a8804b0602) (w 0x4542ad854f0ab2 0x5e295808500f2 0x1bac19680990ad5 0x15642a8867b0e0a)) (q (w 0x15bc2938085022a 0x47c09086430b66 0xc0401c84e70cc2 0x9e29580790096) (w 0xca444c83ab1411 0x4542ac85510072 0x5c025808500f2 0x190c08f867b004e))) (q (q (w 0x22d200bc52b0242 0xa2c231402785d6 0x1c741d986788097 0x1e634283a4809b) (w 0x2160db851b08e9 0x23e1338acb0549 0x27d204ac38b0b45 0x81204ac095050a)) (q (w 0x7f452080998efe 0x2be52f8274815b 0xa6431d863301b6 0x111437440b78516) (w 0x1c92062c2a9055a 0x148c290871f0416 0x22401d8054819b 0x16141ee403b810e))))) (q (q (q (q (w 0x269c39240558ee6 0x1ae438889b903ae 0x120423f80c305b6 0x165c15b838907b2) (w 0x11a423585370e3e 0x218c403855d08ae 0xe8c36f867d0082 0xbdc47f89a5074e)) (q (w 0x2cc1de86450b4e 0x21c04f856c810f 0xd4c1d24087877a 0x11e438f4089877a) (w 0x22406a88bb045b 0xabe1de882b05ca 0xadc192838911f9 0x1c7c2cb877313ee))) (q (q (w 0x177c234846b0aba 0xe8c06a8041100e 0xabc2d382f7074e 0x191402f83bd010e) (w 0xabe14588f0810f 0x149439289b907f1 0x177c3cf82af0eaa 0x47c1ec82db05a2)) (q (w 0xadc25f864507b6 0xd2c3ff89ad0e3e 0xe9a157c0d5077a 0xca432282af08ba) (w 0x1ffc15b83d9097e 0x72a157c34b077a 0x140c521848502ee 0x25d401e8041010e)))) (q (q (q (w 0x23c41508297053e 0x23b41d3882b01f2 0xc2c08f828b0fc2 0x26b41ec83db1122) (w 0xf61de8843056a 0x22ec2ad82ef0665 0x1b3405c84a704b2 0x354292867d002a)) (q (w 0x1d941d3871f023e 0x1c942aa86630e32 0xe2c16b8245063a 0x210c322803d06fe) (w 0x1c1c376869d05fe 0x20ac157403d877a 0x10601e83bd0746 0xe8417e8023010d))) (q (q (w 0x1ffc1ed81210086 0x10602083bd007a 0x1041d28089055d 0x15fa01ec3bd007a) (w 0x1b44dd404180ba 0x1b4090807280db 0xa2c16e88e71272 0x286c30f8587086a)) (q (w 0x1b64dc801d041e 0x81c03682870bfd 0x119437c406d8716 0x2260608a48810f) (w 0x3e639188bb0c91 0x13fc401895d0445 0x6cc2ff817b0a06 0x81c107806d096e))))))))) (q (q (q (q (q (q (q (q (w 0xd62036c2410112 0x120c4e4408986ce 0xe2c28085030112 0x834120820f00da) (w 0xca4170406d8106 0x15743b9889906ea 0x14044fa80b3148e 0x1404271806d0716)) (q (w 0x90410782070716 0x2261c5850080db 0x1b20bdc38f09b9 0x1ec4193406d8516) (w 0xbac3a24207948e 0x5cc07689ca841b 0x1df40f8884881db 0x1ac0434241848e))) (q (q (w 0x288a043c7230cf6 0xa92115c1750456 0xb1e09082af83c2 0x27ba047c28b011d) (w 0x92c124828702aa 0x26604c886285af 0xb8600a838b1381 0x7be152817303dd)) (q (w 0xbc62d5852513bd 0xbf614982f5852e 0xc7623181210c36 0x5540f7811f0535) (w 0xcae13281390276 0x92c0f880b30131 0x1a9a04cc267136e 0xd0e4ef83338a42)))) (q (q (q (w 0x86a066c0cd0e4d 0xa144f9421b81b6 0x1b4123815502ba 0x576133828705ae) (w 0x92a16bc40d1161 0x99c036c9b700da 0x268420589da86b3 0xccc590436784ce)) (q (w 0x6c41154333850a 0x83c124824d1042 0xef43ff89ac841f 0xf6c12287648457) (w 0xe1626984b8849b 0x205a1c7c2b508e5 0x1410843938786 0xe7e1388b068423))) (q (q (w 0xcca07ac00901e9 0xbcc0d143a18516 0x80e15982028347 0x5e2084c2b30211) (w 0x36c530417982fe 0xf0e29284de85e7 0x2cea04bc2ab012d 0xfd40ec42ab8706)) (q (w 0xe0e1e0857883b3 0x1f1a1e0c42908c5 0x98c16f44038a4a 0x31e05f80c684c7) (w 0xaaa122c3d10489 0x10b41f642ab89ce 0x10361fa840085bf 0xef42f18983074d))))) (q (q (q (q (w 0x11242f481c48827 0x10d606d883e8853 0x10d2115c34b0455 0x2b9c041845380d6) (w 0xefc34080830dc6 0x117600a83bd0a42 0x7ac219c4330945 0x21414386a708cb)) (q (w 0xadc589845d050a 0x118c1dd83b90a42 0x119222ec015077a 0xadc5898b21010a) (w 0x118c22e83bb0772 0x114a232c015077a 0x19fc23286e10fa6 0x11f41df808308ba))) (q (q (w 0x11e400a83bd08c6 0x114e00a83bd08c6 0x7c406d83410b39 0x1b843e9807b019a) (w 0x98414289431112 0x84408f867f13be 0x11e41f6871b08fa 0x118c23d84530e26)) (q (w 0x564227445d802a 0x56613287d10446 0x56421c839d08b9 0x47c1ec87ff0712) (w 0x118c23d84530422 0xf5c460444f802a 0x11ec227881b0672 0x118c484801508c6)))) (q (q (q (w 0x1eb2227c453002a 0x118a22ec1cd0ec2 0x2302232c01508f6 0x332233c9ad0566) (w 0x115c46289b307ca 0x1ffc1c489ab061e 0x1c5408f83d70fa2 0x114c231846508ce)) (q (w 0x5422785210dc6 0x1e3c3ee845d1212 0x1b8c231848708a6 0x128400a844f0a42) (w 0x1a0406d81150aba 0x192402f86e3023e 0x114c23189090242 0xc3e00a844f0a42))) (q (q (w 0xc3c22ec4790e39 0x54231844f0a42 0xa141ce8342861f 0x1ffc1c481590872) (w 0x242408f83d70422 0x118c2328467061e 0xa2c0acc453002a 0x256420681328423)) (q (w 0x7e410082bd0a5e 0x1fd43b98275064a 0x157409281870efa 0x2a9c3ac85590ab6) (w 0x1ac5238951157e 0x20c1948031148a 0x941ec81350282 0x2cc1b780c115a6)))))) (q (q (q (q (q (w 0x6fc48d84cd007a 0x9940b3813b002a 0x114c108811f00f6 0x1ec1a8812102b2) (w 0xf6108811f08a6 0x4d601e82650191 0xe9404f80a50491 0x99401e8135061f)) (q (w 0x108401c403d88a6 0x324229830e826b 0x36c37040c9853e 0xc3e4b885250cfe) (w 0xdbe32385250c85 0xa4c17884e11301 0x564229801506a2 0x114c03d8597007a))) (q (q (w 0x32408f81210422 0x214403f8816807b 0xe4c115407f80f6 0x11e423d83ed00fe) (w 0x56408f8211007a 0xfb403f835108a6 0x84401e847b08f2 0xf62298159023e)) (q (w 0xcd41b1847910a1 0x91a03fc765120a 0x26f428e81ef07d2 0xbc4189873104ca) (w 0x1fc18e833f138a 0xa5c1ed8293104a 0x114c0ac80150eca 0x19ac38d403d807a)))) (q (q (q (w 0x19fc32386fd13f6 0x148437f40c98e52 0xebc2c641598dfa 0x11ec38a42118762) (w 0x1e040188529057a 0xd141be80c1017e 0xae41cd87a50682 0xec41d787ab065a)) (q (w 0x2b542ac88b50d2e 0x1c7406e892505d6 0x1a9438586810c92 0x11e406485210de2) (w 0x5642318121023e 0x180a115c03d002a 0xe6c1a480b5011a 0x15443d5854f065a))) (q (q (w 0x22d41d883af06fe 0x2b542c485590ab6 0x1c7406e892505d6 0x1c2c33386810c92) (w 0x8ac23c80c90a42 0x5642318121023e 0x191a064c03d002a 0x322115c6490a42)) (q (w 0x48400a822b00be 0x48423c81348193 0x7c40bb88a2848f 0xa8443386910946) (w 0x11bc14586d5052e 0x20c40d89ad0ffe 0x264c23e84db11ee 0x1be437d84790042))))) (q (q (q (q (w 0xc4e064811f007a 0x96c04680d30265 0xcb406783490b1a 0x15443d5854f0736) (w 0x37401883b1075e 0x15642ad82eb01de 0x1b5c369868d083e 0x195436d86710d16)) (q (w 0x30405b8867022e 0x228c12581f10166 0x26ac251816702ee 0xdfc1c4829f0542) (w 0xf401083d90516 0xc4c0648121023e 0x11f406380830a4a 0x178c2e7403188f6))) (q (q (w 0x47c01887190cfa 0xc629283130192 0x19f406e87ff0b11 0x8412e408d8e32) (w 0xf4018846f011a 0x149418980c9023e 0x26b41b0808c8063 0xce41eb83d5066a)) (q (w 0x1494189811f0062 0xe410687168063 0xf4018803991f2 0xc62928313023e) (w 0x514099818705e5 0xf9c296840103ee 0x8443e685d70156 0x7641a08397075e)))) (q (q (q (w 0xbb417388d106ea 0x22c3e6408d8f56 0x41c13a8103075e 0x1ffc23583190092) (w 0x153c3fa808d07ae 0xaf436e85510efa 0x156c17282b90576 0x1e1414580210ab2)) (q (w 0x1a6438f85df0e8a 0x198433d86eb0e0a 0x1334041836f11f2 0x91c23f848108f2) (w 0xf41898031087a 0x14940648121023e 0x14b410085fc8063 0xebc3e680b50156))) (q (q (w 0x16c15d81511556 0x11fc3d58773099a 0x1d143c285590aba 0x19ec38286990bbe) (w 0x13441b788f90cc2 0x324090811f007a 0x11e412380310a4a 0x17440c787588093)) (q (w 0x2cc060868d0282 0x11c48d80c715a6 0x940418073034a 0x4ec132828b01fa) (w 0xf402482f908f6 0x129414b855500ae 0x47c09080c90062 0xa2c14f87b8804b))))))) (q (q (q (q (q (q (w 0x11ec064847d0526 0x9601884a5004a 0x124012803909a1 0x9608f803d0a4a) (w 0x2cc04181d70afd 0x9240a081550063 0x1b8442481f11146 0x324145829f1566)) (q (w 0x15643be81210c8e 0x1bf408f867f124a 0xe60128721007a 0x2b5445a832d0421) (w 0x149c09580dd05d6 0x191c37e8039090e 0x9437787090cfe 0x1414090811f007a))) (q (q (w 0xdba012c0150192 0x17c31b801508fa 0x96090802500d6 0xc7201cc4a106dd) (w 0x17c041803908fa 0x17c007403980d6 0xe601c8014801f 0x11e0da81b705c5)) (q (w 0xa5c14a899b09d5 0x1b8a024c1e7036e 0xe6202bc6e10a42 0x148433f405b8b72) (w 0x1ce0ac80e1076e 0x9dc0c784790099 0xc8c02d85bf0a76 0x56402483290072)))) (q (q (q (w 0x15c039847d0106 0xa5414b8015050e 0x4aa024c03d004a 0x56402482eb0a42) (w 0x117401e8297002a 0x540ac804905d6 0x43a024c03d052e 0x2a0c12480b30282)) (q (w 0x204c0e682610072 0xd0c11384a1004a 0x1dd4199805700e6 0xf400a8049004a) (w 0x167c1d58054809b 0xbac0c782770926 0x25ec23c80e11442 0xa4c34885ad0516))) (q (q (w 0x1dd401c803d009a 0x13601280490942 0x63c14c834310e1 0x1dd402682910942) (w 0x28840758049004a 0xa44348897b08f2 0x943ba803d009a 0x12602682890092)) (q (w 0x13602482f10029 0xa2c2318a570495 0x99430d89bd03de 0x941428287009a) (w 0x19ea026c0490072 0x118a02ac67f0a4a 0x16e02480150532 0x1ce36e85250dc1))))) (q (q (q (q (w 0x15449282410ab1 0xc7403981ef00b6 0x944de803904ca 0x12401e84d1009a) (w 0x118c14982f5002a 0x3b200ac049002a 0x9609d801504ce 0x6fa01cc1550105)) (q (w 0x54133842d1456 0x1265948014807b 0xa4c024803d0049 0xdea01ec2a5004b) (w 0x5041c5815d0062 0xc600a826700da 0x140c01882d505ad 0x54133806d0716))) (q (q (w 0xc4090842e8063 0x134c04440318a46 0x5414982671396 0x5dc1c58268809b) (w 0xa5c024804d00b7 0x5401880898526 0x1bfc22a84408117 0x6dc2d7872b0966)) (q (w 0x404117829b0362 0xb9415c83750b2e 0xcbc2d180f90f0a 0x1924371838b01b6) (w 0x5401881210116 0x8bc2d140318a46 0x23c13387830716 0xa944118025002a)))) (q (q (q (w 0x99c0188025811e 0xe2018c101002a 0xcc201cc04d00d6 0x89c509408b8242) (w 0x1ac007808304c6 0x5413381210072 0xf2007c08b052e 0x104201cc01504ce)) (q (w 0xf6541822f139a 0x3c41180390f06 0x3e291801504ce 0x3c047828b0115) (w 0x40400a85230062 0xa2c0448014801f 0x92410783668063 0x45403680b301aa))) (q (q (w 0x54133816d022e 0x226090864300be 0xa1c0be87a10129 0x23e403683a70752) (w 0x5413380d512e2 0x15743b9832305ca 0x190c02f81010112 0x3c01880170242)) (q (w 0xa1402d85aa811b 0x54133806d050e 0x2d61c58014812b 0x100422184810e2d) (w 0x5c191815f0e1e 0x102c44440b78282 0x2d42818415016e 0x81413b832b03e2)))))) (q (q (q (q (q (w 0x23404a86dd0132 0x15743be87f50ee6 0x17c04485590ab6 0x99c01881210c86) (w 0x404012800f002a 0x19ea007c01504ce 0xa44012c6810a46 0x208c0b980390092)) (q (w 0x54133808f054a 0x16c0244031801e 0x47c3408293002a 0xa5c0188523001e) (w 0xc4007811f0d02 0x3c01881d10a46 0xc41ac804c8063 0xe2c2c34031802a))) (q (q (w 0xc4012811f0073 0x122026c015001e 0x47c148804d1046 0x99c0078031004a) (w 0xf4024400f802a 0x5413382a50366 0x8bc4e680830f2e 0x6cc0248a830282)) (q (w 0x5413382a5039a 0xc600a8039001e 0x17c01eca5705c1 0x1341818632809b) (w 0xc4090811f04ce 0xf2026c015001e 0x13431d805f001e 0x122007c0310242)))) (q (q (q (w 0x1b402d8285050e 0x3e00a8267001e 0xc603580db021d 0x5201ec12111f5) (w 0x101a007c00f00a2 0x2e4361401589aa 0xbac10340498cb2 0x289c4268a28809b)) (q (w 0x1b612c86fc80b7 0x2265148aeb0229 0x2361aa82130981 0x1bfa047c2eb0b05) (w 0x17b41914095938e 0x2d61a088e88133 0x2de26b88a70449 0x24e404f81310981))) (q (q (w 0x8c17b8377074a 0xada060c8c506a2 0xcf40b140c989aa 0x21cc4ea87ff03be) (w 0x3b60fe80fe81a7 0x3e603583fd0649 0x19bc31c86950d91 0x289c57540fd8d96)) (q (w 0x7a4016803a81ff 0xee2698834805b 0x852080caa50d85 0x144012403b8076) (w 0x43e007866e820f 0x1fbc010412b84b2 0x516002898e8263 0x1112095c12b0c95))))) (q (q (q (q (w 0x10020a8c301060e 0x1b220aac17102d2 0x15dc0cb4159932e 0x57e3b1862282bb) (w 0x18ca0b4c8c30cfd 0x1d543cf81210996 0xeac32583db0a4a 0x4ac422837f02d2)) (q (w 0x2142087c10f0cfe 0x212a095c3a311be 0xe2c1ef41698142 0x5c61b9889482db) (w 0x12ec0b9c3551095 0x1ea0bec4d3070a 0x541ba407b86a2 0x34a00ac803056e))) (q (q (w 0x14244b440d3823a 0x1c4208ec00f0d9a 0x14d411f814b08fe 0x1b3405c84a70ab6) (w 0x9643c841a5801e 0x200a0dbc0b9094e 0x1ae20dfc3db1086 0xa2c066411d823a)) (q (w 0x16a08ec11d03a3 0xa642a041d980d6 0x1c620f3c6df019a 0x47435c81e708f2) (w 0x10605c804083cf 0x19140eb80b90061 0xc600786cd0242 0xc449182450b0d)))) (q (q (q (w 0x11fc388814b0dbe 0x3c36686b9023a 0xa4c4ba82990cfa 0x12320f7c663052e) (w 0x38413b85a10f3e 0x3c36682990cfa 0x1bec0f78719031e 0x1c9433186b90dbe)) (q (w 0x4740f3871f0a4a 0x132433141e7819a 0x1b7c0f3800f0d9a 0x9320f3c6fb023a) (w 0x29d440541ef877a 0x25aa0fbca690776 0x3c36681ef019a 0x79e35c81e70cc6))) (q (q (w 0x1d8409f81a50e31 0x1bb401881d709f6 0x191400786cd0e0e 0x2a4c2ae878f01b6) (w 0x484040811f0cfa 0x1e3c27a821a8063 0x1f20d2ca930aba 0x15643be8031045a)) (q (w 0x47c040867d1526 0x1ae433181e70242 0xe6a018c11d0dbe 0x173407288690126) (w 0x1204018407d8eaa 0x3540e888688103 0x3c03a40e58166 0x3960728031023b)))))))) (q (q (q (q (q (q (w 0x19f20f3c48d0cc5 0x1e7c08980dd0512 0x2cc07a86fb0eaa 0x3942d381d10102) (w 0xa24143831481cb 0xc432289730242 0xc00d801d01e2 0xc200dc1d101ca)) (q (w 0xa4c393401d8906 0x76c38f89750c6a 0xc40e681e303ba 0xfe2072c3290e32) (w 0xae441583a711e2 0xc8c29e86fb05ca 0x15743b9805f01de 0x3c633e86df10c6))) (q (q (w 0x2e42b880cd0516 0xf541eb86630c8a 0x1c64118811f0242 0x100c38f40f58652) (w 0x267423e837f0e4a 0xa5c3c5897507b6 0x93c409801d0e22 0xaaa0e8c031054a)) (q (w 0xe2c39241ef88fa 0x741bf81ef0403 0x7be01882a5049e 0x1fac102c47d0e3d) (w 0x185c0f783db0756 0x74439380cd0e7a 0x39438c803101ea 0x3d623e803081cb)))) (q (q (q (w 0x1bec314879f03cd 0x1e2c405867d0e4e 0x1c7c07283d90d3e 0x33430c41d181ea) (w 0x1c641d5878b0e4e 0x8020f3c0f50e3e 0x191405c85710a4a 0x3d438f81210cc6)) (q (w 0x3940f383dd03a2 0x12fc23b864481cb 0x964201837f01eb 0x76072801d0e22) (w 0x3d607280f50cc5 0x11f438f801d0e49 0x3d200ec6630062 0x394158801d1006))) (q (q (w 0x3d61c483d8803b 0x8120e8ca670919 0xc449187250a4a 0xeac07a4031819a) (w 0x47c33e871903a2 0xef407a41d18cc6 0x33401881d10df6 0x1da400d80f08063)) (q (w 0x8c41ea811f0172 0x191416c83290e32 0x39401886630676 0x1a5437d401b803a) (w 0x20941e683bd0cfa 0xcec38f86450036 0x7406680310672 0x6e040871901ca))))) (q (q (q (q (w 0x6e00d800f0d99 0x52c00ec1d70231 0x210c32980df0c62 0xe04010800f0902) (w 0x105c29287ff0712 0xc632e838b0cca 0x6c3138b050ccd 0xe241bf80310cca)) (q (w 0xc61c5865d070e 0x11fc01884790cc1 0xeb45298a508063 0x4a41f1873f09de) (w 0x183424a85990312 0x1cf42fb84590ece 0x206292885b0fba 0x202c4218b4b0c61))) (q (q (w 0x195c32680810cb2 0x3c32982ff0cb6 0x33614586668103 0x1984328865f0102) (w 0xfec241847b0cca 0xe2c1c487ff0062 0xd44483408186fe 0x3962db8afe81bf)) (q (w 0x130c26280df0035 0x19541c5866501ca 0x147c29d83891016 0x37e018865f0102) (w 0xe2c2098351125d 0x2a7c32840e58712 0x199c07280d50906 0x20432a865f01be)))) (q (q (q (w 0x149457f40df8062 0x37e1c5866501be 0x198419781d70935 0x120c328806108f6) (w 0x20432a80310cbe 0x210c31880df0cb2 0x3961c4878b0ffe 0x192c32880611255)) (q (w 0x210c08f84830c62 0x1964018865f0ffe 0x186072866701be 0x47c318892d0c95) (w 0x18448440f19086 0x3d6461801a80c3 0x199403083ab0042 0x39433380df0716))) (q (q (w 0x18c40318b3880c3 0x116440a864b01a6 0x199c29080610cc2 0x37c32c82eb01ca) (w 0xe2c33280810caa 0x16da030c0310cbe 0x844214063898a 0xcbc2618631140a)) (q (w 0x1ffc1bf88930e8e 0x105c01883ed0cbe 0x18432e838b0cca 0x12ec14581728103) (w 0xdfc4d1800f0972 0xfb432e838b0cca 0x204333803100c2 0x131406640818cc2)))))) (q (q (w 0x1994330837f0e8e 0x1974040801b0716 0x62c22340df80c2 0xaec2d8853308b6) (w 0x55426387dd110e 0x1d1c42d87f50442 0x37c32a8789113a 0x105c040801b07ca)) (w 0x195c32686610a4a 0x1ffc17f837f0cb6 0x18432e80310cbe 0x40c38b0cca)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,183),(10,9187573050424495276232),(11,131950053294161),(12,7674638260567306018956),(13,1982578),(14,4722875446805297152017),(15,133055537864839),(16,16309264602),(17,14497235079),(18,1135039057962737692),(19,481935193276629009),(20,82209907541635740163252238),(22,524949448326667491403189420177),(23,10552672619533012271118),(24,15772360728),(28,16711491744),(29,9335174031209408135340),(30,16174743697),(31,14020088512500852285469),(32,2029358046731238055953),(34,15906463915),(35,8892267489019131330705),(36,119858981978135),(37,136355549503617),(38,481935192605712406),(40,2040049),(41,544755278406032920444406988938),(42,1117024659453255708),(43,1135043458022514746),(45,981870484633501710),(48,15503925272),(49,563016481593237611),(54,9150566894760553275417),(57,1117024661466521658),(58,8929066404873044705419),(60,1117027412460847258),(61,8966108532149870362770),(62,70374851690515),(63,9335137989768207081632),(64,16107905048),(65,1425454),(66,15906717917),(67,76171182126839188633288751),(68,1288149352678916110),(69,138549270642703),(70,133605830910099),(71,481935193411117070),(74,1135035763588563019),(75,2028471242300489109506482273075206),(76,199566729756686),(77,127242468005662085500534803),(83,133605830647955),(86,517946396431851545),(87,265739867550564366),(88,9298276039463032750131),(90,1558361477936275485),(91,136905506963637),(96,1094503916833038552),(98,199027308986435),(99,126456119541907),(100,1121531013698781384),(101,13355960682153648021546),(102,12550373400),(103,3122240455364105195389349438561857214248787978),(104,1859759),(105,1286289),(113,14351864159359312551942),(115,136904030511321),(118,37783396492986988307603485),(119,3948013103322346209294),(120,66498483969023092189782040),(122,133049296560220),(124,100956448244176647748976687),(125,981870491076804751),(126,72544183072845150305345590),(127,119859250954267),(128,981886985562406939),(131,1135044005765062684),(132,15436849365),(133,58829979476015),(135,9150287690829002579996),(136,133605831172147),(142,1089973925906169995),(149,1121524964841447634),(150,94018043199622),(151,3122383375952297372136621685297776514333548554),(152,133605495488666),(153,14905419600110310195234),(154,1117024658647949393),(155,1504321028166443022),(158,1080963428049485968),(159,247607957310063223079140941863),(162,133606099042451),(168,1630361895557537869),(169,139104597401805),(170,1612345298024603689),(171,788223404620783751),(172,8634112154473641828406),(173,8855473083357954695207),(174,14905446625006609326090),(175,73450914353572713774268550),(176,157233854144537),(177,131955892592797),(178,55919534564749182701256838),(180,102266796662935),(181,9298280542512569057464),(182,16711811232),(184,126458334429393),(188,76171219020328988810092713),(189,139104932765880),(190,9335174031210079273142),(192,72544035498877165318299690),(193,136349106503695),(202,163425616307353245215308726278),(203,10994736881380184383498),(209,76473229078273864857125019),(210,16616688732438838669024236502295650318),(211,579422437386234018282077536410),(215,98967926169768),(219,544965794837250073),(223,136903962919057),(234,100066027339799),(236,981870484633542698),(239,14228791441),(242,1288161447038025775),(251,136905372688544),(257,1121529913986040021),(259,40686628233238),(260,76171514204273410609610896),(261,16712081522),(267,1089973376620331187),(268,986404329086156979),(269,2176931999321182937105),(273,990912328303599755),(276,134702188298408),(277,1135043455203942416),(289,120960977428627),(290,139104463036625),(303,247605237042488134778759692312),(311,76171477058551796005601436),(316,2029353540382831616014),(326,9335174031210683580598),(337,1135044011537260713),(343,101166815117457),(351,126458670022856),(355,12349464721),(357,891425031574052344718489354278),(358,972892980448026775),(366,623997044361407791259945992392),(367,1121524965713928361),(376,9150666023438097121409),(381,73148720008353628869181578),(382,1139547061274083457),(386,122407908650548009959440401),(390,62127104802833),(391,9150666026735557943323),(394,435806883542358030672054009992),(399,16980582641),(403,183623408468015),(408,138548129792015),(411,8966158071747785162956),(417,9298276004824792498305),(419,1522266157712302098),(429,136905439977641),(436,1040451924539949206),(437,9298239976027773534337),(439,1117024658647949328),(440,1139547611231617185),(444,842269349062525062),(448,1094503917504127176),(449,9335038905077570600974),(450,1139547611231699154),(454,136903292166328),(455,1139544312495554773),(463,72544182901655031775617067),(464,1116995523469181057),(480,1135039059909247105),(481,544997684231667760),(487,1121529362619433144),(496,1085488470972170385),(499,194621209395299),(502,15705358563),(503,16242229475),(504,114856808354507320143347802),(505,131957100691503),(507,8486322008206566809616),(524,981863892194385942),(525,1558296054712647739),(529,1288131758479073302),(530,13282160193960348811304),(531,2028404386284037923462673126735878),(532,32644945066118975328665614),(536,1292596872448065618),(537,8892393607402762928297),(538,32438411829262),(541,136900943093920),(549,4722830383871055749137),(560,2535600816102142132265419658395682),(561,138555110064257),(566,1950121864529895450),(568,1139543761464467657),(586,13356005721448725102683),(588,252231818252861462),(590,2454431560583041301546289728946210),(591,19194372113),(592,1974318),(595,157233853972505),(596,7708172398800220013494626989596701),(607,14497161361),(612,576510784042360857),(614,1117024664419311718),(615,1117024664687747178),(616,1117024663614005338),(620,1135044011537080521),(626,9298276039463032750258),(628,216198623455789073),(629,74962293209714411527602336),(630,10552654602935479500891),(633,51509613241051774149857492653679403030),(635,252231819058159630),(636,8633913996085943459883),(637,1360149213027319825),(645,3357676760570014154766),(648,9003105598140648185990),(650,9150638968851158327395),(655,3539072),(661,131952133808209),(663,14942159955973048975366),(664,15089733908562725388294),(665,15089887040847405711394),(666,3449143),(667,3481969),(668,138554572283928),(669,3547451),(671,14315123789751604543522),(672,981870487854866479),(674,3481873),(675,4280162592939336482830),(676,14647165183078376472610),(677,14794739135668052885538),(679,3449113),(680,3416349),(681,3514653),(683,3383583),(687,8590147598),(688,139104395919520),(689,1801510777770672240),(690,3187043),(691,4722830383870988599310),(692,626472924366146531820909822121),(697,14765719709),(703,216198623187353614),(707,136903694557344),(708,972836349491232782),(709,1288149352678916118),(710,14942313105852063088706),(711,2176963526167573512214),(712,15532703475857474396182),(713,576524531696025650),(714,3547447),(717,16712007861),(722,1035926881885814886),(724,136905507012789),(725,1080962878159519856),(726,810742502202245148),(727,138554908754132),(730,1116972981198831736),(731,68727262290027),(733,118755846389777),(734,3514703),(736,3187027),(738,1089987120515678387),(739,9298280542513307295960),(742,3514715),(745,19193315345),(746,1288129559791099958),(749,747788327911460538984306098190),(750,837771247731761298),(751,19193348113),(757,16711811229),(759,931005871429744064899861381174),(762,133605831188693),(764,139104060383445),(767,98968060395688),(770,3449203),(771,35063091961364546388115530),(776,1558304301049856059),(785,1058448728716075162),(788,28723617905),(790,1711489363026616436),(794,563012083009585200),(807,98967590600728),(833,14942272563556993163270),(836,819735405792378934),(845,14832697501),(853,13208413748962376736809),(856,102816485294234),(858,819754099772031030),(917,133605361385670),(922,2941231),(925,133605831155925),(926,3383424),(927,576527280542253112),(928,3481959),(929,4722884455657577693222),(931,544999334170386520),(933,576519582752784426),(934,3547423),(936,11142297321521979711530),(938,3506304),(939,2351232),(940,211692274780913678),(945,1094477525801844870),(948,14027399318),(951,2170465435547780508135207559380998),(952,14698127514),(953,3481935),(955,132505648308384),(956,2951812344557387202574),(958,3416379),(959,2580767),(962,43985162944529),(964,3440768),(965,16980353224),(966,139102919065754),(967,3481903),(972,3547439),(974,3416445),(975,3514655),(979,1139547611231617208),(980,1139547611231699122),(981,3416411),(983,1139547611231748312),(987,133606300934298),(989,1035930179346415643),(990,8590114830),(992,1053962723422060682),(993,8486484158686758821927),(997,2028404384168011861222355525255174),(999,3947868971642804027406),(1001,9150639005139001606187),(1003,1711498159119638644),(1006,3481963),(1009,1292596318933803034),(1011,3416427),(1012,11879653422),(1014,126457931284614),(1018,3449191),(1019,14832853209),(1022,120410617782426),(1023,1777868),(1025,16711885004),(1028,121510196510920),(1029,14832853192),(1033,12148146336),(1037,16174973137),(1038,14497194144),(1039,136905573728361),(1040,1094477526070542490),(1045,120960977551507),(1046,133605361385622),(1050,136905573990569),(1051,14094508182),(1052,819750799357165583),(1053,98416760938634),(1056,1558314197728321565),(1057,14765629585),(1058,563016481593032760),(1061,102266796662930),(1063,16711827606),(1065,252231819058135054),(1066,282281160218219458583758716934),(1067,136905506906317),(1069,3473536),(1070,576519582283071502),(1072,3948044635120968810538),(1074,8590319642),(1076,8590147606),(1078,101166412464273),(1085,1058466323049701515),(1087,96768365953161),(1089,100066833702966),(1094,1094477525197996179),(1095,576491542320398358),(1097,563012083009781840),(1100,16711909584),(1110,136904634417352),(1114,43985431379985),(1115,108203104088588605979025455),(1116,136905573990561),(1117,62127373238289),(1118,157234122432529),(1119,9298276039463033012434),(1121,68727597850716),(1122,133605428519114),(1127,673487741355767225429839192078),(1134,70374851321873),(1135,16711786699),(1136,601707171482019217629267410998),(1137,1010267275345448851108805279782),(1141,76171514204260216671445193),(1142,9335169527061367455956),(1144,102265051635847),(1145,1089990971088339142),(1148,1080983767806246939),(1152,133053122240658),(1153,8929066404872709161106),(1154,132505916833952),(1156,16175038624),(1158,133055538405577),(1160,1089998118048170185),(1166,109420847483397314911485994),(1167,1414162722278776874),(1168,9335169527061702877384),(1169,139104932724896),(1173,563008783400542222),(1177,16980353241),(1178,133605360877718),(1180,98416425255046),(1182,14020102025498824892461),(1184,133605831172274),(1186,8966135553747634798738),(1187,102266795671575),(1188,3947868970543292301326),(1192,8855274904080005603375),(1195,11437499272096421175334),(1197,15638012054),(1202,129207314784410),(1204,8590319638),(1206,4722830383871055749134),(1212,810746351097077906),(1213,837768498281513018),(1220,115460466196614),(1221,1504261105521393734),(1222,1504261105521393678),(1230,136901010202784),(1231,118761350152338),(1238,132505916866772),(1239,1558304301117038618),(1240,73148498570862451714842824),(1250,131955691233424),(1252,128108541444306),(1255,1085467577835462710),(1256,837769596718465051),(1257,819754100107386934),(1258,13960315040),(1264,1630361895557619754),(1265,100065961238662),(1268,14832836765),(1272,98967590600871),(1274,1135041812513841332),(1278,9150404784419448447030),(1280,136903694680245),(1281,386577386038278509654456906192164514570246),(1282,134156727894235),(1283,133605361385607),(1287,136903225057464),(1294,11437499272096421175318),(1296,1053941280395296874),(1297,98967590625448),(1299,119857236893723),(1301,1139547611231748280),(1302,126450682748951),(1303,100953939833753197487767566),(1305,3800277003555106373646),(1308,9150620988537844391975),(1309,133606300934345),(1310,133605361328329),(1312,1288061932712206361),(1313,136904701575337),(1315,19193520150),(1318,157233317101585),(1322,4612203994514123972650),(1326,1396207697397170198),(1328,265735469504053262),(1330,136905506881717),(1333,576523978181894170),(1336,157233853874183),(1340,70370489188366),(1342,1089998668676251814),(1348,139103053684881),(1353,157234122432526),(1356,70374851321870),(1363,4496506894),(1368,16980402344),(1371,1090000315997306989),(1372,8855491099955487432747),(1374,837755302261776400),(1395,9298212957725321977899),(1424,136351992578168),(1429,981870489264152590),(1434,1925166),(1435,702640715297415192),(1436,1892398),(1445,563012083009314833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b40fe81f904bd 0x1fd4302893d02aa 0x131439e87890c2e 0x24843338521108a) (w 0x196c326801b07ca 0x192a06fc6650cba 0xeac1da8909023e 0x1994290850e81cb)) (q (w 0x394129849c8233 0x24f400781190ca6 0x195c326873f09de 0xdfc3ff808105fe) (w 0x148439e86170c1a 0x18432e80310cbe 0x2422072c38b0cca 0x281432c802101e2))) (q (q (w 0x199c07284c301e3 0x20432a80df07da 0x1ffc018865f00c2 0x3961bf838b0712) (w 0x52c02d81110f9d 0x3c08f865300d6 0x242423e8651031e 0x195406f80e50f16)) (q (w 0x197c3ff838906fe 0x18432e803107da 0x37e14580810716 0x7340f1844b0ca1) (w 0x128a072c00f0ca6 0x105431880e50fae 0x185c12784ef007a 0xdfc39e873f0c1a)))) (q (q (q (w 0x20440d80610cba 0x37c3338521070e 0x6a01ec38b0cca 0xf426184c501e2) (w 0xfb404080df0cce 0x1994018865f00c2 0x26b2018c38b0ffe 0x281425c834d0042)) (q (w 0xc426184c50036 0x5c201ec3ed0cca 0xf644d686590696 0x143c32583ab0766) (w 0xc439e86170512 0x199c01e86650a42 0x22f4318403d88f2 0xf6c2b981210c96))) (q (q (w 0x1cf43a686170c5a 0x199c29080310a3e 0xf601e86550cca 0xf644d6834d02e1) (w 0x20b450385108103 0x204010803106a2 0xf426184c50036 0x3c33286670062)) (q (w 0x8201ec47b00a2 0xf423d8081077a 0x13432840818062 0xae432c80b308fa) (w 0x20423c865f11e6 0xf401889ad077a 0x87c263849c809b 0x12c43328151035a))))) (q (q (q (q (w 0x13f44c583ff088a 0x1dcc3a087dd0c0a 0x21842e585c90986 0xddc1a083950c0e) (w 0x197c1f282eb009a 0x23cc15c82d508f2 0x197400d86570c9a 0xef432c878b0756)) (q (w 0x20401e8031135a 0x192c1478654809b 0x197c2c480dd01d6 0x18c402f865908f2) (w 0x1341e283d9067a 0xe0a040c031007a 0xacc02f80810696 0xf6419e86310652))) (q (q (w 0xc401e804d078a 0x28f4405403d88f6 0x2061f28494809b 0x7205ac0b50cb1) (w 0x1974328814b082e 0x3c329847f0902 0x7601e86610a4a 0x75c32f86350199)) (q (w 0x1984197803d0cc2 0x37e332801d007a 0x105c19788930199 0x37c04184830cba) (w 0x7432f803d0cc2 0x3d4333401d8cca 0x202c1d5878b0042 0xc409084bf07b6)))) (q (q (q (w 0x37e0eb83c2819b 0x1994066801d0c61 0x148c46e8658803b 0x192c01e86610cce) (w 0xa2c0908631023e 0x202c24f895a819b 0x171c28f874d019a 0x199c2918031003a)) (q (w 0x18c401e86610516 0xa7c1c640cd8242 0x33400e880b06a2 0x82066c0cd0042) (w 0xa1c327404d809a 0x161c026816b04d6 0x7401880cd07be 0x4dc2e9401d8516))) (q (q (w 0x148c2dd40cd80be 0xa2c01e86610cce 0x48431883d90652 0x76018801d07b6) (w 0x1eac1ba872b0169 0x177c3c285590572 0x192c333863101b6 0xf6c2b983710242)) (q (w 0x7432a8031009a 0x23c406140b58652 0xdd447980a3074e 0x22d415c82e506f6) (w 0x18c44e280db0f0a 0xf6c2b981210c96 0x2d4194803d0062 0x28e00e8655001e)))))) (q (q (q (q (q (w 0xc441048471067d 0x148c0708a6a81cb 0x1e2c32586590cce 0x39425f80d31016) (w 0xc405a801b0146 0x7432a800f0ca6 0x29e2051c03d0cc2 0x19641de86670a46)) (q (w 0xdd405983410836 0x156415c87ab06f6 0x17c06d8a930f0a 0x4843258631065e) (w 0xf641ef85eb0756 0xf433080310146 0xea051c01d0caa 0x199a05aca65052e))) (q (q (w 0x202c3c5865901da 0x58c090864b07b6 0xf401882b3138a 0x7432a800f0ca6) (w 0x18c2072c0a30cca 0x3940ef80cd819a 0x147c3aa874d0b7a 0x199429280310036)) (q (w 0xf433083290146 0x16f409080cc81cb 0x147c3aa83db0e9a 0x149401880e5009a) (w 0x28c332803d0cc2 0x48459b40cd8652 0x149406683df023e 0x7432a80a30cca)))) (q (q (q (w 0xc6018803d0cc2 0x7f44ab81bb04e5 0x3364a0801a8147 0x6da072c05f0c71) (w 0x3ae06d825909e6 0x49429f80e3015d 0x5240a181bd030e 0x63c3748703027e)) (q (w 0x3c041827109f2 0x38e0288716815f 0x3b62b089331211 0x1fe1de807f0ac1) (w 0x2e42ad853501d5 0x1b2408f86791482 0x3b43748703001e 0x1f4c2908ae70cbe))) (q (q (w 0x1c5c0dc86db01c6 0x1484028871a81c7 0x1c5c071828b0e3a 0x2be12880ae81c7) (w 0x2e40d2857f09ee 0x19e4320839f00d6 0x6e408f81210cbe 0x1ba4381800f0d92)) (q (w 0x148c38e828b0db6 0x77a075c0e3090e 0x4fc00d85db071e 0x1c0c00786c903fa) (w 0x248c14586db0dd2 0x1c7424384cf01d6 0x8ea075c0e30a46 0x1e3c075823f015e))))) (q (q (q (q (w 0x45c2ad855d0a6a 0x1b240dc806b0172 0x1c7414586db001e 0x2be32f80e30a46) (w 0x52c071c47b0db1 0x1ca078c23d01d7 0x3b6057818f01da 0xb6c16887af11e5)) (q (w 0xef41e2878b07a2 0x4461c583da81eb 0xa2c076892301ea 0x13ac0f583a081db) (w 0x1ffc40d8909062e 0xe241c38463050e 0xdaa07ac0ed0716 0x155c0f24119850e))) (q (q (w 0x11ec15f4129801e 0x3d409bc3db0eee 0xa142c38118827f 0x148c321415188c6) (w 0x7d43b741558c92 0x8ec0a1814903fe 0x148c3654163847a 0x5420b9c00f0da2)) (q (w 0x3d607680f5027e 0x148c36e838b026d 0x3b407a8ae700ae 0x1c2a02bc0af031e) (w 0x72076c7050a46 0xecc37c401d8172 0x6c21f89410a26 0x8fc45b840103e2)))) (q (q (q (w 0x3c291815b0e1e 0x1c540eb8a3281eb 0xfb407a81378e46 0x140452184150986) (w 0x5cc057838b0a06 0x15643ce811f020e 0x45c2ad87f50a6a 0x15c090815500ba)) (q (w 0x4de02e813681eb 0xa141b5801d01e9 0xa2c0b98287053e 0x149436740f580ae) (w 0x12a09fc00f0d96 0xa42c6404b81ea 0x414027835f060a 0x2ac06b809b0206))) (q (q (w 0x13dc12881330ede 0x50c2ad8189024a 0x15642a8857f0292 0x2e408b855d0a8a) (w 0x4bc401402980ba 0x58c00d80b506fe 0x153c29a80290466 0x17408b857f0ab6)) (q (w 0x18ec4a88ae70172 0x48429186550ce2 0x1b4c55c8073023e 0x3c02584f90dae) (w 0x2bc0c8818f024a 0x14d4078402980ae 0x17412c81170ab6 0x14432a863b0fa6))))))) (q (q (q (q (q (q (w 0x2bc0c781b90242 0x1c52025c02900ae 0x14423d8a390a42 0x3c11e814b0516) (w 0x156c29a804b0052 0x8fa027c05d022e 0x11ec1f68a390162 0x156c29a800f050a)) (q (w 0xa4025805d022e 0x1c4c1f282ca8137 0x6c23d800f1472 0x156c3fa84870136) (w 0xa412c805d022e 0x62412885330bce 0x4940278255015e 0x26c28285628137))) (q (q (w 0x152c0148259090e 0x494057818904a2 0xa4028804f04aa 0xa9c1548326809f) (w 0x1484145870a8137 0x2ac02887088157 0x13e0258029009e 0x1992055c0510051)) (q (w 0xa2c058c6670a42 0x13e025804f0156 0xa2c09080510455 0xa402b804b009e) (w 0x148414586d08097 0x13e00780510d9e 0x12a02bc00f0d7e 0x63c0148057003a)))) (q (q (q (w 0x12c05c8655015e 0x2bc0c7802900ae 0x1d4439a88b68053 0x1484367404b903e) (w 0x13a405c80ab8da2 0x3c02880b10456 0x3c605c8030815f 0x7042be85350476)) (q (w 0x86c1b740f580ba 0x75c27b86608207 0x1afa07ac0f500ba 0x41600785d50516) (w 0x2c402e84f70155 0x4be090800f0456 0x1440b980f502a9 0x6207ac121025e))) (q (q (w 0xf24016412f83be 0x1c3a016c1df07ba 0x13f20a8c7150a46 0x213c1bd84b50812) (w 0xa1c0b441638716 0xe2c521836b02c6 0x58e2318227001e 0x58c10b82a30231)) (q (w 0x4662318227001e 0x12120b1c05d02a9 0xe1208cc1b90232 0x29320b4ca2b05be) (w 0xc3c1b782730efe 0xa7c0b4818b80e6 0xa640f880290242 0x212c0548227042e))))) (q (q (q (q (w 0x62a0c7c00f0516 0x17fc0c7899d005a 0xa6414b8217071e 0xa400781190516) (w 0x1ca08cc22703e2 0x7a40b480550206 0x212c10b80a90bfe 0xa4007828b0532)) (q (w 0x6cc14e81cd044e 0xe423141038232 0xa840d9810306d6 0x14401cc2270232) (w 0x28423d81448207 0xa1c08cc84b042e 0xe4113800f0686 0xf8402941458206))) (q (q (w 0x22fc2fa82b50e76 0x294054809d023e 0x3c425829b0012 0x11ec1f68139044e) (w 0x17451c875880a7 0x13c11580b904b2 0x3c09080f50162 0x27600780aa809f)) (q (w 0x93c035801d10a5 0x13e04e804f054a 0x11ec0f8802900a6 0x14e0818039028a) (w 0x11ec029804f042d 0x7c4014800f0206 0x1692027c039044e 0x8a4105847b0096)))) (q (q (q (w 0x7ac4e783431442 0x13c0e6829d0366 0xe41138029001e 0x13e1de83a48097) (w 0xe4007828b0231 0x9e201cc2270096 0x274115814b00ba 0x12e01480510162)) (q (w 0x11ec38a85210e25 0x10d2025c0510096 0x3c137405380ba 0x2960bc8908813b) (w 0xcf4090816d0685 0x2c609088128157 0xcf409080470155 0xa92023c04b0162))) (q (q (w 0x12c19e8121014a 0x7340574047808e 0x11e014804703da 0x1122025c7e30225) (w 0x1e7c04440998132 0x2e432740a58b02 0x1ad403580db14c2 0x16b44bd800f0157)) (q (w 0xa2c14c82970526 0x10ca057c0470052 0xf14042878b1036 0x21602380af03d6) (w 0x1ac17580eb0851 0x3c36d86bf0daa 0xa2c01481d90052 0x21428e84570532)))))) (q (q (q (q (q (w 0x23c02b40af808e 0x3c0a587c30d92 0x1c342a086d8811f 0xd0405281c5011e) (w 0xe401488ed0982 0x1ac23d83ed063e 0xa2c14c80af0a2e 0x1b6a042c047010a)) (q (w 0x1f0c07f805b0b12 0x2142fc80a5038a 0x2bc28b847b00d6 0xa641458029001e) (w 0x584082405b808e 0x7142c0879f007a 0x298423d87ba810b 0x52c01e80b901c6))) (q (q (w 0x18e4029866e807b 0x1ac042803d00ae 0xa6402d807f0242 0x11c014800f0516) (w 0x11e0078946807b 0xbc54985230db9 0x1c5a017c11f004a 0xc8a02bc71d0a46)) (q (w 0x1e7c017405b8a56 0x7143ac8581003a 0x7601e81730052 0x1532017c5071405) (w 0x290c1bf80cf0252 0xa1414485ab004a 0x5540768463050e 0xba417786610dd6)))) (q (q (q (w 0x7f40fd8854810b 0x8cc11b80850dba 0x52c0a881490246 0x21617786eb02e6) (w 0x16ac047c38b1485 0x9cc36e8287050a 0xa42248447010a 0x52c0a8805708c6)) (q (w 0xf43f3877d02e6 0x21c40581a6810b 0xbc1c8880301aa 0xa242d580251486) (w 0xe40dc8287050a 0x50c09180ed08c6 0x5cc0a581510292 0x1c8c33086eb02aa))) (q (q (w 0xd448e402f807a 0x14fc21381fd0aca 0x1b7448f827704e6 0x1c8c042845f005e) (w 0x15c07680290dd6 0x52c0a481430246 0x1df42a8803d02e6 0x5840b9402f8fce)) (q (w 0x199c0e085810f3e 0xa4017852303ae 0x792017c03d02aa 0x15ec2ac81c103ae) (w 0xa40078155005e 0x21b41b5402f807a 0x48414382850782 0xbac1f88094810b))))) (q (q (q (q (w 0xeac215805b1016 0x6fc2cd879d0b7a 0x7041b5857b0b02 0xa40e681b303d2) (w 0xf4090805708c6 0x29629186f8810f 0x2be02b82eb012a 0x165429d80a30db9)) (q (w 0x1de404c85bf0916 0x12f400d80af0646 0xca41dc836d06ca 0x6d40df8019025e) (w 0xa944ce824f0782 0xbc0908085010e 0xe4014814b02a2 0xf402b817308c6))) (q (q (w 0x740b684628033 0x5aa017c03d0032 0x14041ed881d0192 0x8f41278a0f0716) (w 0x2022042c17308c6 0x213c3b483db103a 0xbc04280b30716 0x7142be8535003a)) (q (w 0xf423180290032 0xae424883248033 0x1e3c3b98a7d0382 0x9cc3e7859f0282) (w 0x28843d4801b03fa 0x25ec2d58ab10d6a 0xe4014800f011e 0xa4c14b828b007a)))) (q (q (q (w 0x75c0ad401d8032 0xbe0e281c107ee 0xe601e8029001e 0xf40dc801d0909) (w 0x21601e83f2803b 0x10b44bd80ab0b59 0xa4007801d010a 0xa4c14b82990516)) (q (w 0x14c1b7401d8032 0x14e01e80290242 0x354070878d09a1 0x20ac03d8a7c810b) (w 0x263417282b909a2 0x280c1d5805b064a 0x1bac33080170072 0xdbc0eb86990e0a))) (q (q (w 0x16842a9877302ce 0x734152817502fe 0x7140a484cf1292 0x21413b859f0f1e) (w 0xa4c14b82f100a6 0xa2c039829900aa 0x7409f80290032 0xd8c0164039807a)) (q (w 0x13441de83a307b6 0xe402d82e505d6 0x21413b859f0ee6 0x1cc178805500a6) (w 0xa5c149801d099e 0xa400c828b0532 0x6fa00cc06b007a 0x7609089231512)))))))) (q (q (q (q (q (q (q (w 0xa636e85230dc5 0x10da01cc0a50dfd 0x299405b839107d6 0x23aa01ec13b0b52) (w 0xf7c08482bf009a 0x1361c5847f07b6 0xf4401d40538032 0x113414b851d1246)) (q (w 0x3c14684d3007a 0x2c51182fa8077 0xec1c58587103a 0x14c00e813d0032) (w 0x146c1ed403b8372 0x6401d846b1006 0xee029829700a6 0xec02683bd0221))) (q (q (w 0xee00c84790032 0xc8a01ec47f0031 0xf9c0fe8197006e 0x15d42ec85e70596) (w 0x8f410e85490a66 0x14d43fa8773047e 0x1a6400b81d3039e 0x15fc3ac855b0aba)) (q (w 0x4dc0a581170a46 0x5540b181510172 0x5e00c843d01da 0xde1e985191171) (w 0xcfc1f781a312c9 0x283c05a81711362 0x5ec01b88990716 0x5c00c8297053e)))) (q (q (q (w 0x4840288031007a 0x125a00bc4e70076 0xc6c07c82e5156e 0x36c00c88bb061a) (w 0x18e40eb821b030a 0x13600786c70d7e 0x134c0a988030169 0x1361fd804c80a7)) (q (w 0x14c026847f0d8d 0x157429b878f0ee6 0x20e414586bf1526 0x5c36581730cde) (w 0x48400c81b9001e 0x5e01d8051023e 0xee0108a3b1015 0x64026c47908c5))) (q (q (w 0x14943304051802e 0x16e00b82fc80a7 0x13402d84790031 0x1992026c0170032) (w 0x123c200405380a6 0x19c2b2857f07ce 0x6340c384270a7e 0x7f40a58019087a)) (q (w 0x9dc39086ef0e12 0x12643be87f504b2 0x49c52085590ab6 0x4fc0a5858f03e6) (w 0x21401e84cd02ce 0xa6402a828b00e6 0x2e40288017009a 0x1c82026c017027e))))) (q (q (q (q (w 0x45c0eb855b0b22 0xdbc02e80410172 0x13340a5804d0242 0x14c01e8017027e) (w 0x5e00c801708f2 0x128200cc8030ad1 0xf342b9403d802e 0x13600b8b348083)) (q (w 0x283c19f838b1039 0xa8414e82fd1246 0x20c0f181dd03c2 0x1c40e54051802e) (w 0x27c40058007003a 0x14400b80831446 0x11b2005c293052e 0x12bc1d3860901aa))) (q (q (w 0x226400c83410616 0x9b418f804d0256 0x2c4ce80370906 0x130c00b808300a2) (w 0x14e269801b03fa 0x22640b88a0f1361 0x120c26980530716 0x20c028899d006e)) (q (w 0x2c136817b002e 0x1441c5883480a3 0xbac285400b8016 0x133c1b7805f026a) (w 0x250423e8a2709a2 0xa6400783551096 0x120c1f6800b0516 0x20c1638341009a)))) (q (q (q (w 0x11f417e4051802e 0x1342029c0170106 0x3c2ee8941004e 0x133c24183ed0516) (w 0x5c0418135009a 0x214016835506de 0xa7c23e8055071e 0x13414c829700a2)) (q (w 0x5c041800b00a6 0x9d40f884c0804f 0x36c08985590efa 0xfb414c805501e2) (w 0x2c013804d0906 0x20c23e80170106 0x36c0254027802e 0xa6401e805501e2))) (q (q (w 0x2e013801b0016 0x56407283410a8d 0x130c00d8a0f115a 0x20d43d383cf1486) (w 0x74136804d0716 0x1ad401e813f01b6 0x2c3378293052e 0x2ce2005c299001e)) (q (w 0x10c42ef401d802e 0xe9c1f2834101aa 0x6c26189c91362 0x20d428182b111be) (w 0x6401b817b02fa 0x9b4090863b0716 0x1b6c007831f133a 0xa4c14b897b03ba)))))) (q (q (q (q (q (w 0x1341f680170106 0xa2c005801d0db2 0x6423e80728033 0x5c041828b0016) (w 0x66272801a8017 0x20c005847d08c5 0x12ec00d4027802e 0x8bc2808026805b)) (q (w 0x64c55387ca806f 0x54402b8147029e 0x7ec241848100b2 0x9dc13a81cb03e6) (w 0x12643be81410246 0xa452080db0ab2 0x6a414a8287004a 0x93c1e0853901e2))) (q (q (w 0x5cc00b8083054a 0x96005803d01da 0x250401c404b853e 0x7c426083410c22) (w 0x36c3f182750036 0x344013811f020e 0x1eac3be848100ae 0x5c04185d30ab2)) (q (w 0x4840aa817301e2 0x136005803d004a 0x72c4a080fb0505 0x5dc4fa84b506aa) (w 0xdac45c85031392 0xa414382850716 0x47c01380d1009a 0x12c005803d004a)))) (q (q (q (w 0x20c24180170106 0x166c1b54025802e 0x2c1c8843703b6 0x20c01281dd004e) (w 0x7601e801d002e 0x76c1b583c1006d 0x940ee801d0016 0x7601e80170106)) (q (w 0xa940ee8a01035d 0xf0401380170106 0x96005801d0362 0x299401480ad0035) (w 0x2c0b98027050a 0x3bc3db80388053 0xca44e285af00be 0x15c44c85010a06))) (q (q (w 0xa414d819f04fe 0x47c08385390172 0x5540b98027004a 0x740d883c1058e) (w 0x9600580170106 0xf54281803b079d 0x740d883c1004e 0x6ba012c0250016)) (q (w 0x9415281dd006e 0x5c04181b10782 0x2e01e800b003a 0x2e005838b004d) (w 0x2c28f40178eae 0x1c6c42e86fc803b 0x86403c40258016 0x30c4c44027940a))))) (q (q (q (q (w 0x374069867e8053 0x60c01483410736 0x1bf438d82eb004a 0x2c24087550b9a) (w 0x191c06984ec804b 0x1d543cf8025065e 0x1c8406880270dfa 0xa0c446800b08fa)) (q (w 0xe00188210d62 0x2c840ab81830f79 0x1b3c33280b90016 0xa0c00187631042) (w 0xc00789008007 0x24e44c44025800a 0x47401285b50152 0x157a001c2830006))) (q (q (w 0x6a012c0d50016 0x2c3de4027911a 0xde00588648053 0x1b0a01cc00b12d1) (w 0x2c3aa403b81fa 0x12e1a8801a807b 0x13c2026c00b09dd 0xd3c00d40518016)) (q (w 0x1561ab801a80a7 0x6a02bc00b0a19 0x22fc00d405b8426 0x19e005888e80bb) (w 0x23b2038c8570035 0x12944794073894a 0x1ee005873c80f3 0x216a042c00b0f11)))) (q (q (q (w 0x17d400d40878016 0x2660058868811f 0x2442051c00b0951 0x1cac00d40a5894a) (w 0x2b625284d88157 0x6a057c4a51219 0x129403a40b1928a 0x2d6470801a80eb)) (q (w 0x6a05bc00b0e85 0x24d400d40c3940e 0x33e005896c8193 0x6a06dc00b1655) (w 0x80c00d40e18702 0x7e252801e81c7 0x6a075c4a50489 0x8400d40a7814e))) (q (q (w 0x3b600585668043 0x6a077c8c50035 0x2c20c40f5866e 0x3ee25282dc81f3) (w 0xd6a081c00b0301 0x2c2644105894a 0x4260058a98820f 0x240a089c00b0e95)) (q (w 0x2c2c94119894a 0x306060801a823b 0x6a093c1310035 0x5400d408d811a) (w 0x4a60af801a802b 0x171200dc82d0035 0x2c03e412b894a 0x1f602587c08017))))))) (q (q (q (q (q (q (w 0x1b3c49988c30da1 0x1b2a097c3ab0716 0x1b44364806308fa 0xe2c367828b0902) (w 0x90c11186888263 0x210c41c81090d86 0x13ec0c28118826b 0xdc365879901aa)) (q (w 0x18e4041847b003a 0x1ffc4218135000a 0x4de098812f0cde 0x12b406c80d70001) (w 0x1b2c23c8159149a 0x1d1c12d879f0c0a 0x27f4422803d010a 0x18e4008828b0da2))) (q (q (w 0x1ffc0188843026a 0x19bc1bf86c10d0e 0x4c4041812f04e2 0x4dc363838b0d9e) (w 0xed412d84608003 0x230c4228057009a 0xdfc360868713fa 0x185c30686cf0cde)) (q (w 0x3ac368401180f6 0x24141ee86cb0022 0x4bc1c58031070e 0x1afc01e879f0baa) (w 0x233c08b40018002 0x1b2c31c88390912 0xa944e789d303ba 0x47c148888300ae)))) (q (q (q (w 0x185c3cf804d0ca6 0xf412785430c1a 0xdfc262884500f6 0xe2c36740118002) (w 0x47c1ee40118022 0x1b441e680eb01af 0x1b2a000c0010022 0xf74484832901be)) (q (w 0x18e424086a9023e 0x27a436386cf01a6 0x943fe401188fe 0x9600087ff0096) (w 0x28bc4f4832901ad 0x1b0c008803d0b7a 0x34c31c805f004a 0xc9415c80788023))) (q (q (w 0xefc1e380e5065e 0x406983db0c72 0x1b2c31485bd0d96 0x402086d1023e) (w 0xf2c19c89d4804b 0x9408f83db0d36 0xefc01040258002 0x9400883db0083)) (q (w 0x44401280408023 0x21a008c11f0022 0x37401b40418e82 0x29c05080c880f3) (w 0x1ffa053c0b1019a 0x12c4cf804b0ffa 0xfb405380cd00b6 0x1ffc13e87fc8163))))) (q (q (q (q (w 0x2c206bc0cd0096 0x30c07a868910f6 0x16c02587fd1006 0x30a02dc0a7019a) (w 0x2c607b80b501ae 0xef402e40b5814e 0x2d4025808f00b6 0x16c05883a480b7)) (q (w 0xfb202dc04b014e 0xdf416082c301c2 0x262047c05b0096 0xe9406a808f0166) (w 0x103c162408f8096 0x27c1be801b05a6 0xe94021808f0d12 0x10e02d804b01de))) (q (q (w 0xb34093408f8fee 0x6c20783ed08a2 0x16c021808f0156 0x96442240438096) (w 0x23e08f881c80b7 0x26e01e85bd0135 0x1ab40a580410809 0xa9c23d86e708fa)) (q (w 0x26c3564041855a 0x122424080c48137 0x1dcc3ee83ff0642 0xa9c04280870fea) (w 0x1b9c04d82ad0552 0x26c24180410dd6 0x10400786c08083 0x19407481148083)))) (q (q (q (w 0x26e0ef889880cb 0x31c1a980bf06d1 0x29e42187fe813f 0x10741ff82c90099) (w 0x1160228072809b 0xf43cf84a70cc1 0x1ce00786cb01aa 0x2cd2055c00f0d95)) (q (w 0xdd43e082b9040e 0x2406480b30fee 0x1cc1d283a905ca 0xda43f6405580aa) (w 0x2449c8073000a 0x40a054c0a9000a 0xda404f8283030a 0xe405981b900e6))) (q (q (w 0x20c31187c0813f 0xd4c0398009013e 0xabc04140098152 0x190c127811b03ca) (w 0x29042e980670cf6 0xf43cf86610172 0x1b7400786cb03fa 0x1b72004c0550012)) (q (w 0x2437c8289020e 0x15600786cb0cc2 0x2402a88f90131 0x262004c0ab01e2) (w 0x1043b7405581e2 0x27e020852e80e7 0x1a0a054c0410a61 0x1040ca40ab8082)))))) (q (q (q (q (q (w 0x2c600785d48083 0x10205ac04b0749 0xbac4f08445035a 0x2fe06a80368083) (w 0xe201bc0370105 0x16c37140c58172 0xecc087405b8dc2 0xf6a063c4e71186)) (q (w 0x43c33d40a7814e 0x2bc34d40d78d02 0x2be3ff83db0042 0x275206cc1cb0105) (w 0xacc07a40af815e 0x44a00ac803002a 0x20a01ac033006a 0x174c31d40df8332))) (q (q (w 0x49409181c481d3 0x3be008866e81d7 0x108a081c0f10021 0x43e31d80f101a6) (w 0xee41dd87f701e9 0x4460788a1c81eb 0x5c08a806b1669 0x1be0378082802f)) (q (w 0x44e025883701c1 0x1b208dc06914e1 0x14d40308111020e 0x3c42c5406d810a) (w 0x2943c581078ae6 0x1b542e9810e814b 0x1e7c052806d01e2 0x23c05740a5807a)))) (q (q (q (w 0x23e078858b023e 0xdfc036805b00c1 0x29401e879f011e 0x1b4425f878a80b7) (w 0xfc036c0e507b6 0x1afc33780890162 0x1b3c01280010d86 0xf430b879f00b6)) (q (w 0x2ce201fc00f00f6 0x1e7c083806102c2 0xfe01f8021007a 0xf43cf8a471671) (w 0x1b240858b3880b7 0xfc030c6c30d7e 0x16a01fc00f08fe 0x12fc405405b81e2))) (q (q (w 0x2c4072808987b6 0x19bc3cf80a59526 0x9400086bf007a 0xfc007805b80b6) (w 0x3d405f83a4815f 0x2bc24180830096 0x3543b8403f807e 0x2260908088815f)) (q (w 0xf43cf838b011d 0x3c23f8061007e 0x12c038801480c3 0x18402d8061007e) (w 0x39c0df4015801e 0x27c0ae403f8112 0x3b406780330356 0xce05d80bd021a))))) (q (q (q (q (w 0x11c02dc0391669 0x94052866e808f 0x11c00780f10002 0x28c058806c80c3) (w 0x94361866f01b6 0x14ec03080f10002 0x7430b879f0b9a 0x11c007807b007a)) (q (w 0x11e0598112804b 0x11c0788101002d 0x16c00a800f004a 0x3c40578098802f) (w 0x272012c00f0022 0x4843c6803f03c2 0xa406a805f157a 0x5400b84850132))) (q (q (w 0x93c2f74047804a 0x22401f82c706fe 0x19bc0588a9301ca 0x11c07886bf0d96) (w 0x183401e879f004a 0x5c242800f00f6 0x78c04e4015802a 0x3c44e88114807f)) (q (w 0xfc041803900d6 0x1e7c00a81f700fe 0x56012800f007a 0x1e7c04c85d31579) (w 0x2c435f403f807a 0x54090803f01e2 0x94007803d0f3e 0x960078102802b)))) (q (q (q (w 0x34c01280f901d1 0x9601e879f002a 0x5401280ff00a9 0x26bc1d580a6807f) (w 0x1b24361803d0b9a 0x3fc00b800f007e 0xea023c015004a 0x5c0078047007e)) (q (w 0xea01fc025002a 0x3c01f812100aa 0x5401280ff002e 0x5c23e8036802f) (w 0x5600a802501fe 0x20a00bc1e10105 0x6740414025833e 0xee0e48082806f))) (q (q (w 0x20a01fc1b900ed 0x76c0414047838e 0x16e068808280ab 0x20a02fc0750105) (w 0x594041406192f2 0x1c6163808280db 0x20a03ac1290105 0xde404140038006)) (q (w 0x1fe21d808280ef 0x8fa041c02b0629 0x2b407d408f81e2 0x2761c5816d07b6) (w 0x26a051c5d30c81 0x52010c0e30042 0xa2c00a409b84e2 0x17c09587c0814b))))))))) (q (q (q (q (q (q (w 0x29e00a86b10506 0x52056c2850029 0x68400a40af8336 0x9601280148163) (w 0x52068c0f70029 0xa0400a40d381e6 0x38e144801481b7 0x52073c2830029)) (q (w 0xdc00a40df81be 0x3a61438014806f 0x52079c27b0029 0x17c00a4027804e) (w 0x3d643d801480bf 0x5207bc1190029 0x1d400a408d811a 0xe001801480eb))) (q (q (w 0x5207cc6b10029 0x26c020401580ee 0xce04d80328083 0x24404981590961) (w 0x36c03e40778176 0x27f4255407d819a 0x1c4a048c1590da2 0x295436840938a2a)) (q (w 0x32c37c409b8d8e 0x2c02040bb8e1e 0x1c5438e809507ca 0x1d3403280870fba) (w 0xd4c3e0400b803a 0x29a020c025002a 0x10602f8041166a 0x1161de8045074d)))) (q (q (q (w 0x191c32180630c91 0x48404140658146 0x1c07885d300ca 0xec0238007815a) (w 0x11404884a10ee2 0xd041a5879f0c0a 0x37c3e0803d010a 0x10400280f7004a)) (q (w 0x14c1d2403b80be 0x3d403a40418772 0x1fdc011805d07da 0x10402580b5009e) (w 0x42402440238076 0xee01e879f022e 0x1bd437f8a550ded 0x13b4063800a8083))) (q (q (w 0x38c06b810900d2 0x614020803d0f3e 0x540048045966a 0x18fa004c023014a) (w 0x28c2e9800b0102 0xf43cf80f10236 0x3f2005c0870fba 0x128400440158022)) (q (w 0x10602086f88013 0x38c02280070d95 0x1e7c01b80df166a 0x2c05d4007807a) (w 0x5c00a80f10146 0x1f7401e879f000e 0x2cd40c28041010e 0x45c0788014800f))))) (q (q (q (q (w 0x1e7c003805900de 0x2cd40c28041007a 0x45c01d81d4800f 0x1a005c03d0f3e) (w 0x8c05280090942 0x7c404780e4800f 0x50408f80e70016 0x1b406c8071054a)) (q (w 0x32004c01d0b2a 0x1543f480f701f2 0x38c00540098012 0x3da004c00900b2) (w 0x1c004c009000a 0x3cc00c40078046 0xfb400380ad014a 0x9640334007804a))) (q (q (w 0x2104368400b81e2 0x1b0c006c6c90cde 0x7c407180310016 0x2e01e85cd01ce) (w 0x3636180110019 0x8c59a80a50015 0x1b2a001c0070006 0x18fa003c6c90136)) (q (w 0xcc4321864114aa 0x1b4403186ca8017 0x26407886cf0d92 0xc0528b3501aa) (w 0x3c407240158942 0x34c41d80cc802f 0x5459a83ed01a2 0x3c400640158006)))) (q (q (q (w 0xf42e68099014a 0x2cd400a800301aa 0x2b403f8a228007 0x174c005401581be) (w 0x5409080f10052 0x1e7c05284a1000e 0x2cd40018185007a 0x19e2005cb35014e)) (q (w 0x374340867714aa 0x1c078809911f2 0x29408f84a10082 0x240018185002a) (w 0x22a003cb350016 0xa447c80a30b6e 0x173400680f10132 0x47c090803d0f3e))) (q (q (w 0x3cc01684c300fa 0x2cd42508037002a 0x2cc064400980b6 0x39452e80d88017) (w 0x742ca802900b2 0x2c07381f1002b 0x3a42ff826d00e2 0x52005c0e7015a)) (q (w 0xf42e6800d01e2 0x17fc13680710016 0x39c07481f100c2 0x2cd40528009004e) (w 0x1e0018007015a 0x2600180a50139 0x1e7c04c80170229 0x24090800b807a)))))) (q (q (q (q (q (w 0x26250800701aa 0x35404c80f10085 0x2a006c009000e 0x1c25080d50042) (w 0x3c0018009001a 0x1ac01740039672 0xc52003c0870f1e 0x1ffa004c12110fe)) (q (w 0xc5400f808912ca 0x4b4071802b0242 0x61400381e90162 0x2e0578a230006) (w 0x14071803f0011 0x288c00381e90016 0x61400180b1015e 0x1fb2003c00307e6))) (q (q (w 0x39c002812b0142 0x452002c00701ee 0x12003c0290066 0x28b4014400988f2) (w 0x36062865c8017 0xf43cf80eb000d 0x8e2003c0870f1e 0x4ca00ac1f504a6)) (q (w 0x22dc04f86ab07ea 0x2f40c8818907ca 0x3ac076800700ee 0x21c3a0878f0052) (w 0x14d40a580150c0a 0x5e001806b010a 0x5bc0c880a911c5 0x33c0768077017a)))) (q (q (q (w 0x100404286050052 0x6604387410296 0x1a84049871b00d6 0x5e0018487002e) (w 0x17942e080ab068d 0xd7416784250bc2 0x8dc4228051023a 0x1ec3068143046a)) (q (w 0x14200ec0bd098a 0x714039825702de 0x2f400e80150386 0x1e7c014811500ee) (w 0x1e3c03d860d007a 0x2143028535010e 0x131438687010d26 0x5c389871500d6))) (q (q (w 0x25a00ac4870006 0x5e46180570612 0x5c0a68013016d 0x1e7c0148115006a) (w 0x1d040268617007a 0x1ac03d860d010e 0x56436789fd0d92 0x1b1436380910da2)) (q (w 0x21430280150d0e 0x29400280030012 0x10f403580068013 0x36001800d0006) (w 0x3ac00383e50031 0x121c03580870f1e 0x1ac005800309ce 0x14004800d0006))))) (q (q (q (w 0x3a408286b4800f 0x2b40028009000e 0xa002c003017e 0x3c4014400780d6) (w 0xe40014007800e 0x2245a586388013 0x1b2436580010006 0x1b0c49580ee8003)) (q (w 0x11fc36486d10002 0x14001806b08f6 0x600780a5000e 0x4433780790d85) (w 0x2605c8008800b 0x278c09384510119 0x6c06180c1133e 0xe24000804b001e))) (q (w 0x12005c00101c2 0xc018800b0012 0x1b0a002c47f001e 0x44337892b0086) (w 0x1c03586d10d92 0xc00280a5001e 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h96 h97 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2541302 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1254,(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z400,Z1490,(R u127 (R u119 Z2847 119) 127),Z3960⟩,⟨Z671,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z4141⟩,⟨(R u82 Z1012 82),Z2239,Z3542,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1303 18),Z2664,Z3881⟩,⟨(R u65 Z446 65),(R u96 (R u94 Z1646 94) 96),Z2897,Z4013⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3265 63),Z4163⟩,⟨Z1069,Z2320,Z3595,Z1069⟩⟩,⟨⟨(R u65 Z237 65),Z1370,Z2710,Z3913⟩,⟨(R u107 Z558 107),(R u107 Z1781 107),(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z917,Z2064,Z3363,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),Z2361,Z3697,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z310 39),(R u96 Z1421 96),Z2767,(R Z3936 u76 76)⟩,⟨Z628,(R u98 Z1840 98),(R Z3015 u114 114),Z4063⟩,⟨Z964,(R u34 Z2134 34),Z3467,Z964⟩,⟨(R u96 Z1216 96),(R (R u112 Z2487 112) u128 128),Z3793,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R u119 Z2626 119),Z3841⟩,⟨Z405,(R u96 (R u94 Z1529 94) 96),Z2871,Z3984⟩,⟨(R u94 Z700 94),(R u34 Z1922 34),Z3194,Z4149⟩,⟨Z1027,(R u112 (R u107 Z2254 107) 112),Z3559,Z1027⟩⟩,⟨⟨Z159,(R u82 Z1323 82),Z2678,Z3885⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),Z2922,Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3317,Z4167⟩,⟨Z1076,(R (R Z2328 u111 111) u125 125),Z3632,Z1076⟩⟩,⟨⟨Z247,(R (R Z1390 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨Z573,(R u34 Z1801 34),Z2969,Z4045⟩,⟨Z934,(R Z2088 u43 43),Z3403,Z934⟩,⟨(R u119 Z1171 119),(R u112 Z2369 112),Z3737,(R u119 Z1171 119)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1429,Z2781,Z3941⟩,⟨(R u15 Z633 15),(R u39 Z1855 39),Z3086,Z4093⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),Z3493,(R u18 Z972 18)⟩,⟨(R u96 Z1225 96),Z2513,Z3803,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R u119 Z2633 119),Z3861⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1538 94) 96),Z2879,Z3998⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1942 98),(R (R Z3201 u30 30) u61 61),Z4155⟩,⟨Z1039,(R u112 Z2266 112),Z3575,Z1039⟩⟩,⟨⟨Z194,Z1341,Z2691,(R Z3895 u76 76)⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),Z2027,Z3327,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2338,Z3641,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z282,Z1397,(R u119 Z2738 119),(R Z3922 u76 76)⟩,⟨(R Z590 u16 16),(R u98 Z1826 98),Z2978,Z4049⟩,⟨Z938,(R u107 Z2102 107),Z3452,Z938⟩,⟨Z1186,(R u112 Z2472 112),Z3756,Z1186⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1447,Z2795,Z3945⟩,⟨Z653,Z1877,(R Z3093 u59 59),Z4101⟩,⟨(R u18 Z985 18),(R u107 Z2205 107),Z3505,(R u18 Z985 18)⟩,⟨Z1235,(R (R Z2539 u97 97) u114 114),Z3813,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1285,Z2653,Z3874⟩,⟨(R u1 Z426 1),(R u96 (R u94 Z1542 94) 96),(R Z2883 u55 55),Z4009⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1955,(R u94 Z3222 94),Z4159⟩,⟨Z1051,(R (R Z2300 u47 47) u61 61),Z3589,Z1051⟩⟩,⟨⟨Z218,(R (R Z1363 u31 31) u59 59),(R Z2697 u114 114),Z3901⟩,⟨(R u15 Z518 15),Z1746,(R (R Z2959 u123 123) u125 125),Z4031⟩,⟨(R u82 Z906 82),(R u112 Z2054 112),Z3337,(R u82 Z906 82)⟩,⟨Z1129,(R u112 Z2356 112),Z3682,Z1129⟩⟩,⟨⟨Z300,Z1404,Z2755,(R Z3930 u76 76)⟩,⟨(R u15 Z620 15),(R u98 Z1836 98),Z2997,Z4059⟩,⟨Z951,(R Z2115 u97 97),Z3462,Z951⟩,⟨(R Z1203 u32 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3774,(R Z1203 u32 32)⟩⟩,⟨⟨Z366,(R (R Z1473 u31 31) u61 61),(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨(R Z665 u79 79),(R (R Z1899 u97 97) u103 103),Z3112,Z4129⟩,⟨(R u82 Z1007 82),(R (R u107 Z2220 107) u123 123),Z3536,(R u82 Z1007 82)⟩,⟨Z1242,(R u34 (R u18 Z2561 18) 34),Z3827,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1256,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2850 119) 127),Z3981⟩,⟨(R (R Z692 u16 16) u30 30),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4143⟩,⟨Z1021,Z2243,Z3543,Z1021⟩⟩,⟨⟨(R u65 Z129 65),(R Z1311 u30 30),Z2665,Z3882⟩,⟨(R u65 Z447 65),(R u96 Z1649 96),(R Z2911 u128 128),Z4014⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3266 63),Z4164⟩,⟨Z1070,(R (R Z2323 u111 111) u125 125),Z3596,Z1070⟩⟩,⟨⟨(R u65 Z238 65),Z1375,Z2719,Z3914⟩,⟨(R (R Z559 u76 76) u79 79),(R u107 Z1792 107),Z2965,Z4040⟩,⟨Z922,Z2070,Z3392,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2363,Z3729,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),Z1424,Z2768,(R Z3937 u76 76)⟩,⟨(R u15 Z630 15),(R u98 Z1841 98),(R Z3016 u114 114),Z4064⟩,⟨Z966,(R u98 Z2145 98),Z3488,Z966⟩,⟨(R u96 Z1217 96),Z2488,Z3795,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,(R u119 Z2627 119),Z3854⟩,⟨(R u1 Z414 1),(R u96 (R u94 Z1530 94) 96),Z2874,Z3985⟩,⟨Z719,(R u98 Z1932 98),(R Z3198 u61 61),Z4151⟩,⟨Z1032,(R u112 (R u107 Z2255 107) 112),Z3560,Z1032⟩⟩,⟨⟨Z173,(R u94 (R u82 Z1325 82) 94),Z2681,Z3886⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2015 39),Z3318,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1077 18),Z2329,Z3635,(R u18 Z1077 18)⟩⟩,⟨⟨Z249,(R (R Z1392 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨Z574,(R u34 Z1802 34),Z2971,Z4046⟩,⟨Z935,(R u107 Z2091 107),Z3405,Z935⟩,⟨(R Z1176 u95 95),(R u112 Z2370 112),Z3738,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u96 Z1433 96),Z2787,Z3942⟩,⟨(R u15 Z634 15),(R u39 Z1866 39),Z3088,Z4095⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),Z3495,(R u18 Z974 18)⟩,⟨(R u96 Z1226 96),Z2525,Z3806,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,(R Z2644 u123 123),Z3866⟩,⟨(R u1 Z421 1),(R u96 (R u94 Z1539 94) 96),(R Z2880 u55 55),Z4005⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1943 98),(R (R Z3202 u30 30) u61 61),Z4156⟩,⟨Z1043,Z2276,Z3578,Z1043⟩⟩,⟨⟨(R u1 Z211 1),Z1343,Z2692,Z3896⟩,⟨Z512,(R u98 Z1736 98),Z2946,Z4028⟩,⟨(R u18 (R Z900 u2 2) 18),Z2030,Z3328,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2339,Z3665,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),Z1398,(R u119 Z2739 119),(R Z3923 u76 76)⟩,⟨(R Z591 u16 16),(R u98 Z1827 98),Z2992,Z4051⟩,⟨Z941,(R u107 Z2103 107),Z3456,Z941⟩,⟨Z1188,(R u112 Z2474 112),Z3763,Z1188⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2802 u114 114),Z3947⟩,⟨Z654,Z1886,(R Z3094 u59 59),Z4125⟩,⟨(R u82 Z997 82),(R u107 Z2211 107),Z3506,(R u82 Z997 82)⟩,⟨Z1236,(R u34 (R u18 Z2551 18) 34),Z3816,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1286,Z2654,Z3875⟩,⟨Z429,(R u94 Z1551 94),(R Z2884 u55 55),Z4010⟩,⟨(R u96 Z817 96),(R u39 Z1959 39),(R u94 Z3223 94),Z4160⟩,⟨Z1058,(R (R Z2302 u47 47) u61 61),Z3591,Z1058⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1364 u31 31) u59 59),(R Z2699 u114 114),Z3902⟩,⟨(R u15 Z524 15),(R u39 Z1752 39),(R (R Z2960 u123 123) u125 125),Z4032⟩,⟨(R u82 Z907 82),(R u112 Z2055 112),Z3339,(R u82 Z907 82)⟩,⟨Z1130,(R u112 Z2357 112),Z3684,Z1130⟩⟩,⟨⟨(R u39 Z307 39),Z1410,Z2757,(R Z3932 u76 76)⟩,⟨(R u15 Z621 15),(R u98 Z1837 98),Z2998,Z4060⟩,⟨Z952,Z2117,Z3463,Z952⟩,⟨(R u96 Z1210 96),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3786,(R u96 Z1210 96)⟩⟩,⟨⟨Z372,(R u94 Z1478 94),(R u127 (R u119 Z2837 119) 127),Z3957⟩,⟨(R Z666 u79 79),(R (R Z1900 u97 97) u103 103),Z3117,Z4130⟩,⟨(R u82 Z1009 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3538,(R u82 Z1009 82)⟩,⟨Z1247,Z2594,Z3828,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1259,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z403,(R u96 (R u94 Z1527 94) 96),(R u119 (R Z2855 u103 103) 119),Z3982⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1916 34),Z3177,Z4145⟩,⟨Z1023,(R (R Z2244 u43 43) u48 48),Z3547,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2670,Z3883⟩,⟨(R u65 Z449 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2912,Z4015⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 Z3269 63),Z4165⟩,⟨Z1071,(R (R Z2325 u111 111) u125 125),Z3613,Z1071⟩⟩,⟨⟨(R u65 Z239 65),Z1381,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨Z568,(R (R Z1795 u97 97) u103 103),Z2966,Z4042⟩,⟨Z924,Z2083,Z3395,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2367 112),Z3733,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u96 Z1425 96),Z2778,(R Z3938 u76 76)⟩,⟨(R u15 Z631 15),Z1852,(R Z3017 u114 114),Z4083⟩,⟨Z967,(R u98 Z2148 98),Z3489,Z967⟩,⟨(R u96 Z1222 96),Z2499,Z3799,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,Z2630,Z3858⟩,⟨(R u1 Z415 1),(R u94 Z1535 94),Z2876,Z3986⟩,⟨(R u15 Z735 15),(R u98 Z1936 98),(R (R Z3199 u30 30) u61 61),Z4153⟩,⟨Z1037,(R u107 Z2257 107),Z3570,Z1037⟩⟩,⟨⟨Z186,(R u82 Z1329 82),Z2682,Z3890⟩,⟨Z471,(R u34 (R u1 Z1669 1) 34),(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2018 39),Z3323,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1083 18),Z2335,Z3637,(R u18 Z1083 18)⟩⟩,⟨⟨Z261,(R (R Z1393 u95 95) u123 123),(R u119 Z2727 119),(R Z3920 u76 76)⟩,⟨(R Z587 u16 16),(R u34 Z1811 34),Z2972,Z4047⟩,⟨Z936,(R u107 Z2093 107),Z3432,Z936⟩,⟨Z1182,(R u112 Z2371 112),Z3739,Z1182⟩⟩,⟨⟨Z329,(R u96 Z1438 96),Z2788,Z3943⟩,⟨Z637,(R u39 Z1867 39),Z3089,Z4097⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3496,(R u18 Z981 18)⟩,⟨(R u96 Z1228 96),(R (R Z2537 u97 97) u114 114),Z3808,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1282,Z2647,Z3868⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1540 94) 96),(R Z2881 u55 55),Z4006⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1944 98),Z3220,Z4157⟩,⟨Z1044,(R (R Z2297 u47 47) u61 61),Z3579,Z1044⟩⟩,⟨⟨(R u1 Z212 1),Z1349,Z2693,Z3899⟩,⟨(R u15 Z513 15),(R u98 Z1739 98),Z2948,Z4029⟩,⟨(R u82 Z901 82),(R u112 Z2051 112),Z3333,(R u82 Z901 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2348,Z3668,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),Z1402,(R Z2751 u125 125),(R Z3924 u76 76)⟩,⟨Z618,(R u98 Z1828 98),Z2994,Z4055⟩,⟨Z948,(R u107 Z2106 107),Z3458,Z948⟩,⟨Z1189,(R u112 Z2476 112),Z3765,Z1189⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2804 u114 114),Z3951⟩,⟨Z663,Z1887,(R Z3096 u59 59),Z4127⟩,⟨(R u82 Z998 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3521,(R u82 Z998 82)⟩,⟨Z1239,(R u34 (R u18 Z2557 18) 34),Z3823,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2655,Z3879⟩,⟨(R u65 Z440 65),(R u96 (R u94 Z1643 94) 96),(R u119 Z2888 119),Z4011⟩,⟨(R u112 Z818 112),(R u39 Z1965 39),(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨Z1063,Z2307,Z3593,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),Z2700,Z3908⟩,⟨(R u15 Z529 15),(R u39 Z1765 39),(R (R Z2961 u123 123) u125 125),Z4033⟩,⟨(R u82 Z910 82),(R u112 Z2057 112),Z3341,(R u82 Z910 82)⟩,⟨Z1141,(R u112 Z2358 112),Z3686,Z1141⟩⟩,⟨⟨(R u15 Z308 15),Z1414,Z2761,(R Z3934 u76 76)⟩,⟨(R u15 Z622 15),(R u98 Z1838 98),Z3003,Z4061⟩,⟨Z960,(R u34 Z2119 34),Z3464,Z960⟩,⟨(R u96 Z1213 96),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3787,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z377 u16 16),(R u94 Z1479 94),(R u127 (R u119 Z2841 119) 127),Z3958⟩,⟨(R Z667 u79 79),(R (R Z1901 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),Z4131⟩,⟨(R u82 Z1010 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3539,(R u82 Z1010 82)⟩,⟨Z1248,Z2604,Z3829,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1262,Z2623,Z3840⟩,⟨Z404,(R u96 (R u94 Z1528 94) 96),Z2859,Z3983⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1917 34),Z3191,Z4147⟩,⟨Z1025,(R u112 (R u107 Z2250 107) 112),Z3553,Z1025⟩⟩,⟨⟨Z146,(R u94 (R u82 Z1319 82) 94),Z2673,Z3884⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z2920,Z4016⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3290 u32 32) u48 48),Z4166⟩,⟨Z1072,(R (R Z2326 u111 111) u125 125),Z3620,Z1072⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨Z569,Z1799,Z2968,Z4044⟩,⟨Z926,(R Z2086 u43 43),Z3399,Z926⟩,⟨(R u119 Z1159 119),(R u112 Z2368 112),Z3735,(R u119 Z1159 119)⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1427 96),Z2779,(R Z3939 u76 76)⟩,⟨(R u15 Z632 15),(R u39 Z1854 39),Z3071,Z4091⟩,⟨Z970,(R u98 Z2151 98),Z3491,Z970⟩,⟨(R u96 Z1223 96),Z2512,Z3800,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1274,(R u119 Z2632 119),Z3860⟩,⟨(R u1 Z417 1),(R u94 Z1536 94),Z2877,Z3997⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1937 98),(R (R Z3200 u30 30) u61 61),Z4154⟩,⟨Z1038,(R u112 Z2261 112),Z3574,Z1038⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u94 (R u82 Z1332 82) 94),Z2690,Z3891⟩,⟨Z472,(R u34 (R Z1729 u2 2) 34),(R (R Z2935 u59 59) u61 61),Z4024⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2021 39),Z3325,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2336,Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨Z262,Z1394,Z2736,(R Z3921 u76 76)⟩,⟨(R Z588 u16 16),(R u34 Z1813 34),Z2977,Z4048⟩,⟨Z937,Z2096,Z3434,Z937⟩,⟨Z1185,Z2380,Z3741,Z1185⟩⟩,⟨⟨Z332,(R Z1444 u76 76),Z2793,Z3944⟩,⟨Z652,(R u39 Z1868 39),(R Z3092 u59 59),Z4099⟩,⟨(R u18 Z983 18),(R u107 Z2200 107),Z3498,(R u18 Z983 18)⟩,⟨Z1231,(R (R Z2538 u97 97) u114 114),Z3810,Z1231⟩⟩⟩,⟨⟨⟨Z113,Z1283,Z2652,Z3873⟩,⟨(R u1 Z424 1),(R u96 (R u94 Z1541 94) 96),(R Z2882 u55 55),Z4008⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1948 98),(R u94 Z3221 94),Z4158⟩,⟨Z1048,(R (R Z2299 u47 47) u61 61),Z3582,Z1048⟩⟩,⟨⟨(R u1 Z213 1),Z1355,(R Z2696 u114 114),Z3900⟩,⟨(R u15 Z517 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,Z4030⟩,⟨(R u82 Z903 82),(R u112 Z2052 112),Z3335,(R u82 Z903 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2349,Z3680,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R Z299 u66 66),Z1403,Z2753,(R Z3926 u76 76)⟩,⟨(R u15 Z619 15),(R u98 Z1829 98),Z2995,Z4057⟩,⟨Z949,Z2109,Z3460,Z949⟩,⟨Z1192,(R u112 Z2479 112),Z3773,Z1192⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2805 u114 114),Z3955⟩,⟨Z664,Z1898,Z3111,Z4128⟩,⟨(R u82 Z1000 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3524,(R u82 Z1000 82)⟩,⟨Z1241,(R u34 (R u18 Z2560 18) 34),Z3826,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2656,Z3880⟩,⟨(R u65 Z443 65),(R u96 (R u94 Z1644 94) 96),(R u119 Z2891 119),Z4012⟩,⟨(R u112 (R u96 Z819 96) 112),(R u39 Z1971 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4162⟩,⟨Z1064,Z2309,Z3594,Z1064⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),Z2707,Z3912⟩,⟨(R u107 Z554 107),(R u107 Z1780 107),(R Z2962 u123 123),Z4034⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2060 u103 103),Z3343,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2359 112),Z3688,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z1415 u32 32),Z2762,(R Z3935 u76 76)⟩,⟨Z625,(R u98 Z1839 98),Z3004,Z4062⟩,⟨Z961,(R u34 Z2122 34),Z3465,Z961⟩,⟨Z1214,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3789,Z1214⟩⟩,⟨⟨(R Z378 u16 16),(R u94 Z1481 94),(R u127 (R u119 Z2843 119) 127),Z3959⟩,⟨(R Z668 u79 79),Z1905,(R (R Z3119 u123 123) u128 128),Z4132⟩,⟨(R u82 Z1011 82),Z2223,Z3540,(R u82 Z1011 82)⟩,⟨Z1251,(R (R Z2615 u55 55) u59 59),Z3830,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
