import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126458467762266) (lf 141838208024582) (lf 141838208024582)) (lf 7315365933) (lf 63228026200147) (lf 132507192074417)) (node (lf 1140973575) (lf 8855301943827363070096) (lf 8120901719) (lf 2072701)) (node (lf 963853893275631750) (lf 94298575369917379513745432) (lf 14967070935) (lf 3211591)) (node (lf 56628003266567) (lf 7047028807) (lf 59930565173291) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 26391433527310) (lf 981902380739747986) (lf 63228495937586)) (node (lf 11879456905) (lf 102816485367955) (lf 1117012018962530504) (lf 3187075)) (node (lf 6107127827) (lf 12550815898) (lf 57731273482311) (lf 3342675)) (node (lf 1035927981128999046) (lf 58829979607051) (lf 1071986469458690250) (lf 100067235512366))) (node (node (lf 900803498022609030) (lf 62125695688749) (lf 14832836821) (lf 68727597867061)) (node (lf 14161207443) (lf 4094074901) (lf 122610245066955) (lf 3178789)) (node (lf 1286173) (lf 68723839311901) (lf 1071984270166999238) (lf 3285391)) (node (lf 1400875) (lf 7315529805) (lf 13429788193594314162220) (lf 117660227125306))) (node (node (lf 13624270987) (lf 132503030849705) (lf 122610110881991) (lf 1135043461982617780)) (node (lf 3691175955) (lf 12282380454) (lf 8389369933) (lf 3326259)) (node (lf 10470228112) (lf 14228750536) (lf 136905372803303) (lf 119856431841296)) (node (lf 129204227498123) (lf 7583965261) (lf 16175194287) (lf 138551351017536)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 63227757748243) (lf 1085498367919587504)) (node (lf 9961448974183116652550) (lf 63225878454323) (lf 5973385241) (lf 68727262117948)) (node (lf 396347555212083208) (lf 33539064487979) (lf 753744) (lf 3195211)) (node (lf 100617059377319) (lf 3837319128084159971336) (lf 59380809351210) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 97318524510351) (lf 1744981) (lf 133605898215603)) (node (lf 1812111379) (lf 133602945163411) (lf 51133398278171) (lf 3285391)) (node (lf 50031738707987) (lf 35738222026805) (lf 57181517660198) (lf 3318163)) (node (lf 7046766631) (lf 120410282221707) (lf 1071985919098699946) (lf 102266795671606))) (node (node (lf 1812062219) (lf 62126769446959) (lf 16443416725) (lf 139104933028083)) (node (lf 86321931657363) (lf 16443154581) (lf 999920078253867162) (lf 3309861)) (node (lf 14832345243) (lf 35738222010417) (lf 1071984270166769830) (lf 3342709)) (node (lf 32438747488267) (lf 14027432139) (lf 139104127639757) (lf 131953878499386))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 122609976631447) (lf 66528305946681)) (node (lf 5838659591) (lf 35737953558581) (lf 139103053766869) (lf 3309881)) (node (lf 368681) (lf 56630687883271) (lf 136904835915945) (lf 133050571571216)) (node (lf 129205167022219) (lf 62127843385361) (lf 1080995317913796782) (lf 1917034)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 1062946280693907596) (lf 12470512453668838203410) (lf 1085497268139327664)) (node (lf 95667176464522) (lf 63225610002451) (lf 103972048106303450790821912) (lf 16980541676)) (node (lf 972861642219094152) (lf 270248416591036442) (lf 194620672491619) (lf 3342667)) (node (lf 127005875314855) (lf 14564335817) (lf 131407546245323) (lf 117658213859356))) (node (node (lf 9740061028098951421958) (lf 131403384971431) (lf 6241853525) (lf 133605831098546)) (node (lf 3422773267) (lf 1089973376486105234) (lf 50583642456090) (lf 3178761)) (node (lf 102814874558603) (lf 33539064504349) (lf 128108608643271) (lf 3178857)) (node (lf 7046897705) (lf 119860459298954) (lf 62129722712109) (lf 119858981978166))) (node (node (lf 5033385995) (lf 35737416572945) (lf 48934106587159) (lf 139104664576181)) (node (lf 954862087250813074) (lf 31339772698647) (lf 1810525) (lf 3309863)) (node (lf 1812127759) (lf 4362534960) (lf 62129454243913) (lf 83572547584016)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 139104396091565) (lf 1572928))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 999917878962176150) (lf 66528238829624)) (node (lf 100615582834835) (lf 66524816023607) (lf 139103053766813) (lf 3350935)) (node (lf 1482925) (lf 118210990497927) (lf 136904835670185) (lf 100065759117336)) (node (lf 1053944578930204810) (lf 132505178546321) (lf 62129722499121) (lf 2064508)))) (node (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 26941189316623) (lf 133605361377491) (lf 63228563054643)) (node (lf 44533509398543) (lf 11289920815357093109778) (lf 119311441666201) (lf 139104597410012)) (node (lf 3959660571) (lf 32438948806682) (lf 15705358563) (lf 3342673)) (node (lf 127005875298439) (lf 15638012041) (lf 130307900137643) (lf 131951865233436))) (node (node (lf 92919001391241) (lf 1071953480082833550) (lf 7852433429) (lf 66528306159669)) (node (lf 12013707411) (lf 7852171315) (lf 122610379350219) (lf 3211543)) (node (lf 120409073868939) (lf 35738221977629) (lf 131407143526599) (lf 3178861)) (node (lf 11879653513) (lf 5436448843) (lf 68727060930605) (lf 136351656640566))) (node (node (lf 11476770955) (lf 97318524526737) (lf 48384350666774) (lf 139104664330421)) (node (lf 1677910023) (lf 30790016876566) (lf 6241869853) (lf 3326251)) (node (lf 10537345169) (lf 178126521466952) (lf 66528037642281) (lf 102264245534736)) (node (lf 96218878664843) (lf 14832738445) (lf 1135037413930401964) (lf 128655746220096))) (node (node (lf 918828891648401546) (lf 8855301943827497320616) (lf 1777753) (lf 16712106216)) (node (lf 118209782161559) (lf 66524816023605) (lf 995415378645057692) (lf 3260741)) (node (lf 56628003282983) (lf 126457260597382) (lf 1117020816129196200) (lf 117657945423896)) (node (lf 7315234859) (lf 131955422724240) (lf 62129655382064) (lf 131955757547606))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 7315234829) (lf 63227623530515) (lf 132507057856721)) (node (lf 3154255887) (lf 1466419) (lf 5973401625) (lf 68726792364093)) (node (lf 963870385950048390) (lf 94300641405253634983526424) (lf 14967062742) (lf 3293511)) (node (lf 56628540137479) (lf 5973352521) (lf 59930564976683) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 26391433494542) (lf 1089988771796639890) (lf 134706483716307)) (node (lf 7674638247921714299016) (lf 133603213615283) (lf 977398781112287384) (lf 3195139)) (node (lf 3959644171) (lf 12550750362) (lf 57731273482279) (lf 3211609)) (node (lf 1384489) (lf 1486237360156401674) (lf 1071986469458690218) (lf 105564793733166))) (node (node (lf 900812294115631238) (lf 35737416622121) (lf 16443449557) (lf 13724918087124272185396)) (node (lf 12013756563) (lf 7852236853) (lf 122610245066907) (lf 3195173)) (node (lf 414364153013288980) (lf 95509714816837451367415836) (lf 1071984270166999206) (lf 3178869)) (node (lf 32438747504683) (lf 5436448781) (lf 139104396091627) (lf 119859250413626))) (node (node (lf 11476885643) (lf 106114751783057) (lf 122610110881943) (lf 2039929)) (node (lf 5838659603) (lf 12282380438) (lf 6241755165) (lf 3178809)) (node (lf 12886179992) (lf 1630279) (lf 132506789404873) (lf 126453501706256)) (node (lf 102816082649227) (lf 5436448785) (lf 16040943847) (lf 1753174)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 63228026183699) (lf 8892402629997261095088)) (node (lf 96216999387275) (lf 63225475784723) (lf 8120901705) (lf 68726725247036)) (node (lf 14563877015) (lf 33539064487963) (lf 720976) (lf 3244363)) (node (lf 96218610196615) (lf 14027399367) (lf 59380809154602) (lf 102265050841116))) (node (node (lf 13355901063) (lf 131403519221931) (lf 5973385299) (lf 134156727894226)) (node (lf 1812127763) (lf 133603213598867) (lf 51133398212635) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 57181517430822) (lf 3162467)) (node (lf 3825606697) (lf 129206375243915) (lf 1941613) (lf 105565330604086))) (node (node (lf 2885804043) (lf 62125695688721) (lf 9003002018649834406036) (lf 136905641320661)) (node (lf 117108525670547) (lf 1499191) (lf 999920078253801626) (lf 3326245)) (node (lf 14832345237) (lf 35738154893360) (lf 1071983720075411622) (lf 3252619)) (node (lf 58827831894059) (lf 14832738507) (lf 139104127639725) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 118211661586583) (lf 66527500640313)) (node (lf 5838921751) (lf 66524279136309) (lf 121510733455517) (lf 3178813)) (node (lf 160532187676712) (lf 1468220762355195910) (lf 136905372803273) (lf 136349106503696)) (node (lf 837765199746654346) (lf 7583965201) (lf 1974385) (lf 1966192)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 120410953392339) (lf 1990771)) (node (lf 95667176464518) (lf 63225878437907) (lf 136903762043093) (lf 16980541660)) (node (lf 1269787) (lf 32989308665898) (lf 194621209362531) (lf 3178833)) (node (lf 100617059360903) (lf 15638077641) (lf 131407546245291) (lf 119857237147676))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 7852466261) (lf 2007157)) (node (lf 5570256915) (lf 1482805) (lf 50583642390554) (lf 3162383)) (node (lf 120407060603019) (lf 68723570860085) (lf 131407277777095) (lf 3211625)) (node (lf 11879653543) (lf 128656552321162) (lf 68726792478797) (lf 126456051843126))) (node (node (lf 5033517067) (lf 62126769446953) (lf 48934106488855) (lf 139104933028053)) (node (lf 954862087519248530) (lf 30239992635415) (lf 6241869909) (lf 3162411)) (node (lf 213014) (lf 1581232) (lf 62129454243881) (lf 85771570872336)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 132507057627309) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 972895731106496662) (lf 66527433523256)) (node (lf 118207768879251) (lf 66524279136297) (lf 139103053717661) (lf 3178821)) (node (lf 12081004712) (lf 127008023044231) (lf 1117024664621465800) (lf 102264782405656)) (node (lf 1417261) (lf 131955422757064) (lf 62129454063665) (lf 119861129461846)))) (node (node (node (node (lf 9597689991) (lf 136355146301546) (lf 9597689991) (lf 9597689991)) (lf 25841409253391) (lf 120410953375891) (lf 63779392733266)) (node (lf 9731956873) (lf 102816619602099) (lf 136903762043033) (lf 1958111)) (node (lf 6107144219) (lf 102816351084699) (lf 16242229475) (lf 3162451)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 131407411962027) (lf 133051376877596))) (node (node (lf 110511187435657) (lf 1071952929991475342) (lf 14564368595) (lf 68727329415253)) (node (lf 14161191059) (lf 4094107701) (lf 122610379350171) (lf 3244315)) (node (lf 837755303000948874) (lf 68723839311925) (lf 131407143526567) (lf 3244397)) (node (lf 15637815465) (lf 6241755211) (lf 62129722466349) (lf 138550679928886))) (node (node (lf 13624254603) (lf 132503030849709) (lf 47834259308566) (lf 1135043461982863540)) (node (lf 3691192343) (lf 30239925518358) (lf 68725718605853) (lf 3162419)) (node (lf 12953297049) (lf 1679561) (lf 13282160193960348811304) (lf 105562780467216)) (node (lf 129204361732267) (lf 15906480269) (lf 1135039063399170220) (lf 131954281152576))) (node (node (lf 918828892453707914) (lf 8855234388183685070992) (lf 5973401685) (lf 16712106200)) (node (lf 118209782145171) (lf 35737953443865) (lf 1135028616763703452) (lf 3293509)) (node (lf 56628540153895) (lf 1646665) (lf 1117024664621220008) (lf 119856968712216)) (node (lf 4094042157) (lf 1728595) (lf 62129386946608) (lf 133055269191766))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 63228026216531) (lf 132507057856689)) (node (lf 3154239499) (lf 32439284441139) (lf 66526426882121) (lf 68727262249052)) (node (lf 1253401) (lf 94300641436780481642561560) (lf 6241853521) (lf 3342663)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 58830516477995) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 136355683172466) (lf 11208351879) (lf 11208351879)) (lf 25841342136334) (lf 1089990970819895442) (lf 134706483716275)) (node (lf 1204243) (lf 102816619585683) (lf 1117012018828214424) (lf 3227907)) (node (lf 6107127819) (lf 102816283967642) (lf 56631493189671) (lf 3244381)) (node (lf 3288670247) (lf 1486246156249423882) (lf 1071986469458493610) (lf 1425454))) (node (node (lf 900812294652502150) (lf 62125695688745) (lf 14564368533) (lf 13724936101522781667380)) (node (lf 14161240211) (lf 12148170901) (lf 122610245001371) (lf 3227941)) (node (lf 414364153013288972) (lf 95509714830349899516968988) (lf 8781695141208057757862) (lf 3277173)) (node (lf 58827026571307) (lf 7315628109) (lf 132507057873101) (lf 126456320278586))) (node (node (lf 13624369291) (lf 132504104607919) (lf 119311441649815) (lf 66528306077785)) (node (lf 47832446984211) (lf 12282282134) (lf 8389369885) (lf 3211577)) (node (lf 12886179984) (lf 56630687899719) (lf 132506789404841) (lf 128652524994576)) (node (lf 129205167055019) (lf 7583965257) (lf 16040943791) (lf 1785946)))) (node (node (node (node (lf 1006706695) (lf 128658296356966) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 12470404365078758055954) (lf 1085498367919390896)) (node (lf 96216999387271) (lf 32439284424723) (lf 5973286937) (lf 139104664527069)) (node (lf 119307280507017) (lf 33539064422427) (lf 1859683) (lf 3260747)) (node (lf 127005338443943) (lf 14564270279) (lf 58830449360938) (lf 105563585773596))) (node (node (lf 13356032135) (lf 97318524477583) (lf 6241820755) (lf 134156727894194)) (node (lf 3422740499) (lf 837769598330101906) (lf 50033349713947) (lf 3326211)) (node (lf 102814874558611) (lf 35738222026781) (lf 56631426072614) (lf 3309923)) (node (lf 3288670217) (lf 129207314768011) (lf 68727060930667) (lf 1490998))) (node (node (lf 5033287691) (lf 35737416605713) (lf 1761367) (lf 136905641320629)) (node (lf 99516339658901) (lf 31339772796967) (lf 990912328639266970) (lf 3162407)) (node (lf 14832345229) (lf 4362567736) (lf 1908841) (lf 3187075)) (node (lf 58827026554891) (lf 15906480331) (lf 130307900154029) (lf 136351925076026))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 122609976533143) (lf 66528238960728)) (node (lf 47832446984199) (lf 35737953558569) (lf 139103053766861) (lf 3277117)) (node (lf 1417385) (lf 1468229558448218118) (lf 136905372803241) (lf 138548129792016)) (node (lf 1053944579064430763) (lf 12396716465226405969936) (lf 62129722695761) (lf 1982578)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 26941189349415) (lf 133605092925651) (lf 64329148555347)) (node (lf 95667109314694) (lf 11289668611578937106450) (lf 119311441764505) (lf 16980476124)) (node (lf 1946378259) (lf 32989308665882) (lf 194621209395299) (lf 3211601)) (node (lf 127005875364007) (lf 15638143177) (lf 130307900334283) (lf 126454307012636))) (node (node (lf 92919001325703) (lf 1071953480082866342) (lf 5973385237) (lf 68727597867123)) (node (lf 5570453523) (lf 3825639475) (lf 50033282596890) (lf 3244303)) (node (lf 120409073885339) (lf 68723570860077) (lf 131407277777063) (lf 3309929)) (node (lf 11342766217) (lf 128657491845258) (lf 68726792478765) (lf 128655075131446))) (node (node (lf 9597722763) (lf 62126769446929) (lf 48384350765126) (lf 139104933028021)) (node (lf 1237015) (lf 30790016974886) (lf 6241869901) (lf 3244331)) (node (lf 213006) (lf 696393) (lf 66527500755017) (lf 95667175669776)) (node (lf 10994736881380184383498) (lf 14027432077) (lf 139104127393965) (lf 119859653066816))) (node (node (lf 112711552868493) (lf 132504104607889) (lf 999917878962077846) (lf 136905641238745)) (node (lf 100615582834823) (lf 66524279136281) (lf 139103053652125) (lf 3195205)) (node (lf 1368103) (lf 126458200129735) (lf 1117024664621465768) (lf 105563317338136)) (node (lf 3288703019) (lf 114912656949392) (lf 62129655578704) (lf 126458199326806)))) (node (node (node (node (lf 10134560903) (lf 138554169589866) (lf 10134560903) (lf 10134560903)) (lf 216198623455920142) (lf 133605092909203) (lf 63779392733234)) (node (lf 14026940559) (lf 100617462112403) (lf 136903762026649) (lf 1949918)) (node (lf 50031738724379) (lf 102816283967642) (lf 16242262243) (lf 3277139)) (node (lf 1035927981531660455) (lf 1663051) (lf 131407411765419) (lf 136349911810076))) (node (node (lf 110512261177481) (lf 1450033) (lf 14832804051) (lf 68727329415221)) (node (lf 10403111059) (lf 3825639445) (lf 121510733439131) (lf 3277083)) (node (lf 981870491076804746) (lf 35738221912093) (lf 127008828350631) (lf 3309933)) (node (lf 15637749897) (lf 7315497035) (lf 13429734148749316948012) (lf 105565599039546))) (node (node (lf 10403045515) (lf 106114751783081) (lf 122610110882003) (lf 1117027414004367540)) (node (lf 5838675991) (lf 100617327796375) (lf 8389369941) (lf 3277107)) (node (lf 12953297041) (lf 1745097) (lf 13282196222757367775272) (lf 1179664)) (node (lf 102815948431499) (lf 8707854109071898132620) (lf 16175194347) (lf 133053792796736))) (node (node (lf 1171471) (lf 8855301943827497320592) (lf 66526426882133) (lf 136905574121688)) (node (lf 118209782145159) (lf 66524816023593) (lf 1135028616763637916) (lf 3342661)) (node (lf 30239724199943) (lf 5436416071) (lf 1925227) (lf 126454038577176)) (node (lf 3288702989) (lf 50033618231379) (lf 132507192107241) (lf 136353804124246))))) (node (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 50033618214931) (lf 1085498367919587536)) (node (lf 3154239495) (lf 63225610018867) (lf 8120901717) (lf 68727262249020)) (node (lf 396347555212083220) (lf 1531963) (lf 753752) (lf 3162443)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 59380809351242) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 138554706460786) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 1089990970954113170) (lf 134706483585203)) (node (lf 1543675923) (lf 133603213631667) (lf 1794139) (lf 3260675)) (node (lf 6107389979) (lf 102816283967642) (lf 57181517660230) (lf 3342685)) (node (lf 3825541159) (lf 129207314784459) (lf 1062978719843958954) (lf 131953073193006))) (node (node (lf 1138699) (lf 35737416622097) (lf 16443482325) (lf 13724936103172250435636)) (node (lf 14161436819) (lf 16443154611) (lf 999920078253867210) (lf 3260709)) (node (lf 10537361557) (lf 1581121) (lf 1044962122311188646) (lf 3309941)) (node (lf 58827831877675) (lf 7315496973) (lf 132507057873069) (lf 128655343566906))) (node (node (lf 13624500363) (lf 132503030849681) (lf 122609976631495) (lf 66528306077753)) (node (lf 3691175943) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3277113)) (node (lf 12886147216) (lf 56629748359175) (lf 136904835915977) (lf 131951059927056)) (node (lf 129204361715851) (lf 5436416017) (lf 16040911023) (lf 1884262)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 12470512451469814947858) (lf 1085498367650955440)) (node (lf 79174434898054) (lf 63225878470707) (lf 8120901657) (lf 139104597410012)) (node (lf 14563877013) (lf 32439015923739) (lf 63229100089443) (lf 3293515)) (node (lf 100616656707719) (lf 15638012103) (lf 131407546245347) (lf 1277980))) (node (node (lf 7305658333200028598407) (lf 131403519221927) (lf 7852433491) (lf 134156727763122)) (node (lf 5570224147) (lf 1089971177462849682) (lf 50583642456138) (lf 3350935)) (node (lf 120407060603027) (lf 68723839311931) (lf 131407277777123) (lf 3342691)) (node (lf 7046832169) (lf 128657491853515) (lf 62129722712141) (lf 117659958689846))) (node (node (lf 2885902347) (lf 62126769446957) (lf 48934106587207) (lf 139104664576213)) (node (lf 117108525703317) (lf 31339772796951) (lf 999919527894007962) (lf 3211559)) (node (lf 990878240020267148) (lf 4362567728) (lf 66528037642343) (lf 3219847)) (node (lf 58827831861259) (lf 13758980237) (lf 139104396091597) (lf 138550948364346))) (node (node (lf 112711552835723) (lf 106114751733905) (lf 999917878962176198) (lf 66528238960696)) (node (lf 84023517546404981246148614) (lf 35737953558553) (lf 121510733389981) (lf 3309885)) (node (lf 1482921) (lf 127008023060679) (lf 132506789159081) (lf 85772107743256)) (node (lf 1053937981860438154) (lf 132505178579089) (lf 62129722695729) (lf 2031736)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 26941189349391) (lf 133605361361107) (lf 64329148424243)) (node (lf 1187857) (lf 11289920813158069854226) (lf 136903762043081) (lf 139104597410012)) (node (lf 1946378251) (lf 32989308600346) (lf 133606435250403) (lf 3260753)) (node (lf 127005338427527) (lf 14564270217) (lf 130307900334251) (lf 128653330300956))) (node (node (lf 110511187370119) (lf 1071953480082866318) (lf 7852499029) (lf 66528306159701)) (node (lf 10403094675) (lf 4094074931) (lf 122610379350227) (lf 3162391)) (node (lf 120409073868947) (lf 68723570860061) (lf 128108608413863) (lf 3342697)) (node (lf 15637749927) (lf 1679437) (lf 68727060930637) (lf 131953610063926))) (node (node (lf 10403029131) (lf 106114751783085) (lf 48384350765078) (lf 136905641074869)) (node (lf 1677910035) (lf 30790016974870) (lf 8389369947) (lf 3309867)) (node (lf 180238) (lf 696397) (lf 66527500754985) (lf 100065222246416)) (node (lf 102816082665643) (lf 15906611405) (lf 1080994218401956012) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 7084346957107568115856) (lf 999917328870719638) (lf 136905574121688)) (node (lf 118207768879239) (lf 35737953542169) (lf 1135028616763703500) (lf 3227973)) (node (lf 30239724216359) (lf 117661167575174) (lf 1080992019110232232) (lf 1245208)) (node (lf 4094009387) (lf 131955422757008) (lf 62129655578672) (lf 128657222615126)))) (node (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 26391433527334) (lf 133605361344659) (lf 63779392602162)) (node (lf 11879456909) (lf 133602945179827) (lf 136903761928345) (lf 3162371)) (node (lf 3959644179) (lf 12550815914) (lf 1892455) (lf 3293523)) (node (lf 1035923583082487942) (lf 58829979623499) (lf 129207851638955) (lf 138548935098396))) (node (node (lf 110512261243017) (lf 35737416622125) (lf 16443416787) (lf 68727597867093)) (node (lf 12013723795) (lf 7852204085) (lf 121510733373595) (lf 3326235)) (node (lf 981886983751221386) (lf 68723839311917) (lf 131407143297191) (lf 3342701)) (node (lf 1044931881915957384) (lf 6241787981) (lf 13429788191944845393964) (lf 1523770))) (node (node (lf 11476787339) (lf 97318524493969) (lf 119311441748119) (lf 1135041812513849524)) (node (lf 47832447000599) (lf 100617260679318) (lf 6241820701) (lf 3309875)) (node (lf 12953264273) (lf 1745101) (lf 13282196226605859799080) (lf 117657408552976)) (node (lf 129205167038635) (lf 1712209) (lf 16175194343) (lf 136352327729216))) (node (node (lf 1140973579) (lf 8855301943827497287824) (lf 5973401673) (lf 16712007896)) (node (lf 819738705199775878) (lf 66524816023577) (lf 1135028616360984732) (lf 3162439)) (node (lf 56628540203047) (lf 5973286983) (lf 59930565173323) (lf 128653061865496)) (node (lf 7315267629) (lf 63227757764691) (lf 132507192107185) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8a415c41908dd 0x1d6a3d1c24b04aa 0x1d563d187550492 0x8823adc3630a4d) (w 0x123c3be47a38106 0x1e02417c54f105b 0x54a418c821091e 0x20243e68833824e)) (q (w 0x20de05e8320906b 0xc82416c82d1025 0x145c2a048398226 0x20f624c83609077) (w 0x1f1241fc54f0cd9 0x1d8a420c801024e 0x1b22421c80f07d6 0x21160b586fb0e52))) (q (q (w 0x6dc2bd484786b2 0x212e20c84c69093 0x1dfa426c3dd06c1 0x1d2c39d484f82b2) (w 0x5ac2df86c510a3 0x16fc42886f690a7 0x79411d45bf86b2 0x21560bf821e90a3)) (q (w 0x44c42bc1c10645 0x216e0aa88598442 0x3d442ec19305c9 0x218631185a090bf) (w 0xc7a431c1130645 0x9241a84865854e 0x21a6196879890cf 0x11d2435c3eb0a15)))) (q (q (q (w 0x49c0aa486d81ee 0x21c60e5822090df 0xd44285866b0bf5 0x21d6155800890e7) (w 0x1b0436dc74d0db5 0xb5243bc16b052e 0xcbc1a5487985e2 0x190419986868697)) (q (w 0x9142ac85f690f7 0x21fe00f804490fb 0x1692440c38b06f1 0x96c2e3823700c2) (w 0x14fc23a488383b6 0x20e40aa48858d3a 0x222606d8156910f 0xd32445c2090d21))) (q (q (w 0x170c303488d865e 0x224624d867e911f 0x1a72449c6490c5d 0x170c2d048958bba) (w 0x22662b58676912f 0x226e09781330011 0x4c4004489d8f86 0x227644e889f825a)) (q (w 0xc5241ec4951079 0x2f408148a18506 0x22960ec82369147 0xd82453c19505cd) (w 0x12043dc48a989da 0x126c33d48ab8f5e 0x22be0db8172915b 0x5ac372874f0d85))))) (q (q (q (q (w 0x22c612b81728dcb 0x1b1c14c86a90db9 0x22ce37983588d53 0x1abe0b586af0d95) (w 0xaf61ac82bd1089 0x19ea365c05d0475 0x97445848458c92 0xd4c102831e9163)) (q (w 0x19fc32688ae916b 0x18c18f48af8cf6 0x78c00448b78642 0x22ee20d84709173) (w 0x169245ec1e50469 0x9941a948bf83ca 0x230e324862c9183 0x1a72462c2830641))) (q (q (w 0x192433b48c78bce 0x6342b285489193 0x6542f385489197 0x233e0ca823a919b) (w 0x234640884051001 0x234e197832d0f3d 0x8ea46ac341069d 0x153c29548d783c6)) (q (w 0x1b96372830291b3 0x1a6c0f186cb0645 0x236e16280d28d97 0x15e246ec8810c1d) (w 0x237e30686090726 0x23863e281190f29 0xb8a471c29b063d 0x183a472c0f1054a)))) (q (q (q (w 0x176a473c391072a 0x72c18b48e987a6 0xd42476c33711d7 0x4d40b048ef848e) (w 0x18241e985d891e3 0x5fc40048f38c1e 0x1d3434f48f58f62 0x5ac00086c111ef)) (q (w 0x23ee0e281cd11f3 0x89247ec48f0ce1 0xbc43ec48ff8396 0x1a7c00049019036) (w 0x18d430f469f8d42 0x240e10281f08d43 0x241617782f10f09 0x1a22483c27106a5))) (q (q (w 0xbd447e49098c6a 0x24360bf852c9217 0x243e03180650b51 0x1824306839307e9) (w 0x17c03085a89223 0x245617883509227 0x1a3a48bc5c30b45 0x70411d49198c66)) (q (w 0x247631986929237 0x153c48fc3eb0bf5 0x248e2e1868e9243 0x131c454c4e91151) (w 0x4dc20d84ce924b 0x24a61638692924f 0x246630d85ab1231 0xc52495c4d11239)))))) (q (q (q (q (q (w 0x10fc211492d851e 0x24c6287858c925f 0x181a499c5ab0d29 0x5fc16a49358ac6) (w 0x24e62238694926f 0x1bcc38dc74d0e35 0x1c1e3a687069277 0x17e249ec6350fe1)) (q (w 0x91c3b3493f847a 0x84c12487a78f4e 0x1e9e3aa87a69283 0x1f7a4a1c5ad0d15) (w 0x1064267494585ea 0x25262d685f8928f 0x11da4a5c3370f19 0xd824a6c029005a))) (q (q (w 0xe34238494f8882 0x254e1e584c892a3 0x181c30681bb0af1 0x110c1cb83608af3) (w 0x255e14182e692ab 0x9f613f816d04f9 0x9fe3eb850f0fb1 0x19da4acc9190b0d)) (q (w 0x19fa4adc54d0c66 0x79c11d495d8a9a 0x447b86f292bf 0x179428c46f386b2) (w 0xa3447c48f78bce 0x14343164961850a 0x259615382e692c7 0x259e294854d0cf1)))) (q (q (q (w 0x1a3a4b4c2a7064d 0x91c3d2496b8886 0xf41b0496d8eba 0x25be1c68376807b) (w 0x13ee27d835f09f9 0x21b227ec41908e1 0x111c3154971907a 0x25d620b84c912e7)) (q (w 0x25de2b884970ced 0x1d5a4a8c95108ed 0x5aa3d0c7a10106 0xf6405146a98d52) (w 0x80c42343d987a2 0xbe417e8439078e 0x50c0a286890d16 0x44c0a94203869a))) (q (q (w 0x10e64a984ce878f 0x18c24a9c0dd02a5 0xa741714979854e 0x25f6197831492f7) (w 0x12ba4bfc6350ce1 0x46c101498189ae 0xe2c2a442038682 0x1941d949838726)) (q (w 0x19724c2c4c9098e 0x17624c3c2c70c4e 0xc3c310498987ae 0x18cc336498b8b1a) (w 0x1584307498d8a9a 0x101c1fe86f2931f 0x8f42a6860e87fb 0x101e17f83510ce6))))) (q (q (q (q (w 0x183c303820d1311 0x2646163831e9313 0x19ca4c9c11902a5 0x12ca4cac54f091e) (w 0x1bc4388499789ae 0x266600083a50d5a 0x18b24cdc5c90b41 0xf942fa499d854e)) (q (w 0x1364283499f8aa2 0x25a60f489689343 0x268e0c885650a85 0x67a4d2c4d10a0d) (w 0x1f40ab49a78366 0x26ae27285069353 0xb924d6c0bd05c5 0x135c28349af831e))) (q (q (w 0x26ce26b86849363 0x55a37ec6fd06b1 0x135c28449b581d6 0x26e60758458936f) (w 0x7aa4ddc1e910e9 0x11c24dec2ad000e 0x11ba4dfc46f0056 0xb924e0c9bf06f2)) (q (w 0x67a4e1c02d0056 0xb8417189c58052 0x27260938318938f 0xb84171816f1389) (w 0x272e0758152938b 0xb8a4e6c54f0a4d 0x15a433f49cf8182 0x193414f862c93a3)))) (q (q (q (w 0x27562f1869c93a7 0xb5a37bc6f706b1 0xb41bb49d781d6 0x152a4ecc5410a86) (w 0x19da424c5411092 0x192434749db8ac2 0x277e1b1847293bb 0x141a4f0c463115d)) (q (w 0x279626889e388f2 0x19fc4f3c1b70aed 0x193414f862e93d3 0x27b609384b293d7) (w 0x131a37dc6fb06b1 0xb1c33049ef874e 0xb924f8c62b0c62 0x7fc2df49f3929a))) (q (q (w 0x27d61f7860c8b7f 0x149c29681a90abd 0x24ee49d83588353 0x133a4fbc49d0cf5) (w 0x17742bc49f98272 0x27f6067844a93f7 0xec24ffc4e90d1d 0x28062d185a100ce)) (q (w 0xd42501c5610c0d 0xa41704a0585de 0x6d443f4a0785c6 0x236e05c88da90ff) (w 0x1e9a4a3c501128d 0x3d44d747a7868e 0x220e2f08882935f 0x2355c6ab0001))))))) (q (q (q (q (q (q (w 0x1a8c00046ad8d5a 0x1a9635280008d47 0x5aa000c6a70001 0x1b0c0b546a78d82) (w 0x1b0e362816a8d83 0x5aa362c6c702d5 0x1bd41ac416b8d92 0xd6637c83588d8f)) (q (w 0x1bfa364c74d0e55 0x1d3435946f58e9a 0x1ade3a686b68d67 0x1b4a366c74d0d99) (w 0x1d3c38446d38e9a 0x1a8e3a786a28df3 0x1b1a360c74f0d81 0x1d2c35246c78e9e))) (q (q (w 0x1b0e3a586c28d4b 0x1c3237bc74b0ded 0x1d0438b46ff8e82 0x63a080008e13) (w 0xd62362c7410d89 0x1ca438143598e82 0x1c36394870e8e07 0x1aaa387c7290e3d)) (q (w 0x1ca437d46ab8e52 0x1afe37886be8df7 0x1b8236cc6f10db1 0x1bc435646e18de2) (w 0x1bc621f89868d5b 0x11f6242847d0df5 0x1a1c242c3490cdd 0xcb41a647178bee)))) (q (q (q (w 0x1084063862c8e3f 0x1cae1eb860c8e53 0x211a3a0c383108d 0x7ba3a5c5550aae) (w 0x314190474d80c6 0x261e35586de8e9f 0xcb4504c1190629 0x9ac13881729417)) (q (w 0x11f623e816a941b 0x18c24b9c43d12e5 0x1a72507c62d087e 0x8342ec4a118bbe) (w 0x1ab2509c6070c1e 0x55c50ac0e901c6 0x286619f86ae942f 0x108250dc64b13b5))) (q (q (w 0x1ab43974a1d8182 0x28861fd862e943f 0x26224b1c28312c5 0xa0c1714a238ac2) (w 0x289e11e834e944b 0x1a52514c5610c1e 0x3f40044a2b879a 0x6cc1704a2d81f6)) (q (w 0x44c1fd84c8945f 0x254e06e895308ae 0x11da518c2a70641 0x15fc3424a3386e6) (w 0x1a2251ac4af0c36 0x16ac49f4a378c2e 0x28e621f8692927f 0x176a51dc0d502a5))))) (q (q (q (q (w 0x2251ec5a90412 0x18cc30d4a3f804a 0x290e37d87349483 0x1cf62de86fb0e79) (w 0x16dc4234a458402 0xa0c30e4a478b72 0x1ab4382836c9493 0x293632986929497)) (q (w 0x11c2527c1131395 0x18cc33d4a5187f6 0x2956197834e94a7 0x11da4e7c0c7139d) (w 0xf2c2d04a57804e 0x24ee49d840e94b3 0xd8252dc6ad0e09 0x27f252ec4f309ea))) (q (q (w 0x1cfa4fec64f082a 0x11044b54a5f8d5e 0x11bc060842492d7 0x1cec2de4a6188ea) (w 0x177c2b185408b7b 0xdbc2a04a6386de 0xe3c1c5860694cb 0x18341c9860894cf)) (q (w 0x21b61b9886c94d3 0x168241dc5e31075 0x29b62f18a6b8a2e 0x29be33982bf0c89) (w 0x29c632784150c55 0x11d2537ca6f0cd9 0x19443164a7381f2 0x29de0c882e494eb)))) (q (q (q (w 0x115422c80af0821 0x29ee1e683b294f3 0x1c9637b872509cd 0x29f62e283a70b41) (w 0x28ca447c5dd111d 0xf142df4a3381fa 0x16fe2a785f50bf6 0x29fe293836308e9)) (q (w 0xeee1e283bb0b0d 0x1a72540c6af0e6d 0x236c0884a838a02 0x152c1c78542950b) (w 0x27164e28660950f 0x181a544c1350641 0x21844914a8b87be 0x2802430c5dd0b86))) (q (q (w 0x2a3628b8a6b0796 0xd82547c37308e9 0xe544474a9186e2 0x4c41914a938722) (w 0x108a54bc1e9152b 0x1a2254cc4cb018a 0x136c1014a9b8cd2 0x1d3e063874e8407)) (q (w 0x17d254ec1df0645 0x158c5094a9f8b6e 0x29422b1c35b0bbe 0xfec30f4aa181aa) (w 0x55a552c2831547 0x173c34a4aa781aa 0x2aae1d984ca9553 0x26142118007018a)))))) (q (q (q (q (q (w 0x2abe15382e0955b 0xd82558c91d0ce1 0x1422559c4ef09d6 0x28a65148ab587be) (w 0x2ade36186d503a5 0x187a55cc37108e9 0x294c3444abb8526 0x2afe016819a957b)) (q (w 0x2562560c5cf0d1d 0x132426583fb073a 0x150c55f854092b3 0x288e2ef8a22957f) (w 0x141c561c4790cf5 0x2b1e2b58360958b 0x2b2624b849306c1 0x2a3a532c56714c9))) (q (q (w 0xe344ec4acb81fa 0x12741b04acd8a82 0xb1c32f4acf893e 0x2b4e2b5867e95a3) (w 0x131a56ac65f0cf5 0x17241b04a999532 0x11d429b82e495af 0x2b6e09784c895b3)) (q (w 0x19e256ec0f902c5 0x1aac3684adf8caa 0x266e1d3899a95c3 0x1a4a571c5cb0d29) (w 0x172434a4ae58caa 0xc8c06182ae95cf 0x28a575c31f15d3 0x178c28d4aed80fa)))) (q (q (q (w 0x1a9c36981d095df 0x2bce287861a95e3 0xc8257ac3fb08e5 0x15b433f4af78536) (w 0x2bee32a817295f3 0x183a13bc20504ed 0xac4b74afd87be 0x2c06230854095ff)) (q (w 0xc7a581c64d0cf5 0x107c3184b0583be 0x2c2645489dc960f 0x54a585c26d0c21) (w 0xf342634b0d81b6 0x13b44ee4b0f87ae 0x14045878ac89623 0xf441b04b138832))) (q (q (w 0x1934151862e962b 0x2b245898b10962f 0x2c4e19d834c9623 0x1a4258cc6490d21) (w 0x173c4ee4b1b8ba2 0x105c4548b1d86c2 0x1ca6394862a963f 0x2992590c2a7138d)) (q (w 0x3fa591c5170bc6 0x17141b04b258006 0x2ca60898154964f 0xe92595c6530cf5) (w 0x191a596c8b30e0e 0xae630d86210572 0x1a42597c65306c1 0x29341b04b318b96))))) (q (q (q (q (w 0x55408b8a16949b 0x2cd616383209667 0x115c22a801706d9 0x2ce63788696966f) (w 0x13e2380c6c70e01 0x94c3574b3b86ba 0x5ec2944b3d849e 0x185c16b417b8aae)) (q (w 0x2cfe15a88768c2f 0x2d0637d87470c85 0x2d025a1c3cb129d 0x25a25a2c2c30866) (w 0x3ec2384b478272 0x192c3154b49883a 0x1a125a6c4151697 0xd825a2c68b168a))) (q (q (w 0x25ae2e18a9312d6 0xc9a305c5ab0c15 0x1b7414a4b4f8556 0x2d4e2b0867e96a3) (w 0x1d1a5aac2830c41 0x107c56d4b578df6 0x2d6621d842495b7 0x2d6e2a083951091)) (q (w 0x2d7645986f5166d 0x175a5afc1b30335 0x17cc1a84b6186be 0x115a2f9c50b0ce6) (w 0x101422a4b63880a 0x2d9e43a832096cb 0x1bf25b4c28305c1 0x19ea370c2950dc2)))) (q (q (q (w 0x36c16b4b6b8caa 0x2dbe063842296db 0xd4a5b8c20d0d21 0x110c32f4b73847a) (w 0x16225bbc67916eb 0xf3c03c4b798382 0x47608e84b096f7 0x21225bec54d0bf5)) (q (w 0x3040044b7f8a2e 0x1b4c0ea4b818052 0x78c1914b838d4e 0xf0c21a82bc970b) (w 0x5140a181ab03fa 0xaf6196834e83fb 0xc9a5c3c2ff0f71 0x26ac3c44b8983ca))) (q (q (w 0x2e3628b85a89717 0x1ee25c7c3370d15 0x123c2834b91891e 0x2e5605888769727) (w 0x1ab25cbc2ff0699 0x2c4a5ccc11f0246 0xafc3444b1385f2 0x1a9a5cdc33b069a)) (q (w 0x1aaa5cec23f0486 0xd325cfc121024a 0x5aa5d0c32905ee 0xc8a5d1c23f0486) (w 0x8b45af4ba5826a 0x10ec315422d804a 0x23411c4b5f8886 0x2ea60f28322974f)))))))) (q (q (q (q (q (q (q (w 0x8da5d5c51716bd 0x1344cc4bad84b6 0x8e4481823a975f 0x2ec60c685429207) (w 0xc7a50ec43b1439 0xf341d84bb38546 0x29ba5dac5a90b46 0xaac1904b5796ae)) (q (w 0x2ee61068694976f 0x28f25ddc1b70341 0xd8251eca6b0a2e 0x19343164a6b872a) (w 0x63411a4bbd8546 0xc8c061831e977f 0x2f0e08d81549783 0x88a5e2c8a90991))) (q (q (w 0x16ac2c44bc782ea 0x2f2e16382ae9793 0x2e062378b8108e9 0x2f360b6825b11bd) (w 0xfd22ecc2090bb1 0x2d6423a4bcf8792 0x2f4e05f800897a3 0x133c265843d1629)) (q (w 0x18ac16382ac962b 0x16d43434bd58c62 0x11c41c6837897af 0x2f6e20d8bd988ee) (w 0x18c25eec4190c61 0x2f7e20c862b058e 0x18c25f0c1f711f1 0x2f8e20c8bdf055a)))) (q (q (q (w 0x1a725f2c25514a9 0x6541724be78bc2 0x2fae104860897d3 0x15042a581b70335) (w 0x2fb61eb85da8337 0xd825f7c5770cf1 0xac41714bf186de 0x2fce172819f02de)) (q (w 0x2fd60c0817911f1 0x1a445fbc3d709f1 0xa3c30f4bf98d26 0x2ff636986a697f7) (w 0xb52380c70106d5 0x9245024bff851e 0x300e13583529803 0x30161ca838f08e9))) (q (q (w 0xe9c26583d70b4d 0x94013854a980f 0x302e324862a9813 0x27e4211843d0995) (w 0x24ce499858a981b 0x303e0e181c911f1 0xd4c348820d0bad 0xc4c0ba8b689823)) (q (w 0x28e45e24b69843e 0x150a274c35d09d2 0xccc1894c138ac2 0x175434a4c15850a) (w 0x2c9e4738b26982f 0x18724abc17512ad 0x15ac3034c198a1e 0x29ae53586789837))))) (q (q (q (q (w 0x1a4a60ec5c90d21 0x30745354c1f896e 0x192433d8b5f0c92 0x168c1e685a8983b) (w 0x1a7422e87289843 0x2d7c315859d074e 0x1f4412482209847 0x309e0bf8224984b)) (q (w 0x3094614c7b7101e 0x1d72612c0a300fa 0x42c0174c2b8106 0x128c1ba8c250122) (w 0x168422e83db0f4a 0x18ac5af83610d3a 0x15dc0dd81bd13ce 0x126c0b14375872a))) (q (q (w 0x28c26580730e52 0x1f46158b5f07b2 0x30b64d5878e984b 0x30c623c8c2f8fe2) (w 0x1fc4619c9b10fc9 0x1cc4d283dc986b 0x1f4261bc4791862 0x30dc1b04c398492)) (q (w 0x88261bcb5f072a 0x1e946128c370eaa 0xd842bb81bd0376 0x30946148b5f072a) (w 0x6f45af83610f4a 0x164c1ca85770376 0xd4c61183750d36 0x7940f4831b1376)))) (q (q (q (w 0x2d7c1b08c1d0382 0x15dc0b782ad0376 0x18b431580c7072a 0x308e0bf822286eb) (w 0x11e460e8c071869 0xe541b08c210d36 0x11e461a4c0796be 0x26d43f14c25983a)) (q (w 0x28c03e8c298f5a 0x3ac22b4c3582ca 0x169c1ed8c34986f 0x30941d38419026a) (w 0x18ac063816f055a 0x301c1a981bd0c5a 0xd841ba85770376 0x1e921bacb5f072a))) (q (q (w 0xdd433c4c07926e 0x1efc08c878e86eb 0x1f2408c8798984b 0xb140a78c2e986b) (w 0xf6c2e6856902e6 0x12dc5368a3d159a 0x117439484c10986 0x18ac60e89d50bc6)) (q (w 0x130e5af84790c5a 0x13042d083d307e5 0x18ac34d845d0e52 0xab251ec39116be) (w 0x2c542d3816f0636 0x19e41d383d30aee 0x18ac1c880c707e6 0x130c1ba8a3d0c5a)))))) (q (q (q (q (q (w 0x3440a78c30947b 0x31c60e8bbd0636 0xf44315849b0c5a 0xf4c1e485a707aa) (w 0x2d7c51e872907e6 0x28f626183750722 0x28f4156816f17dd 0x31c26183750722)) (q (w 0x29aa1bac62d0c56 0x177422e872914fa 0x18ac5af8375112a 0x17742e385a286eb) (w 0x28f661c85f68987 0xc4a1bac3750cf5 0x17944af4a6b865e 0x74435586d692bf))) (q (q (w 0x16ac268869483a3 0x8d402e8a3e962b 0xc8c5e08a3f846e 0x109260ec1d717df) (w 0x197261dc4bd087a 0x1a5461ec691088e 0x31060eb8172987f 0x310e0c980f505cd)) (q (w 0x8d25e6c5e11799 0x2a1c1bb4c458bc2 0x312628b854a988f 0x18ba625c5170a85) (w 0x30f45714c4d818a 0x10f42104c3d8b96 0x24e649c865c989f 0x7bc1eb85e10bad)))) (q (q (q (w 0x314644586930d22 0x314e11d81db1205 0x168a62ac5d11799 0x315e2f281db0b96) (w 0x1a7262cc1d70645 0x24e432d4c5b8bca 0x24e61f587ea8cb7 0x317626b84d90f3d)) (q (w 0x1dba62fc8f70c59 0x1dea630c79d091e 0x239a631c809091e 0x13643c54c658bbe) (w 0x31a62e1860898cf 0x31ae357872f0a25 0xeca636c41d17b1 0xb9a1d9c4cf0872))) (q (q (w 0x17945da4c6f8326 0x31ce2f1854898e3 0x202a63ac1dd0645 0x31de62e879309ca) (w 0x205263cc93d0fd9 0x31ee31a86390e96 0x1da263ec6351031 0x146263fc76d0c6a)) (q (w 0x1eca640c5dd0bbe 0xf5c2eb4c838a1e 0x1a4c34881e5190b 0x31c60f28c70990f) (w 0x16a2428c5e510a1 0x18cc5104c8983ca 0x2ede6268bb69443 0x31363488c850d25))))) (q (q (q (q (w 0x321623889bf01fd 0x22645c18b174d 0x323e0468c8d8116 0xf4c1c9860307e5) (w 0x8c01482388c07 0x2f4c649c69b1923 0x13e264ac2e505c2 0x111c52e83d11152)) (q (w 0x32660ed84c2992f 0x19e433d839513cd 0x110c1ae89e89937 0x1d024f4cc9b0cbe) (w 0x7ec0d582bb077e 0x17dc34386850bea 0xeb409984ca8e83 0xfdc1ad83f8993b))) (q (q (w 0xfe61af83f487ef 0xb1c4c880630641 0x8241068234993f 0x17c0f84ca18d36) (w 0x153c2fb4ca38472 0x146a653c249194b 0x170c34a4ca98c4a 0x24d62ef89349957)) (q (w 0x325e3488c970d29 0x32b62b085df0c11 0x1a42657c0650275 0x118c1724cb18caa) (w 0x32d62e186909967 0xc840318bb70279 0xfc41b04bb7863e 0x32e609a84c8996f)))) (q (q (q (w 0x162265dc5ad0be9 0xe3441d4cbd8396 0x159c33f4cbf872a 0x330e032813e9983) (w 0x14b2662ca5d0d31 0x120c3c24cc78a1e 0x123c3bc4cc98902 0x189c06382b09997)) (q (w 0x332c3fe4ccd858e 0x120c3f14ccb9992 0xb1c1704ccf8eee 0x233e2f388ce99a3) (w 0x2702117c22f0d39 0xd4a669c46f071e 0x17c11a4cd584ae 0xb8405f82b099af))) (q (q (w 0x8bc1704cd985ca 0x70403e823299b7 0x1a662eb869899bb 0x2c9a66bccd70471) (w 0x19fc47986790886 0x6ec0db8238964f 0x33862b688f299bf 0x19fa671c2550bf1)) (q (w 0xc82672c46f071e 0x19fc6654ce78542 0x6340b94ce988f2 0x7944c84ceb8a32) (w 0x33be08c878899db 0x33c637e80850d59 0x287232cc65906c1 0x31461d4a1d88be))))))) (q (q (q (q (q (q (w 0x2dee02d8b7a9877 0x29f2415c5011055 0x179445f4a7d8bba 0x280e2ef8a02917f) (w 0x232a4ffc64f13fd 0x179c5df48cb8bbe 0x31a62ee8c68977f 0x27f2637c0fd18dd)) (q (w 0x5c461e4495892a 0x30f624b8ce493fb 0x31ea670c16d19c1 0x177c5144c7b8c6e) (w 0x24400180929453 0x24e27984948123 0x2a3224ac4ed15cd 0x178c5bf4a8d8bc6))) (q (q (w 0x339610485d696ff 0x33ce35286b50111 0x33d650786610c59 0x4ea52bc02314ad) (w 0x132209dc003000a 0x8044234cf789a2 0x33ee66f817299f3 0x7c267ec50f0a51)) (q (w 0x33fe11a8cd70412 0x340603e81750471 0x11d2681c3c90761 0x8c1724d0586f2) (w 0x34260ca8c9a9a0f 0x2a1c2bd4d0b85ca 0x153c4144d0d8a86 0x19c0f54d0f902a)))) (q (q (q (w 0x1572688c5a30b42 0xd941fe4a819502 0x345614e82e09a27 0x345e33c82c705c5) (w 0x176a66dc29f19b5 0x209268cc5a31842 0x206a68dc8110a9e 0x152a68ec80d0a9e)) (q (w 0x18d43ff4c47988e 0x2f409e4d1f8ff6 0x348e0ed8c449a43 0x582692c3990089) (w 0xf6c03d4d278292 0x34ae09683209a53 0x238c3a6c74d0641 0x3e41714d2d82e2))) (q (q (w 0x34c62e886949a5f 0x2abc67a81910a31 0x196c58d4d33854e 0x82418f465b8ba2) (w 0x2c840d98aae9a6b 0x34e614d81729a6f 0x207a69dc43f0cbd 0x202269ec8230c6a)) (q (w 0xd4a26dc79d09b6 0x1bb2471c8e3044e 0x9741a946ed8d8a 0xc8c032813c9a7f) (w 0x153c3374d419782 0x7942f28bee9a87 0x351e06286309a8b 0x26fa6a4c4190c55))))) (q (q (q (q (w 0x4543564d4b8832 0x3643564117822e 0x353e09a84ca9a9b 0x27e26a8c6331a91) (w 0x99c11b4d53875a 0xa6c18e4d558bc2 0x169457785a69aaf 0x9a41378d3895df)) (q (w 0x2abc01482e29ab3 0x34e41714d5b854e 0x357e014818f1abb 0x253a6b0cb3d0df9) (w 0x253e2388477071a 0x313461f8b610cb9 0x23dc1b9854896c3 0x12fc6a04d638a32))) (q (q (w 0x194c220867a9acb 0x341e0128d069acf 0x35a61c983910cfd 0x35ae153829b0cbd) (w 0x355a6b6c1930475 0x17944894d578262 0x83461f4d6f90a2 0x8342d14d7196c2)) (q (w 0xe742674d739a32 0x35de07d82e29aeb 0x33da6bcc19505c1 0x64469c4cf787f6) (w 0x1a226bdc2e305ca 0x19fa510c4b11442 0x35f62b68b7796ee 0xb626bfc0fd05c9)))) (q (q (q (w 0xb5a06fc2f501be 0x10fc4df4d81851e 0x7ba6c1cb750cbe 0x361610485e70b26) (w 0x361e0318067128d 0x2f026c4c18905c9 0x14043f24d8b83ae 0x183c2e783f49b1b)) (q (w 0x5fc3d64d8f8c12 0x325c3064d918fce 0x364e32983610b9e 0x181634886050cf1) (w 0x21bc6cac1190f25 0x18141a94d9782aa 0xd4c135890715f6 0x2bee32486788c0b))) (q (q (w 0x3652521ca430abd 0x177c55f4d95824e 0x245e2ee89169b33 0x1e926ccc5611b31) (w 0x36c3bc4d9b8bc2 0x72c3da477981d6 0x2e4c3b94d9d8f52 0x36865c987829b3f)) (q (w 0x1eba6d1c11b0f15 0x1de63bc877101ba 0x1ebe0bf80db0ef9 0x36c6d2c08302ad) (w 0x162a6d3c7730eb2 0x204a6d4c5ab073a 0x21ba6d5c7b902fe 0x253c2644dad8106)))))) (q (q (q (q (q (w 0x36be28084190872 0x36c61c783951055 0x36ce1c583911055 0x25cc415853119a5) (w 0x251c6d883611686 0x106428084c90872 0x36de07582d89b6b 0x88c10f804b17c1)) (q (w 0x36ee0d9823a9b73 0x21e4294863312c5 0xbfc43349638cde 0x36fe124834e9b7b) (w 0xb6a6e0c2ef0699 0x13c0e94dc3851a 0x176a0e9c313062a 0xafc0b54dc587b6))) (q (q (w 0x3dc0044dc7834e 0x2143554dc981e6 0x2fee2028bfa9b97 0x1f6a561c6331585) (w 0x20323aac9410eaa 0x88c43887b502fe 0x37362d68cbc9283 0x18ba6e7c1dd10c9)) (q (w 0x2fc2384dd1854e 0x37560ca8ca09ba7 0x5526ebc18b0471 0x92410f4dd98106) (w 0x377626e86fa9bb7 0x2a7a50cc33b1431 0x23443a4a9f87c2 0x1d226efccd70472)))) (q (q (q (w 0x97c0b94de1967a 0x137437e4de384b2 0x37843214de589c2 0xeb42d44de1857e) (w 0x37762708ddc9bcf 0x37a60cc80f505c9 0xd826f5c61319b1 0x440c3497592ea)) (q (w 0x339a0c3c21f0442 0x540c24ce7825a 0xbcc17586ae9bdb 0x37c61d680089bdf) (w 0x226f9c1e3063d 0x1b340c34df5825a 0xbf452341878d4e 0x37e60f382369bef))) (q (q (w 0x1ab46f24dfb9226 0x121c2458a469bfb 0x37be6f786fc9bff 0x2a6e1a68a9b0a0d) (w 0x19e2700c1230d3d 0x1b0c2de4e038ac2 0x32b410488f28b7b 0x381612d81728d87)) (q (w 0xe9c2d24e0784c2 0xe3c3034e098b8a 0x283c2104e0b8af2 0x6cc0d04e0d8c62) (w 0x2486490875e9c1f 0x2efa708c07d0471 0xe0c5964e139946 0x38561f589b6965b))))) (q (q (q (q (w 0xfac70bc4e50a11 0x386e073869e9c33 0x282270ec3830de5 0x24ec2584a09866e) (w 0x1a545348a5c9c3f 0xf846b04e218ba2 0x2eee0128bba9c47 0x191a712c4d90239)) (q (w 0x1b343534647885e 0x15b4567867e8d9b 0x2a8a714c5cf1c4f 0xfac2fc4aa38c66) (w 0x38b632486929c57 0x2952717c3eb0a11 0x18cc5624e318492 0xe042af4e338d12))) (q (q (w 0x55a71ac5290a5a 0x5dc16a4e3785a2 0xa3418c4e3985e6 0x54416d4e3b823e) (w 0x5dc47c4e3d844a 0x48c19a8e3d02fa 0x305471d83190626 0x380608f8e009c77)) (q (w 0x38470d4e3f8d4e 0x1cdc28a8e349c37 0x72c1894e418e5e 0x187432386209c87) (w 0x39163a485110c8f 0x391e35386af0d92 0x24d62ef89831269 0x5ac28886390c39)))) (q (q (q (w 0x22a434949838e5a 0x372e0438dca9c93 0x12d2725c0c70559 0x372c3964e4d809a) (w 0x1cbc722472d8a26 0x17dc1c2855c9c8b 0x15760fd82010bf2 0x170c727c5dd0c19)) (q (w 0x394e6e5816a9ca3 0x3956639851d0a8d 0x395e26b81271441 0x2e8a72cc517188d) (w 0x228472b4e5b9bba 0x15b40b94e57824e 0x397e0ed85a49cbb 0x124636387230921))) (q (q (w 0x1c8e102820d0b49 0x183430785d3158d 0x32de1f78cb6958f 0x9b40b94e61958e) (w 0x2c459f4e6384e6 0x20ca59fc3170626 0xa240e94e6581aa 0x2f4a0e9c6d9167a)) (q (w 0x2fa41708cd71922 0x9b40b346d9832a 0x326c16389e89923 0x325666b8c949ccf) (w 0x325a734c50f0c41 0x3c40044e6b94d2 0x38b41ca8a5c9cdb 0x19ea737c84515f6))))))))) (q (q (q (q (q (q (q (q (w 0x2b7c32a8577072a 0x5c432a8c4c95bf 0x29d614f8a749ce3 0x1912739c1750a55) (w 0x191633786730866 0x170252fca5f0b81 0x127c33f4e75877a 0x1cdc71a4e778ace)) (q (w 0x2e8a73dc6af1cf3 0xaa45834e7d9b96 0x153c2428ca4960f 0x39fe0c48cd8890b) (w 0x3362740c65519b1 0x164454c4e8382ea 0x1843914e858ca6 0x2c9e59386089d0f))) (q (q (w 0x36da14cc9870531 0x1f543d8898785e2 0x1f844c387ba9d13 0x20224c3ce8909ae) (w 0x21e2744c82909ae 0x8e40ba83210506 0x3a2e3f787ad0fa2 0x141a746c01f0221)) (q (w 0x20224c3c175130e 0x4d44c388291362 0xd3a4c3c2391d16 0xa0c16d4e8b84aa) (w 0xc82748c1751d1f 0x3ac7488e93878e 0x113411c89871156 0x1134281498782ca)))) (q (q (q (w 0x3a5e4da87ac9d2b 0x12043f74e9980fa 0x261e74c89869d37 0x1eb43e882471229) (w 0x261e4c387a50fde 0x8f43d689150fa1 0x8724c3c9870fde 0xc8c17281c102ea)) (q (w 0x5540ab811301aa 0x3a763d28247043b 0x32540c988b90645 0x3a7674e813511ca) (w 0x8e411b81931171 0x3a7403e8c2b0f4a 0x3a763e888e51d2a 0x2a5274fc1931929))) (q (q (w 0x3a8e0048ea183c6 0x3a8a752c0f50011 0x872751c85f11ca 0xc8a753c7a5047a) (w 0x20c7534ea9840a 0x261c74e8ea30f4a 0x53a4c3c75d02ca 0x141a74ec323040e)) (q (w 0x12044d84ea39d36 0x12041788b8a9d4f 0x3ab646282d69d57 0x293c2408b8b01d6) (w 0x120475589ab0f12 0x26ac4144b8b8fe2 0x3a444d482389d57 0x5ca4d4c25f0642))))) (q (q (q (q (w 0x2e2c3f74e9198b2 0x26aa757c98702b2 0x1f7c3c68eb18902 0x1aec0954eb38fc2) (w 0x2c44d886bb8d4a 0x55c0a9817d010a 0x3ac4d58db705ae 0x3ad624087ad05e2)) (q (w 0x261c0ac8eaf1d65 0x3ade69c831e9d5f 0x8ec11b818904b2 0x239400481e30116) (w 0x1aac5d14eb990be 0x30b62408c2c9d77 0x1fc275ec2090645 0x2e6c3724c2d985a))) (q (q (w 0x23541a68243047e 0x3ae43d282cb020a 0x20a43ce834109ca 0x3abc7598159185a) (w 0x5ca372c98702b2 0x1afc39049879d3a 0x1afe05984110256 0x1e92616cddd02d5)) (q (w 0x5d410c8eaf8472 0xa6275cc23d00fa 0x108c26642998162 0x1e940f287e89d7f) (w 0x13342814ec19856 0x19ec5bd849d0846 0xa8c16382a1029e 0x16b46714ec3819a)))) (q (q (q (w 0x1d84303880507d6 0x1e426683db07aa 0x43c313814f16f6 0x337c33c867f16ea) (w 0x30ac76087a503c6 0xc8c0ac89b500fa 0x5fc3d243d582e6 0x27442b68cdf1086)) (q (w 0x26dc23c82db0cfe 0xf544da807d1362 0xa0c372815902e6 0x1b942268ec301d6) (w 0x30ac0ab43d582b2 0xf540eb87a519c7 0xc8c0ac832101d6 0x1e940f28ce087ab))) (q (q (w 0x8f412a88ef0f6e 0x1b14373830306a2 0x3b0633181050346 0x1eb2761c2470441) (w 0x28fc3d243d587aa 0xd42762c23d048e 0x293c3d64ec784a2 0x1bb41a143d587aa)) (q (w 0xf561ea87f08687 0x1e9410ecc2b0439 0x2394004885f1d8a 0xb8a376c75d0636) (w 0x44c09886ed1476 0x3a7469c46ed82b2 0x42c08782e5036e 0x261a527c67b0cf2)))))) (q (q (q (q (q (w 0x1640a74987935e 0x33c4c380090646 0x239414d8a4f1ad6 0xf5437286ed0642) (w 0xf562e685a4819f 0x38ca376c3410f1d 0x15b459349878682 0x3a7601c8110949f)) (q (w 0x1a9a762c8b90f49 0x261c3c74ec985d2 0x3b2e272878e930f 0x33e37280cf130e) (w 0x3b361b085710cfd 0x1fc2767cc770a11 0x3b2c71940cf819e 0x9b61368e609da3))) (q (q (w 0x1eb2067c0cf0fa1 0x30ac74b4e6181d6 0x5ca76ac7a51da7 0x3b661638ed79a7e) (w 0x3b6e28384790cf6 0x11e434f80b308ad 0xb1c182867b0dc6 0x4411c88b10566)) (q (w 0x1f40248175034e 0x26d44e582db05ae 0x198c141834701d6 0x1eec2728eda9dbb) (w 0x3b5466a8edd0f12 0x3b560af815b020a 0x1fc276dc8ab0a0d 0x3a8c76ec78f09ca)))) (q (q (q (w 0x3b5676a815b1dbf 0x3b543d688391395 0x293e1388a4e9dab 0x1d72770c3990085) (w 0x15b469c4ee39272 0x3b9e33f8ee59806 0x5ca754cea906a5 0x6dc0048c9f993e)) (q (w 0x42c07a867f0cf6 0x3ba617182e1116a 0x141c77184791dcd 0x6dc1724ee78a12) (w 0x3b2c0af8ee69dd7 0x239477487f102b6 0x54a765c0cf1daa 0x3b2c76f4ee78236))) (q (q (w 0x2082067c0cf02b6 0x142428383eb0902 0x3b0e0418ec29d97 0x3ba60e081d70f4a) (w 0x19fa761c1c11d85 0x1f466f8eed93c6 0xcfc19d8ec09ddf 0x1522719ce33136a)) (q (w 0x3bbc7194ec18ad2 0xa8c0b98ec30f4a 0x111c5684e339dd2 0x134471989e30cf6) (w 0x38ce0438b9e95a3 0x1f443f88ad10eb9 0x33c0b281490646 0x3b0e17887ee95a3))))) (q (q (q (q (w 0x113476d87d113ae 0x2b44067828309a2 0x3ac17882d695a3 0x3b6e3f087bb1052) (w 0x13440ac89870fa1 0x261e3f880cf15a2 0xcc0888a271925 0xb141508b850012)) (q (w 0xd0475584791d22 0x12ec5c5879d1352 0x2b440ac8eb309f6 0x33c14189871db6) (w 0x3ad43f749a981d6 0x3acc18389a90f4a 0x261c76d8ad102b2 0x2e2c75949a98506))) (q (q (w 0x289c4d487b8944f 0x261e5688159130e 0xc824d4c1490641 0x26a427d8a278976) (w 0x261e067898715a3 0x2b125c5c4471ad5 0x261c562cb8b09a2 0x33c56886e5019e)) (q (w 0xb946bd89e68dcb 0x19e4085849f1dca 0x3aa45c58edf0cf6 0x33c0ad84fb0976) (w 0x12ec19086e51daa 0x33c372815b09f6 0x1b9626b87e4819f 0x19e422083950945)))) (q (q (q (w 0x135c34449878cf6 0x75c12c823695a3 0x3ace17787ac9d57 0x1dc275ac08b046d) (w 0x1dd25c3c905170e 0x8e2482c905128a 0x1e24a2c25f0312 0x3240f7814f0b92)) (q (w 0x1a541578209000e 0x2fc08840799c5a 0x211432982af11b6 0x5cc5b580390cf6) (w 0x45c37e4ed596d6 0x3b9622884b09db7 0x2974774caa906c1 0x3bc60d98abe9ddf))) (q (q (w 0x214779ce1b1165 0x12cc5e1842b0772 0x142428383830962 0x3bd608d84d902a6) (w 0x10ac1dc808719e1 0x12c42598bc30816 0x136428485070706 0x3bde3fd8cf18236)) (q (w 0xbf417c833d02d5 0x3be61248867069e 0x1b1c77c871507d9 0x18cc33683850df6) (w 0x134426f84e30d26 0x1e5a77cc5070a16 0x55a77dc81919e2 0x3bf634d89151d72))))))) (q (q (q (q (q (q (w 0x3b962838ee502a5 0x141c0a984a908ad 0x2b9403c83208953 0x5945d284f1026a) (w 0x127c4548e2c80f3 0xc8a780c8451dff 0x3c0e10486930976 0x19247818eff1da9)) (q (w 0x8245744eff82b2 0x7bc5e04ae982e2 0x19541578f03800e 0x3b52574cae9189a) (w 0x173c2e88f05959e 0x33c0ac8eff15d2 0x17247824ae98d36 0x140c0ac8ae90b96))) (q (q (w 0x2ba634d80cf089a 0x81c01d8ab50145 0xc8c26888a9040a 0xe9c7814eff8d2a) (w 0x127c56788a9099a 0x31c04a8eff1daa 0xabc0028007026e 0x5645748cb11632)) (q (w 0x33c226850300f2 0x1d3418f4ae98d36 0x28a76acd350e9b 0x228c01186030376) (w 0x2b3c01c8e9d0cfe 0x1a4c0b9865301a6 0x12ec09b8d2915ca 0x11342818321116e)))) (q (q (q (w 0x56476a85c91a6a 0x33c226850300f2 0x1a5203ccae90d36 0x9cc30448a3944e) (w 0x228a513c69b0ada 0x11342818ae900f2 0x142a03cc69b019e 0x3b8c2844ae99dc6)) (q (w 0x3b5626885089a53 0x39ac5634eff8d2a 0xc8c58d82050ca6 0x289a563c69b1d7a) (w 0x12ec6984a279c52 0xbc43ab4ac7958e 0x16640f74e298ed6 0x1bc475e84cd00ce))) (q (q (w 0x4d434983210d2a 0xb62735cba509e2 0x1fbc07582f11dfa 0x24ac2834efd8f5a) (w 0x183a781c6711257 0x3bf43e84f058ade 0x29ea03cc0791dfb 0x13342ccc0670b32)) (q (w 0x1a4c7168695125e 0x29ee5d284f1026a 0x16ac33f854d0bed 0x2409c84cc9e0f) (w 0xf3414d8173031e 0xb9445484230baa 0x127c24e8acf05c6 0x9247808f070216))))) (q (q (q (q (w 0x1d3224ec8e5089a 0x2b1c2e18f019a72 0x1e9424e87eb144e 0x3d40ee8bd2893b) (w 0xec2b881111a72 0x34c56783610cfe 0x12ec27684470646 0x29ec34a86911146)) (q (w 0xee658844d11ca 0xea513c3ad0b49 0x29ec0b287d1093a 0x1134281807911ca) (w 0x3be201dc69b019e 0x1e943f7878f0902 0x2203cc0971cd6 0x1e4067449d940e))) (q (q (w 0x39ac0b287d10d36 0x3a5434d80cf0076 0x1e62408f028077 0x363453dc9b70fe1) (w 0x1f844db87d4958f 0x1eb477a878e9df3 0x34a77ac1591b1a 0x16a205bc0b70892)) (q (w 0x14043f14f078c4a 0x1db426b87609e13 0x3c3622488da9e17 0x3c3e3cc811b1009) (w 0x88a788c69f0e71 0x23be12388ef1c6e 0x1d7271bc37908e5 0x30ac3d687d111de)))) (q (q (q (w 0x3bd43f148ef8f4a 0x138c26f86fc9deb 0x1e9477a88ee89c7 0x3a340cf48ef8076) (w 0x1d74123821c9d1b 0x8763d288ef0fa2 0xb9201dc03b0fc5 0xbf450c4bc7978e)) (q (w 0x3c4e1a089089deb 0x33c43f682a71a5d 0x5643d28d8d0f1e 0xee10e88ef0076) (w 0x1f8a10ec1271dc9 0x1fc2477c7a51da6 0x54a768c8d31da2 0x1eb40758ed3984a))) (q (q (w 0xec3f188ef02b2 0x55c06a8bc691df 0x3c5601d87be9dcb 0x19fc33d856b1b25) (w 0xcbc3f84d938d36 0x91c3ae4f17869e 0x3b4278dcf171e33 0x3b463d28f1b02b2)) (q (w 0x1a4a78dcc2b1dc9 0x364c24f8d8f0cea 0x13c478d823d0f4e 0x1e94281869b02ca) (w 0x1e9e4778f151da2 0xc5a6c7c2bd0f1d 0x85c3c78c25065a 0x3b4661281549b27)))))) (q (q (q (q (q (w 0x1e9c0ac8d8f1b26 0x1e9e78a803b0f4a 0x33626c9c0831dc9 0xdf453c4f158322) (w 0x23bc78c8f1a94f3 0x1e43ce48ef8f4a 0x1e6469832d0692 0x3b4410b8c25062d)) (q (w 0x23bc0ac8d8f00f2 0xec3f187a50f7e 0xcac0b540798f4e 0x1e9e37d82f905fa) (w 0x1f42477c1b30c11 0x5d4172407980f2 0x3c664378d8c9b1f 0xc341104f1d9856))) (q (q (w 0x1e9478e87be9e3f 0x387278ec0790076 0x141c21a80a70786 0x50c0a288330a12) (w 0x36543c7832d09b2 0x140404380851b1a 0xec3d287bf1b2e 0x3c740ac80790a02)) (q (w 0x3ac3d8403b8fa2 0xf0452240798fe6 0x12ca053c6850d12 0x50e26a85090772) (w 0x4f20a2cd39138d 0x1e421e1c003000a 0xc8221ac7f31dee 0x7740b94a459a72)))) (q (q (q (w 0x2270ecaf70646 0x379277bc139026e 0xb1c0b94f1d9432 0xc002813e9e43) (w 0x3c9609387a89e47 0x211a793c4f5182d 0x4c470e4f2989aa 0xadc43c4f2b8012)) (q (w 0x1ae40774f2d8686 0x3cbe14f8d2e8d73 0x34aa798c2491229 0x38c0a94f33854a) (w 0x21c6e58b9f1e6b 0x127645b849c9e6f 0x2ed279ccd6b0cf5 0x17144fa4bb58d36))) (q (q (w 0x135c40a49f58d36 0x3cf615183209e77 0x3cfe3f485ad0fd5 0x19e2761cec30f59) (w 0x13c434a4f418ad2 0x135426986fc9e87 0x207426b88029e8b 0x18ac725862c9e8f)) (q (w 0x3d2e4cb83449e93 0x3b327a6c57106c1 0xfec2664f4f9656 0x3d4e1ff86f29ea3) (w 0x54435681430df9 0x27227aac085010e 0xa9c3de89c98396 0x189433c4f578506))))) (q (q (q (q (w 0x3d6e25c86949eb3 0x344e22b8d1308b1 0x1d1c37e855514dd 0x141c79b86ad09a6) (w 0x21468980e31362 0x141a537c481010e 0x29be2408a6f09aa 0x12d279bc4d90f19)) (q (w 0x5ca7aec1250742 0x3d860dd8f5f840a 0x8f40af8c2b10b5 0x30ac768485b86a6) (w 0xec0ad8ed182be 0x5fc67e4f638f4a 0x3d9e61588709ecb 0x3da61a9815f047a))) (q (q (w 0x1efa7b5c11902a9 0xec3d287e91ed2 0x7045b982209ed3 0x1e9442d803a9edb) (w 0x1204338485b9ed2 0x1f1c6d687649ed3 0x1f246a187cc9b5b 0x365c3df4f6f8f8a)) (q (w 0x3dce0b88c4c9ee3 0x20a43ce811911d9 0x72c40b4f758f9a 0x21bc3e74f778f92) (w 0x3e45428d2e9ef3 0x3dee1a9803a950b 0x1e946158ee50f49 0x3b960af8f7b047a)))) (q (q (q (w 0x1e3a7bdc0f90fc5 0x7041104f7d9786 0x1a440b989911eff 0x9ac615823d0b86) (w 0x3d8c0af835304e2 0x3e0601d885b0f4a 0x3632207c71b081d 0x140c615878f1786)) (q (w 0x56c7c080cf1e12 0x1e947b1815f0d36 0x13146a0471b8076 0x9ec54e81df0e46) (w 0x1a6c0ad835302be 0x1c6c7b1803b10b6 0x2b1e7718ac69a83 0x3c3c77f85ab0bf1))) (q (q (w 0x30ac7718ecf02aa 0x3c261a9823d02b6 0x12ec2628f070d25 0x1a6c1918aeb063e) (w 0x8f43d28c2b1efe 0x38643af4f0786a6 0x38663fc87910ffe 0x5bc34d8f07019e)) (q (w 0x57c784850102b6 0x1e947b1871b1a82 0x39b2067c03b10b6 0x88a38dc2e3140e) (w 0x3bdc190485b9856 0x3546714a07940e 0x3b940674d4185ca 0x6cc1a9403b8076)))))))) (q (q (q (q (q (q (q (w 0x200a736c2e5019f 0x22dc09e4dad9b5a 0x44c51d4ee58642 0x3c264c386929e0f) (w 0x2c0634d8b0113a1 0x12a624180dd0951 0xc8445b8d2105c5 0x3c3e1a981611ab2)) (q (w 0x3d8e1a9827502c1 0x3dfe3bb80dd1da5 0x281e1a98d59140d 0x5845038f7f0fc5) (w 0x3dfe28182130076 0x1ddc7c0c48f0fdd 0x1e3c4d08d8c9f07 0x84c01d8f831efe))) (q (q (w 0x1a442498bf69f0b 0x5cc32a867b0d26 0xd4c0b0826904de 0xec7bf8f850a02) (w 0x49c3e64bf78426 0x123c3e64f7f9012 0x3e1e0a486949f0b 0x3c6a7c4cf830a0d)) (q (w 0xd4c0ae8f1b847a 0x2fde3e88bf71f17 0x29b65c6820914d9 0x2e3628384d70fe1) (w 0x3e363c3848f1051 0x3e3e7c684d71f11 0x1dca7c8cc770a0d 0xec7c14f859f0a)))) (q (q (q (w 0x36343f14f938426 0x3e5e0ae87609f2b 0x3e66665850118c5 0x2e327cdc4e50f39) (w 0x84c01d8f8f9f1e 0x208c27287989f3b 0xec6678c2e9f3f 0x3e867ca844d0426)) (q (w 0xb8c06a88330f7d 0x3e4c33d8173058e 0x3e8462e850708f2 0xd4c7c5816104d2) (w 0x3e6262ec2130076 0xec23c867f1f3a 0x9c40dd8ae90426 0x317662e835304de))) (q (q (w 0x113428181351489 0x3e52522c26b1f2a 0x9ec75481351d2a 0x84c01d8161148a) (w 0x5745038f0e948b 0x3174109803b148a 0x5747874a0786a6 0xec50384a71e36)) (q (w 0x281e1a98c5d0426 0x29163c384830ffd 0x142a74acf9b1051 0x3e3c109803b1f32) (w 0x2ddc109803b1dc6 0x9c40d981bb155e 0x281c0b7835304de 0x2abc5bb4a0798ba))))) (q (q (q (q (w 0x31760b781b30376 0x1fc2787cc771f11 0x3cfc3454f1b9e7e 0x347c3444f938fe2) (w 0x1f427cdc7ff0ffa 0x5ca503cbf7140e 0x30aa5fbcc8113a6 0x13444a94f9d82ba)) (q (w 0x15c42514fa18a0e 0x3e8e57d884516be 0x3e9608080bd1461 0x3e9e1538d5b05c6) (w 0x3ea632489871c59 0x2ba47d5c15d1da5 0x281c2418fa09f5b 0x3e8625487e5068e))) (q (q (w 0xf941df843716ad 0x142c283854f107e 0x196e0b8865a96af 0x34462ee85c31a21) (w 0x3d8a7d7cd59138d 0x5cc6968cab0292 0x181432d8d390642 0xc842748b6e9ec7)) (q (w 0x13a609a84f11972 0xa7c5b7cc0302e5 0x2f627d8ca11138e 0x44c0a4813b1476) (w 0x27ca7d9c4cf098e 0x3ecc1d6800901fa 0xb45ec4fb38832 0x18c27dac2e508ee)))) (q (q (q (w 0x3d627dbc2e10a76 0x14cc4154fb98a5e 0x14fc23b4fbb8cfe 0x11942a34fbd85ca) (w 0x3eec33a82dd1f7f 0x10647db8fb91a92 0x3f061e384ce9f77 0x2ba40ae844109fd)) (q (w 0x14e44ba4fc388f2 0x26147e1882b06de 0x2f4c7e083a900ca 0x28cc7de80d51f6e) (w 0x1a742f487e30832 0x25d61a38a070426 0x1f8a7e1cb5f13e1 0x27544e382a91f66))) (q (q (w 0x281c7d08fb112ea 0x1f8a4bac213068e 0x37c47e04fb19f42 0x3ed406a80fd01f6) (w 0x3e227d9c41913aa 0x1942648fc589a2 0x3547dd8fc117a6 0x17a45198fbd1f6e)) (q (w 0x3ecc20c82130d3a 0x241c7d88347140e 0x5824bac10512ea 0x15da7d8c35304de) (w 0x3f0633d8679092e 0x1efc7e3c8330fc9 0x2ba40ae8f909f93 0x30f42bb867f08f2)))))) (q (q (q (q (q (w 0x84c4e38fc1199a 0xd1c50389d50bba 0x169c10683529f83 0x3f2e004817303c2) (w 0x3f361a9820b029d 0x5827e7c26906a5 0x3f3c27b8fd19f9a 0x11d4252835b02e6)) (q (w 0x3c8c07e82e5005a 0x5cc7e68f0e9fa7 0x3f2c1d58cc309ee 0x18a40688fd30012) (w 0x275410989c7053e 0xd1c503869d1f82 0x552661c415083a 0x4146614fcb9856))) (q (q (w 0x330e4ba8fa10fc6 0x3f367c2883318c5 0x3f4e787815d15d2 0xd1c5038fb501aa) (w 0x17744ea8fc11986 0x3e844ba87e3020a 0x330e1a38a070d3a 0x2fde34e8c0317ed)) (q (w 0x28747e0c5350cfd 0xb927eac2e305c2 0x19ec33c845f0a6a 0x2fdc2f48fd5199a) (w 0x14cc2374fd58d3a 0x19d47df45338cfe 0xb747dc862b0a66 0x2fdc2f48fbd1f6e)))) (q (q (q (w 0x30ca5fbc69d1faa 0x3e3e7c7880b18c6 0x3e3a7bccf791015 0x1f8c6618bf7020a) (w 0x281c10989751f42 0x5745744bf7868e 0x3f4c4e88fb108f2 0x3541a38a071422)) (q (w 0x18c2661c19105ca 0x11e422f8ae91902 0x1a740b682e1115e 0x19ea22fc347140e) (w 0x6fa457cccd143a 0x11e457482710ada 0x30f41bc804108de 0x3f422f82dd115e))) (q (q (w 0x19e222fc347140e 0x3ed40db88af999a 0x57422f82e305ca 0x330c1a38a071f62) (w 0x4143f18bf71f1e 0x202a22fc9751f42 0x31824bac7cf024e 0x13da5fbcf851326)) (q (w 0xd7c2524cc387a2 0x275469b83529f63 0x2407e87e29a6f 0x5cc6e78321017a) (w 0x373e1538d371a5a 0x373c7dbc2a705c5 0x3e9c20c8a1c9b9f 0xb8c28c867f12f2))))) (q (q (q (q (w 0xb840c881b71a66 0xa9c69b8d2d1b9e 0xd1c503821308be 0x206a22fcfa1020a) (w 0x281c5084d339eea 0x3eac6714d37868e 0x2dda7bac0d51b9f 0x9d442d4fa79a2e)) (q (w 0x216e0ba8353047a 0x216c73385350d39 0x281c17182e51f4e 0x8f4111485b868e) (w 0x30ac172817506a6 0x9d41a94e679eea 0x20a4504879c9f57 0x3f3c0b94a098f9a))) (q (q (w 0x208c4bf881e9f73 0x30bc2478e949f7f 0x3dd442d815d1f12 0x216e733845f020a) (w 0x399e3e781cb1039 0xf841f284890df9 0x89402781549eeb 0xb45f94fcf810a)) (q (w 0x3c527e9c9cf05ca 0x300c0a24f1582de 0x19c27eac213028b 0x34dc7ea4fd798f2) (w 0xa6c6964fd590b6 0x3f666ac83529a5b 0x1a74696853516ed 0x22d40b94fdb93aa)))) (q (q (q (w 0x84c6968fdd9fb2 0x216c4ea8fd515d2 0x20827efc347140e 0x3f641704fbf9f7e) (w 0x84c7ec89c69fc3 0x3f547ef885b15d2 0xd741ca8ad49fbf 0x271c14d8b770aee)) (q (w 0x1d9c63f883e95ab 0x35f27f1c76b1086 0x9bc1a94d7d82de 0x3f7c4838ae91fcb) (w 0x10fc2998cce9fbf 0x84c34e8d2d0cbe 0xd1c50389d50cf6 0x117c0828f8308f2))) (q (q (w 0x3e02299cfdf10b6 0x84c7ea853315aa 0x14ce7ef885b08be 0x216e23c89d10fdd) (w 0x10fc23c8cd3199d 0x281c33f867b0cbe 0x3e040b78479068e 0x3f7c247853310b6)) (q (w 0x2dba21fc10508be 0x281c34e8c8114ea 0xac222fc907068e 0x197e05f85339252) (w 0x197c1098907138d 0x241c0cf465f89a2 0xb9449482b1000a 0x141c268865f05c6))))))) (q (q (q (q (q (q (w 0x10fc22f82131a6e 0x197c4838f628cbf 0x10fc082821308be 0x117c3028f8288bf) (w 0x287222fc43f020a 0x3ea4172862b1f76 0x2bec42285350a5e 0x3b9c3c7452f8c92)) (q (w 0x3547d6465f8fca 0x12941ad8c1090b7 0x11d47de8a71199a 0xb9429f853b0fc6) (w 0x1a74297885b05c6 0x14be1a38a0713aa 0x14ee3df81270fc9 0x14ba29fc4d90f1d))) (q (q (w 0x10fc22f8fa1020a 0x1a747d985e88a5f 0x1f8c574815d0cbe 0x3541a38a070426) (w 0x2dc65b88c4c8cbf 0x14bc22f8fa10cbd 0x2cc406781728cbf 0x17a43f18fb5199a)) (q (w 0x1a7422f8fa10426 0x14bc21f8347140e 0x197c171829f05ca 0x11dc1c684a48a5f) (w 0x153c339438d88e2 0x11e44228f828cbf 0x14be21f81050a5e 0x19fc33d85351d01)))) (q (q (q (w 0x304622f885a9663 0x1a747de8535115d 0x3e841a38a070fc6 0x22be60882e505c6) (w 0x3f4234cc1710d31 0xac40b98fb90186 0x110c22284410d32 0x2754238838d06be)) (q (w 0xd4a34cc2e31e2a 0x1a646668d3796e2 0x14bc08282e3115e 0x10fc4ea87e31822) (w 0x3e8422f8347140e 0x11e4598869c8d33 0x281c34c81051f06 0x1a66297843f068e))) (q (q (w 0x3ed44e789a50a65 0xd1c503885b05c6 0x1415845338fc6 0x33640db819f138e) (w 0x3e0c33f867b0caa 0x414109853308f2 0x14bc22f843f1f42 0x269434a452f8d32)) (q (w 0xd1c503869d1b0a 0x2194153832100c6 0x273c6ad80088a67 0x18c2f4859b12f2) (w 0x1a6643282a70642 0x332c5a48acb0011 0x36142998b1908f2 0x1a7408282130d32))))) (q (q (q (q (w 0xc840318347140e 0x14bc22f8865054e 0x9bc7ee4533887e 0x281c4ea8d2d15d2) (w 0x1a661a98213068e 0xc8a42dcd7106a5 0x584102820d1f0e 0x14d41708fe11a72)) (q (w 0x216c1a989d10cfe 0x1a74696869908f2 0xd1c503821313aa 0x2ba41378fae8a6b) (w 0x1a6629a821306a6 0x58457181491539 0x6ec4e38d591a72 0x34e242dc3530cfe))) (q (q (w 0xd4c17182e50366 0x17a442d8f82915f 0x14d434c84790d3a 0x4141a38a070426) (w 0x14cc21f852f08be 0x117e2b288f2887f 0x512297c16d04e2 0x11944b745339afa)) (q (w 0x83413d44658056 0x1e2c08d87c28a6b 0x19fc0858fa68d33 0x3c44bd485b8ac2) (w 0x3a54717876a92df 0x10fc3bb497b9042 0x30464f48cd89663 0xb9420a81b51509)))) (q (q (q (w 0x267a66cc0f908e2 0x1b9c36283590b72 0x19cc31f86410602 0xc062a78a9f107e) (w 0x1d943b385ad1949 0x34f460c43598eda 0x31f231fc81f102e 0x2b6444846e78b5a)) (q (w 0x31f624d8ad981f2 0xa5e14b8dcb0dbd 0x34b65988f8b1da1 0x36164c988330f25) (w 0x3c02740c50f12b1 0x64415389d5116a 0x3546d24ed1955e 0x216c0af8d7b0ed6))) (q (q (w 0x216e1098ed11806 0x84c7ed8fe11a81 0x35061a38a071a5a 0x25ea6bdc5ad0d09) (w 0x216c6a0815b02be 0x281c6968b311da2 0x1fba42dc213068e 0xb8c0db810b0cfe)) (q (w 0x84c1538aaf1642 0x25ee6968b3110b6 0x14cc56a8c5d06a5 0x25ec3f78d2d0426) (w 0x102435d453390b6 0xb9444287e28d77 0x30bc23c84811ef6 0x281c2998b3102b6)))))) (q (q (q (q (q (w 0x44c7e5485b868e 0xa6c0b98a9d1fb2 0x34b442d8213138e 0x20c1ac8762910b) (w 0x814191811302aa 0x5cc1a98fd9047a 0x271c14d8b6f110a 0x14cc42d8d2d0426)) (q (w 0x12047bd8e6c90b7 0x14cc598815b185e 0xfac7cf453390b6 0x216e283850b1fc6) (w 0x198c42d84811c31 0x2216421894890b7 0x284429a8ee31dfd 0xd4c1a38a070426))) (q (q (w 0x3a34172497b8a66 0x141c0a9847901aa 0x3c3419184d10226 0x22d410286950d22) (w 0x25ec0a2827b0a6a 0x2cc40ad83530426 0xc8a13dcd2d0a66 0x35c42c988b5878e)) (q (w 0x354085867f187e 0x5b40b7869d115e 0x2cc40d98aaf0376 0x9ec1388347140e) (w 0x9ee2998d2d06a6 0x14ce3b58e2b1041 0x9ec457c15f0eed 0x120c3fc427b887e)))) (q (q (q (w 0x250c402443f8f02 0x1db4435882292f7 0x1dbc241879095ab 0x2dbe31a883e9663) (w 0x349262ecd9f0f99 0x83c6e24d25837a 0x2de16480b69a5b 0x1d526a0c5011a95)) (q (w 0x177c4d147558426 0x31d60988c749347 0x3a7a536c5e314d9 0x15a45804d4b8d36) (w 0x367e302865a9603 0x1b6241bc0bf106d 0x1a6c64a46d98bce 0x35f63028d7c992b))) (q (q (w 0xc8a0b4c1690ab9 0x1814527455d9aca 0xfe61ae83f8949f 0x1fac3f38c79107d) (w 0x208431f880e9acb 0x37161f58fe28c7f 0x108c21e835f1555 0x16b43b24aab8766)) (q (w 0x38662fd85f707d6 0x2f4652b802717a1 0x1d4e3b084d90ea5 0x7ba715c20902e5) (w 0x30ec4a74e6d840a 0x3a3630c858c9877 0x132426382a9195d 0x25fc6874e9f8c62))))) (q (q (q (q (w 0x20c5e14ed18ce6 0x3bfe1fd8cb89dcf 0x373443e887b18d5 0x9743d2487b8b5a) (w 0x22f243ec27b06a6 0x2245ec1890bca 0x3b2c3b54c6b854a 0x31dc42d8f018ffa)) (q (w 0x21ac4024f6384c6 0x141c56a89b11e16 0x98c7b1815b1996 0x2b5613d87a506a6) (w 0x37143fc89530f01 0x332c283850b09a2 0x56c42d495384c6 0xd4c1318ad512a6))) (q (q (w 0x332242dc27b0f4a 0x3c0474a886b02b6 0x216c3fe88210ed6 0x9ec3d2835304c6) (w 0x6542f38d0c90b7 0x21f428e885b12a7 0x3ada42dc27b0f4a 0x12043e0487d83ca)) (q (w 0x1e9462d885a8f83 0x45a8485b84f6 0x19cc7688d1a95ab 0x9ec62d87a496a3) (w 0x37163a0866e9993 0x1e9274ac6d90f49 0x3b4613d8eb797ce 0x17942d1485b90b6)))) (q (q (q (w 0x2d465a88fbe9e03 0x216c3d28cdb1161 0x5743ca485b84f6 0x336e28589ab1086) (w 0x1e2a42dc85b06a5 0x2052785c7cf1356 0x12043ff4cdb99b6 0x3e065ab88149ec7)) (q (w 0x1c027c5c27b0f49 0x227cfc5290032 0xf1c18e4fa19abe 0xb8c17080d5044e) (w 0xd4c458829b063b 0x123c3bb4fa79f16 0x20b466d4b5196a2 0x336c2a78e1899b7))) (q (q (w 0x4431b870099b7 0x273429485af07d2 0x32942fd81570c3a 0x2054687876d0a1e) (w 0x35466d8827103a 0x33f21f4c63f089a 0x209c40e88151a1e 0x386611782e49a1f)) (q (w 0x8f442d828307d2 0x1c141b543e984c6 0x2045cc85290702 0x1d9c3e4850f198e) (w 0x55c40f8817101e 0x336c6874fa982a6 0xb8406a81751f52 0x98c22683e905c6)))))))))) (q (q (q (q (q (q (w 0x3e9c42d823d1f16 0x3e470c43e98fde 0x216c1a98f8b07d2 0x5e60bc884687d3) (w 0x336e2d68b731949 0x2f7c1718e651015 0x1f3c28c88b1053e 0x39944014d0f86a6)) (q (w 0x22c414f8bdf05c6 0x336c1a987c70a32 0x216c13d87a51a1e 0x2da266dc3e91f4e) (w 0x21ee0e5887b066a 0x2f7c1718e651001 0x21ec3d288b1053e 0x20341a98613047a))) (q (q (w 0x216c66d88150f8a 0x21ee1f48fa70a32 0x2f7c1718e651009 0x1f2428c88b1053e) (w 0x216c43d83531f16 0x1d4243dc3e91f4e 0x136a5b4c48f07d6 0xcdc5c786871aa2)) (q (w 0x2dcc29944db8f3a 0x14ce41085ad02ba 0x136a5b9c523043d 0x16b43e6885b0a66) (w 0x21ec41488211036 0xfa67d3851907d2 0x1d0226dc16f1cfd 0x33241f44533948e)))) (q (q (q (w 0x216e4638f8a87d3 0x11e452843e987d2 0x1f3c7b5879e90f7 0x1e2c773875894a3) (w 0x25cc4f847598f86 0xfa25c7c4191d3e 0x3c1c16f43e99da2 0x34e46b8832111c6)) (q (w 0xfa47c5825d04ae 0x97445e48e386a6 0x3e2c47189fd10fa 0x8c4170487d87d2) (w 0x21f434e82a710ca 0x271a118cf8b1182 0x328c11a487d945e 0x238e6658ae8917b))) (q (q (w 0x3e2c471826306a5 0x120449087f493fb 0x138c03f86ac9243 0x3b2c0aa80e901c6) (w 0x1dac23f81191326 0x138e3fe87cd0f3a 0x138c24089210ff1 0x56c5748353047a)) (q (w 0x138e11889fd02be 0xdaa3fec3e3108d 0x12043fc492194b6 0x22c41a947f99042) (w 0x1f063e087cc93fb 0x2ba2517ccd502e5 0x296e7c5835304c6 0x11c414183fb0c41))))) (q (q (q (q (w 0x328e28780f91a5e 0x1f2c3e287c70ee6 0x143c06a8a7e9993 0x31843c1877f1326) (w 0x5d446c4a7f88f2 0x336e23a82e506c6 0xeec3804d0f81f2 0x14a45b480190a12)) (q (w 0x29fc287815d0a4e 0x153c68787830efe 0x121c2478479089a 0x1bc462647018916) (w 0x3e4697847119aa 0x123c6648701105a 0x138c62d8a5b08f2 0x1c0611883e91f16))) (q (q (w 0x256608984f112b1 0xd8c31089570a59 0x29fe238847507f6 0x54c5fb895918c5) (w 0x29fc06a80f91066 0x209440d87cd0a1e 0x316c11887011026 0x11e41f48f8b09c6)) (q (w 0x343c7c1423194b6 0x3364517470188f2 0x209623c882d02b6 0x29d441287010fdd) (w 0x138c62d85190462 0x8c652d83e91f16 0x331c0b98a75103d 0xb941b181750312)))) (q (q (q (w 0x20c407c847519aa 0x11e428c880f102e 0x138c62d8a5b0462 0x216c76883e91f16) (w 0xfa61528d768463 0xd662a7891f06b1 0xd6440a88851019 0x138e0ad877c86b3)) (q (w 0x37e2380c2a91aed 0x110c1c648258116 0x2d2415480fb0c5e 0x3ec45d485b883a) (w 0x28c0358162910b 0x247e0da819e9177 0x25663f08b6f0fb9 0x1f6a52dcc39043d))) (q (q (w 0x1e0a4acc7d712b2 0x1e043c3877d16de 0x2da64ac8a7585fe 0x25646658a7516a1) (w 0x33d24acc2311996 0xa9c4b4851915ee 0x25647d28fb694eb 0x2dbe1978b9692b3)) (q (w 0x1f443df87f10eee 0x256611889591873 0x37da5b4cb6916a1 0x36fc5a887170576) (w 0x20bc3c187750c6a 0x121c2458f8d1062 0x8c43d28b69091e 0x1dfc2d6874098c7)))))) (q (q (q (q (w 0x123c2438f8d1062 0x2d445b4866b0cd2 0x1d0462d8c628e83 0xf1c53a47418462) (w 0x216c17180d50012 0x1d064ac8741054e 0x1d063a082311871 0x377450c8ba3069d)) (q (w 0x155442dc5071bca 0x11c455282e292b3 0x1f4c31a8aa581f2 0x17da5a8c7e10fba) (w 0xf8433582fd19f2 0x36fc43988670576 0x11e45a8824916d3 0x1e9424584870902))) (q (q (w 0x318e50c86fc9873 0x2d46240847916a1 0x1fe261cc2311871 0x30e469e881f154a) (w 0x2a966b284790e82 0x153c31a85ad1b89 0x1f5c3f087dd0fb2 0x20446b08ca49873)) (q (w 0x199431a86e7153e 0x1c5a373c48b090e 0x1fdc2a787178b5a 0x1c5c40c4cc98fea) (w 0xa0c69747179a36 0x11c41fd87170c3e 0x2c4c3738cc901f2 0x2072373c48108f2)))) (q (q (q (w 0x20544138f631946 0x8c462d8c390dce 0x2bca373c48708f2 0x3e4238881707f6) (w 0x34f440f87f918b6 0x11e455286e7101e 0x3e42373c7411aca 0x2453a81310272)) (q (w 0x3edc4728f7b0902 0x2da238bc7410dce 0x1fe6124848b090e 0x18d41a6832f0f95) (w 0x329c3e2481f8cd2 0x141c7c08e310d06 0x8c43e886131b7e 0x1a0e38b86e70f4a))) (w 0x197c2d681ab1949 0x1f5c3f087d90602 0x603 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(29,14966702233),(30,954875282531164297),(60,981902378725490711),(72,11678122127),(73,9335146994218279608473),(83,309520072802661997625461055560),(91,134700644655253),(103,12953395367),(111,544983387358937113),(139,224852074258438),(142,414381199000559645),(157,102265051635847),(161,6107537434),(162,72846267003352858871840936),(180,13282196227155414196269),(181,222104838832168),(188,255041038339229630809367740455),(189,544992186337779753),(195,252556090431459955862663413800),(205,71939609680754869359984774),(212,108807751488354105707528262),(232,17531121683048928624328710),(233,67959114041414731755368597689827967020),(254,1866202061346350925282251137851418),(257,4612231004014911168541),(270,50583642497083),(278,100067437764751),(279,122057670385831),(280,136354341593271),(310,9187564047073665196177),(315,7084346957107501006992),(317,12953509935),(318,1080969475564880016),(319,8634112159971199967296),(331,34456378341592113434738703),(332,34456525915544701768908806),(348,112434676557185976996888658),(350,35738087718941),(384,41875428520582555462586575688026210328),(398,842273747579052207),(417,37478951172067865624117276),(421,562985691509096496),(428,623994323983120669882964647984),(442,9187577560622870315190),(454,74961592138866218084008086),(473,8634076146023963771018),(477,58830449516621),(481,119857237680263),(483,1269782),(490,8781708637711677890730),(492,8154384215269987958920),(500,118210050842771),(507,16107839632),(508,14295900304),(510,27506272503542194532073478),(515,72846562218775742375272473),(519,14352080346988189212690),(538,8929206034052403609647),(540,999919527894032538),(543,1080981568514555993),(559,623994626362167588360891498665),(562,14564253847),(574,36573289955642605348159528),(578,36574286196933771584348221),(584,36271058496239748084465688),(586,139103993290957),(590,102816619577490),(596,6107619353),(609,1085496717980573866),(621,1089973376687399081),(625,1035934027704221720),(628,76473487314676498885468317),(637,138553297944732),(638,8966117539351138853014),(663,76171219038350535688724649),(665,20771540473459218341595872759017537576),(666,8855504605810728960144),(669,14631256091),(671,10469744731),(686,995407130629849244),(689,9298244509318174605513),(700,74962293218737005958660296),(716,15906463915),(734,33853944816841031007174696),(735,2515318406498379772374779905572936),(748,1135037413930401963),(761,544997683224911928),(769,15906709713),(770,139104932995265),(773,8892402627796626964589),(779,4317056072838673784854),(799,623996742129952889802278699058),(802,112434676561689027270869044),(803,112434676557185976996626482),(812,1139545409590984885),(813,1139547061408899245),(815,544997684231733304),(833,343045836792523127959749079626792408326232),(844,981886983817609243),(847,213856219643910),(848,563016481592983602),(849,216055242899462),(850,218254266155014),(851,213308745809960),(852,34456525915544702910005266),(853,222652312666118),(854,224851335921670),(855,224853617901608),(857,3186959),(859,3186967),(860,118477903405421912725274630),(861,2332699959924212464562009437978630),(863,282277532887434866873424109578),(864,216057524879400),(865,5111783787106347402141972267663531),(866,220455571390504),(867,216059672625224),(868,3187043),(869,1004405532986228875),(870,162181455118376),(873,3186987),(876,127005875372207),(877,3186995),(880,207996898847108949220239237138),(882,14630756445),(883,5111781311528574055241475312107641),(886,85770296107069),(888,136355885244595),(889,3099395317538511470598),(890,3187015),(891,218258695880776),(892,3219787),(893,222656742391880),(894,224306009833544),(895,3285323),(896,133605092679827),(897,3318087),(899,3187019),(900,3285329),(902,3318091),(903,3318099),(907,5111781310923742174504648061272185),(909,100617260572810),(911,35738087784477),(913,1071985917487882413),(914,37480131907821365445066780),(916,9003105606939157643476),(917,8892402621749313249456),(918,4206317070396749398031),(926,33853944816845430664527916),(928,5111781310923742174502446957641849),(933,36573880323514957748928556),(934,1053945129088696492),(935,14161502355),(937,981870490338172944),(938,1080969473349263407),(940,8043618171439626534959),(941,109408387129442),(956,117659959230487),(976,819750799357165583),(977,26391433527313),(979,299606879753503327853501440057),(983,8486186851289478258711),(992,1117010367815032890),(1020,544997683292020783),(1022,25390430908734917042307089),(1039,73146874838496966750183489),(1042,8781708621766947119243),(1045,1094495120471548102),(1046,1117019161626460249),(1047,8486186887577791701081),(1048,1117024659184681049),(1049,6107389974),(1050,1117012566838542358),(1051,12550594707),(1052,12550815771),(1053,1094503917638443206),(1054,119311441690777),(1055,544999334170386520),(1056,1035947773545725979),(1057,1080990364070625361),(1058,139104933011672),(1059,3099395317540793450536),(1060,74962256325246109491986630),(1061,8966117539901095993546),(1062,71334740879533037279838348),(1063,1053928634199130136),(1064,1058448728514674830),(1065,37480722275684918531293224),(1066,463901001410535466),(1067,12550619179),(1068,842199521751687182),(1069,37782178814209045379276840),(1070,100617059221639),(1071,100617059246215),(1072,76473524293741835720483018),(1073,12550750235),(1074,133603213631658),(1075,62126769504303),(1076,8855139778499468304443),(1077,7584022545),(1078,8523395679932774555783),(1079,6107389966),(1080,481917598943272974),(1081,544997682688041008),(1082,1094477525801844870),(1083,34456378341592113233592338),(1084,544971292731129894),(1085,999917324843294803),(1086,1035928531555983534),(1087,109962371203209),(1088,126457864577158),(1089,1085496714558021771),(1090,8191340775807120760979),(1091,12550815758),(1092,3691192334),(1093,139104596893867),(1094,68723839295544),(1095,1139543212648366288),(1096,136904768675993),(1097,1139547611231568050),(1098,16175161566),(1099,9335137999664885547210),(1100,1121530463808848073),(1101,120407060603014),(1102,707150362641645626),(1103,102814874558598),(1104,98410317701146),(1105,9335115473419337425074),(1106,8781442908839042203787),(1107,1040432131183337622),(1108,139103053766856),(1109,1117010367546597430),(1110,136905573982361),(1111,12953198616),(1112,106114953126063),(1113,213310893555784),(1114,12550750230),(1115,12550815883),(1116,842269349062525062),(1117,515041091275998237371667669128),(1118,71939720181063231424790694),(1119,1062978718233223343),(1120,16174817455),(1121,1139547611231699122),(1122,12550619187),(1123,15503966383),(1124,1139547611231748312),(1125,1085494517078286505),(1126,1044962120432017583),(1127,1040432130981970062),(1128,8929260079443331440723),(1129,1134992872366907451),(1130,68723839205405),(1131,8781492448434473517195),(1132,544997684231585830),(1133,116560246309013),(1134,72846562326922064265871494),(1135,74962293218737005958398120),(1136,1035930179346415643),(1137,1117024663345758352),(1138,102816619372691),(1139,1085498366644265136),(1140,1135039063399211180),(1141,481918149437284378),(1142,4612167936026263920666),(1143,8892402629997260775591),(1144,986391133134454928),(1145,76171219038350535755694252),(1146,8486484158686758821927),(1147,16040878255),(1148,1918659564040838266886),(1149,32340684347767820887670790),(1150,66528238567449),(1151,481917598876090382),(1152,9150639008432972570679),(1153,71939720181062681064751242),(1154,1116998270905163831),(1155,16174817449),(1156,563016481593065532),(1157,66528238559257),(1158,463924642386993199),(1159,1071985919098314891),(1160,8892402629995381784720),(1161,1071985919098216587),(1162,66524816007216),(1163,1139543212648317098),(1164,9335043356444288893010),(1165,1071952929722843179),(1166,16980344949),(1167,1035923583015133318),(1168,3173164278885084381190),(1169,1139544862318485724),(1170,9335052420824927125704),(1171,8191340775256492564627),(1172,139102986346675),(1173,16979501144),(1174,517946946456313882),(1175,1103514963975757970),(1176,517972787932512298),(1177,1139531659185045546),(1178,1085497268072161446),(1179,463901551636135983),(1180,16106790929),(1181,34457559077345613054541842),(1182,138546586230899),(1183,130304007086160),(1184,70730646769417284110114830),(1185,563012083009683516),(1186,8781474434036165386382),(1187,1094495120404332698),(1188,563012083009585200),(1189,7084252354570109820987),(1190,999917328870465671),(1191,8191349782456284315798),(1192,999917328870744214),(1193,74962256293718160435437736),(1194,134704738697353),(1195,100615380688935),(1196,2535600813684069055535636829036584),(1197,136903694131305),(1198,16711876713),(1199,1058442130840731787),(1200,17833685210871661313736710),(1201,601675432936124829964601581606),(1202,1094477526070509718),(1203,1121530454546858022),(1204,8966176068551893532811),(1205,1139543212648243404),(1206,95667175825457),(1207,100617461899411),(1208,8191322754810400415879),(1209,133605831188693),(1210,1135026965348057115),(1211,1121530462063894697),(1212,1094498968359362743),(1213,72543592520302671315025980),(1214,562985691509047322),(1215,563016481593032760),(1216,68725584314442),(1217,1000292125991859179243174199336),(1218,8634076146574324023500),(1219,1121530462466654360),(1220,76171219038350535756062928),(1221,34760565358550211042435099),(1222,134705811759192),(1223,9187564047074940551344),(1224,134702725243050),(1225,3959660566),(1226,544997684231471129),(1227,68725584248858),(1228,3911052058430999183366),(1229,9335124487216131956941),(1230,1099011914909311159),(1231,62129655570505),(1232,6107627549),(1233,1085494518957400233),(1234,1810520),(1235,1035925232752582790),(1236,121508585685149),(1237,8389328925),(1238,100617260589203),(1239,100616656593031),(1240,8389353560),(1241,68727262249051),(1242,5838921742),(1243,8389353552),(1244,48384350666807),(1245,8966176068551625236614),(1246,56221766037669437796352171),(1247,999917878962176135),(1248,8486502191785355919560),(1249,13356163207),(1250,623996742240588306150480822446),(1251,1035928531555958952),(1252,481935191867539503),(1253,5838921754),(1254,544997684231815238),(1255,14161469587),(1256,136904701575337),(1257,1121529913046130869),(1258,15772475614),(1259,47832514355250),(1260,8781695141208057888968),(1261,1121530463808970968),(1262,1139547611231781084),(1263,972895731106103367),(1264,75264598393051414915244183),(1265,1777756),(1266,1810649),(1267,1080992019110232231),(1268,76171514204273412018700455),(1269,1121529911972389045),(1270,50583642390587),(1271,8670969634721743126733),(1272,9298276039463033012434),(1273,8191322758107928641671),(1274,8892389112049741201553),(1275,136905573965977),(1276,8191340772507713495179),(1277,74962293209729256948105416),(1278,12953485487),(1279,1139544312226996437),(1280,8781713157805590659276),(1281,1121528814205984976),(1282,35737819283481),(1283,122607827943471),(1284,9298276008122253246514),(1285,35738087735325),(1286,132504104632497),(1287,133605831123122),(1288,16175128798),(1289,76171219038350535755956428),(1290,224855966539786),(1291,224855966466058),(1292,1842040971433844776),(1293,9187573055923462799573),(1294,119861331779735),(1295,195164521971718),(1296,73448811145479500027363354),(1297,76171514199766513923891408),(1298,12282150963),(1299,8781713157805120503947),(1300,9187564043217320550460),(1301,139102986543307),(1302,118209782145162),(1303,106114953109672),(1304,133603213631642),(1305,8523395679382683443335),(1306,37783212025555049519997010),(1307,4612203982967640916019),(1308,139102986608851),(1309,1237018),(1310,864753258110713903),(1311,8781442908838840983698),(1312,134697892724818),(1313,36271907132035531643879464),(1314,1135024764043100249),(1315,37783101318056363772248104),(1316,98414076256354),(1317,3763460089243790032902),(1318,1139547609688015048),(1319,9187564047072390119593),(1320,1135009371148746766),(1321,16711876725),(1322,68723839295536),(1323,999917328870269063),(1324,8781713157805590683853),(1325,864753254016565286),(1326,139103053611165),(1327,37480832969660159670714408),(1328,73148203422957272563351750),(1329,1085494518957662409),(1330,9187550532427432255689),(1331,1085498367919333575),(1332,1085498367919333552),(1333,562985691509047338),(1334,1094503917571096749),(1335,36574212364912133549711375),(1336,1139544311555875029),(1337,8191327264457341984921),(1338,623996742166801316111747072139),(1339,127005875314838),(1340,836881924263586380632608612425),(1341,16912179280),(1342,1085496717980950733),(1343,549710667369892224928651731042),(1344,36271648864101102147436584),(1345,15973703895),(1346,65289927314005407328051336),(1347,1071983720075436198),(1348,120409074057373),(1349,1085498367919587409),(1350,8966180598543021744346),(1351,8523395679932774531207),(1352,968390481809039495),(1353,1139543212648243401),(1354,102815746990219),(1355,129205166907531),(1356,73148203431966121018425546),(1357,563016480049340476),(1358,129205167038618),(1359,68727060889677),(1360,999917878961135639),(1361,134704335314994),(1363,1237006),(1364,139104395952333),(1365,599233709365912283561411625098),(1366,599233709365916789913845137612),(1367,133603213631654),(1368,1139531660124684344),(1369,121510733349021),(1370,1712220),(1371,32038452888361113923944458),(1372,8191327264457543041159),(1373,522480784196984851),(1374,1121515062860415036),(1375,71939646596776408078729384),(1376,1139544862318362829),(1377,16711065689),(1378,9298280530965414994099),(1379,1135039062459736208),(1380,136903762043084),(1381,8523395679932774801543),(1382,8781695141208057913558),(1383,136903761952921),(1384,68727262109756),(1385,136905372664009),(1386,17531416866987303042629638),(1387,1139541013624946888),(1388,75264155666690598900261017),(1389,8966117539901095518355),(1390,968379485283123351),(1391,9335174029561080225960),(1392,162179173138438),(1393,139103993299117),(1394,139104932823221),(1395,139103993299149),(1396,16107307096),(1397,1089973926376145066),(1398,7674638247921580048399),(1399,1090000867967975594),(1400,17531343052985563827470346),(1401,522480785875066962),(1402,972895730300797011),(1403,102816619602074),(1404,136905372663977),(1405,139104933011688),(1406,1085498367650693201),(1407,119311374540951),(1408,9187519004481060266153),(1409,136905506881717),(1410,129205167079597),(1411,1094498968963309715),(1412,9335174031210750632136),(1413,8892393620597372199057),(1414,3691200537),(1415,1067475172176052429),(1416,9335174031209609765079),(1417,68727597441077),(1418,16979435613),(1419,1121529911972421813),(1420,139104933011692),(1421,139104597450925),(1422,76473745663681218024734920),(1423,76473745663681217957617864),(1424,8966153550553756844200),(1425,9187573052624927908041),(1426,819738705199775883),(1427,76171514199768713013887148),(1428,1269774),(1429,139104932790485),(1430,32039818118579697450835978),(1431,1139547611365736648),(1432,963856092365529116),(1433,224855966588942),(1434,134702725243034),(1435,12027736551604970209352),(1436,9335169523761758757043),(1437,995415378108162204),(1438,1842034374364004401),(1439,282268465021333457680875208744),(1440,36272091640008665385730100),(1441,121510599155912),(1442,309521281802277595749064212552),(1443,8966176086144348250251),(1444,8966117537701804040339),(1445,1121529913046376658),(1446,1121529913046393045),(1447,1094477525197996179),(1448,5111766450201702433466834733441088),(1449,136905372786904),(1450,98414009008210),(1451,4575337528514627559512),(1452,1089990971155439762),(1453,74962256325246109492125894),(1454,30830855418989369409241160),(1455,133605831155925),(1456,76473708765688922161709228),(1457,517963990832963606),(1458,517963990832963654),(1459,1094477524124123270),(1461,139104932790453),(1462,30790016974873),(1463,563016478237351961),(1464,1139544862251368625),(1465,3874280180669672185898),(1466,1135041812513890484),(1467,1135044011537268916),(1468,94015492808802),(1469,111611974123661),(1470,128100688592944),(1471,74962367014719950362837190),(1472,8191327264457341853834),(1473,32038674276311596202786826),(1474,102816082509963),(1475,1116992773347090489),(1476,1058448728716075162),(1477,9298262516566905512115),(1478,16912179288),(1479,41875712506513727203578876721913847964),(1480,1116992769119141913),(1481,8120926233),(1482,34456378341592113233592347),(1483,66524816048153),(1484,224854087524358),(1485,68725651284021),(1486,1747432393037717551),(1487,222657211752454),(1488,35738087759897),(1489,1819489987075645487),(1490,120409073991837),(1491,8781442908838572466311),(1492,129205167055002),(1493,1094503917571219669),(1494,8892402596458196713614),(1495,3911052058430999224326),(1496,8781695141208057569449),(1497,133603213615274),(1498,8670987650769452613770),(1499,9003105602539030462620),(1500,139102986313901),(1501,1049465169229701263),(1502,1121529913046163637),(1503,1040428282691272873),(1504,12550750355),(1505,6107144206),(1506,9335052420824927109274),(1507,824241198402494478),(1508,130299309342762),(1509,1103514961828012178),(1510,9150670557827942441133),(1511,114912589840528),(1512,599230082440861437500792627335),(1513,98416425255046),(1514,8966135548799832473746),(1515,563013732276863021),(1516,8486502191235264069766),(1517,69521425968616430548181126),(1518,1094498968963571890),(1519,1094498968963571893),(1520,18438037404183536125165574),(1521,73450582456316567458594962),(1522,563012080190840849),(1523,16175055023),(1524,127005875363990),(1525,8892402627794479456427),(1526,1135039063399309484),(1527,1071959527463968938),(1528,1040449725651321031),(1529,599232499111764944048062873734),(1530,31131758528153741401669642),(1531,9150422815862736756758),(1532,1139544860774793372),(1533,4280162589091381600311),(1534,164380478373928),(1535,517946396499173414),(1536,508942495712141337),(1537,16174817453),(1538,1049460773398061206),(1539,783682963769843762),(1540,1071983720074961031),(1541,1139547611231699154),(1542,4908892835657731691631724427624587),(1543,17833574512392270791196678),(1544,623997044361407791257596911796),(1545,9187564047074940698790),(1546,562982392705753130),(1547,139102986543277),(1548,522480785875066930),(1549,9187564047075276095689),(1550,1071959527463968941),(1551,1139544861110395091),(1552,1071985919098724522),(1553,463901001410535438),(1554,12483526683),(1555,463901001343385614),(1556,14362787854),(1557,9664061455),(1558,4612104892778641981480),(1559,16912711768),(1560,16913211548),(1561,14630756440),(1562,1080966175620202523),(1563,48384350765111),(1565,73148203436467520950984854),(1566,1121518367436062921),(1567,1139547061408858292),(1568,842272098110234792),(1569,824256600088977543),(1570,1085464278964977830),(1571,8781690634858845749382),(1572,8966189605742276296870),(1573,8966189605742343676070),(1574,1139544862251368620),(1575,995415378779332754),(1576,9335151511013455913098),(1577,71937949244090909535092874),(1578,9335169526511208620205),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1582,1116994972370567226),(1583,1099011915781652655),(1584,1116978479696125980),(1585,37782031258274703375573032),(1586,1085494518353567920),(1587,837755298839748666),(1588,1139543212648366256),(1589,842273747645841542),(1590,73450730043779953600913542),(1591,968374537145409671),(1592,8670987648018593210506),(1593,1058473471284658342),(1594,102815948316811),(1595,138553096110173),(1596,138554706436213),(1597,623991297499098549949783703596),(1598,9187519002281499877529),(1599,9298248963432396005392),(1600,16175194339),(1601,8486321992267675230262),(1602,67103352950441142543122578),(1603,76473561182699992212930731),(1604,8781708649256550097071),(1605,8781442908838773792903),(1606,788210208870621318),(1607,96217066512527),(1608,1085473075192242328),(1609,1004399485672153223),(1610,1004403334030155942),(1611,139104060317896),(1612,1085496717980590253),(1613,1121530463741853863),(1614,8670969634721742692491),(1615,1103484724587069579),(1616,1067475718978773158),(1617,549710667369892226577919205479),(1618,544997684567400496),(1619,4464621031976145002543),(1620,134705611301043),(1621,139104396075228),(1622,1121528814205984944),(1623,914332989407846546),(1624,139104932954293),(1625,1004422028345139366),(1626,139104597450987),(1627,132505379938449),(1628,8191345281055680061597),(1629,563012083009781840),(1630,486447590205251631),(1631,1094503917571219657),(1632,136904701575369),(1633,1135028616763703505),(1634,1139544861982654621),(1635,517972787932479526),(1638,134704335896755),(1639,14362542169),(1640,134702456807590),(1641,8597218688323234226386),(1642,12953444525),(1643,1071953480082833547),(1645,549710667369892224929054466151),(1646,792729752825061391),(1647,1071984816164249742),(1648,76171514199768713148104873),(1649,9664061462),(1650,1080994218401956011),(1651,102816485187731),(1652,127557711364185),(1653,8634098642579275219111),(1654,1103511113872875695),(1655,819740898048262171),(1656,63228025888797),(1657,1697181528371671154694),(1658,9298276039463032750258),(1659,999919524135018579),(1660,32946327979816186408239144),(1661,8781699616766715854990),(1662,517972787999858726),(1663,71939831077705953421156518),(1664,1071953480081793039),(1665,119860794843274),(1666,69521425955105635021537414),(1667,12282093703),(1668,9187577558970112794791),(1669,9187577558970112794774),(1670,74962256325246109491724454),(1672,76473450479738993033724076),(1673,255043154402203381366324805638),(1674,100617462005907),(1675,1121523862846480534),(1676,76171182144862937689718954),(1678,9150639029324163661929),(1679,9298249001915302977622),(1680,981870491076845706),(1681,8892389086209204658342),(1682,128103306305670),(1683,121506437988496),(1684,16107307100),(1685,102816283861139),(1686,138554573168781),(1687,118209782366361),(1688,139104395952301),(1689,76171477274726775800135727),(1690,130304678707373),(1691,1139544862251368641),(1692,842273747646120104),(1693,1135041812513841332),(1695,12953444521),(1696,1094495120471548039),(1697,544999334170386488),(1698,129205167063215),(1699,1094498966211616915),(1700,1099011914909573335),(1701,1004403334030155911),(1702,1841985993033531402),(1703,8191345281055143190685),(1705,8670969634171383144587),(1706,1085463728873414798),(1707,6899906541816393212043),(1708,7121285486199533084817),(1709,133603213631623),(1710,842273747176325270),(1711,842273747176317063),(1712,34155253799430815851380785),(1713,70730720759141332610760839),(1715,139104932831445),(1716,16711819465),(1717,9298262511619103187123),(1718,8781474434036232470663),(1719,8670987630975357599883),(1720,76473708765688922161709233),(1721,76171182144862937689759914),(1722,999919527893614667),(1723,118209782366355),(1724,127005875388591),(1725,563013732679901276),(1726,1121529364297031849),(1727,118209782268039),(1728,517946396499173398),(1729,76171366630310925731004551),(1730,119857236893718),(1731,1094495120404078731),(1732,100617059377302),(1733,102816082665619),(1734,14967038042),(1735,12282150951),(1736,126456051392551),(1737,100608535552017),(1738,119857236893723),(1739,119857236893710),(1740,75264524642109965081100456),(1741,16175194158),(1742,8633913996085943459883),(1743,1139543762806513837),(1744,1089954680828477532),(1745,837755298705260571),(1746,3154296849),(1747,6862873421732043481135),(1748,130305751867434),(1749,9150620988537844391975),(1750,8634058113479082852399),(1751,1094495120403939478),(1752,1094502817254269129),(1753,1094495120404390089),(1754,1094502817254269082),(1755,47832514355238),(1756,151044402599570505968350543878),(1757,8781447412438468468878),(1758,544997681681260569),(1759,62126769537071),(1760,35738154885145),(1761,265742617134940179),(1763,1819518574713471015),(1764,118207768879242),(1765,222654258888719),(1766,4612194984015730008111),(1767,106115354714134),(1768,1099011913835569335),(1769,8191327264458147258515),(1770,8744797145060078903469),(1771,8781442908838773768327),(1772,3154329617),(1773,508942495175229478),(1774,222659493994568),(1775,601710797078850408706309669009),(1776,297140974715081595626671513649),(1777,98967926202513),(1778,224308761436232),(1779,8781708649257690808459),(1780,127005875183751),(1781,837770148085809267),(1782,10847144907794660253719),(1783,36573105438660073663946796),(1784,1058466322579603590),(1785,102816284008587),(1786,842259452384067718),(1789,8781708649254805168267),(1790,4612104892776360001542),(1791,37783396483989686670753832),(1792,213858971246598),(1793,136905574195431),(1794,1085466478122492072),(1795,132503232192687),(1796,8892402629446632841386),(1797,74962293218737005958660295),(1798,8966135553199758000274),(1799,1035927981732978822),(1800,1071953480082833423),(1801,4827792911429812183138106617438374),(1802,68727060783121),(1803,8389263389),(1805,213858702778378),(1806,842273746907775115),(1807,2312422503289754552858214825934866),(1808,9335137999660925690013),(1809,34155253821948813988233265),(1810,50033282474013),(1811,1121528812057993369),(1812,9150404794861318774800),(1813,130304208887976),(1814,139104933011676),(1815,7584055313),(1816,563012080190840879),(1817,1824007880018452495),(1818,108807751488354105707266086),(1819,69521204589670402100478086),(1820,544965794837422121),(1821,4611951761045328355370),(1822,2029367053930761338907),(1823,2176950012070290743302),(1824,1010195344037820853437998628902),(1825,481918149437308975),(1826,1010196553185014907750503055410),(1827,2515315931222764106895402796941352),(1828,139104597270728),(1829,950361788171845811),(1830,409872647812407307),(1831,1085497268340654256),(1832,1139543212648169648),(1833,1918673077040220094479),(1834,1089998668676251814),(1835,1094443435035164731),(1836,73451025250240728497700998),(1837,37782363281649782474809391),(1838,1121528814004240556),(1839,8781713157803979694253),(1840,12214525975),(1841,132503232192657),(1843,9298212957725321977899),(1844,517972787932577842),(1845,9335169514413695025309),(1846,1053939631262097546),(1847,139104933011613),(1848,1139547611030438069),(1849,91816201084998),(1850,13429788193594314154028),(1851,136904701452441),(1852,123314861323729655803740198),(1853,297139463151911136130586968102),(1854,2398310943704054120463),(1856,626464763378944796438863634535),(1857,1089973376687439911),(1858,344407132515148118647215148768832901570774),(1859,8781708622316568699019),(1860,1135043460169924701),(1861,62126769537041),(1862,4243233067748024541226),(1863,98409981984790),(1864,842272098110210202),(1865,12550815766),(1866,127005875372078),(1867,12214525966),(1868,12214984791),(1869,16643727447),(1870,7969754632302258978961),(1872,102816082534539),(1873,16643752023),(1874,824242854582960266),(1875,68727597654103),(1876,106115422855322),(1877,8781492448434943303822),(1878,842257796472168470),(1879,1071953479478657070),(1880,68727597621277),(1881,100059920670745),(1882,8781442908838840901771),(1883,16175054894),(1884,130845172359183),(1885,19646963250823611354791942),(1886,130304678666394),(1887,599229478014840648822615654546),(1888,9187550532425552830630),(1889,136351656190009),(1890,842267148361449518),(1891,35737886334993),(1892,14314966166514163875880),(1894,1121515068699803817),(1895,138553096110160),(1896,132506050896055),(1897,12483526678),(1898,1810512),(1899,106114953109676),(1900,1103488023591772332),(1901,3099395317539249807366),(1902,16912711773),(1903,138555109376087),(1904,1049431081818857606),(1905,16107307089),(1906,981887535050621074),(1908,1139543211641569480),(1909,128105386942614),(1910,16712007772),(1911,1139543211104600221),(1912,589329584920792334981152489639),(1913,3099395317540994605066),(1914,15089999668772650590265),(1915,120409073868934),(1916,1135026965750349888),(1917,8929278059757248929839),(1918,1117015316020772951),(1919,8191345281054136311891),(1920,1062978719843737770),(1921,139096341807160),(1922,8892402614602017669289),(1923,1269911),(1924,1139547611298709656),(1925,1135009371148451898),(1926,134702188167317),(1927,1135043460170219672),(1928,200662080110598),(1929,4612231017210392879133),(1930,1089998115900416169),(1931,138542827659312),(1932,122609975386126),(1933,138554573144173),(1934,4612104892779514535976),(1935,2250768515762013560846),(1936,134702188298408),(1937,119859250946183),(1938,837769592356388891),(1939,139101979648157),(1940,28110882991803498058055720),(1941,6899906534668695126150),(1942,20605488267178881248048900605305208860),(1943,1094492919233421465),(1944,544997681681326127),(1945,102816619405459),(1946,5838684179),(1947,864776896603971648),(1948,76171514087164425658622131),(1949,1135033556780425307),(1950,133603213615258),(1951,131957099831405),(1952,136905574113449),(1953,139104060399773),(1954,224306613936200),(1955,1135035763588415581),(1956,9003105606937009897652),(1957,6409466762208566914037605126602778),(1958,1121524414548639913),(1959,1139547609419579561),(1960,990912328102002771),(1961,284752506234715910802440798214),(1962,27506161773522210166816783),(1963,601696894284350849942334996527),(1964,1121529913449144499),(1965,1139540463063883979),(1966,58829979664395),(1967,98967926169768),(1968,128105185681579),(1969,1135024762164027481),(1970,4243233079294842822703),(1971,648577174173253679),(1972,66528238821432),(1974,106114348081166),(1975,74962256289192566078259256),(1976,119859250954254),(1977,1139544862251368629),(1978,1837530776347484185),(1979,8855491099955487432747),(1980,1135026965348057102),(1982,10469728270),(1983,1117012566838542363),(1984,76170812696508426298990680),(1985,16644243545),(1986,1116994972370542650),(1987,139104059891867),(1988,16644243548),(1989,12953510062),(1990,1135043455740772441),(1991,138555109884056),(1992,138553096110168),(1993,1135039063196926012),(1994,14966014038),(1995,981890832175677456),(1996,1117015313335664729),(1997,76171477310770961686642748),(1998,106113408557071),(1999,257522661627163368079881732167),(2000,6899906536868389470346),(2001,76473745663672971284521112),(2003,12953542839),(2005,16174817425),(2008,1117012018358452376),(2010,8486502191235264340118),(2011,133603213631638),(2016,1121527714358689959),(2017,9298276039463033053394),(2018,16644808856),(2019,14630215702),(2020,14631256086),(2021,9664061466),(2022,9150566947543487029270),(2023,3154427915),(2025,599232500034174211926862971030),(2027,1135040155125219384),(2028,869297544702091409),(2034,12953395345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c1278b131859 0x141c2858a5507ca 0x316c1808f810f7e 0x184c08282cb0d06) (w 0x8c43a087170dce 0x1e640ac8ee28603 0xc04411850b1356 0x4a434f43018e82)) (q (w 0x236425888b30302 0x153c02384d7153e 0x1f843de80090faa 0x121c3d287f90fae) (w 0xd8c1fd8b490916 0x3e4238841908ea 0xc0423c84810fc6 0x8c43a087170dce))) (q (q (w 0x1a0e6c788d88253 0x203419784d71285 0xd8c34187c51002 0x1f8c07c847908ea) (w 0x316c3e887f10902 0x3e423884190252 0xc0423c84810fc6 0x8c43a087170dce)) (q (w 0x7fc1de81788253 0x1904345852b0696 0x260456886650cd2 0x203c24584870f4a) (w 0x5e626b87c9065e 0x1994345857f0a4d 0x316c40b898115a2 0x201419784d702f2)))) (q (q (q (w 0x1f6c411880f0f92 0xfec20c83630252 0x1f8c07c847108ea 0x1b9c18084790902) (w 0x4a611887410e2e 0x5e67508f330011 0x134465385ab0d2d 0xc0641f85070c66)) (q (w 0x1dbc3bd8cf10f05 0x200467888108697 0x31ac19046e78f2a 0x22a401f8a848e2f) (w 0x3a740b2403f9c3a 0x1f1441988008e83 0xbf417c8cf88edf 0x21cc4338ca707c2))) (q (q (w 0x121c24582491b7e 0x5643b143018602 0x1f9c18087a48ff3 0xc0609482310fa2) (w 0x11e424084710fc5 0x269c48f80a291b3 0x269e22b87e2923f 0x22ca180c3010fd5)) (q (w 0x2241f284d30d66 0x1ace285850710d6 0x1abc1a782011949 0xbe421b86fd167a) (w 0x21ae32f883f05fa 0x21bc359800f0edd 0xf9443587c51002 0x1ace285850707c2))))) (q (q (q (q (w 0x2a7e06a80f917ed 0x2a9606a80f91f99 0x2b459e83290629 0x1bf4282869f10e6) (w 0x3c0a184b11166 0x20043b7886f024e 0xfec1b186830f8a 0x1f8c55288d908ea)) (q (w 0x11e424084870916 0x1f9a341c0470d66 0x141c1f083e510d6 0x143c4c546b38a16) (w 0xfec20c877f0f06 0x132c264839d075a 0x2a7c7c284f102a6 0x336c4c5c0d501f2))) (q (q (w 0x12043f1848f08f2 0x1f4434186b30fce 0x1a0e5c282130462 0x1ace2f281e71bcd) (w 0x4a618086830251 0x141c1f083e510d5 0x28ec66d43018a16 0xc0423c84810fc6)) (q (w 0x44c11887d10fce 0x105431741298252 0x2407d8cda8d07 0xc0423c84810fc6) (w 0x4a411887e70fa2 0xc0679b87d48253 0x1adc077486b8a0e 0x2f0c0a988b3001e)))) (q (q (q (w 0x3be3f987910286 0x2a9a35bc4f10991 0xf9c0444ad180fa 0x1ab435286fd0d6a) (w 0x1d2a5a4c00f01c6 0x2e5c5d086730656 0x1e9c1a84b6985fe 0x26604c83e7069e)) (q (w 0x4a63f781290fd5 0x12c23d3c0af1275 0x209243dc50710f6 0x35443d48258bca) (w 0x11240a74bf782a6 0xb1c32e80591873 0x134434983230642 0x3412664c507171a))) (q (q (w 0x332e212835d0876 0x141a32ecc390cb9 0x336621a84810a7e 0x1e9266dc1e90645) (w 0x33665188b8519b2 0x141c35683651e89 0x2d8c07480e316ca 0x1f5c3ee87d30902)) (q (w 0x38c1b286f299f3 0x34165b18b6501d2 0x12ac0e085ab0b15 0x29bc0aa83230d2a) (w 0x26c468288271032 0x141c26a84d309a2 0x38c1be86f29033 0x20445b18b6501d2)))))) (q (q (q (q (q (w 0x1354269850b1032 0x7045e448198a0e 0x143c19186951793 0x1fd43fd87f70ffe) (w 0x141c4d884d11032 0x102c1e086e09033 0xcec51a86850c3a 0x1fec7cd8f631a3e)) (q (w 0x5bc5e48c3e8dc3 0x26da5e4ce1d0646 0x2f247b184d70dc2 0x1fd43fd87f70a1e) (w 0x206424084870916 0xc1c16587a519f2 0x28c41188179008e 0x5e63f28cd9152e))) (q (q (w 0x46c1a58ca30f35 0x141c5fb8479091e 0x1e943738efb0a7e 0x5e466d8b850697) (w 0x1b9e2878bc88a7f 0x1f5c3ee87d90fc2 0x328e1238d929033 0x2f262878bc90fe1)) (q (w 0x1ac0b7865d0d25 0x3d1c3b2865d9c3a 0x19743b44cd989a2 0x19743b14cdb904e) (w 0x336466d8bc9102a 0x26c426888191946 0x197611887a50a0e 0x20643ba868116a1)))) (q (q (q (w 0x3e47c14819891e 0x29fe23c850f14fe 0x20742848635014d 0x121c2f58a7f1e8e) (w 0x213c3b24a7f8916 0x328c2478a7f0dce 0x1da40ac87828dcf 0x1b9c3fc882c909f)) (q (w 0x123c40c8ca3109e 0x4a411887a50cba 0x355232ec53f02f2 0x62470246e78116) (w 0x55c03e823b046e 0xde23fcc5e101aa 0x11c423a842506ba 0x4a466484790ff2))) (q (q (w 0x78c6ab8179000e 0x1dd20bcc53f0cba 0x28a29fc48f16a2 0x22540bc465d8072) (w 0x5e63f28a310252 0x202c3c98c771e25 0x1fdc28786e08ff3 0x1204243848b0fea)) (q (w 0x1b8663b85070a12 0x39a23fbc3e90011 0x5e438b4819880a 0x1f744bf87e082f3) (w 0xd440fd834c909f 0x19c426a882718f6 0x213c28389b10ce6 0x19b417e8958909f))))) (q (q (q (q (w 0x256631a897f1626 0xc5a53fca6f10dd 0x163452f82010956 0xbe417e850f197a) (w 0x213c7a387e1102a 0x26c43e78e67104e 0x1ef2427c50709aa 0x3547e44b519066)) (q (w 0x1dba63dcbf31793 0x1c63d476f81aa 0xdf41fe4c7b82f2 0x204422c845706d2) (w 0x332c5ec4cc996c6 0x336644a81289997 0x1f2c66dcb4910dd 0x141c26a84d31a0a))) (q (q (w 0x1f1267cc213008e 0x13546648cf919b6 0x11c283850b09a6 0x33263f184810426) (w 0x2d4441984070ee5 0x142c1ef80d501f2 0x33242f080071996 0x2d4617e8ec6880f)) (q (w 0x1c2038aa51995 0x8c409481791992 0x135404c440798f6 0x1f3c3b68f7909a6) (w 0x26c4283850b0fc2 0x203412388708133 0x4c1f687d70f8a 0x1b1c38a83fd06d2)))) (q (q (q (w 0x1f8c22c845706fa 0x29be5378f7887fb 0x1f624b6c96d10e1 0x29fc3df4c7b9eae) (w 0x1f9c3d287e30c26 0x27264e4881c94ff 0x72c18c84ab1265 0xa0c4e444ab89a2)) (q (w 0x2da43c380f905c6 0x24ce26a84d30fc2 0xa0c664c4ab0fd1 0x1efc4998bc905c6) (w 0x5e43d289b10a0e 0x3bd41a849338462 0x1bf437d8ba3069e 0xe7e5898981073e))) (q (q (w 0x272266dc12710f5 0x336a67cccdb09ae 0xa0c3df8cf91992 0x101c53f8aa505c6) (w 0x12aa664c1790f4a 0x1dbc40a82e30506 0x141c49987c5101a 0x101c53f8cc91362)) (q (w 0x3d52203c1790f4a 0x27247bc8833015a 0x1dbe0ac87868957 0x101e0948be7080d) (w 0x141c3e784d11955 0x2e8c1a849339362 0xee405386fb0cd2 0x135c58989810a12))))))) (q (q (q (q (q (q (w 0x382a4e4c48b090e 0x22044e487cf0b86 0x2a9446c847507f6 0x1ef449984790f82) (w 0x4a42ee857d0bd6 0x336a440c2310f4a 0x12043f184d7154a 0x5e420388811362)) (q (w 0x24ce53787a49103 0x223a440c8810fe1 0x13441ef8923131a 0xde24c6c5070a16) (w 0x1f8c552847514ce 0x170c4c684790902 0x101c09485dd1102 0x101e2038c5b02f2))) (q (q (w 0x220607d89cf17b1 0x10143f48f5d1a09 0x141c26a84d30fda 0xdf45ae49c98fc6) (w 0x272440888d116ca 0x1354269850b0fc6 0x220400448118a0e 0x2362408c4071022)) (q (w 0x1f8c55284751fa6 0x204423c84811103 0x273c318481182f2 0x234628c80090552) (w 0x2042499c9331029 0x2e32408c40711a2 0x196c68848d18902 0x31dc0ac80989393)))) (q (q (q (w 0x13543e78b690f0e 0x1f8440a850709a6 0x23444404a679362 0x299c23c851b1392) (w 0x8c40bc851b1392 0x24ca440c1291022 0x12044c684811362 0x5e409487e30c26)) (q (w 0xaa46bb88811022 0x5e620388810012 0x5e60bc8be70251 0x178413081890469) (w 0x20462e38bcc880f 0x2c4c484848b1cb5 0x2206197895914aa 0x2e8c42d870f14f1))) (q (q (w 0x295426e8b130486 0x216e240850b0a0e 0x19b465e834916e5 0x1a5431985ab1ed2) (w 0x23460e584810d26 0xbe417e823f1729 0xd341a78e43062e 0x263440181cb11a2)) (q (w 0x141c268885b1016 0x3adc24086130f86 0x20043ea82cb0fc6 0x19a46ee868891a3) (w 0x2954589834d1746 0x1f92334c48b065e 0x1c606417982f2 0x2e1438b493380ce))))) (q (q (q (q (w 0x1e342688efe94cf 0x29be4d585070c36 0x1f743eb87d90a1e 0x148422a4a798462) (w 0x134465c866d07f6 0x26ac2838a6f0f1a 0x2a0c3ee86350fa6 0x5e40948a790bba)) (q (w 0x8c43ee86350fae 0x1f5c57987d894df 0x3e423883fb112a 0x120424787d30eea) (w 0x1f8431a8a6f08f2 0x29be09482310fba 0x1fd43fd89590ffd 0x19c19147ff88ae))) (q (q (w 0x132c3a7800914f3 0x29fe28384d10992 0x19b4343854d0c15 0x29fe53f81788c17) (w 0x1c5e38b89330645 0x368432ec2730cb9 0x3e32499c1730ed2 0x1a840b98c7f0cba)) (q (w 0xf7c65189330c3e 0x132c1fd84d10a12 0x17c141829b099e 0xc840ee806700b2) (w 0x29bc53f81290646 0x1e9438b87f702f2 0x1f6232eca6702f2 0x141c4c684d11d02)))) (q (q (q (w 0x1d02499c7d70fba 0x1884287877f01f2 0x196c14188db1a72 0x20b23a0c4790642) (w 0x13c43f68741007e 0x133c26583fb087a 0x225424784790462 0x29fc38b87f714f2)) (q (w 0xfe094865d02f2 0x1f8c32ec41b0011 0x14843ec8455075a 0x132c1fd861b0a1e) (w 0x141c33684d10992 0x1f743f0853f0c6a 0x3545f9453f8fae 0x1c5e1fd87a50ffe))) (q (q (w 0x1e0a3a0c2ff1fad 0x1dcc3c3877d1102 0x1c5c5f980f90e82 0x1e940bc853f000e) (w 0x207238bc231007e 0x25643a0ce671262 0x29545898e5a8fff 0x209a46dc7c5102a)) (q (w 0x236c3ff87cb10b6 0x141c3f1845506fa 0xe7438b865d0a16 0x134426484cb07f6) (w 0x14fc3d284a70a0e 0x19760bc8231007e 0xdf446d89590fd9 0x13241fd84550fe2)))))) (q (q (q (q (q (w 0x1f8c283850b09a2 0x106c6f847178f4a 0x1c5c4d284c90996 0x5e401f853f0cba) (w 0x2bcc3e3465d8462 0x1a2419787c50f96 0x19943ad4717903e 0x143c07c861b08ea)) (q (w 0x2054413881d0f0e 0x132c1fd84d10e2e 0x1f1a332c479099e 0x1d6e30d850f1102) (w 0x236a334c6690f95 0x207c38b86690eb6 0x1d0441347178916 0xcbc7c24741902a))) (q (q (w 0x236426880f91212 0x19a438b83fb0992 0x123c332839d0e82 0x133a332c4810fc6) (w 0x12043f188851be2 0x207c342466988f2 0x132c2d584d10fe2 0x241d685dd0b42)) (q (w 0x12043f188850cca 0x1e9428d865d08f2 0x4a40bc803f0a7e 0x14fe0948be70462) (w 0x8f432eca550f7d 0x18403382370ccb 0x3a043bf47418bc2 0x269a3adc77d0f06)))) (q (q (q (w 0x2fca3c1c0d501f2 0x1d6c3c187cb939e 0x132455883fb05fe 0x5e4499850709a2) (w 0x4a429f851b1392 0x20b23adc231007e 0x245f980f91316 0x2a7a3c1c479110a)) (q (w 0x1f8c26488d909e2 0x1e0c3f147ff8902 0xfc3ad8481091e 0x4a45f381790a7e) (w 0x14fe53a8008807f 0x1fc43e8885b0f7d 0x1d6e3d287e3094e 0x243f887410fa1))) (q (q (w 0x1d6c11881290a7e 0x132c20f84190a7e 0xfc30982310992 0x13ac4f8453f82f2) (w 0x11c43348a9f0a32 0x11e424087e30832 0x5e401f8a310a0e 0x1a4a29fc53f09a2)) (q (w 0x1bc617186698de2 0x1f8c22b80d50992 0x120426483fb0832 0x14fc26484190fc6) (w 0x1ffa3a0c179007e 0x141c24087e30832 0x14fc518874109a2 0xe6a01fc179007e))))) (q (q (q (q (w 0x11c201ec56f007a 0x11e424084351476 0x4c463b87a50a0e 0x4b47c841798226) (w 0x1b843fd44358012 0x120444f87d30fe6 0x8c416587f7086a 0x201a21ac307007e)) (q (w 0x109c1a587d50ff2 0x10d4003813102f2 0x1f8a0bcc03f0462 0xd2e24088d9154a) (w 0x200440389591015 0x1f2a213c84f0faa 0x12041a587e3154a 0x8c40bc87a5084e))) (q (q (w 0x4a45f381290bd6 0x109e4d887e082f3 0x10d63f084e50f19 0x72c73389ab0f2d) (w 0x141c21a88d3062e 0x4cc617453f9e16 0x294431a860a8dc3 0x7d411b887700fa)) (q (w 0xad411e81ab0382 0xc541a78317069a 0x142c21a83df11a6 0x1e942f08f0b0a0e) (w 0x24052812f0a7e 0x3bdc08982cb0dc2 0x1f64476878c825f 0xc5a21ac7bd0fc2)))) (q (q (q (w 0x1c5c3e78e6711a6 0x1b9c0b24435886a 0x23641fd84350f4a 0x8c403181131476) (w 0x1f8c44280090266 0x3bdc09784790902 0xfc094823102f2 0x146c487803e825f)) (q (w 0x4be094812f0bba 0x21da0bcc4051c99 0x30c4d6443583ea 0x4bc01f80090c17) (w 0x1e446828794825f 0x1c5e26984d90f36 0x23ec38583a30b19 0x3a40718b490d4a))) (q (q (w 0x143c0a9815509be 0x201c40187930fe6 0x142c1df87171002 0x28ec66544df8a0e) (w 0xbf417c84df0e2f 0x21ac28384d11562 0x2408980470262 0x4be097803f0462)) (q (w 0x4bc2ee890f0011 0x182c28d803f0252 0x2bc258412f807e 0x1e4407784d902a6) (w 0x4c438b80ef8fe6 0xfc08982cb0012 0x122c243848f0902 0x11c407744df825e)))))))) (q (q (q (q (q (q (q (w 0x137c05e80c5025a 0x11e401f81130596 0x122c243848f0902 0x3be01f8ef7025e) (w 0x2f9c0898a3b17e5 0x4a4077803f0c16 0x4b67c1850a81df 0x314004806310c9)) (q (w 0x1464077803f12f2 0x1efc4b68dac825f 0x1e94172891f1856 0x1741fe80d518f6) (w 0x24706804700ae 0x44c0a185190bd6 0x141c269850b07be 0x1f8c24087a511a2))) (q (q (w 0xff60618d4680af 0x8c45f3851900ae 0x4bc077803f0252 0x2da43b7809880af) (w 0x109c3e7881509a6 0x50c4d885070a7e 0x2f6204cc7a50226 0x134451d82e30cd2)) (q (w 0x1f9404c81130a0e 0x15c118803f025e 0x109e25587ce8133 0x109c26886f10695) (w 0x15c552887b09ae 0x121c245803f0226 0x26409787a50fca 0x26679d880080af)))) (q (q (q (w 0x15e0948be700ad 0x4be24086e10011 0xfec22b80d50de1 0x13440048065098e) (w 0x15c09784810a0e 0x1dd2097c7e3007e 0x123c7c28c61057a 0x184407c823d0a0e)) (q (w 0x1a344a78db11b66 0x2e3c26884ed1152 0x240328133098e 0x4bc20c8d4912f2) (w 0x15c1fe81290462 0x336401f80ef0a32 0x15e4b984f6807f 0x1fba032c4091ea5))) (q (q (w 0xcbc72b40ef807e 0xaf607d8dae825f 0x53a1a5c0231205 0xd043c54409826a) (w 0x77c2e68aee884f 0x137e0028bd08957 0x1a0a29fc1e3064d 0x22940b945cd8c9e)) (q (w 0x19a6068814e8c17 0xaa4341c41d0c61 0x1c09c8c0c8dc3 0x1c5e07d8bda8de3) (w 0x2a621d4c3a9098d 0xde23a0c35f079a 0xea44c2475b871e 0x1dbe46387a48753))))) (q (q (q (q (w 0x3423c1cbf11055 0x170c50040bb8176 0x1e4648287aa8f1b 0x1eec3da88ed0f11) (w 0xebe1e583ae8f27 0x18323e5c97b1005 0x49c25847f799fe 0x1fee1fc8cc28ff3)) (q (w 0x28823ffcf670fd1 0x20b6093881f9142 0x213e1ad835d09ed 0x1fe2435c64d13b5) (w 0x1344416487787f6 0xaa4004482d865e 0xf5c02b487b811a 0x1f4202bca8d0a2e))) (q (q (w 0xf44395482d905a 0x2a6c55e88088e57 0x134441687d5065e 0x288c50d8cc29103) (w 0x121c49d87f8910b 0x26c40a180e10706 0x22960938833136e 0x8e427b809d07f1)) (q (w 0x9940ca872b0fee 0x22943d6827b0f4a 0x177c309844d0fde 0x27c2452c4d1060e) (w 0x229428c897310ee 0x1ffc3d2487789a2 0x1ffe11e827504ca 0x1ffc395869b17ed)))) (q (q (q (w 0x25cc27b812709a2 0x220443b88850a32 0xf441eb89fa8fff 0x26c40a18b2c90ef) (w 0xa0c18c8053136e 0x10f422389ed0c5e 0x134443b84f70852 0x15c093857d109e)) (q (w 0x1c8c39540538ffe 0x10ac39e44298796 0xcd41c187f9168a 0x207c4db89b10286) (w 0x198c2f581270c26 0x1ffc2be84d100a6 0x1405f8e3680a7 0x1fc402987e48e7b))) (q (q (w 0x1ffe0ad8f8880a7 0x18aa40fc1590eed 0x1d72440c6770a62 0x34a2452c7eb1c2a) (w 0x14c26884fb02ba 0x27943f887e5105a 0x20b61b8897080a7 0x1e3c49d80af1325)) (q (w 0x141c0a183830856 0x134409387f90a12 0x99c11c48d18c26 0x234622688d091b3) (w 0x50c24387a70ff1 0x49c1bd8fc90a0e 0x134422687ef14ba 0x234418380530c26)))))) (q (q (q (q (q (w 0x177453448d18fca 0xd6c59d48db8b86 0x247e17c86a6920b 0xba498c0fd1571) (w 0x2114468493382ea 0x9ac308405380a6 0x256626887fe91a3 0xd42434c8690fb5)) (q (w 0x1744468496d970e 0x14e4f2805291a3 0x25c64ce82a71389 0x2c32376c6ed0fe1) (w 0x3cfc342497b8236 0x1d8c0bf87569317 0x110451184a4931b 0xa8c62049ad909e))) (q (q (w 0x5244d483231443 0x26242b287bf1447 0x3212528c5df0ff6 0x5b422f4a6f9ba6) (w 0x288c62e445f8bbe 0x29440ac826708be 0x3a845b34a2389a2 0x13ec0298a2294eb)) (q (w 0x17643064a23910a 0x21d213bc2770e56 0x9dc192806910da 0x1efc01d89890aca) (w 0x14c3fd81670122 0x5340a485df075e 0x5647e2406989f6 0x288c27d888500d2)))) (q (q (q (w 0x1ff2034c4d113c6 0xcfc12884870916 0x24544d885090676 0x1fbc3d6875d1536) (w 0xc8c5108320829b 0xebe0ca8aae84ef 0x176653a8c8b04ed 0x103a3fec197174d)) (q (w 0x2fdc1cf8b9d0242 0xec243848b0676 0x3e24283834d122a 0x1fbc3f48ec30f5a) (w 0xe7e3d28613089a 0x2592207c3fb13bd 0x37d2436c19901fa 0x21964328a3100c6))) (q (q (w 0x126c27b83d11359 0x15e2442c8850882 0xf442f0884f07ae 0x1a428c897309ee) (w 0x1fc41cf87d08af3 0x14644b8c971073f 0x14c26885790f7e 0x15e6034851912e6)) (q (w 0x1caa4c4c0530f7d 0x26245de84f71c0e 0x1a428c89730bc2 0x4c14c49ad8af2) (w 0x160c2968c271c7a 0x27041fd89810afe 0x11e41c18b451736 0x3f3c5fb85070a12))))) (q (q (q (q (w 0x1fa43f387ad1b22 0x198c30987f10fa2 0x28143bb457f8f4a 0x8f43e885838f5a) (w 0x15fc34d803b0c1a 0xedc427805309a2 0x15e427b83d707a2 0x26b4034851912e6)) (q (w 0x15fe50e82e287a3 0x25e42bf8af91641 0x26b44c483d1054e 0x1f9403485190af2) (w 0x14640ae8a5080d3 0x178439584f712e6 0x5ca1e8c05304ca 0x14bc601874d0546))) (q (q (w 0x2164258452f8bbe 0x8f413a87a51856 0x25cc4f883fb06a6 0x13444c4852f0a32) (w 0x14be27d806907a2 0x1eb42bcc8890eed 0x1e94395cc2b0aff 0x13ec1e8815d02b6)) (q (w 0x241c0a2485980d2 0x14bc44287bf10b2 0x1a427d805307a2 0x3cc43d640698fca) (w 0x1f441e8c7ef0fd6 0x216643688648a5f 0x1f447c481590299 0xebc268814d8fe2)))) (q (q (q (w 0x3a846fa8a74875f 0xebe1d787be910b 0x13ec1d784d1073d 0x13ec3df885900a6) (w 0x11a44b2439f80a6 0x15a4620823a875f 0x65c23985490046 0x2c5c44285e706e6)) (q (w 0x1fa479f858890b3 0x44c25849ad8fe2 0xfec314832113bf 0x21662688859143b) (w 0x28862f3818d1d81 0x13443df89e310b1 0xdcc0cb854a90b3 0x21644428a238bce))) (q (q (w 0x13ec1cf80530f7e 0xc8c098887490b3 0x189433e4a51863e 0x2233ec1ef116e) (w 0x77453cc8751a56 0x14c44df8a510cfa 0x13ec42c87bf08de 0x1dda33ec39f00a6)) (q (w 0x1f443f587ad1802 0x219453fc7a514a3 0x21b453f4a8d8936 0x19f4546c49b151a) (w 0x13ec1cf88590f7e 0x26a233ec05300d2 0x13ec3df867d0c52 0x2194528467d80a6))))))) (q (q (q (q (q (q (w 0x21944368a5090cb 0x1efc33e803b0f4a 0x14c03484fb10b2 0x2196313867a8cfb) (w 0x21d40ee89d102e5 0x2ef444f83210646 0x21941904a518f7e 0x1efc52889bf0292)) (q (w 0x2a7e63a817294a3 0xa423986271351 0x1efc1b9854b0cf6 0x1a6c5808a9f14f2) (w 0x2a343df8bbd14a2 0xe7c42c867d0f7e 0x1f9403484fb00a6 0x19f601d8f88873f))) (q (q (w 0x21661918ea903dd 0x1f940ae88a50fe1 0xe7e03484fb073e 0x13444428d5b0299) (w 0x25c402984fb0f7e 0x14644b987bf09a2 0x13443ff8053073e 0x141a0a6c7e509f6)) (q (w 0x1f9c4cf87ff968a 0x25c63f88f3f0fd6 0x25c2528c8651381 0x534331861309a2) (w 0x14644b984f7076e 0x1dca034c069073e 0x8f45f7414d9112 0x22fa4b8c915073f)))) (q (q (q (w 0x1eb253cc3d70796 0x25c63f787d112e2 0xa8c4b888b117dd 0x10f42238dd10c5e) (w 0x7942f28a7909ee 0x258a4b8c98900d2 0x11044e0496385e2 0x28744e04a79887a)) (q (w 0x168426889e309a2 0x29e427b83d70796 0x15c2ee884f1312 0x1ebc16a4a1d80d2) (w 0x2e4428347af85ae 0x1ebe5c387af0ee2 0x1f5c3d58791126d 0x18bc14187af8f5e))) (q (q (w 0x21dc27b843d088e 0x13443d28a1d0076 0x1a402b884f12e2 0x1fec2cb89fa943b) (w 0x25cc0a4815d0646 0x13ec50e887709ee 0x1a402b884f1312 0xfec2cd89f08ff7)) (q (w 0xc8408984b1063e 0x52c088459b89a2 0x26ec0b98dc9006a 0x18a42d381e903be) (w 0x203a0a5c2a31382 0xb546038dab0be6 0x52c76184790f4a 0x13443d282830f5e))))) (q (q (q (q (w 0x29e43d6869d0b36 0x13dc1eb83cb0fa2 0x213c4c484fb14f2 0x25c43fd806900ae) (w 0x25644b884d10cfa 0x26a427d414b89f6 0x52e4c4814b054e 0x1fac2cdcd911bb5)) (q (w 0x1eda2d3c1c10fa2 0x26a23d7c80f02fe 0x13444c489e314a2 0x15c427814b09f6) (w 0x111c33d47fb80d2 0x26a2223c4f71592 0x141c23c867b1952 0x111c1eb83cb0b42))) (q (q (w 0x13443fd869b1312 0x1a402b814b09f6 0x1a62ee842880af 0x387a02bc0570fc9) (w 0xe0c0a5c48701c2 0x142428381530286 0x1fbc3c7811b0853 0x1344309844d0fca)) (q (w 0x13de66b8874888f 0x258a223c4470f59 0x1f9c2a787ad1b22 0x58a27dc7ef0fd6) (w 0xe7c1a847fb8076 0x3cc450887ea873f 0x1eb446387a50fde 0x8fc796834c90ef)))) (q (q (q (w 0x3b0c6c889150486 0x14c5f387a50fde 0x21dc22381410d02 0x20b4442405380ae) (w 0x14c27d8f890f4a 0x262452e84f509a2 0x1eb443b8057088e 0x15bc77140538fa2)) (q (w 0x44c1cd82770bb2 0x126401b823d07be 0x3e2448a85090852 0x11343f287ef0f5a) (w 0x9de44283710c26 0x9da214c08d005d 0x111c0298a5d0d36 0x19f426880571312))) (q (q (w 0x14e3e8805309a2 0x14e0298959088d 0x9de2e18c9713f5 0x111e137826902e5) (w 0x1a441eb8ac91089 0x14e02b80530c92 0x26a415383e91dc9 0x14e0298989054e)) (q (w 0x35b202bcc790fdd 0x369c3d444fb8046 0x19f66c882da8bb3 0x19ea435c86b02e5) (w 0x275c3d948778c96 0xcdc3e249598fea 0x940d049638f2a 0x31145dd823692e3)))))) (q (q (q (q (q (w 0x54c4198da29313 0x27ee0ba8e349353 0x137a50ec8c70aed 0x123437e44df8046) (w 0x8f474a4a518912 0x19ea546c34f1b7e 0x53c0b14aa599a2 0xa7614e8d769573)) (q (w 0x2bce051807102c5 0xf8428483c50bf1 0x2cb61e483f29643 0x53a59dcc050aed) (w 0x35c3564b49841e 0x1c5e280871696bb 0x2b225b3c5e11759 0x2be43048b270b9e))) (q (q (w 0x1bca5b4c16d0ada 0x87a5b9c42d0166 0x69c5f04b8d834e 0x884055804f002a) (w 0xaec0ab81550446 0x263e2ef898e971f 0x2a025c8ca03041a 0x2e340c34a818362)) (q (w 0xd445c7834e972b 0x41c0548152971f 0x279c17240a981ae 0x126c23a867f071e) (w 0xf4c5774ba78076 0xb1408780d0975b 0xc8402c814f088a 0x2eee09880070646)))) (q (q (q (w 0x1e8a5dec1cb0631 0x3d6c39147a38496 0x3aaa391c69b0b96 0x3041d94bd18116) (w 0x3a1c11d40c1826e 0x78c16e8d39046a 0x64c6354bdb8bca 0x1f825f0c2e505c6)) (q (w 0x6542a54bf18c6a 0x2fde20284b097e7 0x59a602c1370a05 0x2de45754c078076) (w 0x303620284b496f3 0x1e92620c50f1035 0x3c442e04c5d84c2 0xec61e583b098c3))) (q (q (w 0x31d60b981db16cd 0x2fae12d8beb16cd 0x1bc60f780670de1 0x19da3c8cb870f21) (w 0x31e64ed8b8799a6 0x1ea20f6c6f103d9 0x1bc64a087c51846 0x25066c289a90f85)) (q (w 0x28024d4c5c3192d 0x5ca63dc5a10792 0x2c6e57c8b6b1636 0x31fe2f0825b1839) (w 0x271e30e8283138d 0x1a62e880690d29 0x1fb42878e830a51 0x325c63f89c6992f))))) (q (q (q (q (w 0xd8403487e90a1e 0x1f9c33f854d0ad6 0x18cc57c8b6b02e6 0x2c6c32487ed0ca6) (w 0x294c30e406996a6 0x271e03487ad051e 0x1422529c8991151 0x2a2e268868d1516)) (q (w 0x1efc34a85ab16f1 0x1fb40348655138e 0x5cc2b68a8a9637 0x14a2545c65518fe) (w 0x2a2c3d28d9112ba 0x2d4c4e387bf0fce 0x2a2e58d87ed00d2 0x3aea55acab51835))) (q (q (w 0x87c6638013009a 0x7046c88c270b1a 0x2a2c2f08aeb0f4a 0x195430e8291050e) (w 0x1f443d687e70c66 0x271c3df8b5300d2 0x1fb4287867b0fda 0x271e5a987e7108a)) (q (w 0x19c4918a530761 0x245c2ee85c30b42 0xd82529c9c70fd2 0x1a5426883cb156a) (w 0x170c2d08a530ca6 0x294e4e387e90bba 0x170c5298b190a35 0x271e5a989c70fd2)))) (q (q (q (w 0x3252529c3510fa1 0xe2c2a04a8b8312 0xd9429349d993b2 0x15d60dd8574956b) (w 0x1efa58dcec30fa1 0x1eb23fcc7e50ff2 0x22c411c4b79851e 0x75c3d24c1b8d36)) (q (w 0x328e4e587ac992f 0x2bfe1728aff0cfd 0x183a654c47916a5 0x19da661c5650bbe) (w 0x95c5f74cc98a62 0x9c1bb4cd183ae 0x336e01d84a299b3 0xb6267cc5ad0d0d))) (q (q (w 0x8346a24d058432 0x8dc4b882349a1f 0x346e567884492e3 0x1aa268fc0c7055d) (w 0xb6415b8d2b815a 0x94c127834d05aa 0xadc3544d3d86a2 0x7942f2839e8d53)) (q (w 0x17241d388be873f 0x75c76c8c4c917f 0x18cc2d584849a8f 0x35464c88690890b) (w 0x8e42a2838b19b1 0x17842b2818d1986 0x330e1668e348a8b 0x3366306823d06a1))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a6aac2f50ce1 0x142a5bace0316ea 0x32dc3074d5788f2 0x12f406284209ab7) (w 0x17743a64421887a 0x55221ec2a302e2 0x1343794d6580fa 0x4744f680af0856)) (q (w 0x54c0aa800f0286 0x142428383830232 0x27b61dc83a2823b 0x12c00781c711f1) (w 0x35b60a98155062e 0x35de23d847f0df9 0x23e26c2c4830a15 0x6b400681fb0582))) (q (q (w 0x4241a880a9020e 0xcbc345400d82ae 0x41e31a86848153 0xd341268251123d) (w 0xf9c4594109869e 0x145c5da41ad87c6 0x131c65784c88583 0x2f4c02e8232898f)) (q (w 0xd32345c0f505ba 0x55c0a98049001a 0x22c140400d8fb6 0x32140ccd70476) (w 0x1ef2006c7db05fe 0x1f2248fc7cd05e2 0xc62657c805024e 0x9845df4d8f851e)))) (q (q (q (w 0x36864b589c69b27 0x116422d842b0821 0x1a1c21b86428823 0x1a9a6d1c32f0152) (w 0x54470d83150652 0xb5c7008ec89b4f 0x369e4b08da702a6 0x1c09b874f0765)) (q (w 0x36b606d88328e9f 0x4426a7c4f11a9d 0x6ec4474037806e 0x6cc428488f9ca2) (w 0x37160f285e5046e 0x2646349899115d5 0xb8a04dc09b0221 0xe5479c48a19142))) (q (q (w 0xa9c5bb857706ba 0x38146224dd18536 0x32226e9c29b080e 0x118c66d4c898bca) (w 0x5166be814499b7 0x13ec7af894502cd 0xb7414d8d4b1836 0x1a6c63580f51a0e)) (q (w 0x27c278840889f7 0x218a04fc26f02c6 0x9f4549815303de 0x27c281427d9f16) (w 0xe540b681bf04fa 0x1a540a48162813f 0x2bcc7af820d0646 0x58213ec29b1fb2))))) (q (q (q (q (w 0x3aa41a985351f0e 0x5cc13e81670c0a 0xe545bb809f0813 0x341c16e80d5054e) (w 0x35a427d801d01fa 0x31ac07a835d01a2 0x102204fc29b054a 0x19ec33f8d6b0ae2)) (q (w 0x13ec00e8d07013e 0x31ac07a835d1ad2 0x23a463d409f8536 0x20643f144098d36) (w 0x1f943f687e90fce 0x21646ac88f09033 0xd945b9485986a6 0xeec042862108b2))) (q (q (w 0x143c283815702a6 0x1fb43f387e9199e 0x35414184a71f2a 0x31ac07e80f50016) (w 0x31ac07e8503054e 0x23a607e850290c7 0x54c04286bb08ad 0x392235dc9ab02ae)) (q (w 0x352e1b088f18ca6 0x333c35d87f11336 0xc1c2538f950fda 0x27c34d800b01aa) (w 0xa9c07e851b01ea 0x3f4281886318d6 0x12a43be486398d6 0x1aea3fac8010fea)))) (q (q (q (w 0x1aee3bd87f30906 0x13ee27d88630f49 0x2a744548a5d0279 0x2e2c4c347f395c6) (w 0x2a76618867a90c7 0x2e943f6861d0c66 0x5cc0ef87f311d2 0x39542b4850d0a3a)) (q (w 0x1a6c04f84fb0a96 0xa6c15282a70506 0x27e635802b05ba 0x34ec211843b0cf5) (w 0x32e413d81628877 0xa9c152829b0876 0x31ac07a80fd10c6 0x13a40b1427b813e))) (q (q (w 0x24bc2c8868e8877 0x133a274c4c90996 0x359c21183230b3a 0x12fc577442389d2) (w 0x1a4a274c9870d1a 0xc6c27486951d0a 0x216421d44238846 0xa9c34e827b0846)) (q (w 0x27c07e80f5054a 0x115a13dcc6b0426 0x2522211c50719ee 0xf1c555443b8492) (w 0x3f406a82a5054e 0x9ec3d28851013e 0x9ee6358d0705ba 0x4844d886ad1aed)))))) (q (q (q (q (q (w 0x13ee35d880689d3 0x26c421f83e109d1 0x2140a984fb136e 0x29145b144e982ae) (w 0x13a627488271016 0x9243ba8d850fa5 0x33a421f854d0bf6 0xf8468944fb8a16)) (q (w 0x333c3f287e3010a 0x225427d81570fd6 0x1f8a27dc7f51032 0xf7c771827d09d2) (w 0x2c06a82a7060e 0x7407e80f51a0e 0x1f8a13ec29b02e6 0x15a413e87771b0a))) (q (q (w 0x2c27d8a111caa 0xac04f827b01ea 0x35416e8c6b01fa 0x2062015c283054e) (w 0x1e94428869d0bce 0x341c16e82830056 0x9ec04f8c6b01fa 0x27f47c5402b854e)) (q (w 0x2eb2015c29b0056 0x9243f5409f8792 0x387213ec7d104f7 0x1d8a1e4c16d078e) (w 0x20c3b287691832 0x1842274c27302ae 0x255402085cf07de 0x1060df8397021a)))) (q (q (q (w 0x10413084e90f49 0x15b457c86790c66 0xa9c14183c902e6 0xc16e80d50536) (w 0x78c6e940418056 0xf262ef8c12821b 0xb74153851d0082 0xeac4b58b528083)) (q (w 0x245c2e18aef0a36 0xac153804103d2 0x2b2456781008083 0x18042e982108757) (w 0xd7c0378cdb0d3a 0x43400182a50756 0x5cc0ee856b05ba 0xa9c0208b770ada))) (q (q (w 0x2062037c02b0536 0xec0a981130992 0x51456e80d50202 0x2e2c54a851b0986) (w 0xa0c037867b1a76 0x5cc0ee8003054a 0x1045ba8b770ada 0xac08682a70536)) (q (w 0x3064401404185ba 0x30643cb406f900e 0x1be037811b0f36 0x1bc3ca811b1001) (w 0x436319806f82a6 0x5165c58c391ad5 0xac001813914cd 0x6ec086867887df))))) (q (q (q (q (w 0x4360868b708987 0x8cc75084c31ba2 0xb7406a8283119e 0xa9c1f7802b03c6) (w 0x146a1f7cad10082 0x2f6c6b7846d1442 0xac16e82a718b6 0xac001810107de)) (q (w 0x1e92080c7a5054a 0x179c08643ef93fa 0x299c34e81390d16 0xc06a82a70506) (w 0x1b2c62d81e30202 0x1043d2802b05ba 0x8cc0dd8dd08203 0xa9c5bb8ad1119e))) (q (q (w 0x78c02082dd0536 0x3a84080410d8056 0x4063d2810d0056 0x1a740a7803b01a1) (w 0x27442b885e914ba 0x13d45dd410d8cfe 0x3134329810d0756 0x3874191816d00b2)) (q (w 0x4360018a970262 0x39542f481e915dd 0xf2c1eb8bf90cea 0x17a2261c35f09da) (w 0x1a5433a85c91caa 0x336c34e84c30d26 0xeac232835b06be 0x1fec34e44c38006)))) (q (q (q (w 0x6ec2f4835309d3 0xa6c2ea817313a2 0x19fc02081010426 0x159c09c806e89eb) (w 0x13d467283610646 0x194c31980d50506 0x434261867f0cf6 0x10408082130536)) (q (w 0xa9c15282dd0056 0x17247a6817280df 0x19fc34a806f15c6 0x434261867b0ca6) (w 0x10408082130536 0xa9c15282dd0056 0x13d6783832280df 0x6f41b083d919c5))) (q (q (w 0xc6c70e81bb0ae2 0x194c03784f500be 0x434261867b0cfe 0x35414d82a5054e) (w 0x404109802b05ba 0x436562806f8082 0x19ec087844501a1 0xa6c1528145029e)) (q (w 0x43c02c8322821f 0x1bc015810d0262 0x6ec2f4835309d2 0x10408082130ad2) (w 0xa9c037829b16ee 0x311c236854a8083 0xd4c0b1406f8d36 0x5cc0ee84f48203))))))) (q (q (q (q (q (q (w 0x106015829b0082 0x35402081e91169 0xe4c596402b8056 0x43648783228083) (w 0x23ea087c69b03d2 0x79478041318c72 0x23041318d28828b 0x77634a84d106a6)) (q (w 0xa9634d8a8300a5 0x25cc31584b70e51 0x5cc12e8a8a8727 0x8f477185f887b3) (w 0x16ac460835304c6 0x77646087eb03ba 0x142c7c2886f1f31 0x130e14f82e2888b))) (q (q (w 0x254a274c9950ee5 0x2a944af829f0a3a 0x18fa27ac1951af2 0x98c1138d1906b2) (w 0x146c0ee87ef047a 0xb1c14f8d0b06a6 0xb8c5f482831182 0xd6666a869b05ca)) (q (w 0x1fac2a78ee30bf5 0x99411e87ef0fce 0x2df467444fb84c6 0x3b74284443f887e) (w 0x142c21f815b1dc6 0x98c11e85011dc6 0x3547d38fc904ca 0x42c784443f86b2)))) (q (q (q (w 0x10fc5b5865508c6 0x10fe1a9835909f6 0x176c1af83d71d7d 0x18428e85030b4a) (w 0x1740ee89530452 0x42c0048aa509ea 0x5bc66a885f01f2 0x1b641328d1506b2)) (q (w 0x35e414f81950d36 0x11e4574410b887e 0x994471867b09f7 0x98c0858d79058e) (w 0x53a2b8c43f0db2 0x13d402e884f00aa 0x2a9400481dd0af6 0x11b423180fd119a))) (q (q (w 0x42c0b085710a02 0x34541328263058a 0x10fc0ca86d91af2 0xf6202ac16f06b2) (w 0x228202ac05519aa 0x135c10e410b81aa 0x229c6f98d2083bb 0xd661c28a8084c7)) (q (w 0x314a1ecc64d1c05 0x179c62380031812 0x239c251443f832a 0x177c7018b530886) (w 0x24a40a4855c8947 0xd4a27ac31f0646 0xe5450e422f845e 0x22c455282c70cf2))))) (q (q (q (q (w 0xd4c11882e104ba 0x62445e422f845e 0x8bc7c5423182e6 0x42e0858152845f) (w 0x3e2a117ced1045d 0x279a02ac22f00aa 0xac172422f8a6e 0x15c661582208abb)) (q (w 0x28c22c8c8371f6d 0x1f722e9cfb71e0e 0x18063ec87d71832 0x2aa2345c17115d5) (w 0x120441f468d89da 0x10a621481648d1f 0x23c235dc5e10c1d 0x1204283472986ba))) (q (q (w 0x15762ae82e08ed3 0x1dd61ae84131789 0x30ea35dc56d0d75 0x2b24498479789da) (w 0x63c2ae479b86c2 0x1f4e6bc803a831f 0x271a3eec5011095 0x178c62547f38c0a)) (q (w 0x10f62f0843c8feb 0x1c5a1c9c2a50725 0x179c3fe4717800a 0x201e2ee8e088ffb) (w 0x1d02413c5e71761 0xd6c416474187ae 0x30600380c0905b 0x2a120a2cd0f0289)))) (q (q (q (w 0xd7453c48378936 0x213e2f089889097 0x3682063c0c70e79 0xd7401e473d8c0a) (w 0x1fde2f087f6807b 0x1e5a2a2c2610a89 0x7946a347978976 0x151c232867e90a3)) (q (w 0x11962b4819105ca 0x151e0f285e5046d 0x1dd201fc663007d 0x5b452747758a02) (w 0x1e362ee878c90b3 0x2e9a01ec3f10079 0x126c6a0486381f2 0x1db60ac876c9143))) (q (q (w 0x1462453c35b0ae5 0x108431748b58ad2 0x14fa466c3210d26 0x244017453f8272) (w 0x238e11e8e108123 0x2f5a474c62308dd 0x6243d248f1866a 0x8be1c7822e925f)) (q (w 0x22021c7c055180d 0x244c6e248818c96 0x257e49481729263 0x209a498c93118e1) (w 0x16924b5c1730aca 0x220c12d860d1a06 0xd824c4c5c703b6 0x335c2e788750b9a)))))) (q (q (q (q (q (w 0x117c1b7837319fe 0x984465818d0c12 0x31c22e6c69b0aca 0x176c50048cb821e) (w 0x271e6b982368bb7 0x3d8430349e79226 0x30842e28c7b0c1a 0x1f944d987f0943b)) (q (w 0x18ac3198a710a02 0x140450085ab082a 0x1ec21afc69b06be 0x2ed24d9c77b01b6) (w 0x1eea086c69b021a 0x291641487871216 0x1dec404890b0f61 0x840884a4f89ae))) (q (q (w 0x2fba533c0f708e6 0x78c34d86cb1c1e 0xec533800914f3 0x293c5224a67818e) (w 0x2f545338a459f12 0x18ac2248633169a 0x31c5388501082a 0x293e5af835d141e)) (q (w 0x1f54533c2ff0ce1 0x1f82540c77b1f32 0x135c3c38f8d14ce 0x299e7c48e891502) (w 0x9c01680031205 0xec07c847306f2 0x293c02a82a714ce 0x2d345af835d0d36)))) (q (q (q (w 0x10543158633141e 0x293e538850106be 0x29dc66b8e051a19 0x1b8407c81950012) (w 0xec5118b4d0d36 0x26c0474a67949e 0x4743cf409b9206 0x109a53bc80b0f9e)) (q (w 0x1f4453b8a9b11a6 0x10c0ac8c771412 0x2fc04d818d0222 0x288c5338bd5000e) (w 0x2d7c1ae869b0076 0x11245a68a0f0506 0x14041af84150c56 0x291204dca4f14e2))) (q (q (w 0x109e3158633169a 0x26c5388501082a 0x1dcc17f87cc94cf 0x26c5a68f8894ef) (w 0x1dec5b787c29503 0x2a0e50387f109ae 0x288c0ca806f17d1 0x3a2454187a500df)) (q (w 0x140404d8a671502 0x26e5278b4d14e2 0x109a533c5011ee1 0x26c02a8a710a02) (w 0x57c0214427882a 0x182469440438222 0x306c11b85371c56 0xec458815f011e))))) (q (q (q (q (w 0x56c63b816d0d36 0x5cc0f88bbe9503 0x109c01d88b11502 0x1400380bf08e6) (w 0x140404d805517aa 0x10545078a7116be 0x229204dca4f06be 0x8b40b98eab16ce)) (q (w 0x1a6c3658bef031a 0x8b643a81e3054e 0x1fc21afc2f10699 0x140451187e5045a) (w 0x29c4507809b149e 0x8b401d8a44845b 0x18ac319809b054e 0x10545388a0f169a))) (q (q (w 0x2a7c787409b8a02 0x119c2a5819b031a 0x140434d89f110ea 0x13da116c2a70136) (w 0x109e0c688270376 0x5cc2b288ef0a85 0x13de34d8d310b9e 0x189c1b78b5b08e5)) (q (w 0xa9434d869306c2 0x123c6aa87ac904f 0x18cc452c7770fde 0x2124233862b1163) (w 0x3fc34d882706b6 0xd82424c2ab054e 0xa944248a6309ee 0x11ca116c22d0136)))) (q (q (q (w 0x58227bc62b0cea 0x2a7c0b18353088e 0x8b61168b0110ea 0x334454f8bd102c9) (w 0x21d40b9803b0d36 0x8b401d8427045a 0x1c40a7422d8d36 0x5d406d8e8e884f)) (q (w 0xa9c3d6869b0a96 0x288c01d83730eee 0x135c258422d845a 0x1a52424c7e50fe2) (w 0x44c42448ef9a6a 0x18c428083fb0642 0x6dc0b982a511de 0x18c423385410a96))) (q (q (w 0x2122116c69b045a 0x18c41fd853b1186 0x37ba507c501045a 0x1fe433784d509a6) (w 0xdec3f287ad0fde 0x305c1b04a458a9a 0x6dc0b981f3148a 0x119c34d854b0a82)) (q (w 0x11a4171850107f6 0x18b43198a0f19ea 0x8b404d82a50c62 0x1d646158d968c5b) (w 0x17405181668eb3 0x31dc54d4a0f829e 0x1fc45078a090dda 0xa94106820f0c06)))))))) (q (q (q (q (q (q (w 0x1543d28a070076 0x1bb454d46038a02 0x281c63b8a090fe2 0x1fc2504c5010f4a) (w 0x53c03182110cca 0x1e9450382a50c06 0x117433d8a0900da 0x2404d80d11a4a)) (q (w 0x33340c881730332 0xab42a581950076 0xa0c2338541083a 0x1a4c34d822d0c5a) (w 0x18b411682a5199a 0x343416e88268423 0x5b434d85d10baa 0x180e15286490d2a))) (q (q (w 0x19962a5846d05c9 0x14dc33f4a098d36 0x13dc2a04a0f88c2 0x282416e8a0f09ef) (w 0x6443324a098d36 0x2824330860302e6 0x18ac316809b0d36 0x44445246038422)) (q (w 0x19243198173037a 0x2a1c1b08c170a86 0x282660b81728ccb 0x1a6c2a584610cc9) (w 0x2fc05c809b054a 0x18b4116860317aa 0x3ba22a5c2110c56 0xec452466594c6)))) (q (q (q (w 0x305c4134a45831a 0x152c3328a4502e6 0x18cc04d82a50c92 0x180c5ea80bf0c56) (w 0x152e316822d0422 0x53a27bc69b09ed 0x76c160407780ee 0x1d404e83dc8ccb)) (q (w 0x1a6c6508903011e 0x1d628083b5054a 0x1fa43f888ed0f1d 0x1dc28087bf1b2a) (w 0x1d615280750f4a 0x11457987550ae1 0xec3d2809506a6 0x199402081c1040a))) (q (q (w 0x158403a8a6d0582 0xd8427b8a0f0a86 0x27c45808a6502e6 0xff405c80bf0a96) (w 0x180c5ea8005000e 0x1a6c116862d0422 0x1762020c09b0a02 0x3440a78c2b1b2e)) (q (w 0x43c48789131176 0x83c1a98bb5000e 0xe64500820d1c56 0x5b42bb835b1ad2) (w 0x1d63d2803b0d36 0x5cc0dd803b0201 0xa9404d804100ea 0x34b450040778a02))))) (q (q (q (q (w 0x30ac051809d80e6 0x6ec03b857f00fa 0x1d42048173037a 0x140434d803b0f4a) (w 0x1d6020809b054a 0x20143e48dad0f01 0x76c4b840778f6e 0x35ca108c1730203)) (q (w 0x842116c69b1ec2 0x1a0c06942118d36 0x21bc3e442c19e1a 0x29ec3f244f7900a) (w 0x5642b8cee30a97 0x15fc6e481110582 0x1f428083750136 0x6dc0de8cdf19ae))) (q (q (w 0x19d403a822d0422 0x1d61ba869b0082 0x1a6c1ed83cf0b41 0x1f40518ae8845b) (w 0xb0412f8ae88583 0x76c0b98409045a 0x19fc23c8ac91842 0x5ca160c5010d36)) (q (w 0x308411c81db0372 0xb04564849710fe 0x1a6c03e867f1122 0xf3e448857e8583) (w 0x102620e80c70c61 0x3e42160c2c1079d 0xaac18d80d1029e 0x11e422e8631137a)))) (q (q (q (w 0x34642ed822d0cfe 0xa94280869b02da 0xf3e160803b0136 0x53c1fd8c770ff1) (w 0x3c8c2ecc0d117aa 0x26c1528501000a 0x13ec20446038076 0x25402280090146)) (q (w 0x31ec500835b0c06 0x8140f082070412 0xec020869b03be 0x1762022c50102e6) (w 0x1c087890f00b6 0xf3c0228bb50b52 0xa9403a82c10076 0x11634d85010136))) (q (q (w 0x176c116814f1e1d 0xec0ef831b01a2 0x107408788cb176a 0x33d433089f11e92) (w 0xa94280869b008a 0x63c0b940458136 0x2ed400489c503be 0x1d608782a7133a)) (q (w 0x7ac116890f1571 0x154152869b0bb6 0x1b8403a803b01a2 0x140404d8041008a) (w 0x81c09f8ab8812b 0x154152809503c2 0x1b8403a803b01a2 0x140404d8041008a)))))) (q (q (q (q (q (w 0x243c02d8ab880eb 0x34403a8bb50b52 0xa94280869b0076 0x11402a86e10136) (w 0x5cc0ed89c680eb 0x3dc406a807d1b12 0x232c022869b1282 0x4fa04ac50100ea)) (q (w 0x2740a7410f921e 0xa94068809502ce 0x1a6c370810f0136 0x15403a85011196) (w 0x279c5da4095808a 0x36240b981db013b 0x11403a809501f2 0x272022c5010d36))) (q (q (w 0xf40b340758d36 0xd845648371012b 0x5cc04d803b10b2 0x1a6c50e8a010b8e) (w 0x18c204ec501008a 0x3e3a087c41d0556 0x7ac0878009013a 0x287450085c7176a)) (q (w 0x11401d85010d36 0x119c01e8758813b 0x7ae28081e188ba 0x27c4103cac90cfd) (w 0x1640a781eb045b 0x243c3d282a503d2 0x15bc01d800701a2 0x5cc04d809d06c2)))) (q (q (q (w 0x1a6c50e8a010b8e 0x27c202cc0450a02 0x25a40a7820703c2 0x34448787a5054a) (w 0xd842b7803b000e 0x28042e381730136 0x16c0228501143a 0x27434d80590b52)) (q (w 0x119c01e872a80b3 0xd8401d87a508ba 0x28042e381730136 0x1a6c0228501143a) (w 0xd842b7822d00b2 0x28042e381730136 0x1404022869b143a 0x1aec65b8166807b))) (q (q (w 0x3d243308e2710b2 0xf449882610136 0x287450085c702e6 0x2a2c34d8501008a) (w 0x171c0b9803d04c2 0x1142808a1d1402 0x6cc659403d8d36 0x1a6c670804595f2)) (q (w 0x16e0d982e480b3 0x11a402d8eeb11e5 0x5b434d805913e2 0x2abc5e482e480b3) (w 0x38c43f5409d8a02 0x7ae3df81e18fe2 0x3eda116c7a5140e 0x624116897908d2))))) (q (q (q (w 0x16604d803d00b2 0x272116c3af12f1 0xe6c426405980b2 0xec02a8c90813b) (w 0x17409f42c184b6 0xf3e0388166875f 0x8b4204c5011f91 0x8ea116c2e501aa)) (q (w 0x18c22ecc90303b2 0x58a16ec2dd08d2 0x189c71b45db80aa 0x34bc24d88910732) (w 0x10404d8661106e 0x8b401d819305ba 0x3ad40ec81728733 0x117408881650142))) (q (q (w 0x64c1cc862b0012 0x1a6c06985db0076 0x16437080550136 0x1fe2050c22d05ba) (w 0x1f1a069c7e509ae 0x1fc21ccc80310de 0x18ac069c3fb01a6 0x1d6c23945db8a02)) (w 0x34bc24d88910c4e 0xec0c985db0cc2 0x8b416e80410136 0xbb7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,72542633271599188418961430),(21,1121499123834839191),(27,7969898747490334834823),(29,14966702233),(30,76171292811811633061617844),(31,1035949972367917177),(32,8966158075596545646772),(33,534850550383464911527149207686),(34,75264524606075120815317161),(41,133605495619799),(42,1581239),(43,138555110080629),(44,623995230382305989514925342889),(45,100617193595030),(50,34759827421229969580310534),(52,1139547611097399479),(55,8523413698179574980783),(58,623994324019996187069093634218),(59,8855419042366147985520),(60,981902378725490711),(72,59848248285541806252294279),(73,9335146994218279608473),(74,596752388456989396939947974808),(76,1135033564565127261),(77,8966135555948604465332),(78,39216931939441972540383522010923368584),(79,1090000316467355818),(80,623995230382305989514925342876),(83,309520072802661997625461055560),(84,563009333223759931),(91,134700644655253),(93,954879131560116373),(96,8634076146022420242579),(99,8486475169636828995731),(103,12953395367),(105,138553096560826),(111,544983387358937113),(119,1117019166324744326),(128,589330491578065396123341004968),(131,563016481593196636),(132,1747463180235800593),(133,100609340956698),(134,8670987650769452753066),(135,1094498968694907027),(139,224852074258438),(142,50583642267677),(148,9150666050929243381894),(150,16644243536),(151,1094443435035205691),(152,2454461274771610029127131088437254),(157,102265051635847),(161,6107537434),(162,1058470169796796589),(165,164715608954881166892338476180098538225687),(166,837753097467387918),(180,13282196227155414196269),(181,222104838832168),(188,4243161012349788348427),(189,544992186337779753),(195,252556090431459955862663413800),(199,1121499123834757255),(205,71939609680754869359984774),(212,108807751488354105707528262),(214,213310893596689),(232,17531121683048928624328710),(233,67959114041414731755368597689827967020),(238,68725584355387),(240,1135039051855257647),(245,1135039059975479343),(246,599233709365912283562754015403),(254,1866202061346350925282251137851418),(257,4612231004014911168541),(259,136904768676044),(264,581901339926824181354634535080),(270,50583642497083),(278,8966135555948604219558),(279,131957033328807),(280,589330187723301519778324537516),(305,571994191506921224460878184603),(310,9187564047073665196177),(315,9335169526511544615112),(317,131945757810735),(318,131954280636463),(319,8634112159971199967296),(320,4868367622369997219398796692471947),(331,34456378341592113434738703),(332,34456525915544701768908806),(334,118209782390931),(338,133605629862103),(348,112434676557185976996888658),(350,8966104026351018393747),(352,1085490118025158829),(366,73450582474330965766627479),(384,981890282352779328),(398,842273747579052207),(417,37478951172067865624117276),(421,589330187723265483283046154375),(428,36271648864106050285371436),(431,66524816048183),(442,9187577560622870315190),(454,74961592138866218084008086),(455,122607828844688),(457,1099011914909606109),(460,1053962172055240718),(463,1058448728513847352),(468,8634076146574324023435),(469,9187455941986816770182),(471,981886983751221391),(472,121510666264714),(473,8634076146023963771018),(477,58830449516621),(481,119857237680263),(483,1269782),(484,1121528813870399654),(487,864786246748274829),(488,1117024661197561903),(490,8781708637711677890730),(492,1121529914053157045),(500,118210050842771),(503,12953485358),(507,16107839632),(508,14295900304),(510,133605830647955),(515,1085468127255675049),(516,122609976426518),(519,972895727079022663),(520,102158438020456770957393938),(528,121510397894811),(529,8191340741713736687638),(531,8117346601489736564881),(532,490282290453460200168900067463),(538,282266651374322594358569009170),(540,999919527894032538),(541,4612194984014522097711),(542,1094507216642728117),(543,69823804974938738677637293),(546,9150589465541623808014),(547,106114953126033),(559,9298244509318174343337),(562,1121523315976364201),(574,36573289955642605348159528),(578,74055450753084659509764157),(584,36271058496239748084465688),(586,139103993290957),(590,102816619577490),(593,9187564043225508741272),(596,6107619353),(597,8929282590301354418349),(609,133602945179798),(611,67103500542408130997485714),(621,1089973376687399081),(623,8929224050653896237191),(625,1035934027704221720),(628,56220658967276348559015992),(634,1139522318705795242),(635,1080983769819512846),(637,16107905168),(638,8966117539351138853014),(663,1117024661869609007),(665,20771540473459218341595872759017537576),(666,8855504605810728960144),(669,14631256091),(671,986391134678147211),(674,8892371099301103132841),(675,1058448728581857422),(677,16913219664),(686,136901748514982),(689,9298244509318174605513),(696,138554573013136),(698,1117024664621465777),(700,10200997902),(703,12215058446),(705,100065759207472),(712,133603213631635),(716,15906463915),(717,8486321991165344604202),(723,8855473088860211470383),(734,33853944816841031007174696),(735,2515318406498379772374779905572936),(742,601711705507443275628719497385),(745,16308986039),(748,71939720181062681534709902),(749,5111768927291850666107917877805209),(761,544997683224911928),(768,73148646198845036336513074),(770,139104932995265),(773,71937727887666724293689483),(779,4317056072838673784854),(799,623996742129952889802278699058),(802,112434676561689027270869044),(803,112434676557185976996626482),(812,1139545409590984885),(813,1139547061408899245),(814,102262970523696),(815,544997684231733304),(820,544757696995541912651406917772),(830,8486321959278500765718),(833,1094498968694833299),(837,1089973926376087722),(838,139104395944141),(839,544999334170386519),(844,981886983817609243),(847,213856219643910),(848,563016481592983602),(849,216055242899462),(850,218254266155014),(851,213308745809960),(852,34456636623030742931537938),(853,222652312666118),(854,224851335921670),(855,224853617901608),(857,1058470171944280203),(859,9335052420824926757018),(860,118477903405421912725274630),(863,282277532887434866873424109578),(864,216057524879400),(865,5111783787106347402141972267663531),(866,220455571390504),(867,216059672625224),(868,3187043),(869,1004405532986228875),(870,162181455118376),(873,3186987),(876,127005875372207),(877,3186995),(880,1094498968694874259),(882,14630756445),(883,1085463728873414795),(886,138548934615101),(888,70730646787499302584705038),(889,3099395317538511470598),(890,3187015),(891,218258695880776),(892,3219787),(893,222656742391880),(894,224306009833544),(895,3285323),(896,133605092679827),(897,3318087),(899,3187019),(900,3285329),(902,3318091),(903,3318099),(907,1035948325248360595),(909,100617260572810),(911,35738087784477),(913,9335110969819709972653),(914,37480131907821365445066780),(916,139104932815061),(917,100065759854639),(918,4206317070396749398031),(926,1139547611097555148),(928,8929291606847599067341),(933,36573880323514957748928556),(934,1053945129088696492),(935,1053964373293752467),(937,981870490338172944),(948,8120926295),(950,1134993428028817424),(951,15503966254),(954,1139531116678127770),(956,117659959230487),(961,73450766923757856256327884),(966,9335137998015014060236),(968,1116998272919207993),(969,623992508675596551167242788890),(971,76473487310172899324944534),(973,75263823593769874975285383),(976,819750799357165583),(977,62125561430033),(979,34457559077345613054541847),(983,8855473083357954695207),(992,1117010367815032890),(997,72544183234957690970783804),(1001,1040454121751462041),(1006,1094495670428688586),(1017,139104932995288),(1018,1094503917638443174),(1019,72846414644858892733243558),(1020,119859250430034),(1021,122608432824476),(1022,1040428282691068039),(1023,37783359595004589324730440),(1027,1085496717511073962),(1032,9150670557278186627245),(1036,8929278100446696357938),(1039,10537279512),(1042,1058442681200550027),(1045,1094495120471548102),(1046,999917328266371207),(1047,8486186887577791701081),(1048,1117024659184681049),(1049,6107389974),(1050,1117012566838542358),(1052,12550815771),(1053,1094503917638443206),(1054,119311441690777),(1055,544999334170386520),(1056,1035947773545725979),(1057,1080990364070625361),(1058,139104933011672),(1059,3099395317540793450536),(1060,138553095503898),(1061,1035949974918717653),(1063,72846377850447738093035690),(1064,76473413397078220318564523),(1065,37480722275684918531293224),(1066,463901001410535466),(1067,12550619179),(1069,309521584033651431862675398703),(1070,100617059221639),(1071,100617059246215),(1072,76473524293741835720483018),(1073,75264487744112170787782809),(1074,1121529912375271603),(1075,62126769504303),(1076,8855301932278463569979),(1077,75264598474125007253766312),(1078,8966158069546815512711),(1079,6107389966),(1080,481917598943272974),(1081,544997682688041008),(1082,1094477525801844870),(1083,136905506881749),(1084,544971292731129894),(1085,73448995856160250357997706),(1086,1035928531555983534),(1088,75264598429080764441837767),(1089,1085496714558021771),(1090,1094477525533565062),(1091,12550815758),(1092,3691192334),(1093,139104596893867),(1094,68723839295544),(1095,1139543212648169641),(1096,136904768675993),(1097,1139547611231568050),(1098,16175161566),(1099,9335137999664885547210),(1100,1121530463808848073),(1101,120407060603014),(1102,707150362641645626),(1103,102814874558598),(1104,9187573043827760636039),(1105,9335115473419337425074),(1106,136351656902772),(1107,1117024664621465805),(1108,139103053766856),(1109,1117010367546597430),(1110,136905573982361),(1111,12953198616),(1112,136355885007000),(1113,213310893555784),(1114,1121524965713928361),(1115,12550815883),(1116,842269349062525062),(1118,71939720181063231424790694),(1119,9335110967619747274927),(1120,16174817455),(1121,1139547611231699122),(1122,12550619187),(1123,15503966383),(1124,1139547611231748312),(1125,8670987650769452753071),(1126,9335151513211137122482),(1127,1040432130981970062),(1128,9335137996364538454189),(1129,1134992872366907451),(1130,68723839205405),(1131,8781492448434473517195),(1132,8892402596457726746766),(1133,1139543212648112304),(1134,72846562326922064265871494),(1135,74962293218737005958398120),(1136,1035930179346415643),(1137,1071952929722081295),(1138,102816619372691),(1139,1085498366644265136),(1140,74055672591455035493900486),(1141,481918149437284378),(1143,1139531664554606765),(1144,563013732276854829),(1145,76171219038350535755694252),(1146,8486484158686758821927),(1147,16040878255),(1148,1918659564040838266886),(1149,32340684347767820887670790),(1150,66528238567449),(1151,481917598876090382),(1152,9150639008432972570679),(1153,71939720181062681064751242),(1154,121510666248348),(1155,16174817449),(1156,563016481593065532),(1157,66528238559257),(1158,463924642386993199),(1159,1071985919098314891),(1160,8892402629995381784720),(1162,66524816007216),(1163,1139543212648317098),(1164,9335043356444288893010),(1165,1071952929722843179),(1166,16980344949),(1167,9150449853946866901047),(1168,3173164278885084381190),(1169,1139544862318485724),(1170,9335052420824927125704),(1171,8191340775256492564627),(1172,139102986346675),(1173,16979501144),(1174,517946946456313882),(1175,100616656707630),(1176,71939757254718454488228009),(1177,7305586271207541497895),(1178,1085497268072161446),(1179,463901551636135983),(1180,16106790929),(1181,34457559077345613054541842),(1182,138546586230899),(1183,130304007086160),(1184,119859250954262),(1185,563012083009683516),(1186,8781474434036165386382),(1187,1094495120404332698),(1188,563012083009585200),(1189,7084252354570109820987),(1190,999917328870465671),(1191,8191349782456284315798),(1192,999917328870744214),(1193,74962256293718160435437736),(1194,134704738697353),(1195,100615380688935),(1196,8486466144289054720050),(1197,136903694131305),(1198,16711876713),(1199,1139531664017686696),(1200,17833685210871661313736710),(1201,8486340029207381065789),(1202,1094477526070509718),(1203,1121530454546858022),(1205,8892371099298821431468),(1206,1116992773347090480),(1207,100617461899411),(1208,71939572589096243238879400),(1209,133605831188693),(1210,1135026965348057115),(1211,1121530462063894697),(1212,1094498968359362743),(1213,50031470288921),(1214,562985691509047322),(1215,563016481593032760),(1216,68725584314442),(1217,1000292125991859179243174199336),(1218,8634076146574324023500),(1219,1121530462466654360),(1220,8892402629446565486765),(1221,1080992561818927196),(1222,8486322008206566809616),(1223,1121528813870252208),(1224,9335142493365686681770),(1225,3959660566),(1226,544997684231471129),(1227,68725584248858),(1228,3911052058430999183366),(1229,9335124487216131956941),(1231,62129655570505),(1232,6107627549),(1233,1085494518957400233),(1234,1810520),(1235,117653650423830),(1236,1139543212648177864),(1237,8389328925),(1238,1135039063196975146),(1239,100616656593031),(1240,8389353560),(1241,981884784526180375),(1242,5838921742),(1243,8389353552),(1244,48384350666807),(1245,8966176068551625236614),(1247,999917878962176135),(1248,8486502191785355919560),(1249,13356163207),(1252,626472622208528154501192302766),(1253,5838921754),(1254,544997684231815238),(1255,14161469587),(1256,136904701575337),(1257,1121529913046130869),(1258,15772475614),(1259,47832514355250),(1260,8781695141208057888977),(1261,1121530463808970968),(1262,1139547611231781084),(1263,85218325913682),(1264,75264598393051414915244183),(1265,1777756),(1266,1810649),(1268,76171514204273412018700455),(1269,1121529911972389045),(1270,1486237360491945994),(1271,8670969634721743126733),(1272,9298276039463033012434),(1273,8191322758107928641671),(1274,8892389112049741201553),(1275,136905573965977),(1276,8191340772507713495179),(1277,108809485518330779562426408),(1278,12953485487),(1279,1139544312226996437),(1280,8781713157805590659276),(1281,1121528814205984976),(1282,35737819283481),(1283,122607827943471),(1284,1139531665762582696),(1285,35738087735325),(1286,132504104632497),(1288,16175128798),(1289,76171219038350535755956428),(1290,224855966539786),(1291,224855966466058),(1292,1842040971433844776),(1293,9187573055923462799573),(1294,72846562340430665400033460),(1295,195164521971718),(1296,1121523314097250473),(1297,1040455773166362759),(1298,12282150963),(1299,8781713157805120503947),(1300,9187564043217320550460),(1301,139102986543307),(1302,118209782145162),(1303,106114953109672),(1304,133603213631642),(1305,8523395679382683443335),(1306,37783212025555049519997010),(1307,4612203982967640916019),(1308,139102986608851),(1309,1237018),(1310,864753258110713903),(1311,8781442908838840983698),(1312,134697892724818),(1313,36271907132035531643879464),(1315,37783101318056363772248104),(1316,98414076256354),(1317,3763460089243790032902),(1318,1139547609688015048),(1320,224306345377817),(1321,12885360688),(1322,68723839295536),(1323,999917328870269063),(1324,8781713157805590683853),(1325,864753254016565286),(1326,139103053611165),(1327,37480832969660159670714408),(1328,73148203422957272563351750),(1329,1085494518957662409),(1330,9187550532427432255689),(1331,1004420926887133198),(1332,1085498367919333552),(1333,562985691509047338),(1335,67103352950441142543343768),(1336,1139544311555875029),(1337,8191327264457341984921),(1338,8965959889170965151878),(1339,9150422813657874776121),(1340,69521462717971249627226246),(1342,1085496717980950733),(1343,1080969475900424344),(1347,1071983720075436198),(1348,120409074057373),(1349,1004403334030155945),(1350,1040432126820360252),(1351,8523395679932774531207),(1352,968390481809039495),(1353,1139543212648243401),(1356,73148203431966121018425546),(1357,563016480049340476),(1358,138555177205916),(1360,999917878961135639),(1361,134704335314994),(1362,1121515066753458342),(1363,1237006),(1365,599233709365912283561411625098),(1366,599233709365916789913845137612),(1367,133603213631654),(1368,1139531660124684344),(1369,121510733349021),(1370,468430992672743497),(1371,32038452888361113923944458),(1372,8117432168233254944908),(1373,522480784196984851),(1374,1121515062860415036),(1375,71939646596776408078729384),(1376,1139544862318362829),(1377,16711065689),(1379,1135039062459736208),(1380,136903762043084),(1381,8523395679932774801543),(1382,8781695141208057913558),(1383,136903761952921),(1384,1237135),(1385,136905372664009),(1386,17531416866987303042629638),(1387,1139541013624946888),(1388,75264155666690598900261017),(1389,8966117539901095518355),(1391,9335174029561080225960),(1392,162179173138438),(1393,139103993299117),(1394,139104932823221),(1395,139103993299149),(1396,16107307096),(1397,1089973926376145066),(1398,7674638247921580048399),(1399,1090000867967975594),(1400,17531343052985563827470346),(1401,515041091276092816812334497928),(1402,972895730300797011),(1403,102816619602074),(1404,136905372663977),(1405,139104933011688),(1406,1085498367650693201),(1407,9187523501482006995110),(1409,136905506881717),(1410,129205167079597),(1411,1094498968963309715),(1412,9335174031210750632136),(1413,8892393620597372199057),(1414,3691200537),(1415,1067475172176052429),(1416,9335174031209609765079),(1417,68727597441077),(1418,16979435613),(1419,1121529911972421813),(1420,139104933011692),(1421,136352328237113),(1422,76473745663681218024734920),(1423,76473745663681217957617864),(1424,7583932464),(1425,9187573052624927908041),(1426,819738705199775883),(1427,76171514199768713013887148),(1428,1269774),(1429,139104932790485),(1431,1139547611365736648),(1432,963856092365529116),(1433,224855966588942),(1434,134702725243034),(1435,12027736551604970209352),(1436,9335169523761758757043),(1437,72544146395566073649102998),(1438,1842034374364004401),(1439,282268465021333457680875208744),(1440,36272091640008665385730100),(1441,121510599155912),(1442,309521281802277595749064212552),(1443,8966176086144348250251),(1444,8744747577974642131092),(1445,1121529913046376658),(1447,1094477525197996179),(1448,66524815892497),(1449,136905372786904),(1450,98414009008210),(1451,4575337528514627559512),(1452,1089990971155439762),(1454,1841985993033465862),(1456,76473708765688922161709228),(1457,517963990832963606),(1458,517963990832963654),(1459,1085463729074946190),(1460,9187564047073866547369),(1461,139104932790453),(1462,30790016974873),(1465,28110587807869520008265734),(1468,100063276130355),(1469,111611974123661),(1471,74962367014719950362837190),(1472,8191327264457341853834),(1473,32038674276311596202786826),(1474,102816082509963),(1475,75264635318068610969821394),(1476,1058448728716075162),(1478,256731570193645609),(1479,35737349513230),(1480,1121528813870252205),(1481,8120926233),(1482,252556997199629658077849288746),(1483,66524816048153),(1484,224854087524358),(1485,68725651284021),(1486,1747432393037717551),(1487,222657211752454),(1488,35738087759897),(1489,1819489987075645487),(1490,120409073991837),(1492,129205167055002),(1493,1094503917571219669),(1495,3911052058430999224326),(1497,133603213615274),(1499,9003105602539030462620),(1500,139102986313901),(1502,481917599077490714),(1504,12550750355),(1505,6107144206),(1506,9335052420824927109274),(1507,824241198402494478),(1508,14631256215),(1509,1103514961828012178),(1510,9150670557827942441133),(1511,114912589840528),(1512,8781492448434943303819),(1513,98416425255046),(1514,8966135548799832473746),(1516,8486502191235264069766),(1518,1094498968963571890),(1519,1094498968963571893),(1520,842273747377504394),(1521,73450582456316567458594962),(1522,563012080190840849),(1523,16175055023),(1524,127005875363990),(1525,8892402627794412347534),(1526,1135039063399309484),(1527,1071959527463968938),(1528,9298023770806375309376),(1529,8781690634857772146863),(1530,31131758528153741401669642),(1531,517964540790104090),(1532,1139544860774793372),(1533,4280162589091381600311),(1534,164380478373928),(1535,517946396499173414),(1536,508942495712141337),(1537,16174817453),(1538,1004420377198420115),(1541,1139547611231699154),(1542,517963990765748250),(1543,17833574512392270791196678),(1544,623997044361407791257596911796),(1546,562982392705753130),(1548,522480785875066930),(1549,8228117150570334437518),(1550,1071959527463968941),(1551,1139544861110395091),(1552,1071985919098724522),(1553,463901001410535438),(1554,12483526683),(1555,463901001343385614),(1556,14362787854),(1557,9664061455),(1558,4612104892778641981480),(1559,16912711768),(1560,16913211548),(1561,14630756440),(1562,1080966175620202523),(1563,48384350765111),(1566,1121518367436062921),(1567,1139547061408858292),(1568,9150638968851158327395),(1569,824256600088977543),(1570,1085464278964977830),(1571,8781690634858845749382),(1572,8966189605742276296870),(1574,1139544862251368620),(1575,995415378779332754),(1576,9335151511013455913098),(1578,9335169526511208620205),(1579,1139539913509036205),(1580,102816082665626),(1581,15772401839),(1582,132503030800430),(1583,1099011915781652655),(1584,307042983687456023622700843014),(1585,37782031258274703375573032),(1586,1085494518353567920),(1587,837755298839748666),(1588,1139543212648366256),(1590,73450730043779953600913542),(1591,968374537145409671),(1592,8670987648018593210506),(1593,1058473471284658342),(1594,8892389088408227872910),(1595,138553096110173),(1596,75264635367608206870896850),(1598,9187519002281499877529),(1599,132503701938349),(1600,16175194339),(1601,8486321992267675230262),(1602,67103352950441142543122578),(1603,76473561182699992212930731),(1604,1058470170803527855),(1605,8781442908838773792903),(1606,788210208870621318),(1607,96217066512527),(1609,1004399485672153223),(1610,1004403334030155942),(1611,102815948431406),(1612,1085496717980590253),(1613,1121530463741853863),(1614,8670969634721742692491),(1615,1103484724587069579),(1616,1067475718978773158),(1617,12214525978),(1618,544997684567400496),(1619,4464621031976145002543),(1620,136905372786777),(1621,139104396075228),(1622,1121528814205984944),(1623,1080983769819512859),(1624,139104932954293),(1625,1004422028345139366),(1626,139104597450987),(1627,132505379938449),(1628,8191345281055680061597),(1629,563012083009781840),(1630,486447590205251631),(1631,1094503917571219657),(1632,136904701575369),(1633,7301964596777753263759890567290920),(1634,1139544861982654621),(1635,517972787932479526),(1636,9187577554025263595719),(1637,599232500440088165882096926854),(1639,14362542169),(1641,8597218688323234226386),(1642,12953444525),(1643,1071953480082833547),(1644,8892402629995649310776),(1646,792729752825061391),(1647,1071984816164249742),(1648,76171514199768713148104873),(1649,9664061462),(1651,102816485187731),(1653,8634098642579275219111),(1654,1103511113872875695),(1655,819740898048262171),(1656,63228025888797),(1657,1697181528371671154694),(1660,563013732679901244),(1661,8781699616766715854990),(1662,517972787999858726),(1664,1071953480081793039),(1666,2066283061176164335631),(1667,12282093703),(1668,9187577558970112794791),(1669,9187577558970112794774),(1672,76473450479738993033724076),(1675,1121523862846480534),(1677,1139547611231518873),(1678,9150639029324163661929),(1679,1089987120515678387),(1681,8892389086209204658342),(1682,128103306305670),(1683,121506437988496),(1685,34456525915544702910005271),(1687,118209782366361),(1688,139104395952301),(1689,76171477274726775800135727),(1691,1139544862251368641),(1692,842273747646120104),(1693,1135041812513841332),(1694,34458555115943455212625958),(1695,12953444521),(1696,1094495120471548039),(1697,544999334170386488),(1698,129205167063215),(1700,1099011914909573335),(1701,1139547609620906184),(1702,1841985993033531402),(1703,9335052420824390131869),(1704,1139540460647653546),(1705,8670969634171383144587),(1706,544999332492271641),(1707,1777744),(1709,8892402627796895400081),(1710,842273747176325270),(1711,842273747176317063),(1712,34155253799430815851380785),(1713,70730720759141332610760839),(1714,1171482),(1718,32340979549721143571333138),(1720,76473708765688922161709233),(1721,76171182144862937689759914),(1722,999919527893614667),(1723,224306345467980),(1725,563013732679901276),(1727,118209782268039),(1728,517946396499173398),(1729,76171366630310925731004551),(1731,1094495120404078731),(1732,100617059377302),(1733,102816082665619),(1734,14967038042),(1735,517946396431958042),(1736,126456051392551),(1737,1085494515534741673),(1738,119857236893723),(1740,75264524642109965081100456),(1741,16175194158),(1742,8633913996085943459883),(1743,1139543762806513837),(1745,921065172587917929112461074484),(1746,3154296849),(1747,160950038792278780000107315206),(1748,130305751867434),(1749,9150620988537844391975),(1750,50031738937369),(1751,1094495120403939478),(1752,1094502817254269129),(1753,1094495120404390089),(1754,1094502817254269082),(1755,47832514355238),(1756,151044402599570505968350543878),(1757,8781447412438468468878),(1758,544997681681260569),(1759,62126769537071),(1760,35738154885145),(1761,265742617134940179),(1763,1819518574713471015),(1764,118207768879242),(1765,222654258888719),(1766,4612194984015730008111),(1767,106115354714134),(1770,8744797145060078903469),(1771,8781442908838773768327),(1772,3154329617),(1774,222659493994568),(1775,601710797078850408706309669009),(1776,297140974715081595626671513649),(1777,98967926202513),(1778,224308761436232),(1780,127005875183751),(1781,837770148085809267),(1782,10847144907794660253719),(1784,1058466322579603590),(1789,8781708649254805168267),(1790,4612104892776360001542),(1791,37783396483989686670753832),(1792,213858971246598),(1801,4827792911429812183138106617438374),(1803,8389263389),(1805,213858702778378),(1806,842273746907775115),(1808,9335137999660925690013),(1809,34155253821948813988233265),(1810,50033282474013),(1811,1121528812057993369),(1812,9150404794861318774800),(1813,130304208887976),(1814,139104933011676),(1815,7584055313),(1816,563012080190840879),(1817,1824007880018452495),(1818,108807751488354105707266086),(1820,544965794837422121),(1821,4611951761045328355370),(1822,2029367053930761338907),(1823,2176950012070290743302),(1824,1010195344037820853437998628902),(1825,481918149437308975),(1826,1010196553185014907750503055410),(1827,2515315931222764106895402796941352),(1829,950361788171845811),(1831,1085497268340654256),(1832,1139543212648169648),(1833,1918673077040220094479),(1834,1089998668676251814),(1835,1094443435035164731),(1836,73451025250240728497700998),(1838,1121528814004240556),(1839,8781713157803979694253),(1840,12214525975),(1841,132503232192657),(1843,9298212957725321977899),(1845,9335169514413695025309),(1846,1053939631262097546),(1847,139104933011613),(1848,1139547611030438069),(1849,91816201084998),(1850,13429788193594314154028),(1851,136904701452441),(1852,123314861323729655803740198),(1853,297139463151911136130586968102),(1854,2398310943704054120463),(1860,1135043460169924701),(1861,62126769537041),(1862,4243233067748024541226),(1864,842272098110210202),(1865,12550815766),(1867,12214525966),(1868,12214984791),(1869,16643727447),(1872,102816082534539),(1873,16643752023),(1874,824242854582960266),(1875,68727597654103),(1876,106115422855322),(1877,8781492448434943303822),(1878,842257796472168470),(1879,1071953479478657070),(1880,68727597621277),(1881,100059920670745),(1883,16175054894),(1884,130845172359183),(1885,19646963250823611354791942),(1886,130304678666394),(1889,136351656190009),(1890,842267148361449518),(1894,1121515068699803817),(1895,138553096110160),(1897,12483526678),(1898,1810512),(1899,106114953109676),(1901,3099395317539249807366),(1902,16912711773),(1903,138555109376087),(1904,1049431081818857606),(1905,16107307089),(1906,981887535050621074),(1910,16712007772),(1911,1139543211104600221),(1912,589329584920792334981152489639),(1913,3099395317540994605066),(1916,1135026965750349888),(1918,1117015316020772951),(1921,139096341807160),(1922,8892402614602017669289),(1930,1089998115900416169),(1931,138542827659312),(1932,122609975386126),(1933,138554573144173),(1934,4612104892779514535976),(1935,2250768515762013560846),(1936,134702188298408),(1937,119859250946183),(1938,837769592356388891),(1939,139101979648157),(1940,28110882991803498058055720),(1941,6899906534668695126150),(1943,1094492919233421465),(1944,544997681681326127),(1946,5838684179),(1950,133603213615258),(1952,136905574113449),(1953,139104060399773),(1955,1135035763588415581),(1956,9003105606937009897652),(1957,6409466762208566914037605126602778),(1959,1139547609419579561),(1960,990912328102002771),(1964,1121529913449144499),(1965,1139540463063883979),(1966,58829979664395),(1967,98967926169768),(1969,1135024762164027481),(1970,4243233079294842822703),(1972,66528238821432),(1974,106114348081166),(1975,74962256289192566078259256),(1976,119859250954254),(1977,1139544862251368629),(1978,1837530776347484185),(1979,8855491099955487432747),(1980,1135026965348057102),(1982,10469728270),(1983,1117012566838542363),(1985,16644243545),(1986,1116994972370542650),(1988,16644243548),(1990,1135043455740772441),(1991,138555109884056),(1993,1135039063196926012),(1994,14966014038),(1995,981890832175677456),(1996,1117015313335664729),(1998,106113408557071),(1999,257522661627163368079881732167),(2000,6899906536868389470346),(2001,76473745663672971284521112),(2005,16174817425),(2008,1117012018358452376),(2010,8486502191235264340118),(2011,133603213631638),(2016,1121527714358689959),(2017,9298276039463033053394),(2019,14630215702),(2020,14631256086),(2021,9664061466),(2025,599232500034174211926862971030),(2034,12953395345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc0a781d9027d 0x59c64683cf04b2 0x53a09fc0550326 0xf3c09f819f1e46) (w 0x3440b980550d36 0x26c15280a10bb6 0x16437085010082 0x8b416e8fb7045a)) (q (w 0x2b24432847280b3 0x15d422e839a8143 0xf741b080a113e2 0x82c106831f07ee) (w 0x30740eb8eab18fe 0x2faa09fc69b054a 0x34c5ea41d98d36 0xed4014813f000a))) (q (q (w 0x9401685010006 0x5b40ce81a1003e 0x26c020803d00b2 0x34e7718ece804b) (w 0x264295837f0921 0x1534284850b0862 0x1a6c2ec40998cc6 0xe6465d84f6827f)) (q (w 0x4fc03e87f10a9a 0x140401e80250076 0x1e1c65d877e833b 0xf4280819d00ee) (w 0x22320cec54d00b2 0x1ec43e187d505a2 0x8b63f8815709ae 0x30ac16ec13f0f49)))) (q (q (q (w 0x8b404c439980fa 0x14241cc8c03076e 0x6742b5826d06c2 0xf4020869b089a) (w 0x3d2433080250a02 0x55a04cc09b00b2 0x1fc426b819d9366 0x9b41cc822d8a12)) (q (w 0x36b43dd439b8d36 0x3d1c65d880b0f9e 0x4141cd80770a12 0x9401e85010132) (w 0x26c02c8f490cc2 0xff41d740998a9a 0x1f40f582dc8737 0x3dc216ec7d11ee2))) (q (q (w 0x1a6c16e826d0732 0x1984012803d0a02 0x9b604d80591e92 0x1dda16eccd50075) (w 0x1e4c3f283af9b5a 0x365403e8c1b0f4a 0x9b416e8a670f7e 0x164012803d0a02)) (q (w 0xf41cc857e84db 0x16416e826d02ba 0x1c04742dd804a 0x2e43184399800a) (w 0x234646841d029e 0x14041cd82a500e2 0x224477180988737 0x1647a4866104b6))))) (q (q (q (q (w 0x9409f839b02ce 0x26c13682dd007a 0xf7c3fb8ee2879f 0x59c1e788910132) (w 0x9401e813f0736 0x26c02c8f490cc2 0x1a0a04cc2dd04da 0x59a05cc0d10172)) (q (w 0x34604c803b05ba 0xff45ea83fb1091 0x53c02c85010226 0xec05c80d100e2) (w 0x26c152826d0132 0x59c213816280e3 0x2e403882a51d52 0x2c343db40998136))) (q (q (w 0x2c343bb40d18f02 0x264089826d8f5a 0x2842ba409980b2 0xfdc1ee883d013a) (w 0x8c00d8027063e 0x82c12c825b011e 0x75c1da89710476 0x26401d8ca10d96)) (q (w 0x1a6c0b6802500e2 0xf4020809b054a 0x29d2012c0590a02 0x26dc3f24071828e) (w 0x121c0928ef28133 0x1f43f7815502ae 0xf8c4d8823919c2 0x1d74130809907ce)))) (q (q (q (w 0x1f943d681730fe2 0xf456380998d36 0xec01280590a02 0x335c0468008813b) (w 0x1a6c050c25f0472 0x9404e81730076 0xad414c409d821e 0xa6616d82d90417)) (q (w 0x21c3bb80db02a6 0x5fc3098579010a 0x1e943d682dd8fce 0x5cc08783070142) (w 0x10402c8025013a 0x2642b840a18d36 0x2843d682dd0f4a 0x164280803d0082))) (q (q (w 0x26604e8307004a 0x318a04ec6e50fe1 0x1f441f083e50866 0x141c3f8898b1f26) (w 0x33c3f5809d0a12 0x68c0db81b311e6 0x140404c81730d36 0x200204cc025007a)) (q (w 0xcd41998847133e 0x13842d68cf90f86 0x262c7a384d709ba 0x5cc3f581a30fe2) (w 0x30ac37840a18a02 0x8f413082730f4a 0x2840b9869b19c2 0x2647a486330cc2)))))) (q (q (q (q (q (w 0x26c01e8059004a 0x356c1cc40258082 0xf61308237109e 0x23040ba88790fa1) (w 0x16618c81c1188a 0x35b4195800f1b4d 0x56c3e8883310de 0xfec7128f5d0f1e)) (q (w 0xa0c142828d0c62 0x1ddc01d826100b2 0x14ec3df87ef1216 0x1f943f481a30f5a) (w 0x3d2432481730a02 0x941528d31004a 0xb044ee88de80b3 0xa9434d816d0ba2))) (q (q (w 0x111204cc0250082 0x1e9401d8cb71856 0x28634d860d07be 0x1a6c1b08cb71e09) (w 0x173c0b9838f019f 0x26c34d82310142 0x28602c8099004a 0x16c13980f902cd)) (q (w 0x264050817300aa 0x25dc0b940a180b2 0x2640508649163a 0x9404d82a500b2) (w 0x16601282a5123a 0x26601d80f91b11 0x30ac17281b50145 0x9ec02d8bc700fa)))) (q (q (q (w 0x16c11887a5140e 0x59a050c16d0d36 0x2f24050427b84be 0x1a542eb83d307b6) (w 0x1642808025054a 0x3c8c55c40a182da 0x8dc01d819f0172 0x154020809b0d36)) (q (w 0x1a54106820f1c56 0x9405082a502e6 0x3c643df40a18a02 0x28417240b980fa) (w 0x2862808bc90172 0x2e6338882f0cdd 0x1ee44048dad0f09 0x1e447b780770172))) (q (q (w 0x67e48f87a880ef 0x1edc3ed82f11041 0x1f9c6a187ee841f 0x18cc58d87eb0583) (w 0x2847a486490082 0xd4a02cc059004a 0x47216ec695127e 0x56c3c7811d89b2)) (q (w 0x242c199c7770633 0x1f943d687bf0fde 0x3d24319864900b2 0x16601285010142) (w 0x3e0c16083191635 0x1efc3f587ef107e 0x10428087e50fce 0x1e32050cf490c66))))) (q (q (q (q (w 0x329c3f542c1943a 0x3546c487a5140e 0x3e1432f43199066 0xc643e487bd14ee) (w 0x265218cc0550fca 0xc643f3433585fe 0x172c0b980990fde 0x14041608a010b56)) (q (w 0xa940508ae70d36 0x9402c82c10082 0xa94716869b0a02 0xa947164059804a) (w 0x30043c240a1804a 0xc663dc88210fbe 0xe3e01282a50d25 0x4f402e8dbb147d))) (q (q (w 0xd4214405d864e 0x78c004839b8316 0x43c280869b00ba 0x189c233846900b2) (w 0xba02ec03b071e 0x62c01a81131aca 0x11a402e88850642 0x189c02c803b08ce)) (q (w 0x56c772405d871e 0x164087850100ba 0x3b9202ec38f0c4e 0xed602c810f0a02) (w 0x1e4406880b90fdd 0x173c04a83608173 0x44c34a80b9012b 0x6e404840b98642)))) (q (q (q (w 0x5741a9825d0366 0xed445b80090172 0x10404d82a500ba 0x28402c810f004a) (w 0x189c319846708d2 0xe3c31382e3071e 0xe2c1fa405d88d2 0x182430785cf196e)) (q (w 0x2e634d8dde8123 0xd6c2eb81e90219 0x162068c00306f2 0x29e41c7c63110ea) (w 0x25e4020803b01ee 0x175a1dac05900ba 0x2560b68095114e 0xb043e888670fd5))) (q (q (w 0x1e443d28695012a 0x1a6c1a98239037e 0x2842808025054a 0xa404d846d0082) (w 0xed407f801d0046 0x164087805d12f2 0x2843c88a52803b 0x9bc6714095847a)) (q (w 0x25e41da80d5012a 0x1743d2801d00b2 0x25460d827a812b 0x3fc0148023003a) (w 0x1744bc810f076a 0x8f4529401d80b2 0x34443a80271bae 0x1e4434a869b02da))))))) (q (q (q (q (q (q (w 0xd842b780908047 0x8a048c5cf04c2 0x1a6c34a809113fa 0x18c42808025054a) (w 0x104050805912f2 0x26c02e801d08e6 0x1df449b87708047 0x2db447e87b8812b)) (q (w 0x26ea04ac791012a 0x26c08685c91522 0x9434a80590a02 0x2ca419140ff854a) (w 0x3446158e6d04f7 0x2541a9827104de 0x8c3d2869501fe 0x5b401282a50a02))) (q (q (w 0x18ac31986310506 0x104050805912f2 0x8e02e801d08e6 0x1edc3ed89151041) (w 0x8f412f8ee30bf2 0x21d401680270472 0x1a542d5809101a2 0x1044bc816d054a)) (q (w 0x8c01d89fd0d36 0x174318801d08e6 0x140401280590142 0xf0c53c401d8136) (w 0x11741c74023827a 0x1184231839b00bb 0x25e4011832303c6 0x104087801d08ba)))) (q (q (q (w 0x9ea011c0590a02 0x15cc0df807d0452 0x62c017883d0b9e 0x8c750805d006a) (w 0x28402084991a7e 0x1a5400e846108c6 0x8e02c82a5004a 0xd6c2eb826111cd)) (q (w 0x1a6c4988023094a 0x28402c809b0a02 0x9434a801d02da 0x19c418c4023854a) (w 0xd4c3d2803b0f22 0x18cc23c869b11ce 0x117402c89790c56 0x26c011803b094a))) (q (q (w 0x88202ec01d0142 0x7044dd802f00fa 0x1e940b685d7021a 0x252017c1b3047a) (w 0xe5c02e802f04e2 0xec3d284a506b6 0xa0c31986950046 0x1184318862b12f2)) (q (w 0xa9400e845d08c6 0x140401280410136 0x5ca00ec0a100b2 0x2ee40b9402391de) (w 0x1a4c3198094805f 0xa0c15387a506a6 0x8e01d802f0046 0xa9c34a820d12e1))))) (q (q (q (q (w 0x8c0b988ef03ae 0x9402c80a1003a 0x76152869b0082 0x31fc0b982590ae1) (w 0x5cc280869b183a 0xa9400e86250d26 0x9601d826c8047 0xa9c19181130046)) (q (w 0x1eec5b687868047 0x142c4db8f98805f 0xd4c3c8802f0083 0x1a6c656860d07be) (w 0x3d7c28c803b135a 0x7040ef81d70412 0xa0c0b9850d0046 0x743128693054e))) (q (q (w 0x5cc5828023854a 0x1660eb831e805f 0x9202eca3b08e5 0x8c190811300b2) (w 0x28a43f5402582e6 0x1bb45cb89430fde 0x281c3f487f10eee 0x31dc131803b0f4a)) (q (w 0xc84012886d113e 0x5cc01188ef0a02 0x740178519054a 0x9628b82108047) (w 0x1efc02a83af0f59 0x5343d4402f8fca 0xebc3df405990de 0x28bc01d802e8123)))) (q (q (q (w 0x11ca017c0230a02 0x20f411b853d15a2 0x17547158ca10c46 0xec34d86950d26) (w 0xa9400e81730a32 0x2560b982a51772 0x26e3f8865d0fa1 0x1f42050c35f1011)) (q (w 0x2cf2068c7bf025e 0x3443f840ff85d2 0x5647b840d18fca 0x4be178888c821b) (w 0x8c017809501a1 0x1a5404d40958a02 0x254012823d041a 0x740b982a50076))) (q (q (w 0x3702012c02f0046 0x1efc3e88777065e 0x1eb204ac7f10f5a 0x94048c7e50122) (w 0x1022012c5010046 0x1a4c31282e301aa 0x9428080d1054a 0x8e011801d005e)) (q (w 0xb9a012c2591049 0x6244a28a2d10f6 0x322a017c0230d36 0x1a5204dc25f0d36) (w 0xa9434d82350b2e 0x4f6011825f003a 0x8da03bc91d00ed 0x43403e86950b2e)))))) (q (q (q (q (q (w 0xa94280869b00ee 0x4f40db8afb18d2 0x2094017801d0a2e 0x97c6a2802304be) (w 0x35147b840778046 0x79444f8b4e821b 0x536437819c827b 0x14040a680590f85)) (q (w 0x1404086813d02b2 0x209404d8009005e 0x24202cc02304be 0x11ca086c50102b2) (w 0x31dc1ad837913c6 0xe2c1f9413d8a02 0x1ec41e80a308e6 0x4340b180f3027a))) (q (q (w 0x1f42a38239036a 0x145c0b6869b00b2 0x26c004841d005e 0x8c12f8825003a) (w 0x165c427405980ee 0x43634d8e4f0c1e 0x26dc23c897500b9 0x192c3c8405d8a16)) (q (w 0x11cc225888d01e6 0x11e440587c30faa 0x1074152850b00ba 0xd741bc85010196) (w 0x8c04d825f019e 0x32e249887680bb 0x2f45c4805d1d9d 0x107428080c708e6)))) (q (q (q (w 0xd741bc80770012 0x33c08683df0136 0x7428b805913ea 0x8c12f8825005e) (w 0x16408683df1aae 0x209400e802f0a2e 0x2b5a017c02304be 0x19244ee80cb12ee)) (q (w 0xd3202cc023054a 0x1761a782551c52 0x17602e820f0699 0x67c03bc25506a1) (w 0x369c3d640c78f92 0x3f24437800f00fe 0x202412a8914819f 0xcac06787b1100a))) (q (q (w 0x350a063c7d1018e 0x1dac3b187671c52 0xc7c3e8805d018e 0x189431985170b2e) (w 0x140402c86930d2a 0x7401181a3054a 0x176280854b005e 0x4b2063c189155d)) (q (w 0x95452a87f100b2 0xb840dd8f58819f 0x1d4209ec1891516 0x33c3b58763066a) (w 0x142a067c01d0a2e 0x33e77180cf1062 0x29dc3e284e90f91 0x4f43e880cf0f9a))))) (q (q (q (q (w 0x3b8c02e8099018e 0xbc00e85170046 0x31e1308a8a80bb 0xbc44db888d0f85) (w 0x21843d68e891ef2 0x142c284847908e6 0x794067c2a50a02 0x1f43e88c93004e)) (q (w 0x335c11c859f011e 0xb6a013c69b188a 0xa0c314847301aa 0x18bc23480ce827b) (w 0xe443d6813d1712 0x8dc1fa8a3f00fa 0x165c2ca85c5007a 0x182446e8ef90cc2))) (q (q (w 0x5d40db818b18d2 0xfe4280869b004e 0x17413080c7021a 0xbc00e85170046) (w 0x15b402c8b26804f 0x8c130816d0d36 0xbc1ef8026805f 0x17413080c7021a)) (q (w 0x9e00e85170046 0xbe28580411f19 0x106634803d8076 0x1042b782770079) (w 0x9c00e85170046 0x1894491802e807b 0x10601d851710fa 0x30ac0208cab0459)))) (q (q (q (w 0xa94280803d04e6 0x1e9401d801d0046 0x9cc395403d804e 0x2a9c23940418046) (w 0xd8433d838b0c46 0x32dc2e28c2b1592 0x1a6c020860f0c12 0x9c01d87a5003a)) (q (w 0xf401180cb0ada 0x1040228b688083 0xf6011869b007a 0x1a6c30681bb0c0d) (w 0x15b42808f8e8083 0xf7c44780270076 0x3e3a022c023007a 0x1042e28045040e))) (q (q (w 0x140401e83df111e 0xf6013803b0046 0x36443bb82ef1a79 0xc1c3e887ad0fd6) (w 0x1fba022c613012a 0x1763f587771b7a 0x208441880db0019 0x1f4443387810f6e)) (q (w 0x145c02280590f22 0x9c01d87a5003a 0x326c659400d807a 0x278417040458cf6) (w 0x74022862505c6 0x281a022c02302da 0x1e9401d805980ba 0xf40068045004e)))))))) (q (q (q (q (q (q (q (w 0x7aa006c01d0a2e 0x1a4c22f40278d26 0x8c43d28a07004e 0x16c17389650c4a) (w 0x6440b682a50d36 0x8c00e800d0a32 0x335c02c87a4804f 0x27442a485650376)) (q (w 0x9c231846d145a 0x8c34d80990322 0x9e00e800d0a32 0x15a451084610cfd) (w 0x9c2808090807b 0xd44471886e808b 0x1f943e88b1b0f7e 0x11401d818d007a))) (q (q (w 0x146401185010d36 0x116013801d001a 0x11e458d86710fdd 0x14c431784730c66) (w 0x2e400481bf083a 0x11401387fd0072 0x8c0c68cd71b92 0x1a6c00e800d0a32)) (q (w 0x51c31483208073 0x2ba423c84730222 0x23c1b9803502ca 0x335c11c8dc90072) (w 0x14640c680450d36 0xd600e8023001a 0x1184088807102c9 0x97c2a48d6308da)))) (q (q (q (w 0x1a6c01a81bb0372 0x1464011818d008a 0xc0201ac01d001a 0x22143c88f8906a2) (w 0x140411e81bb1ac6 0x14640c68045004e 0xd400e8023001a 0x188c349802e8073)) (q (w 0x23c1b98c9308e6 0x3b8c01c8cd70472 0x14640c682a50d36 0xd400e8023001a) (w 0x8e403e8886805f 0x11434d825f0172 0x8c0068519031a 0x13ec0174035803a))) (q (q (w 0xf428c402f806a 0x740178023001a 0xbc01d8a7e805f 0x32c096402f804e) (w 0x9cc30783df196e 0x1ddc06d8da50eba 0x173401d87a50f5a 0x1464013802f0aca)) (q (w 0x8c00e869b001a 0x7646d89a8801b 0x9e00689070045 0x1a6c28c8ceb1c25) (w 0x34fc01d402f82da 0x229201ac00d0046 0xa9434986330c92 0xd601a800d00aa))))) (q (q (q (q (w 0x135c2848fe51dc5 0x1fc4011800d004e 0x3601a85010fca 0x8e15286930fe1) (w 0x3401186510fe1 0x9e3408f8e8047 0x230406940358c9a 0xd401d815b02be)) (q (w 0x3401186810a02 0x26c44d98fc8806b 0x2c0c23c845d162e 0x8c0068501004e) (w 0xe61518bb6804f 0x50c258842b0f4d 0xe0c4a08f7102a2 0x11346c689b10a12))) (q (q (w 0xe43408c770c26 0x8c280800d02b6 0x1a4a011c035004e 0xd043e740278ca2) (w 0x1ec201ac8d30f16 0x140406840398142 0xa8c15280270046 0x50c0a5403d801a)) (q (w 0x54c3f287ad0fde 0x11628385090706 0x1404309809d089a 0xc8415280270226) (w 0x19ea02cc03d001a 0x1643268b1708ba 0x9c04e4059801a 0x16e28082a5001a)))) (q (q (q (w 0x370432688ad0ef5 0x202c3e1832f0072 0xa9401387b10faa 0x164280800d0046) (w 0x18bc1fd87f88047 0x1efc0938044804f 0x16c01386130c9a 0x3401e844d0046)) (q (w 0xb8a011c0590a02 0x34011829f08d2 0x1ac1e3814e804f 0x35451681671282) (w 0xb2438082e3093a 0xa7c79780270c5e 0xa94006802300aa 0x3c6c2fb400d8a02))) (q (q (w 0x9e37a87308047 0xe62d08e2b0b51 0xf64b7885f0011 0x39ca022c0eb0f65) (w 0x30c44940598a9a 0x30dc3d6405b818a 0x1c60f3828080d7 0xc4c02781f5156d)) (q (w 0xe0c0fe4095862a 0x12046a087e28133 0x143c3f340a188f2 0x30e58c87ec8173) (w 0x32e3f789150f59 0x1f42067cd950d31 0x2fea068c78f065a 0x3c943d840d3923a)))))) (q (q (q (q (q (w 0x4b61e18322821b 0x149a09ecca30fc5 0x3463641479f3e 0x36246ae414b800a) (w 0x3960728dc2829b 0x5961dc83c10b0d 0x59e0d881a70a51 0x62e65683d3131d)) (q (w 0xdbc65f8b81150d 0x6762f18517001a 0x28720dac00d0d39 0x143c3e241b994fa) (w 0x320c3da41bf8f8e 0x1a6c4b8803a83d7 0x81e0e5885483fb 0x3122108c7370abd))) (q (q (w 0x1b5c0ea42298bc6 0x140420c8a56845b 0x170c52c878c8463 0x6cc6cc42358bba) (w 0x261a131c3c9195a 0x3b82136c6491a36 0x32fc1b041bd837a 0x120428542739756)) (q (w 0x101409384b484ef 0x91c0418b8e84f7 0x20541a08794848f 0x1d8425487508503) (w 0x3112152cda50ebe 0xb060c981d704b6 0x295428485f10151 0xc6671887a48603)))) (q (q (q (w 0x26fa19ac24910e5 0x12042f943799f86 0xe46240865e871f 0xbe417e866b0a65) (w 0x21c442a872c872f 0x309c289439b8396 0x1a9c0b586c91b96 0x37341cd8241048a)) (q (w 0x23a4531439b8396 0x3450983610716 0x23241b08b230bbe 0x62c5648a1b13b6) (w 0x10544e0438b8ac2 0xebe006835d0926 0x11ba1daccc908dd 0x3456483611102))) (q (q (w 0xf262f38bf28787 0xf3e59e87491b45 0x55c0a980811c01 0x17c46ff850a87a7) (w 0xf765d08e3e87b7 0x7942f28d731a89 0xfd61b1893287e7 0xfde12182fb06a1)) (q (w 0x4840a980af0969 0x385c04c834c8813 0x290a20ec4e51356 0x109e0d883870cd6) (w 0x79464484f515d5 0xf04429442980aa 0x10c62cc86948857 0x27a222c5e111b1))))) (q (q (q (q (w 0x17140c58a03044e 0x89e1e08b40813f 0x2762225c4d11561 0x8ca22ecb910ac2) (w 0x2d74528445f8382 0x33e415f834c88cf 0x1b0a234cb3d1432 0x11245a4446f8ac2)) (q (w 0x121c16188468893 0x19cc33781fb0706 0x121c2834473869a 0xf8c0b58ddd0df6) (w 0x2c4c5a8824d07ce 0x64c0ca803e849b 0x7600e8e5087c7 0x6ce0dd81b318e5))) (q (q (w 0x54c1a6830b05ad 0x124602a87d087cf 0x162224ec5e31cb1 0x1882252c5ad10ae) (w 0x1a7c37b828b0806 0x170452f87390e76 0x4c0ff81af0bde 0x89410f8381009a)) (q (w 0x143c2c683bd19fa 0x100e31a8cf88517 0x1dea254c32f1579 0x8a43f644b58236) (w 0x134c26a88b28453 0x13a60e58e3a89cb 0xa3c142828d0735 0x2b243c1439b89d2)))) (q (q (q (w 0x1fb227ac4ef09d6 0x395c3f644f797ba 0x2ecc3288c8689f7 0x99412e825702e6) (w 0x140c62d425786a6 0x2752289cba90272 0x144c004812d0976 0x5245e084290a36)) (q (w 0x1a4c6268ba903ca 0x4f2096c26504ae 0xb1c190811300aa 0xd4c12e8173025a) (w 0x4b40eb868a825b 0xd4a096c05504ae 0x14d41a94149840a 0x55212bc16d0d2a))) (q (q (w 0x44c02a89cb0f42 0x57c1a982050646 0x95a12ec12d0fc6 0xd4c60182691a4e) (w 0x9740a48323025a 0x6ec2688eec8293 0x19540a4817306a6 0x1de467141bb930e)) (q (w 0x5cc1a9826f0f4a 0x4b402a81bb15ca 0x1543d641bb8292 0x194415188cc84af) (w 0x37e06f87ee84bb 0x1f8c0dd87a51b22 0x1eb43bb812d00aa 0xb1c626426980aa))))))) (q (q (q (q (q (q (w 0x1dda137c74d16c2 0x165c543817501be 0x12ec4c840df8bc6 0x275428180df0646) (w 0x15ec0b9825d04de 0x6ec13482571fca 0x1543f1812d0292 0xb1c45189d481bf)) (q (w 0x37c34a8691120a 0x974137815d0af6 0x5240dd8fe502e6 0x3a4a06fc269025a) (w 0x2afa151c691058e 0x4b402a83230b2e 0x9bc15183c70bc6 0x5240dd817304ba))) (q (q (w 0x3f9406f8269025a 0x37e7d580550ef2 0x1543d287790549 0x58473580df025a) (w 0x37e0dd812d01be 0x57c0898fcb0f49 0x338a0ddc0df025a 0x1eda134c75701d6)) (q (w 0x9a46d280eb0f46 0xc8c0e087a500aa 0x40c220804284d3 0x7b400184f9120a) (w 0x1a4465a85cf1cda 0x97416382a1058a 0x9a41388a0d12be 0xec0dd83230642)))) (q (q (q (w 0x37c0ad835302be 0x1543f1812d0292 0xa4414388fa8087 0x4b631887ec81bf) (w 0xc4a0a4c613187d 0x186409641bb92c2 0x1eba0f6c3fb0a1a 0x894110898d0496)) (q (w 0x9a610985e884bb 0x3dca137cef10a85 0xa2418a42718ca2 0x140444a42a38662) (w 0xb165648f4e854b 0x2daa189ced70f49 0x3d243f643319592 0x52e0a587ec8853))) (q (q (w 0x110618a8a370961 0x19fa25dcb9110d5 0x76c03a44f999be 0x144e34d88d680eb) (w 0x205a298c1ff0b79 0x49c4be45339a3a 0xa3c17480948a6b 0x96c691453d8356)) (q (w 0x111e2238c2a8a87 0x32c402185c90661 0x2c8476d43319ce2 0x26ac0a98489091a) (w 0x1fc41988ed28a8f 0x1e3c3bb80db0a8e 0x5740af80870fd6 0x8f402a82750f5a))))) (q (q (q (q (w 0x24ac6aa42759856 0x15c338448f891e 0x3e0c3bb82f5091e 0x57c02a87ad0fde) (w 0x1fb213acc2b04ea 0x184c15844198832 0xa7e14f87ec8563 0x1fb2247c64d0fd9)) (q (w 0x18bc3f645478ca2 0x145e28b87ec8a97 0x14722afc8750fd9 0x18943f6451d8c26) (w 0x15be31487ec8acb 0xaba2b9c6230fd9 0x184c21242af8c26 0x15d632487ec884b))) (q (q (w 0x1fb22bcc64f0fd9 0x105c3f64415882a 0x107e20f87ec882f 0x1fb22bdc6270fd9) (w 0x192c3f642a7854e 0xaae15587ec8aff 0x1fb2154c2a90fd9 0x184c28d4597928e)) (q (w 0x167e4f887ec8a37 0x29822d0c9eb0fd9 0x29c43f645a98c26 0x171641d87ec8b83) (w 0x1fb2049c0930fd9 0x27fc3f645cd92e6 0x176e41587ec8bb3 0x1fb22f3c6131559)))) (q (q (q (w 0x184c54c45e99622 0x186658f87ec8c07 0x1fb2311cb030fd9 0x2b6c3f6462596fe) (w 0x18a65f187ec8c4f 0x1fb2315cbdf0fd9 0x184c4f4437586ea 0x18be46187ec8c5b)) (q (w 0x1fb2318cc5f0fd9 0x35243f646499a82 0x1936309865a8c97 0x2d82327c6131b05) (w 0x184c6b846518c26 0x197657d87ec8cb7 0x1fb2332cbd50fd9 0x2c243f6466b9b0e))) (q (q (w 0x1a0e6da87ec8ce7 0x1fb234ccdb30fd9 0x184c57746bb9b5e 0x1b266d887ec8d87) (w 0x1fb2370c9d30fd9 0x21143f646e59c5a 0x1c0673787ec8de3 0x3042395c61315d5)) (q (w 0x184c7e9472d8c26 0x1cee3098d9e8e73 0x1fb231fc6130c7d 0x184c26d47519f46) (w 0x1d5658387ec89b7 0x1d023acc6131391 0x184c26f47418c26 0x1d6e3098cca89bf)))))) (q (q (q (q (q (w 0x3c5215ec2bd0fd9 0x184c255475f8c26 0xff61fe87ec8957 0x1fb2029c0530fd9) (w 0x1e0c3f647638fba 0x15e30980568ecf 0x2aaa3b8c6131ca9 0x302c3f6477b8c26)) (q (w 0x1e0e46487ec8f03 0x34ea3c5c6131795 0x346c3f6478d8c26 0x1e863fa87ec8f27) (w 0x1fb221ec43d0fd9 0xf643f645d38ba6 0xe4e1c987ec87b3 0x18023d3c6131031))) (q (q (w 0x28c43f646018c26 0x1f563098b588f87 0x1fb23eec8a10fd9 0x184c3cb45918b22) (w 0x1a2e309868a8f2f 0x1fb23facb4b0fd9 0x343f6405b80b6 0x28605087ec801b)) (q (w 0x1fb2087c10f0fd9 0x6743f641b5836a 0x9b613687ec833b 0x1fb23fbcf3d0fd9) (w 0xf0c3f6427384e6 0x1fe65a387ec8787 0x347a27ec4fd0fd9 0xe2c3f647fd8c26)))) (q (q (q (w 0xde61bc87ec8717 0x27a1d7c3af0fd9 0x8c43f6409f8c26 0x127624e87ec8463) (w 0x1fb227ac4f50fd9 0x12ec3f6427184e2 0x130e26187ec8977 0xd3a13ac61304e9)) (q (w 0x1a9c195831103ea 0xc4617682e9059e 0x218a309c8690f91 0x7046c747ed98fa) (w 0x206620c83b29007 0x1962412c6350cdd 0x196634a86930b9e 0x1fa4413c50f0b11))) (q (q (w 0x1204404482b8fce 0x20c61978686905f 0x33f241bce250f39 0xd642fb483b8a9e) (w 0x5bc56f43598bf2 0x21261f28e22908b 0x1eaa2eac5d51989 0x21363eb87d91eca)) (q (w 0x3ec2427c28f1779 0x5e40aa485386b6 0xdf4272869f024a 0x38c074850b0a0e) (w 0xe9c3b1417996c6 0x1b2434c860690b3 0x1fbc58d8f688c0f 0x1a4431986070fc6))))) (q (q (q (q (w 0xb2c6408a6904d6 0x1f8a135c8a90ba2 0x218626886079d46 0x1f44004882d12d9) (w 0x8f47af83230272 0x2fc46886110cca 0x253c364869909ee 0x9ac430800d0832)) (q (w 0x5b40b882cb1152 0x174434a84ed0ba2 0x1fca135c5d10186 0x1a66268861193c6) (w 0x3d421f8c3f11615 0x1a6434a46c98226 0x20b632686998ba2 0x15ac1f8426b84d6))) (q (q (w 0xfc452e8d3087e3 0x20c61143f18ba2 0x1da402987e28ad7 0x1744416869509a2) (w 0x9ae34c87ef04d6 0x20220dec1bd0221 0x330c32345d1906e 0x1b1435787450e6e)) (q (w 0x39ea34cc2e905da 0x75c4b846c58486 0x1fa23a2c16d0bc2 0x37b416a482d8a1e) (w 0x21bc3d8483785ae 0x159c3c148618f52 0xff405f86ba90cb 0x22621fec62909ee)))) (q (q (q (w 0x170c33985751526 0xffc21b861a8c53 0xe161c28ab487ff 0x1472434c405166d) (w 0x21ae0048c4703ce 0x136463b80d30f11 0x34e5fb84d118ce 0xfe4250818b06c1)) (q (w 0x1f820c5cc65131e 0x209a1fcc0351296 0x7e40ea44a18b5a 0xe3e178838e8fc3) (w 0x1422436c0fd10b9 0x2ec0a748719092 0x15ae125856a8177 0x1ef243ac5ab0bed))) (q (q (w 0x20a243bc7c910ce 0xd43de487b9ec6 0xbc41f3403587f2 0x17462e887cc87f3) (w 0x6e243ec3eb1291 0x10dc6f041b98bba 0x33e44a1834d069e 0x22066af855c90ff)) (q (w 0xb441a8488582e2 0x224e6c98172911f 0xcbc446853d14a9 0xd4411e801c9133) (w 0x7dc5c148a185e2 0x22962e38e5e9147 0x229e1a888e302ad 0x1af245bc0d71a99))))))))) (q (q (q (q (q (q (q (q (w 0x14409583a30dfe 0x4ae413858d077a 0x183235ec0530dc9 0x13cc34b46ff996e) (w 0x3428144438886 0x149c207862089e7 0x195e32b8360881f 0x22ee0f481df1f41)) (q (w 0x212e209884b0991 0x1d72461c41306c1 0x5b408048af915e 0x23265b984568203) (w 0xb6c6db80490415 0x1e82105c9cb136a 0x1f427c47a18ad2 0x64457f854889f3))) (q (q (w 0x19722a4c5690d36 0xd423a8c751116a 0x189245ac25305da 0x19d41ba46259422) (w 0x171411481990c4a 0xc5478373033a 0x6d20cec517001a 0x2c6c43343758bc6)) (q (w 0x86410545c58fd6 0x3ac0ab8351010e 0x55c71981528c4b 0x4840098a4a919b) (w 0x54c22d847f0092 0x23462028b6302ae 0x19b2469c18312cd 0xdfe2aa852706fe)))) (q (q (q (w 0x14641ca8b4307a9 0x1974378888b04da 0x1a6c2ba86e50726 0x8d611a8caa8727) (w 0x18321cac1e9122d 0x1a6c12d8b671c56 0x15566b9810087ab 0x17ec1768f1d1045)) (q (w 0xd3c33f854d0f5a 0x222e771850906a2 0x1c8c12c825b0fa2 0x40634d8101047a) (w 0x12a408f800b1bf9 0x316409f87bf0342 0x272c03e81130092 0x1f443d687f1136a))) (q (q (w 0xec279810102da 0x3423c87e308fe 0x1b9425b87808953 0x13cc08085190952) (w 0x343f1847f0076 0x13e44da410188f2 0x12a634d87ad02e6 0x1f8c01d86230202)) (q (w 0xd82006c479001a 0x1a6c4c441019982 0xd842bf854a896f 0x237c534851b0552) (w 0x13040ca81930012 0x150c12d84b7074e 0x5b444188a51932 0x1fba25bc69b0b8e))))) (q (q (q (q (w 0x282c3e8454384ee 0x1eb417180550506 0x30944c989cb01aa 0x14043f187bf0f1e) (w 0xa41b982288b8f 0x184c1a6419d833a 0x2f40a542298fb6 0x8a41678314817b)) (q (w 0x8a630987c902a6 0xd3c1a681ab167d 0x220e685803a8e47 0xb6c6e381830d55) (w 0x87a452c0eb13ae 0x360246bc8ff1cfa 0x42a46cc2ef01b6 0x1fc1f648db865e))) (q (q (w 0x237e079847091bb 0x1edc3d287af05b1 0x13f628084fc8f5f 0xba471c501124d) (w 0x177c237402f82de 0x11762ef845c88df 0x212a40cc5011031 0x1794038484b8a02)) (q (w 0x239e2f0898880e3 0x142c28484d514a1 0x23b678f834e91d3 0x2f943ab48ef82aa) (w 0x1edc3d587a90f76 0x23f614882da91e7 0x1ea43dd8337062d 0xcde3d28d9d0f12)))) (q (q (q (w 0x3c47af886b053d 0x37a45f486d90fa6 0x1a6c46781950a92 0x1322482c03b0a02) (w 0x43c1fe49078832 0xdf41df8b729217 0xbc430b86709227 0xcfc17e86a68c2f)) (q (w 0x247e589834f06a2 0x255a491ccfd0fd1 0xca45fa492781aa 0x249c5de8e430156) (w 0xc541678152924f 0x24c652889b09257 0x1b1c34f871511b9 0x135626984d509ca))) (q (q (w 0xbd63f782f50eed 0x2d52363c28b104d 0x10741a744ad895a 0x79c51343418682) (w 0x1c5634d8dfa883b 0x1dc42a0809f0a39 0x1a6c5a984611592 0x27e2b0850109e6)) (q (w 0xc82230ce1b09c9 0xda2a0c78f113e 0xc744b68dc90932 0xb2432c8ae50a82) (w 0x9940b9895f0fa2 0x1a4c698823d04c2 0x140404e8ea109a2 0x11347ca84d90f1e)))))) (q (q (q (q (q (w 0x298c32c896a8ee3 0x23765f781c11056 0x34c434a85ab0ee2 0x147434d84d1013a) (w 0x23723b8c50109e6 0x1404279851d0d36 0x237634a85ab1a62 0x1f44572831d0195)) (q (w 0x984132817312be 0x99669888dd047a 0x14241a68099069d 0xe8435640998a0e) (w 0x12cc007840b0dfa 0x2f0c0a984b10286 0x56c529431d8236 0x1534213860f047a))) (q (q (w 0x1f9c2878165028e 0xc743c78a5d14c6 0x3e0c245848707be 0x1a6c3f785070a12) (w 0x11347ca850109e6 0x994308831d8bd6 0x1fa428084f30a3a 0x18ec0a342658ee2)) (q (w 0x183c2d5854d0d0a 0x100451a44278c1a 0x19ec50c86330dfa 0x8f41a7835102ce) (w 0x11e41c18165084e 0x143c4db850707be 0x13cc34d809f0fce 0x1f443b887e90a02)))) (q (q (q (w 0x3e5413287f11182 0xf47614427889a 0x3a840208cd902e6 0xf7c37685ab18fe) (w 0x26dc7c78909020e 0x23043e884270fde 0x1a6c3b882650fe2 0x11347ca850109e6)) (q (w 0x10044ef8ba88083 0x15a132c57d014e 0xe0c13286330cf6 0x2744db89b108f2) (w 0x224a132c5eb0fe2 0x245c2e1851b1aa2 0x10413288e703ca 0x11347ca850109e6))) (q (q (w 0x8f404f80ca8083 0x7040ad82370fa2 0x1eb46d68d8f0eee 0x14ec279869b17d2) (w 0x21bc03e811d0f1e 0x3e54280883301aa 0x27e02087bf089a 0x12c4026840b1331)) (q (w 0x32e3f8809d132e 0x32c11a809f0a35 0x21bc4198143001e 0x11347ca84f30afa) (w 0x1404020853b0f7e 0x99652e8658813f 0x18cc1718b790c39 0x1fca213c69312be))))) (q (q (q (q (w 0x109c268831d092e 0x99453187e70a1e 0x1404279851d02e6 0x4743c7809f0fd2) (w 0x11347ca883301aa 0x1eb218ec0410f7e 0x9846c482371006 0x102c37944278d36)) (q (w 0x12c41c183a10802 0x2744db89b1132e 0x38821d0c1430fe2 0x109c1d0831d04b6) (w 0x1e3c03e80d5001e 0x1a6c08e886f1066 0x1efc2268f9509e6 0x1fa428080410a76))) (q (q (w 0x28b45f44041813e 0x328446785a500c2 0x27e0ca869b03b6 0x11b451681b300e1) (w 0x147402a86d917d2 0x1404279851b032a 0x13cc28d851d013e 0x1efa038c0410a02)) (q (w 0x1c4037409f8602 0x19fc23182e280df 0x33f430e854d0506 0x18cc62b87e90a1e) (w 0x13cc0ba8d090c5a 0x6ce0b887e70a02 0x13cc0d9855d1bd5 0x28b20d9c1710a02)))) (q (q (q (w 0x13cc1728deb0d96 0x1d218ec1710a02 0x5d441d87e918ae 0x13cc0d987ef063a) (w 0x1c402087eb0a02 0x21d203ac06f0fce 0x79c38a85a3047a 0x1a6c2a7883b0fd2)) (q (w 0x27464f809e8367 0x1fbc4228d090fe2 0x5cc14e80090366 0x13cc0ba81890326) (w 0x1f4402087eb0a02 0x1bc3f3807100aa 0x144c29d406f80ea 0x2f4c0ab815300fa))) (q (q (w 0xb9417080d501fa 0x1caa037c50100de 0x187a038c17103ae 0x20cc14780d515ea) (w 0x8bc31980710f7e 0x3e5444888ad0936 0x13cc020806f0f5a 0x1efa03ac44d0a02)) (q (w 0x1ddc6d680db1d26 0x1eb42268f9500ea 0x36c749409f80de 0x1fc404e898a8313) (w 0x18cc0b98b6b19da 0x2244456849b036e 0x1bc3d681890eee 0x27e04f85010082))))))) (q (q (q (q (q (q (w 0x1a7c0ad83110fa1 0x1e3c07087770096 0x20cc6d68d8f001e 0x14ec5ff886f023a) (w 0x121c6b041b38f7e 0x245443c82b70916 0x1f4458d835f0be6 0x33ca0ebc7ef0f5a)) (q (w 0x38bc259822f809a 0x56c3c784d90623 0x84c0aa814303ae 0x6243bb809f0fd6) (w 0x5d428084f30366 0x39c2268f950082 0x54c03787ad01c2 0x1eb40ba81b31072))) (q (q (w 0x13cc2268f9500de 0x46c188409f8a02 0x6263c78f7d09b2 0x22b403a81b71e41) (w 0x6240ad8b1b1122 0x39c07080db0eee 0x27c14182db05aa 0x84c2268f9502ea)) (q (w 0x1bc3d680410fd6 0x33ec0ac839880eb 0x22b4163878b00e2 0x13cc34d8b1b1122) (w 0x3062038c15b0a02 0x1b440b581850586 0x93c3f48155173e 0xd341cf8eb904a6)))) (q (q (q (w 0xa0c03882d506a2 0x1f4428084f30d36 0x39c070818902b6 0x1043f5806f0f5a) (w 0x27e2268f950426 0x6ce4478eb9110d 0x8e4190808d113d 0x1dc1a8875d047a)) (q (w 0x1f9c5118540811b 0x143446587e919fa 0x22b42a686330c3a 0x2341678b1b1122) (w 0x56c3e8809f0366 0x39c07081890282 0x3e5428084f30d36 0x1043f58213089a))) (q (q (w 0x23603a806f0f5a 0x1f4445380710641 0x44c08d878f02b6 0x3e5434d808d02a6) (w 0x1c603a806f089a 0x57419088510ae1 0x8ec11e8a050fa2 0x1f43c781130472)) (q (w 0x36c444897b02a6 0x140434d80710eee 0x1eb4020844d1f2a 0x246a020c07500de) (w 0x14ec4378d8f00fa 0x1eb403a80410f7e 0x1404279869b00de 0x5aa020c44d1f2a))))) (q (q (q (q (w 0x42c5d0832b07ee 0x35c3d686ab140e 0x20cc6d68087010a 0x263c3f5406f90de) (w 0x1ba038c23d0492 0x3e5428087bf0a76 0xec3bb87a5089a 0x644795406f8082)) (q (w 0x1bc2ae83e90332 0x15402087fa80eb 0x50c233407580ea 0x21c042850702a6) (w 0x1e3c7be84d90236 0x194c77787ea811b 0x1394349837b07ca 0x141c3f884d1013f))) (q (q (w 0x119c34f893111d2 0x54c0a180d7116e 0x134404f809c8323 0x143c05387f0813f) (w 0x6a425787f30c2a 0xdac1f083b90fd6 0x11e4244848d14a2 0x1c14474809f0a0e)) (q (w 0x2e7c34f86ad0e6a 0x21c04281910242 0x3af472e409f8cc6 0x23a41ef860d0c1e) (w 0x49435687eb15ee 0x35c11e82490226 0x55c5c7815501b2 0x1d43f3808d013e)))) (q (q (q (w 0x3e5428084f30d36 0x1bc01d8777089a 0x1d602087a5140e 0x3e0c17f844b1725) (w 0x281c03a87ef1f1e 0xec3bb87a50a02 0x5743e840758082 0x30ac0898ead05de)) (q (w 0x36c046815702a6 0x1ddc03780750f5a 0x3e5402087a50076 0x35c3554041889a) (w 0x1d634f84e480df 0x2daa046c6a30d71 0x2acc42c409f8936 0x1064587883c814f))) (q (q (w 0x167a06cc04109fa 0x25441b041918a32 0x31421241998082 0x6ce0208a72818b) (w 0x33ca0dbc2330f49 0x3cc0a541d78306 0x8ce0208ad881e7 0x1dda188c2af0649)) (q (w 0x9245c7431d9122 0xe863208c2c873f 0x12c21dcc0410d39 0x102e02081531542) (w 0x35dc22c837d0a15 0x331a212c4e11bca 0x1efa213c0110026 0x1162225c11310ae)))))) (q (q (q (q (q (w 0x1bdc074836908fe 0x133c3858f950d4a 0x16341de839d0746 0x1f94089844b104e) (w 0x2cc30e842f07f6 0x1632225c50f0c42 0x1f8a231c04f00a2 0x109c45c88e31666)) (q (w 0x1c2c38886a50016 0x4ac1de839d0746 0xc9c0e088270b1a 0x118c22582830162) (w 0x1f943d281130a1e 0xa3c16d412b8f7e 0x112e02087e2864f 0x2e32233cb9f1745))) (q (q (w 0x104667446d8356 0x12ce45f8ecc895f 0x3872160c2c10f49 0x10428144d98272) (w 0x1e0c2b388a889e7 0x2cd433d45018dca 0x7b22a0c1130a27 0xcac5ca41ed8506)) (q (w 0x48c08f81d68ae3 0x167e30b845683af 0x23220bcc17916c9 0xdf40098049077e) (w 0x11640a981570a0e 0x244c28544598a16 0x55c02480130a0e 0x1162307c45702a6)))) (q (q (q (w 0x12be257844b01ba 0x274220bc4170fe9 0x1a6c2b48517159a 0x5d416c46118082) (w 0x4c6794615914e 0x9cc3fa81008c2f 0x145c01c83a70982 0x1392080c69b0c22)) (q (w 0x2d941be88690dea 0x345a139c5070a16 0x12bc3bb461180b2 0x18b67ae869e895f) (w 0x37a45f480f110d5 0x1a6c0ab807d119e 0x19060ca84af0082 0x2fa232cce9b0895))) (q (q (w 0xec32086b981aa 0x398422c4641895e 0x112c32c86410d97 0x1b4657081848cb3) (w 0x360416d82ed0022 0x1eb43df828f023e 0x55c024851f0426 0x1e2237ac7d102a6)) (q (w 0x144c74846f782b2 0x54c08986f50a27 0x1043f18e6113a2 0x1964320803b08f2) (w 0x2ebc0aa4659895e 0x1f8a37ac143181a 0x398432c804108b2 0x190602086410fc6))))) (q (q (q (q (w 0x14f66c083490a79 0x115e0a986c908ad 0x116232cc75f12a5 0x544364c7ef0902) (w 0x1f8a38acca31d2e 0x1dc6771875f8a86 0x12bc01e80c702e5 0x3ac19347838d66)) (q (w 0x1204075859e864f 0x112c3e887ef0f5a 0x10428188110f06 0x12bc01d86410a36) (w 0x18cc34980568b3f 0x1fbc3b4868f09a2 0x167c3f187eb0fce 0x5ca2cfc0410c82))) (q (q (w 0x2b3c33d8ad30cae 0x326453e84af1c4e 0x140c257803b0b3e 0x195e320851b0082) (w 0x136c3968c5702e5 0x1a3e28d84af007a 0x9542548ae51115 0x1fac23c847f09a2)) (q (w 0x142c28487d10eba 0x195c34787e31dc6 0x10428186b30b3e 0x12bc01d86410a36) (w 0x26d40eb83268953 0x1efc3f387ad1396 0x1f8c10984a9012e 0x1acc2cf86570d1e)))) (q (q (q (w 0x190428d80410a06 0x155204bc4af0076 0x1a3c04b81db18ae 0xec359859f0d36) (w 0x146c0208503095e 0x5ca04bc6410cae 0x2b945678b2b0966 0x32241f98c210972)) (q (w 0x195c04b81e5028a 0x10434d85030b3e 0x190428d84af0076 0x38c074869e812f) (w 0xffc459804708b2 0xf42408769070a 0x5cc3f7850f02ca 0x1f8c3f387e90a86))) (q (q (w 0x104257803b09b6 0x2a920a2c641012e 0xb920ebc67f00b2 0x11e422c80d50c22) (w 0x290433d41d783ae 0x1bca227c479089e 0x141c07183bb07fe 0x143c023844f08b2)) (q (w 0xd941b487e90012 0x5cc4b787e703ae 0x136c42f87e3028a 0x25c02084af0076) (w 0x19043f341458c82 0x1f4402b883083af 0x2f343f885ab0f7e 0xec0a2864118aa)))))))) (q (q (q (q (q (q (w 0x2bf428544a9895e 0x331c67e844f0a9a 0x5d40eb87e90a1e 0x5c412d84a91bd6) (w 0x12bc01d869b028a 0x75e04b80410fc6 0x23440a18a151aed 0x12a67ae844f84e6)) (q (w 0x1fbc015853f0011 0x3d422c85030902 0xec0a680d501e2 0x31fc0a6c041095e) (w 0x75c257803b0896 0x111416481bc83af 0x5cc0d0867b0cfe 0x11e424087ef15f2))) (q (q (w 0x1f8c32084af0076 0xc0eb80070206 0x3d4202fc05f0082 0x17c283806b09a2) (w 0x75c3f1806300ce 0x19fa02fc4f30082 0x2be40b980cd037a 0x1f8c23c84810fde)) (q (w 0xc0eb80070206 0x17c37385c70082 0x18e27984af0076 0x8dc11d82610341) (w 0x13441fd84cd00c2 0x4cc031850700d6 0x1a6c001805f0b8e 0x75c3f184af0076)))) (q (q (q (w 0x17e27980410c82 0x1a6c0d0808f1205 0x1a6c014834a80c7 0x6c00f823a8053) (w 0x5cc06680290222 0x25c413385c700c6 0x11e424087ef15f2 0x1904257803b0d36)) (q (w 0x13cc02081d70fc6 0x6e04b805f03e2 0x1f8a00fc7150fc5 0x6c22c80411cc2) (w 0x6e02081d70fc6 0x248c0ba8e990471 0x18242a687e30fce 0x5b412d81fd0412))) (q (q (w 0x1a6c257803b0036 0x75c0208641012e 0x5cc2a089ca8037 0xa602087e30f66) (w 0x17e0a981130a25 0x3ac0f5895d0a4d 0x1043f1805f08a6 0x1fbc57c802908f2)) (q (w 0x12bc01d84790902 0x190436580410fc6 0x6c0eb87e3012e 0x96c3a240298082) (w 0x75c257803b0052 0x1fc200dc6410036 0x5d449140299bca 0x3a6c33f8deb0a9a))))) (q (q (q (q (w 0x25c32084790fce 0x1bec6e3406382e2 0xf941c8883f07fe 0x1fa43f5850f1076) (w 0x141c28583bf0fce 0xa0c416861c80cf 0x1fbc68582e30c66 0x11643f380d500ce)) (q (w 0x25c00d844b00c6 0x7cc257803b0c82 0x114c02c4063828a 0x3a6c02f855d0cfe) (w 0x166257803b08f2 0x3547718bd117c1 0x1f9c02c84590a16 0x112c031814d02da))) (q (q (w 0x6c257803b0d36 0x3a431640598c82 0x101410e84e501c6 0x1f0441788351036) (w 0x18e3f1847f0902 0x3ae40248b2100c9 0x272c19381830c42 0x1efc287828f136a)) (q (w 0x11fc3f587e90f5a 0x6c34d87e70d96 0x1643f180970c82 0xf94285401b8082) (w 0x1eb409589ca80cf 0x13cc25387e70fd2 0x1904257803b0426 0x10402c87e3012e)))) (q (q (q (w 0x17a00dc01b060e 0x1a6c07589b509f2 0x17e4dc847900b3 0x1e22035ce311131) (w 0x56c257409782b6 0x54c0698078819b 0x10400d80550fc6 0x12bc00d815b019e)) (q (w 0x34c0ad85c681a7 0xea069c4af0036 0x40e00d84af1182 0x1c5470b8059012d) (w 0x1b2c23c815f1dc6 0x34c02187f10206 0x1543f184af0076 0xb8200dc0410036))) (q (q (w 0x25e00d8195053e 0x1a52069c01b07b1 0x12045ab41039baa 0x4ae34d86148223) (w 0x4ce3d98b570f71 0x3c9c52e8acf10c9 0x51600d84af0dca 0x15120a6c32f10fd)) (q (w 0xbe0208261005e 0x68634d82670dfd 0x6f63e88b1b0699 0x32520ebc5c709e5) (w 0x7f60ca817304b2 0x1fba0d0c5d90341 0x1eb40de8613071e 0x6f602087e30fa2)))))) (q (q (q (q (q (w 0x97c04d849d1179 0x10434d816d031a 0x26e257803b0036 0x25c11cc041003d) (w 0x2ba204bc4af0076 0x188c069847902b2 0x6c25781d7012e 0x12e42248660812f)) (q (w 0x10a462b85a3098a 0x145c01c81db087e 0xec00d80410d36 0xe62798173095e) (w 0x44c13b897d0f99 0x310c141856f099a 0xf7c5e787f1011e 0x24d47108cd709de))) (q (q (w 0x6c12d89110c1a 0x10421f84910fc6 0x4fc34d8dd509e6 0x34e257803b032a) (w 0x12bc01d84f10205 0x2f943b5410389e6 0x1fc413b87cd1042 0x7f40698ee30206)) (q (w 0x1f8c257803b0922 0x25c01c81730082 0xf7c2b1403983ae 0x34e2688ab30a12) (w 0x133201cc0390471 0x242b7889b00c2 0x24143e98ab30552 0x1046f48e77087e)))) (q (q (q (w 0x13cc257803b0036 0x18406984cc8207 0x28fc0cb8573011e 0x11bc1cc8ca113b6) (w 0x96c0ec86090316 0x10434d845d0ac2 0x6c27984af0076 0xba44234061828a)) (q (w 0x222c075812b0356 0x142427084af0076 0x11fc3e887f11dc6 0x2ba4479847908f6) (w 0x7cc02087e300c2 0x6c08181450202 0x13cc04b817303ae 0x75c25781590072))) (q (q (w 0x18677185428073 0xec02087e3018e 0x10400f809b095e 0x26e4479408f8072) (w 0xbc32e836308f2 0x15242b48a2113a2 0x63404d808f0f42 0x12bc01d801b0072)) (q (w 0x152a017c0410fc6 0x6c14f8547183e 0x3d6c2d2403989e6 0xe40b981db0b96) (w 0x13cc257803b0d36 0x23e74d84568073 0x3c46f885c709e2 0xe46c489af01aa))))) (q (q (q (w 0x1f8c27984af0076 0xaa438d40398082 0x1b243f140978012 0x130c06a809b8082) (w 0x204403040d38036 0x12bc01d80d302e6 0x56401780410fc6 0x23a030c4af03ae)) (q (w 0x246f8841d17da 0x26bc06380d501e2 0xe4030816d1b12 0x13cc257803b0d36) (w 0x53a01cc0410fc6 0x13146f88b7b0192 0x1f8c2578e61011e 0x13cc2e380390082))) (q (w 0x19942ca869480c3 0x18404780050982 0xe402087e31cc2 0x6c2e384f115c6) (w 0x6189e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,616563661026859866146051342425),(13,1826931),(14,139104396075184),(15,16644751542),(17,9298240005710627536944),(18,1058442131310518411),(19,2957639),(20,224317284261960),(21,1121499123834839191),(23,127008559857850),(26,1135012671697158205),(27,7969898747490334834823),(28,9150643529080802590903),(29,14966702233),(30,824258249356419210),(31,1035949972367917177),(32,1827031),(33,139102583791803),(34,1035927976699158551),(41,121510666362994),(42,1581239),(43,138555109056627),(44,75263860491747876179468343),(45,1139547605325471858),(46,1117024659184295983),(47,75263860361136884010238007),(48,76473708734154376102756496),(49,74962034874235883896070233),(50,34759827421229969580310534),(51,7584022601),(52,1139547611097399479),(53,37783175123059151278137399),(55,1823971594523983878),(56,9187518994574851055663),(58,3431504264859693957126),(59,62126769504273),(60,981902378725490711),(70,25993897478173524536410118),(72,119859251167384),(73,9335020892325443477618),(74,262461424392744853085664690216),(75,824242853710446706),(76,414366903872757786),(77,16644825110),(78,16913219677),(79,1139547609352282265),(80,986362543550120025),(83,71032472544650382047158386),(84,563009333223759931),(91,134700644655253),(92,126451555590243),(93,544757698139343629662230347916),(94,1035946122198278258),(96,8634076146022420242579),(97,139104932954226),(98,981901281160552563),(101,5111706996737877806168127817506822),(102,14966857885),(103,119859250954267),(104,105563585749051),(108,8744743097464490475634),(111,284758549830683712087677796358),(114,391845606865551379),(119,1117019166324744326),(121,1035946122064060530),(127,15089945594790259646513),(131,563016481593196636),(132,1747463180235800593),(133,100609340956698),(134,981886985562406939),(135,1017931725836279922),(136,4575337528514627559511),(139,224852074258438),(142,6107389981),(148,9150666050929243381894),(150,124258908258418),(151,563016478237351991),(152,2454461274771610029127131088437254),(153,614087779435349809391328755766),(157,102265051635847),(158,14362787866),(161,6107537434),(163,31435871780659590830063688),(164,1139547061005746291),(165,1035946121862733938),(166,37783359595007339110342715),(178,58830449418317),(179,56631425966121),(180,13282196227155414196269),(181,222104838832168),(188,63228026224727),(189,544992186337779753),(195,252556090431459955862663413800),(196,5755893107786139189254),(199,1121499123834757255),(200,76171477274750968814780530),(204,968390482211733654),(205,71939609680754869359984774),(206,1058472920454586482),(207,9150449853955188408377),(208,626470506366901826422813368434),(212,108807751488354105707528262),(214,213310893596689),(217,972895730301067417),(218,15973671026),(219,792727004046802990),(220,1085496717980836020),(221,148570638399424978352305422342),(222,74962256257670671920185500),(223,8634112156672665083962),(232,17531121683048928624328710),(233,67959114041414731755368597689827967020),(235,14966800540),(238,68725584355387),(240,1135039051855257647),(245,8634112154473641828406),(246,6644457523),(257,4612231004014911168541),(259,3948067134974747607087),(261,34457595853724774448676870),(263,9150666030035837517881),(264,15053083657681976754216),(270,50583642497083),(275,297140974715063581229235896372),(276,72542633564357355064713242),(278,14905446625006609326090),(279,2767218786535970299910),(280,986406525491798130),(281,9187518998982964994201),(282,1139543212648317146),(284,16644825270),(291,4362461201),(294,4612230998516883136529),(299,1581110),(302,72544035498885957049204750),(305,75264524664630714949877934),(306,1139543210299138205),(308,1080995317913796655),(309,139104395567159),(310,9335174019114646208626),(311,71939646596776408078753966),(312,1139542662825025650),(313,517970038348251223),(314,7121258461298937946127),(315,8120885328),(317,517963990765748283),(318,131954280636463),(319,8634112159971199967296),(320,9298194926832661831741),(325,2515303550009019421672902249234470),(331,34456378341592113434738703),(332,282267860410764114538807771142),(334,118209782390931),(337,517946396297633818),(338,132506923524311),(339,102816619585650),(340,100617327632498),(341,102816350888050),(343,819754100241612915),(344,837768498751094899),(348,112434676557185976996888658),(350,8080642278820318175346),(352,8892172917275247042606),(354,1139547609352470697),(366,1139531664956727376),(378,136349642858551),(384,563012082002829371),(392,56523997492568145945313395),(393,106114953084974),(396,783695062223036475),(398,136904768675864),(403,517961789863288870),(408,9335174029558597247157),(409,106108979470360),(410,544997682688041007),(411,623992508823287660575994593306),(416,68723839049754),(417,37478951172067865624117276),(428,297139765567851497672801648684),(431,66524816048183),(442,129208120172658),(444,623996741539576004203577925746),(447,544999333499256905),(450,463924643528056905),(453,9187564043225575850098),(454,74961592138866218084008086),(455,544997683157803063),(457,76473745605124526861295730),(458,9335137998015013806219),(459,2535600817008983998871387580670009),(461,4612194984013112729647),(463,62126769430542),(464,37783396501995287946297384),(468,8634076146574324023435),(469,9187455941986816770182),(471,1121522765482598514),(472,121510666264714),(473,8634076146023963771018),(474,616567892562534070508934848722),(476,1949911),(477,58830449516621),(481,75264155635162102235725938),(483,1269782),(484,1040455772025577647),(487,2535598340524442603861469882122289),(488,1117024661197561903),(489,213858971205649),(490,596754504224653086892846547086),(493,37783396483989684187701288),(494,19647221482718797465067526),(497,999899734335611001),(499,292766415130648598),(500,118210050842771),(503,12953485358),(504,9335174030107010637969),(505,9298240006267967332527),(506,5534662808035803062311),(507,35737282355225),(508,544971292999606294),(510,8338914727845095194738),(513,4612231017211802509372),(515,1085468127255675049),(516,6107512851),(517,972895723186774042),(519,534855082268629758326092873778),(520,102158438020456770957393938),(522,118211795902578),(523,1121520566727778418),(524,120410953375858),(527,120410684416114),(528,121510397894811),(529,8191340741713736687638),(530,1837537373685735446),(531,517972787932028935),(533,37480722275687667310362664),(536,139102986526891),(538,282266651374322594358569009170),(540,999919527894032538),(541,4612194984014522097711),(542,1085498914386649202),(544,37783175028475312430604314),(545,1139540462661181597),(547,869293696007659535),(551,4243210554148806410250),(556,5906292758),(559,792729752825872427),(560,3431504264862177091594),(561,58830448975883),(562,1121523315976364201),(563,27505460707176517778759686),(564,123617277250579846629040168),(566,31339235852329),(569,299612924567086856134644342824),(574,36573289955642605348159528),(578,74055450753084659509764157),(583,136905640812658),(584,1499200),(586,139103993290957),(592,4612203994514123972650),(593,9187564043225508741272),(594,6899775906637048275042),(596,34760565376569558226845722),(597,8670893063630325391475),(598,6604452346227344367643),(599,1826968),(602,981868283596857368),(603,8892389112048264798381),(605,75264524642104469267742834),(609,100617461874802),(611,67103500542408130997485714),(618,277326679682903474274297831430),(620,986391135013634187),(621,837770147750289523),(623,8191336271652905345139),(625,1035934027704221720),(628,4612167936026800963631),(633,1827034),(634,75264155662188648540119154),(635,1017933926738837618),(637,563012631691493435),(638,986407080079573106),(640,9335174024612539990130),(651,129208120270962),(653,15436898419),(654,15705333875),(663,1117024661869609007),(664,33853944816841031007215656),(665,9150666053128802877545),(666,562999985562935346),(669,14631256091),(670,284758247968199723100043329558),(671,986391134678147211),(673,16643711056),(686,136901748514982),(687,842271545871089778),(690,134705409581170),(693,508963386433069073),(696,16948975453928433289928853281218879530),(698,139104933027954),(700,139104664330354),(701,134704335839346),(703,136905641074802),(705,100065759207472),(712,102816619323506),(715,986406529451376754),(716,15906463915),(717,8486321991165344604202),(720,1121511768218574962),(723,8855473088860211470383),(724,67103426741923787801411699),(734,33853944816841031007174696),(735,2515318406498379772374779905572936),(736,1139534964968824946),(738,9150666030035837132847),(739,122610244862108),(742,124259646742642),(744,9150566947543755718738),(745,12550856818),(746,9335151492319476555933),(749,986407080079966322),(755,579423041886100378984556101747),(756,9335174018015335997554),(761,544997683224911928),(768,70730646814484620961644594),(769,67103500542410331765948531),(770,139104932995265),(771,16644751452),(773,71937727887666724293689483),(775,48384350674966),(779,2619644833946293886986),(780,76473745654661923538010226),(785,136903694655602),(786,34457595885251622315941935),(787,8191345281052122964082),(788,9335174030111171895410),(789,1017933926738862194),(791,1139547610090455154),(792,1099009712664731762),(799,623996742056138889702935494706),(802,112434676561689027270869044),(803,112434676557185976996626482),(804,986407080079450226),(805,1099002568590942322),(806,1139547061341233267),(807,76171366540235082543718515),(808,76473708756678420748140659),(812,614090803558139171936910303347),(813,76473708756678420748181619),(814,139104932921458),(815,544997684231733304),(820,544757696995541912651406917772),(821,986406527370879090),(825,9335174027361318928498),(830,8486321959278500765718),(833,1049459124130234482),(837,842273197487636595),(838,139104395944141),(844,20605468108578696989517223633793507372),(847,213856219643910),(848,563016481592983602),(849,216055242899462),(850,218254266155014),(851,213308745809960),(852,34456636623030742931537938),(853,222652312666118),(854,224851335921670),(855,224853617901608),(857,1058470171944280203),(859,9335052420824926757018),(860,127005875363863),(861,986406526230118514),(862,1139547609553887346),(863,282277532887434866873424109578),(864,216057524879400),(865,1062978718233084019),(866,19940691821694616254324426744403427366),(867,307043890308155370335036063782),(868,16643710998),(869,12214534231),(870,162181455118376),(872,30829305680793252013359110),(873,3186987),(876,127005875372207),(877,3186995),(880,1121520564311597170),(882,139104932823154),(886,138548934615101),(888,139104932790386),(889,3099395317538511470598),(890,34760528433539611789246470),(891,819739254552182812),(892,3219787),(893,222656742391880),(894,224306009833544),(896,139104932307058),(897,3318087),(899,3187019),(900,3285329),(902,3318091),(903,3318099),(907,1035948325248360595),(911,35738087784477),(913,34456784205994930580324394),(914,37480131907821365445066780),(916,139104932815061),(917,842273197957398643),(924,569516196250901509626647462003),(925,1139543209829310579),(926,1139547611097555148),(928,8744756610466489933939),(933,36573880323514957748928556),(934,1053945129088696492),(935,1053964373293752467),(936,76473745623133974548381810),(937,981870490338172944),(938,1017933924591100018),(940,626472622171607639805522198643),(941,569519521498012310903213572211),(943,16644751440),(945,990912328974811250),(947,69823546729544850863652978),(948,8120926295),(950,1134993428028817424),(951,15503966254),(952,136355549724816),(954,1139531116678127770),(956,117659959230487),(957,579423041849184339849221587059),(960,1139547610090717298),(965,1103481976277581939),(966,1135041810433212531),(968,1116998272919207993),(969,1139547608613855346),(971,76472712537912401219207283),(973,75263823593769874975285383),(977,62125561430033),(979,8634112174271495036978),(983,72544035498902454085812246),(993,102816619380850),(997,72544183234957690970783804),(1002,981904029939548275),(1006,9187464955233519591538),(1008,10994750418568285085706),(1014,75264487708083373768818841),(1017,139104932995288),(1019,102816485163122),(1020,8670956105778502656114),(1022,950359589014364275),(1023,37783359595004589324730440),(1027,1085496717511073962),(1036,8634062633022300176498),(1039,10537279512),(1042,563016481593163832),(1043,517973337956999210),(1045,1053968764360294442),(1047,1117012560395837527),(1049,6107389974),(1051,88859811129698100147765288),(1053,4464630041924447559718),(1054,119311441690777),(1055,544999334170386520),(1056,1035947773545725979),(1057,1080990364070625361),(1058,1139547611030405301),(1059,3099395317540793450536),(1060,4169342507561641214001),(1061,1035948325248606362),(1062,579425458704555252495883436079),(1063,4243233054552609906714),(1065,136354006147224),(1066,463901001410535466),(1069,309521584033651431862675398703),(1070,100617059221639),(1071,100617059246215),(1072,981886985562406926),(1073,75264487744112170787782809),(1075,62126769504303),(1078,118209782341767),(1079,6107389966),(1080,4169378538007927619633),(1081,544997682688041008),(1083,8855301948767514066991),(1084,544971292731129894),(1085,1135043459901522009),(1086,563012083009323025),(1087,37783359595007339110342716),(1088,1121499123834781831),(1089,75264635363105154784239766),(1090,1121499123834855559),(1094,68723839295544),(1096,136904768675993),(1098,16175161566),(1099,9335137999664885547210),(1100,37783175091511413495488558),(1101,120407060603014),(1102,707150362641645626),(1104,9335137998007966375991),(1105,32038784983802034270830602),(1106,289709102242615255323354742794),(1108,139103053766856),(1109,1117010367546597430),(1110,136905573982361),(1111,12952207376),(1112,136355885007000),(1114,62126769496105),(1117,8670811988390598467730),(1118,71939720181063231424790694),(1120,16174817455),(1121,986406530055766216),(1122,12550619187),(1123,15503966383),(1126,222657211916310),(1129,9187577483647861055495),(1130,68723839205405),(1131,264938815628590130272194052114),(1132,517949695235383321),(1133,824227455648096282),(1135,8191327264458147045523),(1136,1035930179346415643),(1137,986406529451647123),(1138,102816619372691),(1141,481918149437284378),(1142,2398342468351689973774),(1143,292766414593712142),(1144,563013732276854829),(1146,8486484158686758821927),(1147,16040878255),(1148,1918659564040838266886),(1149,32340684347767820887670790),(1150,517944196267687955),(1151,481917598876090382),(1152,9150639008432972570679),(1155,8191345281056015335538),(1156,563016481593065532),(1157,8338914727844826472562),(1158,463924642386993199),(1159,1071985919098314891),(1162,66524816007216),(1163,1139543212648317098),(1164,9335043356444288893010),(1166,16980344949),(1167,1747465383017193520),(1168,3173164278885084381190),(1170,9335052420824927125704),(1171,30408260876442836635694517285195800586),(1172,139102986346675),(1173,270248417060904986),(1174,517946946456313882),(1175,100616656707630),(1180,16106790929),(1181,34457559077345613054541842),(1182,138546586230899),(1184,119859250954262),(1185,563012083009683516),(1186,8781474434036165386382),(1188,563012083009585200),(1190,999917328870465671),(1192,999917328870744214),(1194,134704738697353),(1196,8486466144289054720050),(1197,136903694131305),(1199,1139531664017686696),(1200,17833685210871661313736710),(1201,8486340029207381065789),(1207,100617461899411),(1210,1135026965348057115),(1213,50031470288921),(1215,563016481593032760),(1216,68725584314442),(1217,1000292125991859179243174199336),(1218,8634076146574324023500),(1225,3959660566),(1229,9335124487216131956941),(1231,62129655570505),(1232,6107627549),(1233,1085494518957400233),(1234,1810520),(1235,117653650423830),(1237,8389328925),(1238,1135039063196975146),(1240,8389353560),(1241,981884784526180375),(1242,5838921742),(1243,8389353552),(1248,8486502191785355919560),(1249,13356163207),(1253,5838921754),(1254,544997684231815238),(1255,14161469587),(1256,136904701575337),(1258,15772475614),(1265,1777756),(1266,1810649),(1270,1486237360491945994),(1271,8670969634721743126733),(1273,8191322758107928641671),(1275,136905573965977),(1276,8191340772507713495179),(1277,108809485518330779562426408),(1282,35737819283481),(1284,1139531665762582696),(1285,35738087735325),(1286,132504104632497),(1288,16175128798),(1291,224855966466058),(1292,1842040971433844776),(1295,195164521971718),(1298,12282150963),(1301,139102986543307),(1305,8523395679382683443335),(1308,139102986608851),(1309,1237018),(1310,864753258110713903),(1312,134697892724818),(1315,37783101318056363772248104),(1316,98414076256354),(1318,1139547609688015048),(1322,68723839295536),(1325,864753254016565286),(1329,1085494518957662409),(1330,9187550532427432255689),(1333,562985691509047338),(1335,67103352950441142543343768),(1342,1085496717980950733),(1348,120409074057373),(1349,1004403334030155945),(1350,1040432126820360252),(1357,563016480049340476),(1358,138555177205916),(1361,134704335314994),(1369,121510733349021),(1371,32038452888361113923944458),(1373,522480784196984851),(1376,1139544862318362829),(1377,16711065689),(1380,136903762043084),(1381,8523395679932774801543),(1383,136903761952921),(1385,136905372664009),(1386,17531416866987303042629638),(1393,139103993299117),(1394,139104932823221),(1398,7674638247921580048399),(1400,17531343052985563827470346),(1401,515041091276092816812334497928),(1404,136905372663977),(1414,3691200537),(1417,68727597441077),(1418,16979435613),(1421,136352328237113),(1424,7583932464),(1426,819738705199775883),(1428,1269774),(1429,139104932790485),(1431,1139547611365736648),(1432,963856092365529116),(1436,9335169523761758757043),(1437,72544146395566073649102998),(1440,36272091640008665385730100),(1442,309521281802277595749064212552),(1451,4575337528514627559512),(1458,517963990832963654),(1461,139104932790453),(1465,28110587807869520008265734),(1472,8191327264457341853834),(1474,102816082509963),(1475,75264635318068610969821394),(1479,35737349513230),(1482,252556997199629658077849288746),(1483,66524816048153),(1484,224854087524358),(1485,68725651284021),(1486,1747432393037717551),(1487,222657211752454),(1488,35738087759897),(1489,1819489987075645487),(1490,120409073991837),(1502,481917599077490714),(1504,12550750355),(1506,9335052420824927109274),(1510,9150670557827942441133),(1516,8486502191235264069766),(1520,842273747377504394),(1522,563012080190840849),(1523,16175055023),(1524,127005875363990),(1528,9298023770806375309376),(1530,31131758528153741401669642),(1531,517964540790104090),(1532,1139544860774793372),(1534,164380478373928),(1535,517946396499173414),(1536,508942495712141337),(1538,1004420377198420115),(1543,17833574512392270791196678),(1546,562982392705753130),(1548,522480785875066930),(1552,1071985919098724522),(1553,463901001410535438),(1554,12483526683),(1555,463901001343385614),(1556,14362787854),(1557,9664061455),(1559,16912711768),(1560,16913211548),(1561,14630756440),(1562,1080966175620202523),(1566,1121518367436062921),(1568,9150638968851158327395),(1569,824256600088977543),(1574,1139544862251368620),(1575,995415378779332754),(1576,9335151511013455913098),(1578,9335169526511208620205),(1581,15772401839),(1582,132503030800430),(1584,307042983687456023622700843014),(1591,968374537145409671),(1592,8670987648018593210506),(1594,8892389088408227872910),(1595,138553096110173),(1596,75264635367608206870896850),(1602,67103352950441142543122578),(1607,96217066512527),(1611,102815948431406),(1614,8670969634721742692491),(1617,12214525978),(1618,544997684567400496),(1619,4464621031976145002543),(1620,136905372786777),(1621,139104396075228),(1623,1080983769819512859),(1624,139104932954293),(1627,132505379938449),(1628,8191345281055680061597),(1629,563012083009781840),(1630,486447590205251631),(1634,1139544861982654621),(1635,517972787932479526),(1639,14362542169),(1641,8597218688323234226386),(1642,12953444525),(1646,792729752825061391),(1649,9664061462),(1651,102816485187731),(1655,819740898048262171),(1656,63228025888797),(1657,1697181528371671154694),(1660,563013732679901244),(1662,517972787999858726),(1664,1071953480081793039),(1666,2066283061176164335631),(1667,12282093703),(1672,76473450479738993033724076),(1682,128103306305670),(1685,34456525915544702910005271),(1687,118209782366361),(1688,139104395952301),(1689,76171477274726775800135727),(1691,1139544862251368641),(1692,842273747646120104),(1695,12953444521),(1697,544999334170386488),(1701,1139547609620906184),(1703,9335052420824390131869),(1704,1139540460647653546),(1705,8670969634171383144587),(1707,1777744),(1718,32340979549721143571333138),(1722,999919527893614667),(1723,224306345467980),(1725,563013732679901276),(1727,118209782268039),(1728,517946396499173398),(1732,100617059377302),(1733,102816082665619),(1735,517946396431958042),(1736,126456051392551),(1740,75264524642109965081100456),(1741,16175194158),(1747,160950038792278780000107315206),(1748,130305751867434),(1749,9150620988537844391975),(1750,50031738937369),(1755,47832514355238),(1756,151044402599570505968350543878),(1759,62126769537071),(1763,1819518574713471015),(1764,118207768879242),(1765,222654258888719),(1767,106115354714134),(1772,3154329617),(1774,222659493994568),(1777,98967926202513),(1778,224308761436232),(1780,127005875183751),(1781,837770148085809267),(1792,213858971246598),(1803,8389263389),(1805,213858702778378),(1815,7584055313),(1816,563012080190840879),(1818,108807751488354105707266086),(1820,544965794837422121),(1822,2029367053930761338907),(1823,2176950012070290743302),(1824,1010195344037820853437998628902),(1825,481918149437308975),(1826,1010196553185014907750503055410),(1827,2515315931222764106895402796941352),(1829,950361788171845811),(1833,1918673077040220094479),(1840,12214525975),(1841,132503232192657),(1843,9298212957725321977899),(1848,1139547611030438069),(1850,13429788193594314154028),(1852,123314861323729655803740198),(1860,1135043460169924701),(1861,62126769537041),(1862,4243233067748024541226),(1869,16643727447),(1873,16643752023),(1874,824242854582960266),(1875,68727597654103),(1879,1071953479478657070),(1880,68727597621277),(1881,100059920670745),(1883,16175054894),(1885,19646963250823611354791942),(1890,842267148361449518),(1898,1810512),(1902,16912711773),(1903,138555109376087),(1905,16107307089),(1918,1117015316020772951),(1921,139096341807160),(1931,138542827659312),(1933,138554573144173),(1934,4612104892779514535976),(1940,28110882991803498058055720),(1944,544997681681326127),(1946,5838684179),(1952,136905574113449),(1953,139104060399773),(1957,6409466762208566914037605126602778),(1966,58829979664395),(1970,4243233079294842822703),(1974,106114348081166),(1977,1139544862251368629),(1978,1837530776347484185),(1979,8855491099955487432747),(1983,1117012566838542363),(1985,16644243545),(1988,16644243548),(1990,1135043455740772441),(1993,1135039063196926012),(1995,981890832175677456),(1998,106113408557071),(2005,16174817425),(2010,8486502191235264340118),(2016,1121527714358689959),(2019,14630215702),(2020,14631256086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec00d85c30341 0x1840de84f3095e 0x12bc03081590072 0x1efc09787ee80c3) (w 0x23e3d687d10fe2 0x19ca01cc0610072 0x1bc424f8acf0b92 0x31d2030c01b095e)) (q (w 0x1fac03e862315f2 0x11645f2815708f2 0x1d74257803b0036 0x1fc402087e30f7e) (w 0xe43e884f300c2 0x19e4403857680c3 0x123c24f8acf03ce 0x6c0b78623007a))) (q (q (w 0xf625784f30076 0x217c00d8025012d 0x97c5454025895e 0xec01e802502e6) (w 0x15943594025895e 0xaa425b80091106 0x6c6c482e302e6 0x12bc01d885f09e6)) (q (w 0x25c06a8060812f 0xe4017803d004a 0x12bc0068458804b 0x94730802f0072) (w 0x9600d80410fc6 0x31543f8824d14a9 0x1efc3f7875d02e6 0xec2a18ee30fa2)))) (q (q (q (w 0xbc02087e3095e 0x1b2406a8d890986 0x1f8c257803b0036 0xbc3f340398082) (w 0x18664783d4807b 0xf945ab82fd0741 0x1843f5883f0be6 0x150c240876907be)) (q (w 0x5cc0f987d10fde 0x1d5402087e3007a 0x362401c84f30a32 0x26c06a84c30076) (w 0x6c257802f004a 0x251430540398472 0xf634d808b1bc6 0x6b437880290a11))) (q (q (w 0x11ec23f80811732 0x55c0a983d308f2 0x1a1a014c01b08b2 0xc0c71a8581057e) (w 0xcbc0a68a6b04a2 0xe4c3f88a55111a 0xa0c0ba86e90e6a 0xb8c17286ab02e6)) (q (w 0x35407180e91b12 0x11c01e875d0052 0x1f9c3df87e90012 0x1043f181050fa2) (w 0x1d5437082cb0cc6 0x6c01780250a32 0xec01c885f09e6 0x343654025895e))))) (q (q (q (q (w 0x943f1801b095e 0x3601c802f0082 0x310c0048c050f85 0x6c02082a70a7e) (w 0x6e27984af0076 0x6c0208efd0fc5 0x1b3441b4025801a 0x12bc02c803a8053)) (q (w 0x17a017c0410fc6 0x3ac257803b0c1e 0xbc23c80410fc6 0x34012801b0f5a) (w 0x75c0218ede801b 0x3402087e3019a 0x11e401787888037 0x10c3f88c2f1c2e))) (q (q (w 0x57c46085c71dc6 0x12bc01d80cd0036 0x104006805509e6 0x6e50f8514801b) (w 0x2842012cb131739 0x1ae40a9402f801a 0xee0068c5a8073 0x1e9401ec00d17cd)) (q (w 0x3ac1ba87e28083 0x17e006889480b3 0x369a030c00d13a9 0x39c19581a5039e) (w 0x24b448a8d8f17fe 0x1eb458d883310de 0x1efc29d87ef0fd2 0x25fc3e7408b8fa2)))) (q (q (q (w 0xa5a04bc7cd033e 0xe204dc2b7015a 0xe9420440c7824e 0x23438380c98396) (w 0xcac22786a7172a 0x21c17f82f905fa 0x36fc4198143010a 0x1e94124839f10ce)) (q (w 0x147c3f587ef018e 0x15c2046c1270596 0xc043f840c785f2 0x2343f240cd813a) (w 0x1182046c02f0f7e 0x1d740aa8e2f00fe 0x1ddc068848b02b2 0x2c3449685f305ae))) (q (q (w 0x1fbc3d68b1b051e 0x2343df81270fd6 0x21ca03fc7e5005e 0x1f42046c25507d6) (w 0xbc3f5407f80fe 0x3c601d87a481a7 0x61c38680c91b95 0xbe417e832b02d6)) (q (w 0x219c6df8249010a 0x21bc01c81430f4a 0x147c3f787bf0a76 0x33ca064c7e50596) (w 0x38449d87e91eba 0x50c03b800f00b2 0x121c3df886f1066 0x2c6c1c785f30916)))))) (q (q (q (q (q (w 0x14ec3f787ad0b8a 0xbc03f80d30192 0x295202cc7d10fca 0x21c3f88e01004a) (w 0x1de58d8350804b 0x1dda03fc9150f99 0x18dc55d40c990be 0x1a7c37e8153015e)) (q (w 0xcac35386af1c02 0xf841f28087010a 0xe7c6df82f905fa 0x1a72069c867066a) (w 0x94c0144101801a 0xfe2014c32b0652 0x24243f8410381d6 0x8f436c87a51a66))) (q (q (w 0x34404c4105869e 0x13443df878f184a 0x3e2424c81b28133 0x2acc047860706de) (w 0x134402c809909e2 0x179c53183608133 0x16434689851472 0x4ae00680610a3a)) (q (w 0x4ac01a8edd0209 0x5ca01ac09900c2 0x298c2f3410584ca 0x34c4082812b86ba) (w 0x416006851d0d1a 0x44c264846b05c9 0x147401c83c907c6 0x540ab4039801a)))) (q (q (q (w 0xa4c0128e0111ae 0x2c4c5358317173a 0x1fc40e5832f14aa 0xe43d240158fd2) (w 0xd408287ef002a 0x16404c851d1346 0x270c1bb402580c2 0x1fbc00a87a50792)) (q (w 0x14744d18105004a 0x18404c80350f7e 0xd6c095401580b2 0x18428e8059002a) (w 0x261200ac00d0132 0x298c006868d1186 0x26402c808f0a3a 0x179a012c061002a))) (q (q (w 0x3434689851472 0x16400a8025011e 0x1faa00ac09900c2 0x1fbc3df802581a6) (w 0x18428e86590f4a 0xa3c0144035802a 0x1eb42e2834d06a2 0xe628f87eb1636)) (q (w 0x1efa014c02906bd 0x1f4400a80350072 0x2e3c19e8e52802b 0x3a345de4035869e) (w 0x2f144928113073a 0xe600683fb0396 0x1c7a04cc00d118d 0x41608c832d1256))))) (q (q (q (q (w 0x54c2688113120d 0x1a22095c00d0a0e 0xcbc28480a9044e 0x2d0447886ae8153) (w 0x11ec05484e1084a 0xbb4174842308fe 0x3ac0a983e70226 0xea400440a9801a)) (q (w 0x10642788627027f 0x31c4334145801a 0x1fac0e582491b7e 0x147c04c87a50fd2) (w 0x1efc16587ef00c2 0x2643d240c7805e 0x5be063808e829f 0x8a20c3c6bb0fc5))) (q (q (w 0x44c1b985f3028a 0x13f435d847708f2 0xbc420c83e701aa 0x1eb20a2c7ad001a) (w 0x1efc0a287e30206 0x31c3f7801500b2 0x560b78061005e 0x340a981130845)) (q (w 0x1f42063c48100b3 0x38045ce4015802a 0x5160aa88ed0207 0xfa0b7c0d111d5) (w 0x34077418b90da 0x3bc42e873881df 0x636006847508e2 0x3bc00287d513e5)))) (q (q (q (w 0x3f2406a818d001a 0x1164419882e831b 0x2141be8074832f 0x142c283886f16ca) (w 0x6863d280758fca 0x64c203895f05bd 0x3bc00181f10342 0x18c28384d11a62)) (q (w 0x65c07180e901aa 0x5428d82350fc6 0x1efc3d68015031a 0x146c62d875880c7) (w 0x5ba077c00d002a 0x3adc0b7c7e9184a 0x63600680ef0f7e 0x72c2878919104d))) (q (q (w 0x26141fd87e90fce 0x13c401e87a5001a 0x1a3407787bf031a 0x1da031c01500c6) (w 0xb2c00e8077847a 0x22c3f240ef80c6 0x247430f408b8596 0x636006898507f6)) (q (w 0x4140c684f10f1d 0x22c34687bf051e 0x1e92031c06301de 0x5e43f2408b88be) (w 0x62a077c7e30902 0x3bc3d6818b801a 0x18c3f780250f4a 0x33746c74025802a))))))) (q (q (q (q (q (q (w 0x8f40ba853b02aa 0x1e943f7891510f2 0x94165828f07a2 0x322012c7bf00c6) (w 0x1f8c240845901ba 0x326006803f0316 0x122c43888490b7d 0xd7c2f98329090e)) (q (w 0x1f9c3d68b1b122a 0x1fac06987a50192 0x18c3f7857d0d02 0x1c92064c0150f7e) (w 0x1f9c41f81410c6e 0x120409d83bf07ca 0x1f8c3bd8ea304ee 0x1fac06987a50316))) (q (q (w 0xc00287bf0fde 0x5406486810252 0x3401284a700c6 0x1fa4287840e804b) (w 0x17cc3f180d508f2 0xa3c178838f05ae 0x1fac3f3854f0f5a 0x32401287bf0fde)) (q (w 0xa2012c01500c6 0xa3c48a82f11e62 0x14c2014c80f0f66 0x1a2434382fd09c2) (w 0xcbc4468a551626 0x1fbc3f8805700c7 0x943df85eb0afa 0x122c1cb866e8193)))) (q (q (q (w 0x153c31a883f090e 0x1f343e487cf0f8a 0x62c2f8875e81a7 0x295471887a50d0e) (w 0x1fbc31a832f0fd6 0x32400a80d30fe2 0x122c1cb418b804a 0xa426e820f107e)) (q (w 0x18d41978a9b069a 0x34c3f887ef0316 0xa60648025002a 0x14242d9824d07d9) (w 0x1c246ee891f020e 0x32636e86df0db6 0x121c3a581650a11 0x25c337833f1e3a))) (q (q (w 0xb2c178835f02f6 0x187405a80c9052a 0x186c2f58b1306fe 0x1f140df80d30c6a) (w 0x25e3e687c70f9e 0x1622064c0250fe1 0x235a069c1c70b6a 0x2f3445e418b97ea)) (q (w 0x63600685e107c6 0x6343d28e3f11d5 0x1a1c2d581ff00c6 0xd3411e82f905fa) (w 0x17ac01f800b14aa 0x211a0c6c00d065e 0x23c40f587b306fe 0x137417882f905fa))))) (q (q (q (q (w 0x2a6c1a6806309c2 0x18d40c68635065e 0x25c2f580c90fde 0x18e00a80250052) (w 0x11a42d6899f1bc9 0x204c40d88211286 0x6361ed88168193 0x203c423850f06fd)) (q (w 0x13740ff818d0806 0x2c4c54d868709c2 0x22340d580c90c6a 0x18c3f8832f14aa) (w 0xa40128015012e 0x162473a858c804b 0x1cfc3a486470612 0xa6194832b0d5e))) (q (q (w 0xa40d781a519f9 0x18e287834d06a2 0x1634007804d0d55 0xc2c184815302aa) (w 0x5ac3a486470526 0x25e194832b0d5e 0x17ec064c2010855 0xbe417e8349194a)) (q (w 0x16bc2fa418d8a9e 0x943e8416582ca 0x2b41448d6c804b 0x22a0cbc153062a) (w 0x1214349408b847a 0xfec4d341a18d2a 0x514264890702a2 0x3c0c28382f909a2)))) (q (q (q (w 0xfc3d2800b0142 0x6b60068113007a 0x13c4185890712b1 0x1ecc47082f106be) (w 0x14620d9c00d0226 0x6f63d683fd1142 0xcac1b2810907d9 0xfec38986a708aa)) (q (w 0xbe417e84c91c02 0x3c0c26883bf01d2 0x120413b87690846 0x6b40d981bd0fc6) (w 0x5400685eb0226 0x1efc3f787f1004a 0x1adc3c741098a76 0xb920d6c00d0832))) (q (q (w 0x83a0d9c00d07c6 0x5143d281b30266 0x1c9421b867105f2 0x13241fd845506fa) (w 0x3540a880eb01d2 0x1da421184d1077e 0x6b43f1848104ee 0x1efc3f78119094e)) (q (w 0x54012853b0226 0x3e32099c00d0212 0x20545ab808d0eda 0x424099879f1046) (w 0x543df81190fde 0x3f401f4109804a 0x3d43bb4133801a 0x61a0d6c2ff0366)))))) (q (q (q (q (q (w 0x32aa0c3c0d501d6 0x2b40c541d780a6 0x2ef404283290656 0x1fa40aa81cb11d6) (w 0x13520c5c1530fce 0x55410e8277070a 0x3a407187e70fca 0x75c28687e302a6)) (q (w 0x1e942f5818b046a 0x54012800d17ce 0x219c0c687e683af 0x15f407887eb1b7e) (w 0x54c06a81b283b3 0x540ec818b0f4a 0x4243df87ef03ae 0x1fac0d087e68317))) (q (q (w 0x4f402987ad06be 0x75c01280150316 0x1fc408487bf0fde 0x3420c8fb48317) (w 0xd41aa84e68343 0xbe417e83ed1746 0x9dc3b48f03077e 0x1c64393803f0142)) (q (w 0x1f8c0718dcb0d5a 0x376400780850342 0x54c06a87ef02aa 0x2f9c3d285eb094e) (w 0x3409f4035801a 0x4a60068128827f 0x2843f38b570fd5 0x1fc401a87ef0252)))) (q (q (q (w 0x62c0848025002a 0x1f2423c865e806b 0x3ac3f181bd09fa 0x1f343e287a9033e) (w 0x28606a8025002a 0x1d8c0cc83a70a31 0x13c4049841907fa 0x36c3ce87e30f0a)) (q (w 0x3543dc810501d6 0x22ac58d8f028127 0x24c0de87e31396 0xd408481530142) (w 0x67e00a80250316 0xe9c2ca84430331 0x14644548925098e 0x1aec27e8951017a))) (q (q (w 0x2f6006841907fa 0x272c02281110f6d 0x24c0cf80bd0fc6 0x354012818b0142) (w 0x42400a803502a6 0x1464053883c808b 0x10641fe84fd12a2 0x36c3cf87e30f0e)) (q (w 0x1f3c3dd810501d6 0xd40a980d5008a 0x62c0848025002a 0xe9c4924035801a) (w 0x14ec46d87be808b 0xd4340808f006a 0x26c423c840a811f 0x2e8c48f409389ae))))) (q (q (q (q (w 0x2c4c0428dcb0d3e 0x13ac1d681908143 0x1dda053c79d0012 0x3e407e80a7172e) (w 0xaf435d8597120e 0x29e00681130832 0xfc42d81ad0f49 0x129c006832f069a)) (q (w 0x46405387ef0fc6 0x9400a832f0d02 0x5601a87bf011e 0x6ac17c80ad0869) (w 0xd340a98315062e 0xcbc16587ef14aa 0xd401287bf002a 0x1fbc09787ac802b))) (q (q (w 0x1f4401a80150f7e 0x16bc1df85f4802b 0xd657c84ba804b 0x1d72047c48f0cf1) (w 0x1fac2a685fb04aa 0x540178ee30cfe 0x29e0178ee31aae 0x2dac05ec1951bd5)) (q (w 0x36b440f878e81f3 0x4263f287bf020a 0x194c2d485371bd5 0x344579820d198a) (w 0x72c110834f00fa 0x9243df81730fd2 0x1843d2856707be 0x15a407c8acb1a4a)))) (q (q (q (w 0x4243d68b6b0466 0x1fac0068015014e 0x141413940f9805e 0x147c3f287bf043a) (w 0x3e607c812f8fc6 0x72c6928aed0441 0x27543ea87e91466 0x1cc13c8173053a)) (q (w 0x2b244d0878f0baa 0xf7c3f287bf00e2 0x19d423c85690ace 0x5404c87a50936) (w 0x3e4053802f001a 0x3e400a849b0122 0x1e9403a87be80e3 0x3a407187ad17d2))) (q (q (w 0x1f8c22c80d501d6 0x19fc07c847900e2 0x4243d64071802a 0x100426984b080eb) (w 0xd3c19586af0dfa 0x1ddc43382fb05ee 0xf9412487bf0a76 0x1e943f287eb07c2)) (q (w 0x1c424d802f0132 0x11e43654071802a 0x1c6038812e8123 0xbec17b8f290a11) (w 0x219c0f9848d0912 0x1fac3bb81730a16 0x8cc5b589d10fca 0x355c5b580bd0f4a)))))))) (q (q (q (q (q (q (q (w 0x14ec25486f4817b 0x3a428584510fca 0x2f43f18fc901c6 0x29c03880750a3e) (w 0x2a32038c015005e 0x1efc03ac7f1065e 0xa3c29a40a78fd6 0x1eb43f287bf0fe2)) (q (w 0x1c60178071014e 0x1f8c10e84d10dc9 0x1f94053c7bf0d7a 0x1efc06687ea817b) (w 0x540178071017a 0x59c014819680e3 0x1f9c3f4850f00c6 0x49c014c0150cc6))) (q (q (w 0x17ac34082350f7e 0x135c22040638a36 0x1efc09387f1065e 0x29c3f8406380c6) (w 0x29c19784fa814f 0x5403880630f7e 0x48c08f8bf480c7 0x2f607d814a814f)) (q (w 0x394a031c0630fc9 0x2e8406b83f70656 0x1fb43d287771b7e 0x1fac419886f0076) (w 0xd42066c00d0f7e 0x143c04b825302ce 0x1fac3f480930216 0x1efc09386630fce)))) (q (q (q (w 0x143c04b40d7802a 0x1c406680d6812f 0x2d92066c063002a 0x1bf46bb87e706ca) (w 0x13400780e30d5a 0x20cc437814309a6 0x1efc093821d04f6 0x33603880cd0fc6)) (q (w 0xcbc65d895b19f1 0x33606687e481af 0x1fac12486e51e2d 0x3e6029803b0f4a) (w 0x87426886e50fe1 0x3e407dc7e303ba 0x33403180150f7e 0x274197894281f3))) (q (q (w 0x1b943f487eb0fe2 0x1efc07d87bf00a6 0x334031801501f2 0x50c06540638fca) (w 0x20cc4378127001e 0x15f411a87bf0fca 0x12c47c40cb8a36 0x363c07083290656)) (q (w 0x1fac3d688b5125a 0x20cc4378127001e 0x1c43df87e50196 0x24c3f840cb80c6) (w 0x3e609380cd8d7a 0x3e43f18e611065 0x32c07cc7e50f7e 0xa2065c063002a))))) (q (q (q (q (w 0x49c65187e30126 0x3ee3f287bf0bd6 0x1fa445a80971259 0x24c3f387eb0f5a) (w 0x198c0938ca30fc6 0x5407d87bf0fca 0x3e4065806300e2 0x19fa031c063002a)) (q (w 0x39c45044071892e 0x11944548a4d012f 0x159c03840cb8a3a 0x1fac03080750196) (w 0x1654232817280e3 0x19543a085e715c6 0x1ca434986950c06 0xcbc06887f109e2))) (q (q (w 0xbc3f58071151a 0x343df8063002a 0x1d62f4850080e3 0xd6c1ae84970ecd) (w 0x11e44d286e48197 0x5343f840f98a02 0x1fa401787eb01f2 0x198c3df807100c2)) (q (w 0xd82038c063002a 0x29f44258ac915a6 0x81400e40f98a36 0x270207dc9171a22) (w 0x42600684130926 0x23fa097c49715a5 0x1efc07d87e9124e 0xa2405341438f4a)))) (q (q (q (w 0xcbc3f48e4311fe 0x48c0a187f101f2 0x23bc0aa823f0226 0x1e943df851b02ae) (w 0x29e00a87e7007a 0x2b0428780391481 0x125c56487e91152 0x1e943df87f301f6)) (q (w 0xc5c14481028073 0xcbc52a821714d6 0x21c01c80f98fe2 0x146c01e87a5014e) (w 0x29e00a87bf0fce 0x35439b89fb05c9 0x3092081c157142e 0x55c0aa80dd103e))) (q (q (w 0x11620a1c2470eba 0x3ec23c802902a2 0x146c00a86810fe6 0x21c07c85eb0f7e) (w 0x1f8c01e87a50286 0xa63df8063014e 0x2f641fd8a250c41 0x29e006815701aa)) (q (w 0x1dd4278806d0175 0x5cc0898c250d6e 0x1b433440bb801a 0x344394889b09e2) (w 0x5cc69780bb0216 0x136c3df88450562 0x1c5c4368009002a 0x42c08f8cf280db)))))) (q (q (q (q (q (w 0x1b43f8832f17ca 0x1fa428780a7084e 0x21b400480470d66 0x1efc3f3851b0426) (w 0x54a023c7170fd6 0xcac1ee816b00de 0x21c04282fb0652 0xe7c4338dbf0eee)) (q (w 0x5402387a510c6 0xa43f587bf00c6 0x1adc4e782b0808f 0xe22036c00d108a) (w 0x35dc1b2855107ca 0x94c2708de50062 0x1fc452a8be50602 0x2e6435882e300da))) (q (q (w 0x3740898c251c02 0x55c0aa80d501d2 0xc63f587bf0fce 0x1d0c1fd847b0571) (w 0x54470086b708b2 0x1a043df8113184a 0x25c2f3406d801a 0x42c068872909e2)) (q (w 0x1fa4287842700da 0x1efc3f386630076 0x11c3f1803109b6 0x5403180710052) (w 0x109c0e9406f801a 0x47c0a88cf3084a 0xc04085824f0246 0x1fc41978a5517ca)))) (q (q (q (w 0x18c109803100de 0x1fac00a87bf0fce 0x1c402387e30052 0x187c14988f88063) (w 0x267c51e80650aa6 0x1a5434985ab0c66 0xca419580d109e2 0x78404380851642)) (q (w 0x1e941cf82491b7e 0x1fac02387e30062 0x18c3f387bf0052 0xec28c402980e2) (w 0x30f455940318f02 0xebc264843909fe 0xc600684190062 0x10e407e83ab0cfd))) (q (q (w 0x3420c86bb0d06 0x15d42f48c78808f 0x11a032c00d0832 0x398c0514047817a) (w 0x66409d802100e6 0x35403e8bd908ee 0x1d7465b815302aa 0x1e9402381131bb2)) (q (w 0x10642d083af007a 0x17a45c34021801a 0x11e00684190aea 0x1efc08980310631) (w 0x3ed2018c0470fe2 0x1fac018815301aa 0x3400a84190042 0x5cc24f87508043))))) (q (q (q (q (w 0x1b843c083f10c32 0x18a43f9851902de 0x5401e87a50f7e 0x85450b8e408063) (w 0x1c8c0e581c9042e 0xcbc52a8243047e 0x91c3ae80310fe2 0x198c2f5803d0f4a)) (q (w 0x843f187bf0596 0x1c43f380630052 0x13c43724021802a 0x18c41418a0b0f1e) (w 0xc600685750d3a 0x1be6df870101a1 0x1efc00a80310f4a 0x341c11b40318fd6))) (q (q (w 0x189c2f280090382 0x3b743d28c9d0e46 0x1fa411e824f09a2 0x53452a83011c62) (w 0x1fac01887f1065e 0x198c01487bf0042 0x3400a82cb00c6 0xf401c87e68043)) (q (w 0x2443f940298a36 0x8401780290fc6 0x22b2014c01500c6 0x236430e87770c66) (w 0x1f9c3d6850f051e 0x1efc1b08a7d0fd2 0xc628d812f0212 0x1f40ba8d910115)))) (q (q (q (w 0x26d41938a5514d6 0x1efc3d687f1051e 0xbc01480310fc6 0xa60108063002a) (w 0x178c4cd8a651a95 0xe600683b48063 0xe424b80451591 0x1874310863307f6)) (q (w 0xe6006850d0a3a 0x48c043832b1b4d 0x22d4427839f1b7e 0x1fac3f4876f008b) (w 0x1eb414780390062 0x18c01480210f7e 0x612018c00d002a 0x1b3c72287eb008a))) (q (q (w 0x4417486a30d5a 0xc9c1f3811f034e 0x272c02487bf051e 0x1f8c3d680eb136a) (w 0x54331851f0062 0xc634080290042 0x125457282c502e5 0x4143c784f115c6)) (q (w 0x143c48e861c8073 0x1e3c27880390fd2 0x1efc082828f0fce 0xc401080630f5a) (w 0x16ec2fb4039802a 0x148c47c8d770a7a 0x1f9c3f58d910a1e 0x4417486ad00da))))))) (q (q (q (q (q (q (w 0xf9c024811f034e 0x3ac4da89cb064e 0x1f8c36587bf0f5a 0x5433180310072) (w 0xc6014802100c6 0x35a01cc0210f59 0x1ddc174849b1092 0xc0452a888d09ba)) (q (w 0x1fc43f588d900d6 0xc401480390f7e 0x446794039802a 0x78408f832f1d16) (w 0x1efc3f887eb064e 0x1eb44da89cb0092 0xa401080390fc6 0x5343f440298062))) (q (q (w 0xbc3df87f10fd6 0x198c1fe80750a2e 0x54014802100c6 0xc0407f84248063) (w 0x1fc43f583e714aa 0x16423c85010f7e 0x1f8c01787ad01d6 0xa401080630062)) (q (w 0x69c3684031802a 0x20cc7cb89408073 0x36c19987e4808b 0x1ae12b87bf1f8e) (w 0x260a036c00d13dd 0x55442781c31b96 0x1c61478e391b1e 0x1e94038815b1849)))) (q (q (q (w 0x38406d87770132 0x1c63df87ef0a3e 0xb5c612815b05e9 0x1efc147807102a6) (w 0x134434a8edc80e3 0x1ddc44d850701b2 0x13f423b847906e6 0x36c3f184190d76)) (q (w 0x1ac03880d501d6 0x13ac3b34073801a 0x4ac483843908f2 0x309406387e30832) (w 0x1fbc00681530226 0x1c6035807100e6 0x126c4568aa308e1 0x47c01c82da80e7))) (q (q (w 0x1dda01cc28f1b02 0x3ac06d87e300e6 0x343df828f01aa 0x447ce803880e7) (w 0x54c16d8049184a 0x1efc147807302ae 0x13f2045c0710a3e 0x36c3f187770936)) (q (w 0x1e946e780d501d6 0x1ac038808b118e 0x1ae02a87ad001a 0x1dda038c57f13ed) (w 0x364471e408b82b6 0x72c12b828f109e 0x24602a806b0fd2 0x1d5c0ae8cef066d))))) (q (q (q (q (w 0x1fa40e587b70f46 0xab204bc0550f4a 0x1ee43c0862f083e 0x25c34082710222) (w 0xff43f187b30f6e 0x14643d2809100aa 0xe6c40a409780d6 0x9044b082da8133)) (q (w 0x264103817f048a 0x120c18240998246 0x11b460a86e9014f 0x208c6e58423018e) (w 0x1541a380990f5e 0x44c07587e90396 0x26d404389cb023e 0x132a04cc00d0f4a))) (q (q (w 0x342788f431b52 0x91412089608177 0x5fc16d8c35017b 0x26405d8795040e) (w 0x264c0898123010e 0x25c07589cb136a 0xff43f187e90396 0x15428c87a50122)) (q (w 0x26c475409780d6 0x1ec44308833177a 0x2443f48055021a 0x25d204cc0970f4a) (w 0x87a04dccaf0736 0x2012068c1cb017a 0x34406bc8230126 0x1f8c07382d3010a)))) (q (q (q (w 0x272c0a98bbd02aa 0x21c05e409b8136 0x81c0bf8c271c7a 0x72c4208123195e) (w 0x19140d7896081a3 0x7ec1a281410ba2 0x87c377874707f6 0x2146e5862f025a)) (q (w 0xa0c14282d3059e 0x23ac0aa80e101ce 0x1a040688153177a 0x14641a380990136) (w 0x2443f481cb00d6 0x2382048c0970f4a 0x103204bc06b09c6 0x266310861d085e))) (q (q (w 0x2e6439080970a1e 0x49c07580e701b6 0x209a04dc28f023e 0x18746e385b1038e) (w 0x4435580390a1e 0x26c0ab8d8105b6 0xa3c08f81230426 0x1c7446980008023)) (q (w 0x2294319842f081a 0x143c06986210c3a 0x4440788230c7e 0x48c093806b051e) (w 0xf845a24011823e 0xe7426584d10a12 0xe600685ad0b16 0xc340e388a519f1)))))) (q (q (q (q (q (w 0x47c0918039061e 0x3ac211847f018e 0x1fa43f8800d0226 0x108c24180970fd6) (w 0x441fe87e301d6 0x2443f4851900aa 0x34089806b04ae 0xc344f6858a8023)) (q (w 0x1c446f287cb0a12 0x20402240398b5a 0xe45cc80e702ae 0x32bc4ba85ad133e) (w 0x49c09180111082 0x4603582570fd2 0x344098b3b1121 0x205427189628073))) (q (q (w 0x438e80990a1e 0x24b41478d8f039e 0x1f8c02a84a707fa 0x20040498814808b) (w 0x379471780888103 0x22635286ad0d6a 0x224026804b0b15 0x25e0aa85ad133e)) (q (w 0x1e1c08e815b0f3d 0x84c3f480971016 0x54c06d80e701c2 0x36c022808101ae) (w 0x54c3f180e101ce 0x1fa428c80111396 0x4603582570122 0x13c40ae884305b9)))) (q (q (q (w 0x116035880f11c2 0xf042f688a5028d 0x16342c38509038e 0x13241bd839d09a2) (w 0xfec2178bc5099e 0xa3c28786210c3a 0x1484012409b801a 0x38bc20884e70776)) (q (w 0x2e6467987210e4e 0x49c08f81230232 0x14b40f6845a804b 0x3460c1836905b6) (w 0x108c068847b0049 0xff43f180eb136a 0x48c34080550136 0x960068113023e))) (q (q (w 0x132c1e68cd50bad 0x9461a84f11e86 0x1ac1098519008a 0xb72012c00d0226) (w 0x1d841f58e2f09a2 0x9465780cf02ba 0x34fc01c4025824e 0x2ffc0d285f68073)) (q (w 0xa8c35382f30ab2 0x1df401c815b0f2a 0x2642878581101e 0x73c34f80010e3a) (w 0x24b41478d8f03ee 0x1f8c02a84a707fa 0x1f9404581888003 0x36c00087eb0426))))) (q (q (q (q (w 0x54c06a80e101ce 0x95c00880251396 0x2443f4806b0a32 0x1fba008c03b0003) (w 0x70c0d588f905d6 0x5fc6138c2317fe 0x1cbc39080990a22 0x47c0a88b9900e6)) (q (w 0x39c253857d0246 0xa3c000867d01d6 0x15403580110f4a 0x946ec88ae804b) (w 0x1e9402a867d01b6 0x96147806b0022 0xb6c3b0815f1365 0x210465788f50ad6))) (q (q (w 0x1ac3d28055024e 0xe947a54039851e 0x20844048b21023a 0xec71c8c0e8077) (w 0x1bac38582bb00e6 0x85c34f86a517fe 0x39c04281c30436 0x5544968d8f01c2)) (q (w 0xa3c012803902a6 0x1e94000857d068e 0x2f442a40258022 0x1f9c3f58039861e) (w 0x61c0ab80870cfa 0x1dda01dc1130246 0x141c268806d107a 0x1f8c27e841908f2)))) (q (q (q (w 0x54c4e580d501b6 0x1534448403b8076 0x145417585291efe 0x91439782d51c7e) (w 0x308c5cc830f0386 0x39c03c89b3184e 0x1ac47a884102a2 0xe2022c12700aa)) (q (w 0x1140ab82db010e 0x48c4208caf11ea 0xe60358055024e 0x1fba022c0cd0fc9) (w 0x364402285290a9e 0x1f8c00d87e70fd6 0x272c07080e7010a 0xec01c815302aa))) (q (q (w 0x42be8055004a 0x603580110f4a 0x95a008c48b00cd 0x6e01e80018002) (w 0x238427480bb1029 0x49c71e88f502fe 0x154427828f0226 0x2002012c06b0396)) (q (w 0x44c0a88187184e 0x31c37180a68073 0x38040d587e300b2 0x81c1fe828505b2) (w 0x1f9c29d867d1b22 0x55c0438055068e 0x72c01281270072 0x24c1a2403980d6))))))))) (q (q (q (q (q (q (q (q (w 0x1bac0fd87e5023a 0x21470d821f07fa 0x55414282d30fc6 0x2ef447581531396) (w 0x1541a380250072 0x1e940e5806b0a32 0x6e3f4801b04ae 0x960ab8d0105b5)) (q (w 0x3400088950035 0x38449040018f7e 0x37a00dc0eb01ce 0xe60ab82db010e) (w 0x1240bf80870531 0x7d4355822c807b 0x5446138c23009e 0x55a033c0e101ce))) (q (q (w 0x243201ec153007a 0x92c43e406b8516 0x22ac1ef803480e7 0xd6283850908f2) (w 0x237a03cc09d1d45 0x3062045c00d0836 0x2463f387ef127a 0x1e02035c06b1979)) (q (w 0x1f8a04cc62f1c96 0x14e42ed409b87fa 0xfec6ba858c814f 0x11d205dc00d0c42) (w 0x3423b40bd801a 0x33e00684ce819b 0x2532068c00d08e1 0x3421c40d3801a)))) (q (q (q (w 0x366006860281af 0x249206ec00d13f1 0x345c040df801a 0x3e60068c8481d3) (w 0x334a07dc00d17b1 0x3465c40ff801a 0x42600683b2820b 0x193a085c00d1aa5)) (q (w 0x341c6410d801a 0xfe006803e8223 0x1d6a08cc00d09bd 0x3435b411d801a) (w 0x4ae00683a8824f 0x1dea096c00d14dd 0x3459d412f801a 0x30600680c08277))) (q (q (w 0x108a0a1c00d0e9d 0x343cd414b801a 0x616006837882df 0x25420c4c00d1a9d) (w 0x34483418b801a 0x6462f287a4801b 0x1e920cac1e50f49 0x84c0f741938326)) (q (w 0x67e0f187a4832f 0x1e920d0c22b0f49 0x2e143d241a591ee 0x66e109819a834f) (w 0x1e920d6cc710f49 0x362c3d241b398de 0x70e1098d98837b 0x1d320e3cbe10f49))))) (q (q (q (q (w 0x84c13141c98426 0x74e1f987a4839f 0x1e920ebc21304dd 0x2cbc33d4025804a) (w 0x400a41d98ace 0x1b940238052802b 0x3940768db883b7 0x228a072c17f05b6)) (q (w 0x1f1461188550096 0xcac0728e4681db 0x219c15d80ed051e 0x3961248dbf116a) (w 0x1f420eec26d0dc9 0x3242fb41e18002 0x1a0418e854d0bf6 0x1f8a064c2bb0492))) (q (q (w 0x22d443380c901ca 0x1a043318c011b7e 0x30a064c7eb03c2 0x3240ed81dd0b92) (w 0x32600a80f10afa 0x36fc45a82e901d9 0x1ef43e488770492 0x256c30f40ed8002)) (q (w 0x3441b183fb0a56 0x77616d80d5017a 0x78e04280871b4d 0x7763f1849b03b9) (w 0x2054072878702fe 0xa3c3318e311802 0x1efc44c87f081cb 0x7960f080c90afa)))) (q (q (q (w 0x3240f080e50fd5 0x15f400a81e501da 0x1f9c009852a81cb 0x2f941e78cf30bde) (w 0x48c0ab82e914aa 0x1fac197888d1256 0x25414682cf059a 0x223452a81ab05d2)) (q (w 0x198c2be87f1065e 0x78407280150192 0xec03140958f7e 0x404a87bf03c2) (w 0x18402f80e50596 0x2b3c0ec867e8077 0x25612485f680c7 0xa2045c49b0115))) (q (q (w 0xa600087d10002 0x5fc103834917fd 0xd62064c28f1c86 0x3b62d680e5867e) (w 0xec1658e710131 0x69408041ab8052 0x190a0d2c0150356 0x6ae6bd85070866)) (q (w 0xf9428583871975 0x28643a481ab1e3a 0x54331887f0676 0x1ef445a80010f7a) (w 0x1f1c3e487cf0002 0x6ae0d280290076 0x1f240d5824900fd 0x2fe203fc0010f7a)))))) (q (q (q (q (q (w 0x1e4c372807109da 0x92450287730e02 0x1fc2ba80010f7a 0x1c60d587c90052) (w 0x219c6df82e901c9 0x1ffa03fcf310492 0xf941f082ed1e3a 0x9244a488671b7e)) (q (w 0x1c43e785ad1e62 0x1ef401d87c70052 0x1c60d587c90002 0x1faa018c0010061) (w 0x1c400081e100de 0x1be0d280150052 0xd9c29540e58fe2 0x291c2f7880d0306))) (q (q (w 0x53426e8ab70376 0x2954180824f079e 0x223417682e9065e 0x32bc054809a829b) (w 0x24ac091814d102e 0xb2c072832f111a 0x5433180710052 0xc401d851903c2)) (q (w 0x38c43f8402983c2 0xa40f0806f00e2 0xa3416688d68063 0x29ac1a682850137) (w 0x208c40b8f77065e 0x78403780710062 0x104014c03b0052 0x90c14383428063)))) (q (q (q (w 0xd341a882d503f6 0x71411f885480df 0x1bc19c86c480e3 0x6fc34c834d06a2) (w 0x198c34080290bd6 0x1f1400a807102fe 0xec3e380010f7a 0x19ec4f2892880df)) (q (w 0x1bc2ba862f0132 0x5401d82cb0a32 0x18c56484a280df 0x70c0eb85cf13a2) (w 0x2662b085df039e 0x1972032c0650d79 0x2a62b080990a3a 0xec165803100de))) (q (q (w 0x1aa037c0150052 0x1f5c13f81cb02fe 0x8640a2406b8fb2 0xd341a8817d0652) (w 0x1bc018806b17fe 0x396000803b0d02 0x32419381dd0efd 0x23e2064c28f02fe)) (q (w 0x48c71e832b02fa 0x72c5de8e43023e 0xbb414780c9101a 0x1ac07282e905de) (w 0x1bc340803b0002 0x1972035c031002a 0x1ac08080c30bfa 0xc405480150052))))) (q (q (q (q (w 0x54014803b0596 0x1f7c5f88600802b 0xcec1218d2a80d7 0xd341a882d505b2) (w 0x1c412181e280df 0x399c40a8855184e 0x1efc01d8015103a 0x390a00ac1e10062)) (q (w 0xc43f481cb0136 0x5444682e9065e 0x560f087bf0076 0x5600a802f0051) (w 0x1b92014c2bb01d9 0x543d64031989e 0x5401081e0802b 0x5618380018002))) (q (q (w 0x8600081b50085 0xee1a981a10201 0x2f0404dc78b1899 0x401d868b063e) (w 0x13c449486508153 0x2ea064c0011512 0x1f9c000850f118a 0x372441e80368177)) (q (w 0x37c26884ed1f12 0x16ac1ce83fb0d2a 0x143c413858d0c36 0x18cc05b87e70382) (w 0x2ec09b8c4d0012 0x7c00081c10192 0x166459c401f8fd2 0x62454484f1024e)))) (q (q (q (w 0x7a01bc001026a 0x40cf8c9701e2 0x16ac6a8872a803f 0x2c6c23940b78002) (w 0x2dc2fa8ca504a6 0x1f9c287854f02ca 0x1fa43e887eb0fde 0x7e07880a9003e)) (q (w 0x207429989011049 0x26b205bc7b51036 0x1fa405dc7e70a1e 0x2da072c1c10193) (w 0x2e9400040b78176 0x2ac23181d081db 0x6dc03e815502ae 0x5d400c823d03ea))) (q (q (w 0x153c41d89cd0046 0x2ec3f380150a1e 0x1fa400cc7ef0fd6 0x3c400f80e50047) (w 0x41988312803f 0x1fc425087e68177 0x2ec3f581c1023f 0x7c07887e9192e)) (q (w 0x1a2c05d41238002 0xc8c00040bb8002 0x1eb40708088824f 0x385c3ca4089801e) (w 0x16b4044899f07ca 0x1fc43f5811f0096 0x49c089815502a6 0x1fa409180ed0176))))))) (q (q (q (q (q (q (w 0x2044c01f01e2 0xa8400040bb8536 0x4de0ef80008247 0x20a2c1e90001) (w 0x157c000414d832a 0x4e609c800082cb 0x209ac1350001 0xc7c00041838636)) (q (w 0x6861928000832b 0x7520d2c3210001 0x5414a41ab802a 0x6ee1538000836b) (w 0x20dfcc970001 0xaac000419f833e 0x72e00a889c8387 0x20e7c8e50001))) (q (q (w 0x37400041d59782 0x69e0d3800081bb 0x20e8c01503a1 0x41400041ad835a) (w 0x75e69c8000820b 0x2bc2085c10b0001 0x6f400041d9802a 0x7766738000837b)) (q (w 0x1afa0efc0150685 0xfa400041e1802a 0x796255800083c7 0x20e3c1c70001) (w 0x30400041e78e56 0x7260e480008183 0x20a1c1430001 0x174c00041e9887a)))) (q (q (q (w 0x63e0c7800083db 0x20f7c55d0001 0x1a2c000402b8056 0x43e087800083e3) (w 0x20fdc7f70001 0x5456a41fd8ff2 0x74e0e980008403 0x2102c2c10001)) (q (w 0x129400040438086 0x8367628000840f 0x2107c0150fc1 0x22040004213910a) (w 0x89e45d8000843b 0x2114c8e30001 0x5410541898312 0x8ae00a86248417))) (q (q (w 0x2116c3950001 0xc4400042338b22 0x626c8000846b 0x1aa2033c01500cd) (w 0x5401e4237802a 0x5600a806e807b 0x10c2037c0f10fd1 0x1e5a0c4c18909e2)) (q (w 0x44c0a9869501aa 0x32c411482af034a 0x5ac17483508453 0x1bec3e887ad0be2) (w 0x134423f847b0a12 0x8a43f180d90d96 0xe7465881730346 0x16342d585af0b62))))) (q (q (q (q (w 0x1f9c0e0850f104e 0x1ca403781bf0112 0x1faa06cc7eb003e 0x70403780d9023e) (w 0x16ac65881e680df 0x1f4206cc7e7104e 0x8a60fa81f7069e 0x2b405781eb0c41)) (q (w 0x8a40e841eb81c2 0x1fa406c82298096 0x54c0f58155001e 0x74206cc1270226) (w 0x8a408f42398096 0x55400780d90fd2 0x49c089815303d6 0x208c1a08798823f))) (q (q (w 0x44c09a811f0fb6 0x22403780d9024e 0x1e2200fc0f1003e 0x1be3dc87bb1d62) (w 0x22627b81831031 0x1eb407580c70fdd 0x67c04480d98fc6 0x47e078801f0a32)) (q (w 0x1f9a114c5751899 0x82c3f482070a4a 0x116c3f587f10026 0x26d4089810907f6) (w 0x1f8c3d680eb1396 0x6fc114819f0112 0x7c078811f0a32 0x242c0c280088027)))) (q (q (q (w 0xfbc58d40898832 0x47e3f387ef1a86 0x18ac02382078c66 0x11e28c87eb0c96) (w 0x1e043728421024d 0x3c428c804701b2 0x37a023c013003e 0x62c0cc88a91456)) (q (w 0x37e25e86e481b3 0x22433085cd0255 0x226315864b0832 0x4e40b28c310c91) (w 0x146427b8127026a 0x11c009801f01e2 0x49c089813c803f 0x1882009c013003e))) (q (q (w 0x6cc1fd82830172 0x140cf812f0212 0x28ec173401f8252 0x1fa400f81130306) (w 0x3c40f681290326 0x196c0db401f8026 0x3f446a887a808f 0x8f43c78c2f00d6)) (q (w 0x341c0db804705ca 0xa0c05d8127026a 0x1540948193032a 0x3c4009801f03da) (w 0x11e49781ee803f 0x5cc0ee896f02c5 0x1540df821d041a 0x1ae009801f008e)))))) (q (q (q (q (q (w 0x4e40e340b9832a 0x2e4015806b024e 0x4e0208013003e 0x204a00fc0eb0049) (w 0x48c32840259882 0x1eb2035c1bf041a 0x69200fc7e3003e 0x69c28d81ad00d6)) (q (w 0x1f54069406b8026 0x464757802d01d2 0x314400f802d800a 0xa0c03580050f16) (w 0x69c28d81ad034a 0x2a43e880770026 0x4c0d3851b035a 0x74c072401f824e))) (q (q (w 0x8a035c51b003e 0x7c035851b03a6 0x313410387ea803f 0x7c0df814d03f6) (w 0x7ec1f74023824e 0x3d741db86f280d7 0xdc43f283610fd2 0x121c06a80e1017a)) (q (w 0xbc42f982d708f2 0x1eb43f780110016 0x1ac3e881a50506 0x8340c283fb082a) (w 0x1e43f187eb021e 0x8c0a68519003e 0x1a5a005c1270026 0x19bc284863309a2)))) (q (q (q (w 0xbc42d585ef0be2 0x1fac3f7801f922a 0x2dc41587d10f5a 0x8e0e0814d0076) (w 0xee0c8890f0359 0x8c3f480a90031 0x4c005851b0076 0x75404d81948033)) (q (w 0x146c01d802303e2 0xd3a011c0130016 0x7ac0e881f503ee 0x54c0aa80e70096) (w 0x8c3d680b70fa2 0x4c28d803b0032 0x47a00cc00b0226 0x18cc3f580f104e2))) (q (q (w 0x4c02180530d26 0x8bc2c540198032 0x3c046801f01c2 0x7c1278238803f) (w 0x1eb4007891501c2 0x1fa43e8815302aa 0x3c400c87ef0fd6 0x1fc200cc00b0226)) (q (w 0x54c07380e1012e 0x1e43f180810fd2 0x3c43f580190f5a 0x2e00581130026) (w 0x143c0d284ad0b19 0x49c3f381c10fd2 0x7e07880198fca 0x27c06887fd0349))))) (q (q (q (q (w 0x54c06a87770936 0xee06d87ac8047 0x7e00f81530046 0x7c3f180191945) (w 0x1af4018401981e2 0x18bc3c081c3003f 0x3c428c80190047 0x31200cc0130016)) (q (w 0x1dda018c0d11656 0xec018806b8936 0x54c65180d50fc6 0x16c00f40318226) (w 0x146400c80310f02 0x66005801301e2 0x386c00d87310351 0x7642a98146803f))) (q (q (w 0x143c0fb82c30c76 0x3c6c3f48f930d0a 0x146c0e983e10fce 0xc609284d7136e) (w 0xee22680930fd6 0x484092861708b5 0x328c20280eb136a 0xe0c064803b0fc6)) (q (w 0x30cc3f289b71272 0x146c0e987ad0fe2 0xf8478d8b448077 0x26c44db84d70706) (w 0x198c3f587e50fe2 0x4c00c803b01e2 0x332005c0410016 0x6609980bd0faa)))) (q (q (q (w 0x643f18e9b02f1 0x1fac28789cd06c6 0x1fbc3f38129000a 0x75a01dc7e90fca) (w 0x366c0d9802d18ba 0xfc07782050006 0x2c009803b0fde 0xb600581ed01e2)) (q (w 0x70401dc1130341 0x6fc10e820c807f 0xac01d815280b7 0xc0e3402b81aa) (w 0xee02d802b023a 0xec03bc1bd02e5 0x1e9a01dc047108a 0x1dc02d81950506))) (q (q (w 0xec42280f1008e 0x24c4cf80308077 0x11343f88f1b0192 0x2fda018c7e70fca) (w 0x2740648283007e 0xc43f287e30f4e 0x3c400987eb0076 0x186a009c00b005a)) (q (w 0x143c20289b11586 0x1f9c3f487e30fe2 0x7b40208012805b 0x37c3c0400b8016) (w 0x55400781528027 0x2e0a7800a801f 0xc63f189cb0069 0xd623c811b0815)))))))) (q (q (q (q (q (w 0x3ea01dcc2b04b9 0xabc3fe80bf000a 0x3e22002c1a50086 0xea01fc15f1dba) (w 0xea020c1c102ba 0x1402081c1007e 0x120c25a403f8016 0x1de422c81531662)) (q (w 0x1063f1815d02be 0x1f8c3bc8ccf08b1 0x2a72023c15f0772 0x3fa02dc0cf0f1a) (w 0x278c33d867f0f1a 0x167402d804118ee 0x2c01d815d008e 0x32401f80050382))) (q (q (w 0x160f381c1000a 0x194201dc52f0015 0x55201fc1490412 0x1f42020c15700ce) (w 0x166c0054005800a 0x8d40528db8808f 0x22d402381c10436 0x21c6df88670576)) (q (w 0x2c0028249171e 0x2ff410740058f5a 0x143f5404783f2 0xa1c17482d4800b) (w 0x74003819680b7 0x69439d8a0d055e 0x17c0024007824e 0xa1c31c8600803b)))) (q (q (q (w 0xe40f580e711f6 0x5fc2ab8cc70d8e 0x1f7c3d587d9109a 0x156c33740778fae) (w 0x23e424587310c72 0x162c0288f031c36 0x55c0aa85ab03d6 0x8fc10c82150292)) (q (w 0x5dc1788915101a 0x2c6d5817f02fa 0x21e41488dca80a3 0x331a03cc81b1746) (w 0x215403c808d8d8e 0x23ea03cc05b184e 0x1040f580e70486 0x25e02d81571846))) (q (q (w 0x24540fb80250d31 0x25c10b8351069e 0x892012c5eb00f2 0x2e8c07388fb1b96) (w 0x24540d182d90522 0x20340b982f110f2 0x14402d80251026 0x2c34085eb04d6)) (q (w 0x209c2d5814880a3 0x86c10a8b8e80f3 0x1dc02887ac8137 0x140038681003a) (w 0x6e439e40518016 0x38d470d8730813b 0x1b1c0d18039039a 0x5fc135890d02e6))))) (q (q (q (q (w 0x1f5c3d587d904fe 0x1fa201cc6810bd6 0x1a6204fc17f011a 0x1fa41a8850f00e2) (w 0x5fc04f8097042e 0x1a043f386630bd6 0x6041de8c60812f 0x27e11288270b1a)) (q (w 0x27401c80970f59 0x2c00380510cc6 0xb62003c0050a36 0x16c48a8b9d1c36) (w 0xe604287d11636 0x14614382eb05a9 0x143c355817b02d5 0x7ac07381cd038a))) (q (q (w 0x1440ab8c270082 0x7fc729409782fe 0x5ec47d8827043e 0x1fa4048850f0522) (w 0x5fc0288097010e 0x1ab473c40518016 0x7ac07381af039a 0x14a40ab8c23184e)) (q (w 0x1443f7409182fe 0x13447c40518fce 0x209c2c684270b6a 0xf145b9404d984e) (w 0x80415b89090d0e 0x5c6634097816a 0x55423180970302 0x25e1bf861d02ae)))) (q (q (w 0x1c00e80510f59 0xb6c14181a4803b 0x5fc1dc87e301d6 0xdac0d88db6813b) (w 0x24342948e350702 0x177404e40a982fe 0x27600287e70016 0x106020850f0121)) (q (w 0xad40b388fb0099 0x54c16c82db0162 0x3d946638381003e 0x2143f487f10a1e) (w 0x17ac0bf8041010e 0x2743f3800b0cc6 0x16002801d000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120408805539979),(2,8486322028004957380663),(5,46),(6,990912328974418034),(7,212999),(8,8121098313),(9,9335174021863760420978),(10,309519466605533047057358880806),(12,569518312461435688780058009715),(13,324298209524637706),(16,139104194404466),(17,1139547610090782834),(18,2765620475704093335794492169065342452625694758),(19,2957639),(20,2535598340221989761007330443862064),(21,136901479973015),(22,76171514168239116367323227),(23,1974503),(24,72846303991413845055471642),(26,968324503527170077),(27,1139547059864821917),(28,5030513005691289273640141615054863),(29,136355549544630),(30,513466986060439574),(31,76473708756678420748132467),(32,38884584281564075484356320059520835598),(33,16980295873),(34,1121516168412020762),(35,4021867618219371855882),(40,76171477274750966800736311),(41,121510666362994),(42,1581239),(43,138555109056627),(44,120402429534230),(45,517949694966931494),(46,1117024659184295983),(47,1974507),(48,1925351),(49,1139547610426212505),(50,1139547611097391218),(51,3911173644627768205335),(52,1139547611097399479),(53,136903762042904),(54,1058466873409683661),(55,9298276005923229720630),(56,3948067138273282482221),(57,563012083009314833),(58,9335174024612539981938),(59,5030617007164318820396362742890543),(60,76473708486397017264545834),(63,37783101313562659279790127),(64,9298194960925105897498),(68,623996741834741925980799418482),(69,1121516718168154259),(70,37480943641132245744697382),(71,136904768397426),(73,118205889339418),(74,508966138500620335),(75,170161290386949751159460525807690223837198),(76,76473745654668521614262319),(77,35737282371623),(79,1382802750809044680330089144173297673814786058),(80,37783396267782814931476486),(83,72241841140173673435160690),(84,7302474630492122543596272253001734),(93,12282405043),(94,118761685827734),(96,128657558528147),(97,139104932954226),(99,120404644126742),(101,9187519000632232583282),(102,118211594469526),(104,118761685926038),(107,120410617782426),(108,9335038907827156041878),(110,120410617757835),(118,14698234013),(121,1035946122064060530),(124,7969961829223346929810),(128,238),(129,3711978096931407598737718757146634),(130,120960977617053),(131,563016481593196636),(133,129207314825355),(134,9298262513267900473459),(135,124259243548786),(136,9150553451042148909206),(139,224852074258438),(142,69521278376613707965841523),(147,1392794),(148,1117024664419754118),(149,1053963273782313099),(150,7969961829223347151000),(152,2454461274771610029127131088437254),(154,14698127515),(155,15772000427),(156,14698111115),(157,8855486620552029077654),(159,8634067138824708964486),(161,15705268371),(162,15771984011),(165,986372986695770134),(178,98415552807026),(179,56631425966121),(180,13282196227155414196269),(181,222104838832168),(183,9187446939189165613191),(195,986372988440338455),(196,139102919155869),(198,307045703918259249555589013561),(199,136901479964807),(202,1458346),(204,968390482211733654),(205,71939609680754869359657007),(206,1058472920454586482),(208,11946770586),(210,1458330),(213,1342130966025822218),(218,1378131176279400466),(221,12282388594),(228,128654807236655),(229,86322065752154),(231,12282175635),(237,1139547610359193714),(239,4575067278447493840924),(240,34457706651298199509360650),(241,14429905043),(242,1058458625931321459),(244,132507191648370),(246,1499250),(247,16711606438),(254,1058466321237368946),(257,4612231004014911168541),(261,4206249492212479082502),(264,15053083657681976754216),(265,136901480063111),(270,136901479989383),(275,1058446529222992018),(277,4206249497711245451311),(278,1139543212648317067),(280,986406525491798130),(281,12282126450),(282,6715425584232027799667),(283,4206132396423546994706),(291,4362461201),(308,1080995317913796655),(309,139104395567159),(314,7121258461298937946127),(318,131954280636463),(320,9298194926832661831741),(338,132506923524311),(354,1139547609352470697),(366,1139531664956727376),(428,297139765567851497672801648684),(431,66524816048183),(453,9187564043225575850098),(463,62126769430542),(472,121510666264714),(481,75264155635162102235725938),(483,1269782),(488,1117024661197561903),(506,5534662808035803062311),(523,1121520566727778418),(524,120410953375858),(541,4612194984014522097711),(547,869293696007659535),(561,58830448975883),(562,1121523315976364201),(563,27505460707176517778759686),(574,36573289955642605348159528),(584,1499200),(586,139103993290957),(634,75264155662188648540119154),(635,1017933926738837618),(640,9335174024612539990130),(651,129208120270962),(653,15436898419),(654,15705333875),(698,139104933027954),(700,139104664330354),(701,134704335839346),(705,100065759207472),(717,8486321991165344604202),(723,8855473088860211470383),(734,33853944816841031007174696),(736,1139534964968824946),(738,9150666030035837132847),(770,139104932995265),(780,76473745654661923538010226),(804,986407080079450226),(805,1099002568590942322),(806,1139547061341233267),(808,76473708756678420748140659),(821,986406527370879090),(848,563016481592983602),(850,218254266155014),(854,224851335921670),(861,986406526230118514),(864,216057524879400),(865,1062978718233084019),(873,3186987),(877,3186995),(882,139104932823154),(886,138548934615101),(888,139104932790386),(891,819739254552182812),(892,3219787),(894,224306009833544),(897,3318087),(903,3318099),(937,981870490338172944),(948,8120926295),(952,136355549724816),(960,1139547610090717298),(968,1116998272919207993),(1006,9187464955233519591538),(1022,950359589014364275),(1036,8634062633022300176498),(1043,517973337956999210),(1045,1053968764360294442),(1053,4464630041924447559718),(1054,119311441690777),(1055,544999334170386520),(1065,136354006147224),(1066,463901001410535466),(1075,62126769504303),(1084,544971292731129894),(1096,136904768675993),(1099,9335137999664885547210),(1109,1117010367546597430),(1111,12952207376),(1112,136355885007000),(1114,62126769496105),(1126,222657211916310),(1150,517944196267687955),(1162,66524816007216),(1185,563012083009683516),(1188,563012083009585200),(1194,134704738697353),(1213,50031470288921),(1216,68725584314442),(1237,8389328925),(1240,8389353560),(1242,5838921742),(1249,13356163207),(1277,108809485518330779562426408),(1292,1842040971433844776),(1316,98414076256354),(1325,864753254016565286),(1380,136903762043084),(1383,136903761952921),(1393,139103993299117),(1394,139104932823221),(1414,3691200537),(1417,68727597441077),(1418,16979435613),(1421,136352328237113),(1424,7583932464),(1426,819738705199775883),(1428,1269774),(1429,139104932790485),(1479,35737349513230),(1485,68725651284021),(1486,1747432393037717551),(1487,222657211752454),(1489,1819489987075645487),(1530,31131758528153741401669642),(1552,1071985919098724522),(1553,463901001410535438),(1556,14362787854),(1557,9664061455),(1559,16912711768),(1595,138553096110173),(1619,4464621031976145002543),(1620,136905372786777),(1624,139104932954293),(1627,132505379938449),(1635,517972787932479526),(1639,14362542169),(1649,9664061462),(1656,63228025888797),(1662,517972787999858726),(1666,2066283061176164335631),(1688,139104395952301),(1691,1139544862251368641),(1725,563013732679901276),(1727,118209782268039),(1736,126456051392551),(1749,9150620988537844391975),(1756,151044402599570505968350543878),(1759,62126769537071),(1765,222654258888719),(1772,3154329617),(1774,222659493994568),(1780,127005875183751),(1803,8389263389),(1818,108807751488354105707266086),(1841,132503232192657),(1848,1139547611030438069),(1860,1135043460169924701),(1874,824242854582960266),(1875,68727597654103),(1881,100059920670745),(1885,19646963250823611354791942),(1898,1810512),(1902,16912711773),(1905,16107307089),(1921,139096341807160),(1933,138554573144173),(1934,4612104892779514535976),(1944,544997681681326127),(1946,5838684179),(1952,136905574113449),(1970,4243233079294842822703),(1974,106114348081166),(1977,1139544862251368629),(1978,1837530776347484185),(1985,16644243545),(2005,16174817425),(2016,1121527714358689959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe040d786ad0421 0x331c67e8223002e 0x1600287ac800f 0xd4c11e82750441) (w 0x2c00281270382 0x7e0e08126803b 0x7400585a7024d 0x7241638f72803b)) (q (w 0xe0400d404d82e2 0x24602f801c8037 0x1f6204ec0e111f9 0x6ac7d581f7069e) (w 0x1cdc054850f0eca 0x1a9435686d50e0a 0x17ac04e80870106 0x308c025866302fe))) (q (q (w 0x14400587e710aa 0x1f42025c01d0122 0x10404380851d76 0x5fc2f582b3013a) (w 0x198c025823d06a6 0x24400e800500a2 0x1da025c00b0fce 0x7c42a4025804a)) (q (w 0x16ac10b882a803f 0x2c3318cb10082 0x8f41a980250bd6 0x5fc0258681003e) (w 0x24400e80050fce 0x22ba002c7ad0016 0x44c6ec815301b6 0x763d6800b000a)))) (q (q (q (w 0x166c45a833b008d 0x1f5c4078dbf00fe 0x36e200fc57d102a 0x16c6df8249116a) (w 0x7c0bf87d10fd6 0x3c0aa80e1010a 0x74002811302a6 0x3e3d6800b00be)) (q (w 0x225c34a84bf0761 0x146c2ee85c3045a 0xba41688db8803b 0x7dc0d5401f916a) (w 0x57c3e88a5b1b7e 0x1d743bb8dcb0dae 0x5540428d910fd6 0x54c06d80e11bb2))) (q (q (w 0x14089800b003a 0x3e3d6800f0afa 0x1fa47b2801b198d 0x55404287e702fe) (w 0x14005811302a6 0x36fa002c7ad001e 0x1fac13e8867003e 0x21c0a980e10fa2)) (q (w 0x1cd40b4816a801f 0x8d40c4878e8037 0x233405281150fca 0xba4738801b1b96) (w 0x219c7988dbf116a 0x44c3e887eb0b8a 0x1428f800f02a2 0x86448a400f8016))))) (q (q (q (q (w 0x2643e887ef0072 0x1474002800b001e 0x1342238352801f 0x2c00781010bbe) (w 0x1ac068400f800a 0x49c0d2803f0ffa 0x5543f18113009a 0x55c06a80db01d6)) (q (w 0x14007802f0016 0x7614181c8801f 0x14030800f0f59 0x7e0308004801f) (w 0xe7c3e88f6d024d 0x2c0aa81130fd6 0x45c7ba8e16804b 0x1ddc3c78c2f161a))) (q (q (w 0x1fc3e8815f02ba 0x21c3f587f11e36 0x1428f80251856 0xbc00f800b001e) (w 0x39c5cf4005800a 0x143d6400f82d6 0x156478e8768800b 0x36fc04a83e50052)) (q (w 0x16b4124843b10ce 0x9601b80ec803f 0xde09c8145024d 0x201ccb1308cd) (w 0x2cac0b78009058a 0xfe0f184951592 0x2b8c2e583b10d85 0x78c004821d026e)))) (q (q (q (w 0x514015811c8083 0x78c01f80410006 0x792001c00500c2 0x4ec33b8ac9074e) (w 0x84c10e80fd021a 0x78c01b8009031e 0x43409d8678806f 0xfe0c7821301fa)) (q (w 0x47400481450055 0xc0f18037007e 0x1fba001c00500c2 0x219c6df87e7031a) (w 0x2c02a87d10057 0x18400180050afa 0x3b201bc7eb0d02 0x1fbc3768019044e))) (q (q (w 0x36fc09489c31afe 0x2c02a87d103c6 0x18400180370fd6 0x12440024003800a) (w 0xae01587ea8033 0x1b540898f350d49 0x7040fb81ab024e 0x5d40428087043e)) (q (w 0x9240f787e3073e 0x1f443f5857d1b7e 0xc002800b00aa 0x1a0401587d0806f) (w 0x15f4005800500aa 0x11f2015c03700c2 0x20fc2db85b905fa 0x15c6538b1306a2)))))) (q (q (q (q (q (w 0x9f43f587ef0fc6 0xac3e887e70fe2 0x1402a8003006e 0xd62001c0610016) (w 0x11e40f98507162a 0x7bc7388fc102e6 0x147c4338dbf0576 0x198c080826908ca)) (q (w 0xc24882490a3a 0x1f92015c00b000a 0x7cc00081df19e2 0x1942000c68102da) (w 0x2400081c90176 0xbe43bb8de9039e 0x219c6df82fd05fe 0xfd429340018fde))) (q (q (w 0x20ec2a780f50066 0x17403e8c2b0a1e 0x4a41cf87e70fde 0x124401580010fd2) (w 0x1fac001800b000a 0x219c0148dbe8003 0x1f4413e80298fd2 0x1402a851f0fe2)) (q (w 0x198c00080030016 0x35ec31d86fc8057 0xf940b38f1d1432 0x36fc4a4850f1642) (w 0x1f9c3f887e910ce 0x15401587d10492 0x4001800b000a 0x35ec17e8f1c8057)))) (q (q (q (w 0x1fa44338dbf0022 0x1f443f887ef00ae 0x2c002802b00aa 0x63f580010006) (w 0x2001c0970c35 0x7430e4011805e 0x5cc2b686790c66 0x141c2688d3115ca)) (q (w 0x1f9c3f484790a1e 0x4002805f00d2 0xdaa00ec0110016 0x33f471a8381004e) (w 0x143c0438219198e 0xb9c31e8a48804f 0x118c003817517ea 0x55c0aa80d50156))) (q (q (w 0x143c11f8243004e 0x7bc39989fa800f 0xcfc19d81670d82 0x9e331834f06a2) (w 0x198c0aa84630205 0xe8c37c87328057 0x209c2c68e350b66 0xac04282170432)) (q (w 0x90c003844d005a 0x1fa43f8850f004e 0x198c2f584910fce 0x2c008801d00be) (w 0x892003c001000a 0x17c000401d8356 0x2cc05886a0804f 0x54c0ab80870142))))) (q (q (q (q (w 0x2b4057861e8057 0xce04380a0805b 0xa0c00b81310c39 0x70410a81a1198e) (w 0x118c11f8243013e 0x5545c781130156 0x23200bc50f02ae 0x33f201bc2170432)) (q (w 0x187403c86670136 0x19340e482830176 0x143c00b803706a2 0x1f9c3f787f10fd2) (w 0x42f58005004e 0x6400380110016 0x10b42de8106802f 0x6d4350840d06ae))) (q (q (w 0x2e8c5ce870f0db6 0x2c4c5c7823f0486 0x2fd4369801c804f 0x765c7823f173a) (w 0x187422885230cd9 0x9c11281b50d42 0x2e74092804f0db6 0x2c4c0aa8b8f003a)) (q (w 0xa00ec02b005a 0xe31a801d0a1e 0xc015802d0065 0x1a043f387ef00ae) (w 0x1c0088019002e 0x17ac00282cb0016 0xdbc0cd40018002 0x400585e30a2e)))) (q (q (q (w 0x1600081ec8007 0xf2003ceb30eed 0x1ddc3d687e701b6 0x411587ac8023) (w 0x5e3f180070016 0x661a8823f0029 0x1947c18f030fdd 0x400388670fd6)) (q (w 0x1c115401d8016 0x400e87e30f5a 0x1d2003c7d10016 0x8640ab401d8002) (w 0x1eb43f880db002a 0x1fac1c587910eee 0x160c11e8249047e 0x2c9200ac00b0002))) (q (q (w 0x9e35d88190182 0x5c00380150fa1 0x400840078fa2 0x1f9a003c0070016) (w 0x140034011807a 0xb5c06a8198800f 0x7242e782830af6 0x9ac2e086950d26)) (q (w 0x20a200ac0010016 0x40058dab0032 0x1a442c7864a802f 0xf200cc0430042) (w 0x1f9c2bc811101aa 0x2c20c87ad0032 0x1542f1804303b6 0x6600380010042))))))) (q (q (q (q (q (q (w 0x11e43f3883f0fdd 0x18cc0ca857b025a 0x14c34a86930b26 0x178c3f581db0032) (w 0x84021805500be 0x14a00cc0070002 0x7600086e5003a 0x177c00e88b11a6d)) (q (w 0x10c000802100aa 0x28a00ec019000e 0x214c4aa807b0462 0x9ac7318165196e) (w 0x13dc09c816101f2 0x9420c87ad0c96 0x17040878055004e 0x840f486050086))) (q (q (w 0xd4a012c001000e 0x14c015c6950bfe 0x741348519004a 0x401080430016) (w 0x4200cc019000e 0x184008c00b0002 0x1eb43bb80db003b 0x42012c00700aa)) (q (w 0xf1c013402d81b6 0x9400380550002 0x5744bd878e804f 0x2c3f280730eba) (w 0x333c02c40378fe2 0x1c01b80270fc6 0x9400c87e901b6 0x1ddc08085df0fd6)))) (q (q (q (w 0x6600380550f5a 0x1eb400c802d0eed 0x2a003c00700aa 0xf0a00cc001007a) (w 0x4065841901ae 0x9e0158100804b 0x1064045810b0011 0xae00080070fba)) (q (w 0xac3f180eb0039 0x8cc752401d8f5a 0x1c0dd82e303fa 0x2200ec01d0002) (w 0x420c810b0c92 0x7600e803a8057 0x1f8c016c0eb0021 0x18400e82a5006f))) (q (q (w 0x7600081ed0f5a 0xac41e84ed00d9 0x1c000841901e6 0x440338044807b) (w 0x1eb4000800b0fce 0xfc01b87ac807f 0x76030801d0afa 0x241b081451841)) (q (w 0x67408785c10006 0xe2f180010a2e 0x76002801d0075 0xfe0bf823710f1) (w 0x204c4008ea71029 0x72020c0eb0032 0x13b4372401d80be 0x1c0008501159e))))) (q (q (q (q (w 0x9409c8008808f 0x400387dd0116 0x427a800c804b 0x127c30c404b826a) (w 0x400387810de2 0x3b744a187f0809b 0x11c3f587e90dda 0x3ac6548058809f)) (q (w 0x13c01287e300a3 0x286400d8822804b 0x8643828703069e 0x21c22d820b06da) (w 0xbb4174804903c2 0x54c0ab847f08f6 0x198c000814b0456 0x4d40a0851f094e))) (q (q (w 0x4d40c380470016 0x9402587e30002 0x9402587e300a2 0x4c0c380108037) (w 0x13fa009c5190002 0x59409f80dd0796 0x1f7420c808b09ee 0x960008417000e)) (q (w 0x6440782811b7d 0x146401287e301d6 0x11e00d80130016 0x134478d86850fe1) (w 0x1464325800d0c66 0x7c407400d8002 0x1f8c00c880d102a 0x11c09a8187001a)))) (q (q (q (w 0x6c000800b0026 0x4e3358126801b 0x13dc01281cb02ca 0x146425380070fba) (w 0x3402680370002 0x743e8801b0a32 0x6e0ac8006801b 0x18a006c00d0f59)) (q (w 0x1c37280c307ae 0x924014401f8002 0x147c33187eb0fe2 0x1f4400e801f0016) (w 0x9ac7a08172803f 0x42b0808f0aea 0x158444880068053 0x1f9408d8030808f))) (q (q (w 0x11c63b80010f1e 0xa6006801f0052 0x3ac014801b19c5 0x2c00f80470fc6) (w 0x7e00080228037 0x26040a885850449 0x1fa40228d910a5a 0xfec3f887e70fca)) (q (w 0x35405e80d106c6 0x1c24d80010022 0x7428c801f0016 0x6c01b800d0036) (w 0xbc01d800d8f5a 0x6e06387de8023 0xb5a00fc0d501b1 0x427b82831636)))))) (q (q (q (q (q (w 0x106400f801d0a32 0x7428c80010b82 0x204a00fc011001a 0x1f8c07580c70032) (w 0x1eb40068011003e 0x8ac1788812803f 0x3ac00d80238032 0x377200dc00b0002)) (q (w 0xfec5d1845506ca 0x2c4c0198105171e 0x26ac07184d10f12 0x1ecc45580c70a0e) (w 0x6c3d587b90f76 0x400f80890fc6 0x4400e800b0a32 0xbc400a401b801a))) (q (q (w 0xf4400080530fde 0x8a00ac5190016 0x1f4400a87e301d6 0x4400e800b0002) (w 0x563d6801b001a 0x24c5cd82ed001d 0x3a2400b801900e2 0x204c40d88291012)) (q (w 0x3e02087e30016 0x205200bcd0502ad 0x6640080810072 0x64000803f0015) (w 0x90c00b80e101ce 0xbc448a835f047e 0x1f4402087e3001e 0x74005801b002a)))) (q (q (q (w 0x1bda007c00d0022 0x26c43ab848b0406 0x1ee43dd87b1048e 0x6c00a800f0f56) (w 0x1400680070016 0x409c8012800b 0x332006c0050086 0x24007c0f706e6)) (q (w 0x1c0a18419001a 0x10c02a80010006 0x1d4c2844003800a 0x16ac0ad85f90496) (w 0x1fac00180530d2a 0x57c005802f1dc6 0x140218001000e 0xf402982dc8007))) (q (q (w 0x402f8ee30fd6 0x1c002815f0086 0x3dc0b240118006 0x106400684f701b2) (w 0x10c00085c1000e 0x14c013400d800a 0x4428c8269001a 0x84021800b0006)) (q (w 0x1a001c0050002 0x92006c00502be 0x56c080849b014e 0xc00280070002) (w 0x30ac03080551852 0x46002800d0016 0x3c0048ed50255 0x1840a180070832))))) (q (q (q (w 0x4017800d1dc6 0xbc00680110ee2 0x20f459480d68013 0x420c80f30056) (w 0x2c0068c2b000e 0x24016400f8012 0x15400787e30f5a 0x56c003400f800a)) (q (w 0x946144011800a 0xc02a800702b6 0x1464005800d1856 0x4e002800f0012) (w 0x30ac00889b500dd 0x2243f1800b001a 0x400485190026 0x1402a8003001e))) (q (w 0x30bc01a87e48003 0x40ad878f18ee 0x30a400280070006 0x34615800500aa) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h64 h79 h80 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4127,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1094 18),Z2070,Z2892⟩,⟨(R u15 Z305 15),Z1234,(R u48 Z2229 48),Z3177⟩,⟨(R Z560 u79 79),Z1415,(R u127 Z2420 127),Z3644⟩,⟨Z936,(R u34 Z1802 34),Z2707,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2112 u97 97),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u80 Z396 80),Z1267,(R Z2270 u112 112),Z3318⟩,⟨(R u15 Z631 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2597,Z3706⟩,⟨(R Z967 u81 81),Z1872,(R Z2747 u125 125),Z4017⟩⟩,⟨⟨(R Z189 u66 66),Z1186,(R u98 Z2154 98),Z2978⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2313,Z3488⟩,⟨Z671,Z1516,(R Z2641 u123 123),Z3823⟩,⟨Z1023,(R u34 Z1917 34),(R Z2779 u50 50),Z4054⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2201,(R Z3017 u114 114)⟩,⟨(R u15 Z524 15),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 Z2343 48),Z3561⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3908⟩,⟨Z1059,(R u48 Z2025 48),(R u127 Z2841 127),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),Z2080,(R Z2907 u128 128)⟩,⟨(R Z323 u39 39),Z1242,(R u48 Z2236 48),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R (R Z590 u16 16) u140 140),Z1452,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3663⟩,⟨Z948,(R Z1824 u164 164),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1158,Z2117,Z2958⟩,⟨(R u1 Z411 1),Z1277,Z2283,Z3324⟩,⟨Z637,Z1501,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3756⟩,⟨(R u18 Z974 18),Z1887,(R Z2752 u125 125),Z4034⟩⟩,⟨⟨(R u1 Z205 1),Z1191,(R u98 Z2163 98),Z2992⟩,⟨Z486,(R u82 Z1334 82),(R Z2325 u125 125),Z3495⟩,⟨(R u80 Z701 80),Z1617,(R Z2645 u123 123),Z3849⟩,⟨Z1037,(R u98 Z1932 98),Z2787,Z4061⟩⟩,⟨⟨Z244,Z1222,Z2209,Z3087⟩,⟨(R u15 Z530 15),Z1395,Z2361,Z3586⟩,⟨(R u18 Z890 18),Z1766,Z2682,Z3915⟩,⟨Z1069,Z2030,(R Z2855 u103 103),(R (R Z4109 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1126 u94 94),(R Z2089 u33 33),(R Z2911 u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1251,Z2247,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z615 u92 92),(R (R Z1468 u31 31) u157 157),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3670⟩,⟨Z952,(R u98 Z1836 98),Z2729,Z3950⟩⟩,⟨⟨(R Z162 u2 2),Z1168,(R u34 Z2128 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z423 1),(R Z1286 u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3351⟩,⟨Z652,Z1506,Z2623,Z3793⟩,⟨(R u18 Z985 18),(R (R Z1900 u97 97) u103 103),Z2757,Z4040⟩⟩,⟨⟨(R u1 Z212 1),Z1199,Z2174,Z2998⟩,⟨(R Z509 u66 66),Z1349,Z2329,Z3505⟩,⟨(R u15 Z735 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2653,Z3895⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),Z2794,(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨Z287,Z1226,(R Z2219 u123 123),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z541,Z1401,Z2365,Z3613⟩,⟨(R u82 Z910 82),Z1781,Z2693,Z3923⟩,⟨(R Z1074 u81 81),Z2056,Z2875,(R (R Z4113 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1135,Z2102,Z2932⟩,⟨Z363,(R Z1260 u17 17),Z2258,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u15 Z621 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3696⟩,⟨Z963,(R u98 Z1841 98),Z2736,Z3957⟩⟩,⟨⟨Z184,(R Z1180 u95 95),(R u34 Z2137 34),Z2969⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2304,Z3424⟩,⟨Z664,Z1512,Z2632,Z3810⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2768,Z4048⟩⟩,⟨⟨(R u65 Z226 65),Z1211,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3010⟩,⟨(R u15 Z517 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2333 48),Z3525⟩,⟨(R u80 Z814 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2665,Z3902⟩,⟨Z1052,(R u98 Z1949 98),(R Z2804 u114 114),Z4074⟩⟩,⟨⟨(R Z296 u66 66),Z1230,Z2223,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z548,Z1407,(R Z2377 u112 112),Z3637⟩,⟨Z924,(R (R Z1795 u97 97) u103 103),(R Z2697 u114 114),Z3929⟩,⟨(R u18 Z1083 18),(R (R Z2062 u103 103) u112 112),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1095 18),Z2074,Z2897⟩,⟨(R u15 Z308 15),Z1235,(R u48 Z2230 48),Z3197⟩,⟨(R Z564 u79 79),Z1418,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3649⟩,⟨Z937,(R u34 Z1810 34),Z2710,Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2114 u97 97),Z2946⟩,⟨Z402,Z1268,(R Z2271 u112 112),Z3319⟩,⟨(R u15 Z632 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2598,Z3726⟩,⟨Z970,(R (R Z1874 u33 33) u39 39),(R Z2748 u125 125),Z4019⟩⟩,⟨⟨(R Z190 u66 66),Z1187,(R u98 Z2157 98),(R Z2989 u50 50)⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2315,Z3489⟩,⟨(R (R Z694 u16 16) u142 142),Z1525,(R Z2642 u123 123),Z3842⟩,⟨Z1025,(R u34 Z1918 34),Z2781,Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2203,Z3071⟩,⟨(R u15 Z525 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2344 48),Z3581⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1746,Z2679,Z3912⟩,⟨Z1063,(R u48 Z2026 48),(R u127 Z2843 127),(R (R Z4103 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u82 Z1114 82),Z2083,Z2908⟩,⟨Z329,Z1245,(R u48 Z2240 48),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z598 80),Z1453,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3665⟩,⟨Z949,(R u98 Z1826 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3945⟩⟩,⟨⟨(R u65 Z129 65),Z1159,(R u34 Z2119 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1280,Z2285,Z3325⟩,⟨Z643,Z1502,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3765⟩,⟨(R u18 Z981 18),Z1888,Z2753,Z4035⟩⟩,⟨⟨(R u1 Z206 1),Z1192,Z2166,Z2994⟩,⟨Z492,Z1341,(R Z2326 u125 125),Z3496⟩,⟨(R u80 Z710 80),(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2646 u123 123),Z3854⟩,⟨Z1038,(R u98 Z1936 98),Z2788,Z4062⟩⟩,⟨⟨Z275,Z1223,Z2211,Z3091⟩,⟨(R u15 Z531 15),Z1398,Z2362,Z3598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1768 u33 33) u39 39),Z2690,Z3916⟩,⟨(R Z1070 u81 81),(R u48 Z2031 48),Z2859,(R (R Z4110 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,Z2091,Z2912⟩,⟨(R (R Z351 u79 79) u103 103),Z1254,Z2252,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z618,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3689⟩,⟨Z960,(R u98 Z1837 98),Z2730,Z3951⟩⟩,⟨⟨Z172,(R Z1176 u95 95),(R u34 Z2131 34),Z2965⟩,⟨(R u1 Z424 1),Z1288,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3382⟩,⟨Z653,Z1507,Z2626,Z3794⟩,⟨(R u82 Z997 82),(R (R Z1901 u97 97) u103 103),Z2761,Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1200,Z2179,Z3003⟩,⟨(R Z510 u66 66),Z1355,(R u48 Z2330 48),Z3517⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2654,Z3896⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),Z2795,Z4068⟩⟩,⟨⟨Z288,Z1227,(R Z2220 u123 123),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z542,Z1403,Z2374,Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,(R Z2694 u114 114),Z3924⟩,⟨Z1076,(R (R Z2058 u103 103) u112 112),Z2878,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1141,Z2103,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u80 Z384 80),Z1262,Z2259,(R u127 Z3260 127)⟩,⟨(R u15 Z622 15),Z1490,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩,⟨(R Z964 u81 81),Z1850,Z2739,Z3958⟩⟩,⟨⟨Z185,(R Z1181 u95 95),(R u98 Z2145 98),Z2971⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2306,Z3445⟩,⟨(R Z665 u79 79),Z1513,Z2633,Z3813⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2769,Z4049⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3013 u114 114)⟩,⟨(R u15 Z518 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2339,Z3553⟩,⟨(R u80 Z815 80),(R u98 Z1735 98),(R Z2670 u50 50),Z3903⟩,⟨Z1053,(R u98 Z1950 98),(R Z2805 u114 114),Z4075⟩⟩,⟨⟨(R Z298 u66 66),Z1231,(R u48 Z2224 48),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z554,Z1411,(R Z2378 u112 112),Z3639⟩,⟨Z926,Z1799,(R Z2699 u114 114),Z3930⟩,⟨(R u18 Z1087 18),Z2064,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),Z2076,Z2898⟩,⟨(R u15 Z314 15),Z1236,Z2231,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z565,Z1420,(R u48 Z2446 48),Z3651⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),Z2719,Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2115 u97 97),Z2947⟩,⟨Z406,Z1273,(R Z2275 u112 112),Z3321⟩,⟨(R u15 Z633 15),(R (R Z1498 u94 94) u125 125),Z2610,Z3745⟩,⟨(R u18 Z971 18),(R (R Z1875 u33 33) u39 39),(R Z2750 u125 125),(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨(R Z191 u66 66),Z1189,(R u98 Z2158 98),(R Z2990 u50 50)⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2317,Z3491⟩,⟨(R (R Z695 u16 16) u142 142),Z1526,Z2643,Z3847⟩,⟨Z1027,(R u34 Z1922 34),Z2782,Z4059⟩⟩,⟨⟨(R u65 Z238 65),Z1217,Z2205,Z3085⟩,⟨Z528,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2345 48),Z3582⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1754,Z2680,Z3913⟩,⟨Z1064,(R u48 Z2028 48),(R u127 Z2847 127),(R (R Z4104 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4153,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),(R Z2086 u33 33),(R Z2909 u128 128)⟩,⟨Z332,Z1247,(R u48 Z2241 48),Z3220⟩,⟨Z600,Z1455,Z2488,Z3666⟩,⟨Z950,(R u98 Z1827 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3946⟩⟩,⟨⟨(R u65 Z130 65),Z1161,(R u34 Z2122 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z420 1),(R Z1282 u81 81),Z2294,Z3327⟩,⟨Z650,Z1503,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3773⟩,⟨(R u18 Z982 18),Z1898,Z2755,(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1196,Z2170,Z2995⟩,⟨Z497,Z1343,(R Z2327 u125 125),Z3498⟩,⟨(R u80 Z712 80),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2647,Z3866⟩,⟨Z1039,(R u98 Z1937 98),Z2789,Z4063⟩⟩,⟨⟨Z281,Z1224,Z2214,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z532,Z1399,Z2363,Z3602⟩,⟨(R u82 Z906 82),(R (R Z1769 u33 33) u39 39),Z2691,Z3917⟩,⟨(R Z1071 u81 81),(R Z2034 u39 39),Z2871,(R (R Z4111 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1130,Z2093,Z2920⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1256 u17 17),Z2253,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z619 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3690⟩,⟨Z961,(R u98 Z1839 98),Z2732,Z3955⟩⟩,⟨⟨Z175,(R Z1177 u95 95),(R u34 Z2132 34),Z2966⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3385⟩,⟨Z654,Z1509,Z2627,Z3799⟩,⟨(R u82 Z999 82),(R (R Z1904 u97 97) u103 103),Z2762,Z4045⟩⟩,⟨⟨(R u65 Z221 65),Z1202,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3004⟩,⟨Z512,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2331 48),Z3521⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1720 34),Z2655,Z3900⟩,⟨(R Z1048 u17 17),(R u98 Z1944 98),Z2799,Z4069⟩⟩,⟨⟨Z289,Z1228,(R Z2221 u123 123),Z3111⟩,⟨Z546,Z1404,Z2375,Z3633⟩,⟨Z917,(R (R Z1793 u97 97) u103 103),(R Z2695 u114 114),Z3925⟩,⟨(R u18 Z1077 18),(R (R Z2059 u103 103) u112 112),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1150 u31 31) u151 151),Z2106,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u80 Z388 80),Z1264,Z2265,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z628,(R (R Z1494 u94 94) u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3703⟩,⟨(R Z965 u81 81),Z1852,Z2742,Z3959⟩⟩,⟨⟨Z186,Z1182,(R u98 Z2148 98),Z2972⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),Z2309,Z3446⟩,⟨(R Z666 u79 79),Z1514,Z2636,Z3816⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),(R Z2776 u50 50),Z4050⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2197,(R Z3015 u114 114)⟩,⟨(R u15 Z519 15),Z1381,(R u48 Z2341 48),Z3559⟩,⟨(R u80 Z817 80),(R u98 Z1736 98),(R Z2671 u50 50),(R (R Z3906 u39 39) u103 103)⟩,⟨Z1057,Z1955,(R u127 Z2834 127),Z4076⟩⟩,⟨⟨Z300,Z1232,Z2226,(R (R Z3121 u92 92) u123 123)⟩,⟨Z558,Z1412,(R Z2379 u112 112),Z3641⟩,⟨Z934,(R u34 Z1800 34),Z2700,Z3934⟩,⟨(R u18 Z1088 18),Z2065,Z2886,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2077,(R Z2906 u128 128)⟩,⟨(R u15 Z317 15),Z1239,(R u48 Z2235 48),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R (R Z588 u16 16) u140 140),Z1447,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3661⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R Z2116 u97 97),Z2948⟩,⟨(R u1 Z408 1),Z1274,Z2276,Z3323⟩,⟨(R u15 Z634 15),(R (R Z1499 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3749⟩,⟨(R u18 Z972 18),Z1886,(R Z2751 u125 125),Z4030⟩⟩,⟨⟨Z194,Z1190,(R u98 Z2160 98),(R Z2991 u50 50)⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R Z2323 u125 125),Z3493⟩,⟨(R u80 Z698 80),Z1606,(R Z2644 u123 123),Z3848⟩,⟨Z1032,(R u34 Z1924 34),Z2783,Z4060⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2207,Z3086⟩,⟨(R u15 Z529 15),(R (R Z1393 u95 95) u123 123),Z2354,Z3585⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1756,Z2681,Z3914⟩,⟨Z1065,(R u48 Z2029 48),(R u127 Z2850 127),(R (R Z4108 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),(R Z2088 u33 33),(R Z2910 u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1248,(R u48 Z2242 48),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 Z604 80),Z1464,Z2499,Z3668⟩,⟨Z951,(R u98 Z1828 98),Z2727,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨Z139,Z1162,(R u34 Z2125 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z421 1),(R Z1285 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3328⟩,⟨Z651,Z1504,Z2621,Z3774⟩,⟨(R u18 Z983 18),(R (R Z1899 u97 97) u103 103),Z2756,Z4039⟩⟩,⟨⟨(R u1 Z211 1),Z1197,Z2172,Z2997⟩,⟨Z498,Z1344,(R Z2328 u125 125),Z3500⟩,⟨(R Z722 u94 94),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2652,Z3868⟩,⟨Z1043,(R u98 Z1938 98),Z2793,Z4064⟩⟩,⟨⟨Z283,Z1225,(R Z2217 u123 123),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z536,Z1400,Z2364,Z3603⟩,⟨(R u82 Z907 82),Z1780,Z2692,Z3918⟩,⟨(R Z1072 u81 81),Z2053,Z2872,(R (R Z4112 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1132,Z2096,Z2922⟩,⟨Z353,(R Z1259 u17 17),Z2257,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z620 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2525,Z3692⟩,⟨Z962,(R u98 Z1840 98),Z2733,Z3956⟩⟩,⟨⟨Z176,(R Z1179 u95 95),(R u34 Z2134 34),Z2968⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2303,Z3422⟩,⟨Z663,Z1510,Z2630,Z3800⟩,⟨(R u82 Z1000 82),Z1905,Z2767,Z4046⟩⟩,⟨⟨(R u65 Z225 65),Z1210,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3007⟩,⟨(R u15 Z513 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2332 48),Z3524⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1723 34),Z2656,Z3901⟩,⟨Z1051,(R u98 Z1948 98),(R Z2802 u114 114),Z4073⟩⟩,⟨⟨Z293,Z1229,(R Z2222 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨Z547,Z1406,(R Z2376 u112 112),Z3635⟩,⟨Z922,(R (R Z1794 u97 97) u103 103),(R Z2696 u114 114),(R (R Z3928 u39 39) u103 103)⟩,⟨(R u18 Z1081 18),(R (R Z2061 u103 103) u112 112),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2109,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u80 Z393 80),Z1265,Z2269,Z3317⟩,⟨(R u15 Z630 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2594,Z3704⟩,⟨(R Z966 u81 81),Z1860,Z2745,Z3960⟩⟩,⟨⟨Z187,Z1184,(R u98 Z2151 98),Z2977⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2311,Z3449⟩,⟨(R Z670 u79 79),Z1515,Z2639,Z3817⟩,⟨(R Z1021 u92 92),(R u34 Z1916 34),(R Z2778 u50 50),(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2200,(R Z3016 u114 114)⟩,⟨Z522,(R (R Z1388 u92 92) u95 95),(R u48 Z2342 48),Z3560⟩,⟨(R u80 Z820 80),(R u98 Z1739 98),(R Z2673 u50 50),Z3907⟩,⟨Z1058,Z2011,(R u127 Z2837 127),Z4077⟩⟩,⟨⟨(R u15 Z302 15),Z1233,(R u48 Z2228 48),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1413,(R Z2381 u112 112),Z3642⟩,⟨Z935,(R u34 Z1801 34),Z2706,Z3935⟩,⟨(R u18 Z1089 18),Z2067,Z2889,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
