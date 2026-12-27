import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 50033618214931) (lf 3457327)) (node (lf 5301985295) (lf 1396146674501730326) (lf 14832803997) (lf 3342691)) (node (lf 117659959222406) (lf 1441222253865271328) (lf 1630362445917274154) (lf 11677319192)) (node (lf 319523) (lf 1679437) (lf 1693423836756508728) (lf 117659958689846))) (node (node (lf 2617434119) (lf 12953444497) (lf 7852499029) (lf 3473723)) (node (lf 88520417992845) (lf 66524816023607) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 745499) (lf 56630687899719) (lf 132507057873101) (lf 100066027552796)) (node (lf 30239724216359) (lf 15906480269) (lf 1711438234930479164) (lf 133053792796736))) (node (node (lf 2885902347) (lf 3691405331) (lf 16711868629) (lf 3211591)) (node (lf 10403094675) (lf 136902151184567) (lf 1612345298024710182) (lf 3219847)) (node (lf 8117414157133615939724) (lf 1646665) (lf 64329148555315) (lf 12886237248)) (node (lf 8486322021408760414342) (lf 114363102478478) (lf 3293443) (lf 133054732320846))) (node (node (lf 24740957921293) (lf 7852204085) (lf 14698569931) (lf 3342675)) (node (lf 1237015) (lf 532541) (lf 66528037642281) (lf 95667175669776)) (node (lf 1318945) (lf 58829979639883) (lf 66528306159701) (lf 16644333688)) (node (lf 7181033515) (lf 114912858284177) (lf 3408159) (lf 15704342629)))) (node (node (node (lf 1138823) (lf 166029410222094) (lf 120410953392339) (lf 3277107)) (node (lf 113809185431687) (lf 101717107859607) (lf 6376087631) (lf 3457383)) (node (lf 10330320810210796666888) (lf 106115490054304) (lf 15906726091) (lf 13825064984)) (node (lf 1368227) (lf 6241787981) (lf 136905574121656) (lf 128655075131446))) (node (node (lf 10134610055) (lf 16174817453) (lf 1745045) (lf 3375425)) (node (lf 114908697043081) (lf 35737953542169) (lf 133056343859362) (lf 3391859)) (node (lf 119857237680266) (lf 98531217785703672605851654) (lf 130307833036972) (lf 119857237147676)) (node (lf 88859811084653856798556166) (lf 44535523139599) (lf 1056863) (lf 14630469699))) (node (node (lf 9597722763) (lf 133602945179827) (lf 2040021) (lf 3342667)) (node (lf 14161207443) (lf 1116994424628740264) (lf 127558852821190) (lf 3441021)) (node (lf 2214813711) (lf 14027399367) (lf 1666395641519685682) (lf 14362632278)) (node (lf 1384615) (lf 62127843434569) (lf 3449251) (lf 126458199326806))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 6241869909) (lf 3490135)) (node (lf 5838675991) (lf 4362575925) (lf 132506789404841) (lf 113259361976336)) (node (lf 2214797329) (lf 99740291179273090748661770) (lf 8121131093) (lf 113261375242286)) (node (lf 129204361715851) (lf 16174948557) (lf 3522847) (lf 128658296356966)))) (node (node (node (lf 1335435) (lf 11745419407) (lf 120410953375891) (lf 3408183)) (node (lf 783705509597364358) (lf 828762948696850582) (lf 778319) (lf 3391851)) (node (lf 1946378251) (lf 811075) (lf 1941613) (lf 15435874328)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 16242262234) (lf 12885450816))) (node (node (lf 13355901063) (lf 16174620817) (lf 1540282755446358038) (lf 3522881)) (node (lf 3422724115) (lf 66524816023593) (lf 893029) (lf 3252619)) (node (lf 85837127537679366701088780) (lf 113812943986823) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 100616656707719) (lf 12322848423588720623630) (lf 1056833) (lf 16241279043))) (node (node (lf 10403045515) (lf 1089971177462849698) (lf 51133398278219) (lf 3457359)) (node (lf 1220629) (lf 3422904347) (lf 127008761233574) (lf 3441023)) (node (lf 6375563279) (lf 1712329) (lf 134706483716275) (lf 15436374118)) (node (lf 1384585) (lf 62127843385361) (lf 3383707) (lf 136353804124246))) (node (node (lf 25839664226311) (lf 16443220149) (lf 6241820701) (lf 3473755)) (node (lf 5838659603) (lf 106115557073053) (lf 136905372803241) (lf 126453501706256)) (node (lf 35736342732825) (lf 120410282221707) (lf 136905641074869) (lf 126455514972206)) (node (lf 4094009387) (lf 132505178546321) (lf 3309861) (lf 131957099724906)))) (node (node (node (lf 4764803079) (lf 16174669997) (lf 1089990970819895442) (lf 3211577)) (node (lf 44532435656719) (lf 35737953558581) (lf 14765654176) (lf 3260781)) (node (lf 6107144219) (lf 1745101) (lf 7315742765) (lf 16643981336)) (node (lf 1482921) (lf 15906513101) (lf 8657805373) (lf 12885729344))) (node (node (lf 22541666230281) (lf 1080969475229286544) (lf 14430134423) (lf 3227973)) (node (lf 3422773267) (lf 94300641436780481642561560) (lf 57731273252903) (lf 3473785)) (node (lf 121506572230797) (lf 127008023044231) (lf 16175177961) (lf 11678277678)) (node (lf 127005338427527) (lf 114912858267791) (lf 3162371) (lf 13825253454))) (node (node (lf 13624369291) (lf 4094074931) (lf 12765570287955624935450) (lf 3211601)) (node (lf 10182981059645553156114) (lf 172626681348122) (lf 62129454243881) (lf 9663873040)) (node (lf 1288081172622163990) (lf 15638012041) (lf 133605898215603) (lf 16107462768)) (node (lf 1400875) (lf 132505178595533) (lf 3424537) (lf 131956025983066))) (node (node (lf 3154239499) (lf 31339772698647) (lf 14832853197) (lf 3318163)) (node (lf 118209782145171) (lf 35738222010401) (lf 1925227) (lf 136349106503696)) (node (lf 10805813393) (lf 129206509461643) (lf 66528306077753) (lf 136351119769646)) (node (lf 1548461) (lf 50033618231379) (lf 3326247) (lf 136355548954736))))) (node (node (node (node (lf 286727) (lf 25841409253391) (lf 63227757748243) (lf 3506479)) (node (lf 96216999387275) (lf 1396146124410372118) (lf 14832738461) (lf 3359079)) (node (lf 31338296188951) (lf 12953559225) (lf 1630361895557480490) (lf 12214255640)) (node (lf 352291) (lf 5436448843) (lf 16712114409) (lf 119858981978166))) (node (node (lf 4764917767) (lf 16174817455) (lf 1745107) (lf 3506491)) (node (lf 9731956877) (lf 31339772715033) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 120407060603027) (lf 56630687948871) (lf 130307900154029) (lf 105563585773596)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 1711438234930348092) (lf 136352327729216))) (node (node (lf 5033385995) (lf 7717969971) (lf 1761481) (lf 3342663)) (node (lf 14161191059) (lf 136901614297257) (lf 128108608643239) (lf 3375485)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 64329148424243) (lf 1335363)) (node (lf 3825541159) (lf 114363102445710) (lf 3326211) (lf 136353267253326))) (node (node (lf 86321394720907) (lf 7852171285) (lf 14698569883) (lf 3408215)) (node (lf 1677910035) (lf 499765) (lf 108807751456828358694338600) (lf 100065222246416)) (node (lf 2214830105) (lf 50033081278475) (lf 66528306159669) (lf 100067235512366)) (node (lf 7181000715) (lf 16174948559) (lf 3440927) (lf 16107044965)))) (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 133605092925651) (lf 3309875)) (node (lf 113811198713999) (lf 100617327796375) (lf 778331) (lf 3539303)) (node (lf 10330428900450345598996) (lf 581699) (lf 15772442827) (lf 14362001432)) (node (lf 1400995) (lf 5436448781) (lf 1990891) (lf 131953610063926))) (node (node (lf 11208351879) (lf 16174653585) (lf 1761367) (lf 3408193)) (node (lf 14026940557) (lf 66524816023605) (lf 133056612294818) (lf 3424627)) (node (lf 119857170497674) (lf 98531217821732469624815622) (lf 131957301805228) (lf 10469810204)) (node (lf 88859811120682653817520134) (lf 52232104534087) (lf 25636634718) (lf 15435874371))) (node (node (lf 10403029131) (lf 133602810945683) (lf 2040009) (lf 3359055)) (node (lf 12013756563) (lf 1116998273120764072) (lf 127558852821158) (lf 3359103)) (node (lf 2214780943) (lf 1646791) (lf 1666395090623021106) (lf 14630469667)) (node (lf 12416524455) (lf 44535523123217) (lf 3482023) (lf 128657222615126))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 6241869901) (lf 3539287)) (node (lf 30238247673863) (lf 4362575917) (lf 136904835915977) (lf 117657408552976)) (node (lf 4362346521) (lf 120410416455883) (lf 8121131061) (lf 117659421818926)) (node (lf 783720904639398026) (lf 14027432081) (lf 3178789) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 96218677297294) (lf 133605092909203) (lf 3424567)) (node (lf 927820697673220230) (lf 101167352037526) (lf 1810641) (lf 3441003)) (node (lf 237595) (lf 11953940565911115726914) (lf 7584194667) (lf 15704342552)) (node (lf 1417379) (lf 14832738507) (lf 8658002029) (lf 113262583201856))) (node (node (lf 13356032135) (lf 16174817425) (lf 1540282755446259734) (lf 3547567)) (node (lf 1812127763) (lf 66524816023577) (lf 958565) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 1657395039200706664) (lf 133051376877596)) (node (lf 127005875314855) (lf 12322848423588720590862) (lf 8658034801) (lf 16643981379))) (node (node (lf 11476787339) (lf 1089970077883973778) (lf 50033349713947) (lf 3490127)) (node (lf 15944596496403) (lf 172627352502314) (lf 1908841) (lf 3473791)) (node (lf 6375530511) (lf 15638077641) (lf 16309313747) (lf 15704342563)) (node (lf 1908905) (lf 12396716465226540220488) (lf 3391755) (lf 14630559834))) (node (node (lf 3154255887) (lf 9002857885867424759956) (lf 6241755165) (lf 3490139)) (node (lf 3691175943) (lf 105565801316524) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 35736342732817) (lf 129206375243915) (lf 134706416484532) (lf 128654538260526)) (node (lf 7315234859) (lf 16174948497) (lf 3326245) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 12953444521) (lf 1744981) (lf 3359035)) (node (lf 44531361882121) (lf 66524279136309) (lf 1859683) (lf 3285391)) (node (lf 221203) (lf 14228750536) (lf 7584194637) (lf 10469269532)) (node (lf 1482925) (lf 14027432077) (lf 7852630109) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 1466419) (lf 14430036119) (lf 3293509)) (node (lf 5570256915) (lf 106115288719541) (lf 1612345848116297798) (lf 3506553)) (node (lf 6936696433977169445004) (lf 963883583378350214) (lf 16175145169) (lf 12214255651)) (node (lf 127005875298439) (lf 113813078204559) (lf 3187075) (lf 126457662455886))) (node (node (lf 13624500363) (lf 3557187605) (lf 12765570287405265141786) (lf 3244369)) (node (lf 99516339626131) (lf 1548349) (lf 66527500755017) (lf 85771570872336)) (node (lf 1288081172622163982) (lf 1663051) (lf 1099011914909499570) (lf 16241279011)) (node (lf 3154485291) (lf 114912858316945) (lf 3375389) (lf 133055537627226))) (node (node (lf 5301723147) (lf 30239992635415) (lf 14832853149) (lf 3514795)) (node (lf 118209782145159) (lf 1441222253865304120) (lf 59930564976683) (lf 10469212184)) (node (lf 12953329821) (lf 1053955576194228362) (lf 1693423836756607080) (lf 105565330604086)) (node (lf 1417357) (lf 63227757764691) (lf 3359023) (lf 136355683172466))))) (node (node (node (node (lf 548871) (lf 166029410254886) (lf 102157552558725185994768402) (lf 3522863)) (node (lf 113809185431691) (lf 101717107957927) (lf 995415378645057692) (lf 3408231)) (node (lf 31337759301641) (lf 12953559201) (lf 15906726115) (lf 12885426200)) (node (lf 417827) (lf 6241755211) (lf 16712114361) (lf 12214640694))) (node (node (lf 4765048839) (lf 16174669969) (lf 1810645) (lf 3522875)) (node (lf 10805715087) (lf 66524279136297) (lf 133606435250403) (lf 3539313)) (node (lf 120407060603019) (lf 47834057990151) (lf 132507057627309) (lf 113260167282716)) (node (lf 56628540203047) (lf 1695823) (lf 1711438234393477180) (lf 13825065027))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 2040023) (lf 3162443)) (node (lf 10403111059) (lf 136902151184565) (lf 128108608413863) (lf 3391869)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 1666395641519816786) (lf 13825761358)) (node (lf 7046766631) (lf 113813011087502) (lf 3350935) (lf 119861129461846))) (node (node (lf 112710479126669) (lf 12416622771) (lf 990912328639266970) (lf 3424599)) (node (lf 1677910023) (lf 499757) (lf 136905372803303) (lf 105562780467216)) (node (lf 2214830097) (lf 58829174300683) (lf 7852679253) (lf 105564793733166)) (node (lf 96218878664843) (lf 14027448465) (lf 3473695) (lf 16241279077)))) (node (node (node (lf 1335431) (lf 11745452199) (lf 120410819158163) (lf 3326259)) (node (lf 113811198697611) (lf 101167352135846) (lf 6376054863) (lf 3342697)) (node (lf 10330428900450345598984) (lf 614467) (lf 15772442795) (lf 14630469656)) (node (lf 1466531) (lf 7315628109) (lf 1990875) (lf 133053121708086))) (node (node (lf 13355835527) (lf 12953395345) (lf 47834326425623) (lf 3440961)) (node (lf 7674566190327676371080) (lf 66524279119897) (lf 827491) (lf 3309941)) (node (lf 1286173) (lf 118211393167559) (lf 1974385) (lf 126454307012636)) (node (lf 100617059377319) (lf 43435743043599) (lf 1056889) (lf 15704342595))) (node (node (lf 11476770955) (lf 133602945163411) (lf 136353804878024) (lf 3408207)) (node (lf 14161436819) (lf 4094058523) (lf 1044962122311188646) (lf 3383707)) (node (lf 1812127759) (lf 15638012103) (lf 16443662563) (lf 14631067738)) (node (lf 15637749927) (lf 62127843434513) (lf 3514795) (lf 131955757547606))) (node (node (lf 1171471) (lf 12416622741) (lf 51133398229021) (lf 3359067)) (node (lf 47832447000599) (lf 4362575901) (lf 136904835915945) (lf 119856431841296)) (node (lf 4362346513) (lf 129206509478091) (lf 112434528969722038816768052) (lf 119858445107246)) (node (lf 1053936882281627786) (lf 16174948553) (lf 3195173) (lf 133056342933606)))) (node (node (node (lf 89070240874630) (lf 12953444525) (lf 981902380739747986) (lf 3506487)) (node (lf 927837190347636870) (lf 100617260679318) (lf 1810593) (lf 3457387)) (node (lf 6107144219) (lf 1679561) (lf 62129722712141) (lf 16107044888)) (node (lf 1482915) (lf 15906480331) (lf 8658001981) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 864786797510852752) (lf 12617996332616565440534) (lf 3178821)) (node (lf 3422740499) (lf 66524279021593) (lf 1892455) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 118211393151111) (lf 1657395039200706640) (lf 136349911810076)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 8658034753) (lf 117661569302606))) (node (node (lf 13624270987) (lf 1482805) (lf 12765570287955625001034) (lf 3539279)) (node (lf 29139004497941) (lf 172627352502298) (lf 66528037642343) (lf 3506559)) (node (lf 1288047087359016974) (lf 1908937) (lf 16309313715) (lf 15704809578)) (node (lf 15637881001) (lf 12396576851988690042896) (lf 3375377) (lf 126458467762266))) (node (node (lf 5301739535) (lf 1499191) (lf 12839352759550854397980) (lf 3539291)) (node (lf 5838659591) (lf 103915929829532) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 35736342700049) (lf 129207314800843) (lf 136355885252788) (lf 131953073193006)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 3211559) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 11745435793) (lf 6241820755) (lf 3391803)) (node (lf 10035172900632860393480) (lf 35737953558569) (lf 63229100089443) (lf 3375473)) (node (lf 6107127827) (lf 1630279) (lf 7584194605) (lf 10940022812)) (node (lf 98967590600866) (lf 15906611405) (lf 7852630077) (lf 128655746220096))) (node (node (lf 109962438189190) (lf 3691421747) (lf 118211594469526) (lf 3342661)) (node (lf 5570453523) (lf 136901614297269) (lf 1612345848116297766) (lf 3539321)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 132506990739664) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 114363102478534) (lf 3195139) (lf 128656685744206))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 14832853203) (lf 3277139)) (node (lf 116558702747794) (lf 4362575925) (lf 66527500754985) (lf 9663963152)) (node (lf 1288081172622131214) (lf 50033081294923) (lf 2007157) (lf 16241680498)) (node (lf 7181017131) (lf 14027448521) (lf 3391773) (lf 136354072559706))) (node (node (lf 3154239495) (lf 1396146674501828646) (lf 121510733455517) (lf 3162467)) (node (lf 117657878806662) (lf 11806492703664571351072) (lf 1630362445917470794) (lf 286744)) (node (lf 12953329809) (lf 1053962173263995018) (lf 13872528070710125199416) (lf 12214362166)) (node (lf 1941677) (lf 63228026200147) (lf 3408175) (lf 1941677))))) (node (node (node (node (lf 9518817198302440800262) (lf 166029410254862) (lf 102158438002440724053245970) (lf 3162419)) (node (lf 96216999387271) (lf 101717107957911) (lf 6376087639) (lf 3424615)) (node (lf 84626873552489231146975240) (lf 12953526433) (lf 130307900334283) (lf 548888)) (node (lf 811043) (lf 7315497035) (lf 16712016057) (lf 126456051843126))) (node (node (lf 13355786375) (lf 12953428113) (lf 2007253) (lf 3350935)) (node (lf 14026940559) (lf 66524279136281) (lf 128658297348258) (lf 3359091)) (node (lf 119857237680274) (lf 98530627489893313900199942) (lf 131957302050988) (lf 117658213859356)) (node (lf 56628540137479) (lf 44535523139655) (lf 1711431637323710524) (lf 14362001475))) (node (node (lf 80396297311661228071944203) (lf 100617462112403) (lf 16711868617) (lf 3244363)) (node (lf 12013723795) (lf 136902151184553) (lf 127008828350631) (lf 3416479)) (node (lf 2214813719) (lf 7047094345) (lf 1666395641519816754) (lf 14362001443)) (node (lf 7046897705) (lf 1712209) (lf 3416479) (lf 14362124374))) (node (node (lf 774704907479523466) (lf 12685058227) (lf 1810525) (lf 3473751)) (node (lf 3691192343) (lf 499741) (lf 132506789404873) (lf 9664225296)) (node (lf 4362346525) (lf 99739700883462732043010058) (lf 7852679221) (lf 11677491246)) (node (lf 129204361732267) (lf 132505178595473) (lf 3490079) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 11745452175) (lf 133605361377491) (lf 3359031)) (node (lf 113811198697607) (lf 101167352135830) (lf 778327) (lf 3359083)) (node (lf 1269787) (lf 680003) (lf 1062978719843958954) (lf 827416)) (node (lf 1859747) (lf 7315496973) (lf 1925339) (lf 136351656640566))) (node (node (lf 11208417415) (lf 16174817449) (lf 1540282755446358086) (lf 3473729)) (node (lf 1204243) (lf 35737953443865) (lf 860261) (lf 3342709)) (node (lf 85835946946058649289785356) (lf 127007486189767) (lf 62129722695761) (lf 128653330300956)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 1056881) (lf 16107044931))) (node (node (lf 13624254603) (lf 819754100241744018) (lf 1794139) (lf 3440975)) (node (lf 7748434236364146507923) (lf 4093992987) (lf 127558852591782) (lf 3408255)) (node (lf 6375563287) (lf 13490512009) (lf 16443662515) (lf 15435874339)) (node (lf 1515689) (lf 62127843418129) (lf 3547567) (lf 133055269191766))) (node (node (lf 1140973575) (lf 16443187381) (lf 6241869853) (lf 3391835)) (node (lf 3691175955) (lf 106115557138589) (lf 136905372803273) (lf 9664503824)) (node (lf 18143888220177) (lf 113813212455051) (lf 136905641320629) (lf 11677769774)) (node (lf 1417261) (lf 14027399313) (lf 3227941) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 11745468561) (lf 1089988771796639890) (lf 3522871)) (node (lf 1187857) (lf 1515577) (lf 1712289) (lf 3539307)) (node (lf 50029725442067) (lf 1745097) (lf 7315742797) (lf 16241279000)) (node (lf 1417385) (lf 14832771277) (lf 8657936445) (lf 119859653066816))) (node (node (lf 13745036271623) (lf 1080959579624636560) (lf 14430134471) (lf 3195205)) (node (lf 5570224147) (lf 94298575369917379513745432) (lf 57731273482279) (lf 3449251)) (node (lf 88521223397517) (lf 127007486173319) (lf 1657395039200673872) (lf 11677319203)) (node (lf 127005875364007) (lf 114912858300615) (lf 8657969217) (lf 119860592590926))) (node (node (lf 11476885643) (lf 3825639475) (lf 12765570287955625000986) (lf 3178833)) (node (lf 46731190542357) (lf 172627352436762) (lf 62129454243913) (lf 3539327)) (node (lf 10551960966120767406094) (lf 1646729) (lf 16309182643) (lf 16107044899)) (node (lf 15637749897) (lf 14027448525) (lf 3178773) (lf 128657491050586))) (node (node (lf 43433863553039) (lf 31339772796951) (lf 14832853205) (lf 3244381)) (node (lf 5838921751) (lf 1581121) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 106113677893777) (lf 120410416439435) (lf 2039929) (lf 133052584837166)) (node (lf 1417387) (lf 1728595) (lf 3309863) (lf 133057014022256)))) (node (node (node (lf 4764852231) (lf 16174669993) (lf 5704933397) (lf 3440955)) (node (lf 10035389081661512728584) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3441009)) (node (lf 221195) (lf 47834058006599) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 1368103) (lf 14832738445) (lf 1711438234930479196) (lf 131954281152576))) (node (node (lf 1812062219) (lf 7717953587) (lf 1761493) (lf 3162439)) (node (lf 10134659219) (lf 106115288719529) (lf 1612345848116068390) (lf 3187075)) (node (lf 8117414157133615939732) (lf 1035945575462789254) (lf 1990771) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 3260675) (lf 131955220676686))) (node (node (lf 15944059559947) (lf 4094107701) (lf 14832853195) (lf 3293523)) (node (lf 116560313360530) (lf 4362575901) (lf 66528037642313) (lf 10939924496)) (node (lf 1288081172219478030) (lf 58829979623499) (lf 8121131123) (lf 16643981347)) (node (lf 3154468875) (lf 132505178595529) (lf 3359007) (lf 15435874405))) (node (node (lf 5301723143) (lf 1396146674501828630) (lf 121510733389981) (lf 3309923)) (node (lf 117659959222418) (lf 1441222253865304096) (lf 1630362445917470762) (lf 1335320)) (node (lf 105563922071696) (lf 1053962173398212746) (lf 1693423836756607032) (lf 113261912113206)) (node (lf 12684992653) (lf 63228026216531) (lf 3440943) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff618583110975 0x1ffe0c081870979 0xf02400c3510635 0x81a401c3c50692) (w 0x1b34341480580e6 0x201e36685de8d07 0x1adc2ff48098c52 0x203636686289017)) (q (w 0xf02407c12102b1 0x204e045881187b6 0x1ad2318c5cf0c61 0x205e31688158d6e) (w 0x1a7e35a86b70d3d 0x17ea40cc4a50991 0x13542bd45fb8d9a 0x207609087d49037))) (q (q (w 0x207e2e886cb0b55 0x1ad62e486b50afd 0x1aca410c6cd0d95 0x206c25d88238d06) (w 0x1b3430d482589aa 0x1a262e58688904f 0x20ae35c88298982 0x16ac410c8210d65)) (q (w 0x13da417c81b105b 0xe444004831839a 0x1a7241ac3c31067 0x20e636588378d9a) (w 0xf861ed83e10635 0x1aea41dc36f0635 0x173c2f446bb8b9a 0x1b5c090815b0bd3)))) (q (q (q (w 0x694102483d8b56 0x21062fd869c907f 0x1b542d54843840a 0x211e2f385cd108b) (w 0x212630086a30bc9 0x1c32425c2df0e61 0x384147484d81d2 0x2146090815a909f)) (q (w 0x81a41ac8350789 0xf941e1485383c2 0x17ac35f860690ab 0x13d2303c191048a) (w 0xef242bc34d098a 0xb8417d485986de 0x2176137857490b7 0x16b42b582e30b41))) (q (q (w 0x2186270853290bf 0x13542c0869f0a65 0x56a431c5ad0a26 0x99412748659092) (w 0x21a6413862890cf 0x20ca435c3e30a79 0x1ac431c486d8846 0x11d4189867710df)) (q (w 0x19de0db84ca88eb 0x21c617f880902b9 0x1b0a439c7490029 0x1a8c32848758ba2) (w 0x194e33d86528ca3 0x172430948778c06 0x177e43a85de8b93 0x21d609181250029))))) (q (q (q (q (w 0x188a336c6cd0cd9 0x1b1c30e46238b9a 0x19ca43dc5e110f3 0x1d3400a46238c46) (w 0x21f633686c28e9b 0xbd243fc7410029 0x18f2440c30903f2 0x17cc18988838b8a)) (q (w 0x221e1ee831a910b 0x221a444c3330779 0x1b442d5488788f2 0x222e2e586008da3) (w 0x49a446c62f0412 0xc6a093c129001e 0x223e3c9812987ae 0x1e52448c48f0f69))) (q (q (w 0x12444484893891e 0x183e366860e9123 0x15fa35dc6bb0afd 0x183c3144895902e) (w 0x185244cc281112f 0x179c140889b8b9a 0x199635b8664913b 0x2286219889f8bc6)) (q (w 0x1a92451c5c90bc5 0xa0a452c5370b9e 0x229e12185e71136 0x1b4a39ec73d0029) (w 0x22a62d586010d46 0x19a2455c5cf0c09 0x199432746bb8d76 0x22b60db82948c9f)))) (q (q (q (w 0x179a457c6c70d89 0x74c2c448b18b9a 0x186436085ec9167 0x8540ce48b58322) (w 0x55e4508156916f 0x179c10485cd0c05 0x1d263a4819c8b9b 0x17ca45cc6350625)) (q (w 0x22da2e2c1910b8a 0x63414a45f38436 0x21e430848b78312 0x22ee14182d50c23) (w 0x198c45ec6c70cdd 0x552460c457117f 0x16b43d148c39146 0xccc1e148c58b62))) (q (q (w 0x1fe41118778918f 0x1792464c5af0b5a 0x13943e448cb8ca2 0x202c30948cd8f9a) (w 0x202e2d787148c27 0x233e0c4818d0519 0x18042e585e502b9 0x2346247876a8c03)) (q (w 0xf0c1de80550121 0xef41c9831a91a7 0x99c14648d58932 0x2366450815c91af) (w 0xf5c46a48db8ed6 0x6dc46b85f291bb 0x12443b445f3919e 0x123c24587c4919f)))))) (q (q (q (q (q (w 0x237e0db84ce91af 0x1f52470c1b70425 0x1b2a471c7ed07fe 0x1b2e2d582ff101a) (w 0xffc3d042ed85da 0x20362c7858b0f2e 0x12fa472c48b0fb9 0x12443e148e789aa)) (q (w 0x23ae24787d091d3 0x5239cc7390029 0x1d1400a48b7916e 0x23b630082088e8b) (w 0xdb40f385230a1d 0x23be292853c8a47 0x1cb2478c189037d 0x19ec36a48f38226))) (q (q (w 0x5722f3c5e70dab 0x172c35048f5908e 0xe661cc852a8d43 0x1acc295c6cd0d1d) (w 0x14c434f85808d1f 0x23e619b83c291ef 0x23ee17381e105ad 0xb260cb819b0591)) (q (w 0xdf2355c6b70d55 0x23f61e183c50722 0x1f52366c6cd0d4d 0x1b0a47fc783034a) (w 0x1acc2c049018a56 0x144c26a88f69207 0x90c45d48f78b52 0xbf443482d4920b)))) (q (q (q (w 0x2426309820a920f 0x17ac485c6bf0b71 0x1aa2486c191000e 0x1b34359490f8d8e) (w 0x244e0f0820a9223 0x1a48ac29f0e15 0xcfa2dcc5bb0b72 0x1ad436445bb8692)) (q (w 0xf142dd83c08d6b 0x245e0fb81ec8b77 0x187448cc6c70bf9 0x2476159870a9237) (w 0x247e14f82a10e31 0x1de2434c86905ad 0xf7c18d492183c2 0xa406280149247))) (q (q (w 0x249e12182d8924b 0x1892494c1a50415 0x157c2d145cf8b9e 0x24ae17387288c4b) (w 0x1b0a254c18f0951 0x1354481492d904e 0x192e41b864a9207 0x20de0cf81d90425)) (q (w 0x1c2a497c2a70e11 0x90c2a54931854e 0xbf444b827e9267 0x39c461827e912f) (w 0x24de1218935854e 0x1a52354c9190d51 0x24e631086a38d46 0x140249dc24305a9))))) (q (q (q (q (w 0x24e416b493d83c2 0x1a4249fc1e10a02 0x24e427f49418d8e 0xf7c1e1493985ae) (w 0x251648e82fc9287 0x14f24a3c5cf05a5 0x2104103494989ce 0x1a4648c86909083)) (q (w 0x191248cc5110a79 0x11dc44346458d7e 0x252e0cf8280910f 0x1e5a4a6c5130b49) (w 0x8ec147494f8b1e 0x254e15387a292a3 0xcb44aac43f0635 0x542088957887a))) (q (q (w 0x122c3cb837706d6 0xddc3cb49598e82 0x256407c887f0916 0xd2c19e49599126) (w 0x12443c9433d887a 0x2576245879692b7 0xf0a4acc95912b5 0x108c419895f8056)) (q (w 0xbc4498033087a 0x2566248879312b2 0x256c019802b078a 0x258e289853492c3) (w 0xa3a343c6b70d0d 0xf124b2c8f10396 0xf7444749678666 0x10dc1de49698f26)))) (q (q (q (w 0x10244b6c96912d7 0x11e418d496f8f26 0x144196846512e3 0x6fa4b9c3c1077a) (w 0xa3c0bf81cb0116 0x21d406584990782 0x255c199847908ca 0x25cc00a80f9087a)) (q (w 0x10fc4b441bf887e 0x122c3cb896f037e 0x25644b084910f26 0x1c8a0dfc8930e82) (w 0x22ec43a895985ce 0x1e84070802f0486 0x11942c6810f12ae 0x224c0cf874108ee))) (q (q (w 0x25a44ae81bf0ef6 0xc6a4b0c3d7074a 0x7240e0496f884a 0x258444481bf0e82) (w 0xcc1df41bf9126 0x256c4b081bf0056 0x258619683bc837f 0x224c248896d0f25)) (q (w 0x10244ae496d837e 0x6fe0df889312da 0x12443c9836b12a9 0x110c4ae81bf1126) (w 0x66c11c41bf9126 0x14f40e984f492ab 0x10fc221831a92db 0xa9c149877a92e7))))))) (q (q (q (q (q (q (w 0xcd421e4975852e 0x25e6225831a92ef 0x224a4bdc9110afd 0x25f64ae836b12e6) (w 0x256a0cbc1970595 0x1a9c2a2497d92fa 0x1e6c359849d0ba2 0x12ac2af84d10afe)) (q (w 0x16a44ba858f0f3a 0xfdc3d081bf0e82 0x103c22287a30e0a 0x1a9e4ae8893087a) (w 0x14cc10284b709fd 0x172c34e85fd0d2a 0x187431085d10b8e 0xb9c28982d70c36))) (q (q (w 0x1dea2e3c1e10b52 0x163414a87a1126e 0x111438287a302c6 0x21fc44987230196) (w 0x1b4016805110ea 0x25f40df87410782 0x172e08787970d4e 0x256a2e8c47712e1)) (q (w 0xd2c35345cb8b96 0x1e5c23b84790636 0x119421b88928c37 0x25f43cb85cb0c36) (w 0x15fa2e5c48b0d4e 0x171c3b2461b8abe 0xf5c20489568d2b 0x12443cb879312d2)))) (q (q (q (w 0x172e2e588930916 0x1e72353c47912e5 0x9fa43ac79b093a 0xdac1df46118c22) (w 0x110c21f8973111e 0x2494062887f0062 0x25ca3a0c7930e82 0x1d04232888f86d6)) (q (w 0x1a9c2e584910f26 0x11941bb895a8e83 0x1e6a492c7410d4e 0xf8c199879f0d2a) (w 0x1e743c983c1078a 0x1c8c2c784910426 0x164092805700a2 0x6fc3a08925021e))) (q (q (w 0x6fc21c85ca837f 0x1a8c28041bf92ba 0x1a5625b85328b97 0x4a20dfc1bf1125) (w 0xf8c1de412987ba 0x181645286048e83 0x52449c9650529 0x90c30846ff8dfe)) (q (w 0x242c31a4611924e 0xdc31ac313000e 0x43406b80d30076 0x2432452c16f0216) (w 0xc6a485c23d0482 0x78449c492587da 0x24de18c844c924f 0xafc184495b862a))))) (q (q (q (q (w 0x2216442819092bb 0x12624b2c1f90611 0x121c3b6496986a2 0xd2c19d49718ed6) (w 0x25f61ba83bc92eb 0x25fe3b180730dc5 0x260624780e902b1 0x1782263c4c70951)) (q (w 0xfac24c49838d8e 0x20842bf498582fa 0x261e2af88218b56 0x18d24c4c8bd0d9d) (w 0xb5a4c5c35d06c6 0x44c4c0898d90f6 0x9fc451815c931f 0x16d444a82fc9147))) (q (q (w 0x26461ce8528912b 0xf24c9c51309f9 0x19ba013c027069e 0x1164407834f9306) (w 0x21bc32d466f8242 0x18d21eac3d50626 0xc02437c40107f2 0x11244bc49838566)) (q (w 0x24961f4892492f3 0x26561b0811508b1 0x265e29e81fd1321 0x1bea4ccc11302b1) (w 0x10f24cdc6d902ca 0x724109499d8666 0xf0c01588d2933f 0x16402883c09343)))) (q (q (q (w 0x16ac2f3815a80b3 0x170c31386488bcf 0x16021b4c00706d2 0x19a24d1c7010566) (w 0x269613f889b9136 0x269e218889f02b9 0x3dc450c8a102b1 0x6cc27484ca9353)) (q (w 0x26ae423815889d3 0x19a24d6c1c911e1 0x10cc36ac5ab0daa 0x26c6423880e935f) (w 0x1c024d9c6cf0b55 0x1b1c36749b581d2 0x1b3e2d586c58d8a 0x18f418949b78b3e))) (q (q (w 0x26d64da84328c7b 0x26e63b182a70e01 0x26ba334c67b0cd1 0x1b142d249af81ee) (w 0x173c36b46c58b56 0x14c24ddc5ab05b2 0x1dd426a881b0d3e 0x18cc30b49bd8ee2)) (q (w 0x16ac13f86d70c2f 0x26fe07682a70c67 0x1d924e0c2e70e3d 0xf1c29849839306) (w 0x271617386c49387 0x271e1e0802d0779 0x16aa4e4c2e705a9 0xf8c4e346d38da6)))))) (q (q (q (q (q (w 0x27360b084989397 0xcfa4e7c6170505 0xa4a4e3c3bd138e 0x23c24e8c0330062) (w 0x274e146828f005e 0x5624eac1211375 0x20e42d549d781ee 0x276615987009073)) (q (w 0x268e3b286b31345 0xa4a4edc4d50975 0xafc14649dd839e 0x2786064828e93bf) (w 0x13b44f1c1b30995 0x18e631c831289db 0x132426580330675 0x279e19b84d093cb))) (q (q (w 0x20c6264883109a1 0x187630e86c71365 0x48416c49e985ae 0x27b61b689c693d7) (w 0x13ca4f7c31b0252 0x5e437049f1839a 0x27ce1e383cd0932 0xc4a4fac12108b1)) (q (w 0x220c2fc463b8c76 0x19ec33945f98626 0x19ee07b827e8ce7 0x220e3b8882f0ee9) (w 0x115a4fbc61d05a9 0x4644c4c5ab1312 0x27ee212849893f3 0x14f24fec323075d)))) (q (q (q (w 0x1d447a49ff89ca 0x280e03a815a9403 0x1b82502c1631301 0x63c2534a0780ea) (w 0x94e0c68252894f 0x12aa0dec1890379 0x62c0f544ab831e 0x7b60c581ec83d7)) (q (w 0x9420e0c1890381 0x6341274251831a 0x219e0c68866849f 0x245a464c8c91189) (w 0x16cc40d49178316 0xcae185832a9037 0x138a1b3c30d06cd 0x12cc2b644e3895e))) (q (q (w 0x9160c282448adb 0x101228fc4b10a3d 0xc3c2034405861e 0x6ae0c081aa880f) (w 0xca20d4c1810351 0xc2c19343298616 0x12860c384a0864f 0x128a24fc187093d)) (q (w 0x122c40744a3830e 0x21862d98860901f 0x181a412c5b31049 0xc0c2f94607830a) (w 0xda618683688be7 0x21ba4c5c30d1315 0xc5446e486f861e 0x26d624789b491bb))))) (q (q (q (q (w 0x203a46dc8d111b5 0x17040034a0982d2 0x170e2e180068b83 0x1a2dec5bd000d) (w 0x174c02340078b7e 0x16fe2f58190808f 0x6422e9c5ed0321 0x17c40c845eb8bde)) (q (w 0xc4e31b83128323 0x17722d5c6d70b55 0x1b1c02345dd8d8e 0x176635b85d8808f) (w 0x18fa2f6c6bf0cf9 0x1b042de45ef8d7e 0x174e36085d28b7b 0x17aa189c6c10625))) (q (q (w 0x1ac431c45eb8d62 0x18de34d86988be3 0x197a003c69b000d 0x19e42e046398cf2) (w 0x18ee33c863a8b83 0x170a306c6270c19 0x62400a45c38c4e 0x6560ca80148313)) (q (w 0x520c7c18f0029 0x63400a418b8316 0x64e0c98014831b 0x52313c7430029) (w 0x1d7400a463f8ea2 0x19e63ac80148cbf 0x5233ec71d0029 0x1d5400a46998ec2)))) (q (q (q (w 0x5636f80148d37 0x672006c00d0339 0x4c0ce40118022 0x67618884a08027) (w 0x128a24fc311093d 0x12b40ce44a18622 0x127e256849e833b 0x215a250c4ad0941)) (q (w 0x16c442d44a3839a 0x1ade24789d68d63 0x263a337c48b0cdd 0x123c4d746bf82c6) (w 0x1b1e18e83bc8d83 0x1b5e3b4836113f9 0x1dcc26a85130a61 0xb9c4fb46df8b16))) (q (q (w 0x8ec240871f0232 0x1d0e08c89808e3b 0x1d46380817b0e3e 0xf1c24c81611346) (w 0x1b5a3aac6df09aa 0x14a23acc3c707c6 0x1d764b6852983fa 0x22c43aa87750eb2)) (q (w 0x211440f86510d42 0xc6c3bc871d0da6 0x25c42c587730eda 0x272238ec7710ed6) (w 0x112438e47558232 0xa1c433471d8636 0xc6c21f871c850f 0x1c762c584a70ab6)))))))) (q (q (q (q (q (q (q (w 0x1d662d684490ef1 0xc6c213831b0e3a 0x1c762c6831b0846 0x1d86008800d0319) (w 0x58438081211301 0xfa436f877490af 0x120c24c86df878e 0x1a8443c87550e3e)) (q (w 0x8ec24586d31366 0x219e17082fe90b7 0x1d5438f817b0eca 0x26cc2d588790c62) (w 0x216c245898f82c2 0x1c74253855b0476 0x216e3b8858b0eda 0xd6c1b083bf0ed1))) (q (q (w 0x4840ad845b00da 0x115c08c871e9347 0x268a4d7c4670906 0x12640b0844d086e) (w 0x22c433986df135e 0xc6436988450d42 0xfdc3bc858b0ee6 0x1dc43bc885b0916)) (q (w 0x1b5a36fc76d0e3a 0x215c24c83c707ae 0x1d5438f84830daf 0x26cc32888b110f2) (w 0x1dac4b886d3108a 0x1dc42ad823b088a 0x1dcc3b6871d094e 0x26ca42dc6df0b16)))) (q (q (q (w 0x224c3b149a3917a 0x2114334843101da 0x1c0400580c9019a 0x11143b58971082a) (w 0xc6436f885b07ee 0x99c17a46df8e3a 0x265c2c382290612 0x216e1f484950906)) (q (w 0x4643aa887b1301 0x12640b0817b0e3e 0x11143b5870110b6 0x1dd43bc876507d2) (w 0x8ec2d785ad0b62 0x17a4502485b8ab6 0x26bc38f86750232 0xd843b449c98906))) (q (q (w 0x234c23780e90cde 0x12640b0817b0e3e 0x1d941f489c9130a 0xcfc2d785b10eea) (w 0x1dac20a87010016 0xfdc2d68779088a 0x129c36f85a910b6 0x1dcc3b6871d0632)) (q (w 0x12243b446df8b16 0x216e1f483d71106 0x27263b6848b1105 0x137626d84dd1109) (w 0x167c2bd82e508d2 0x207c45786b30b42 0x25b4288848b1366 0x15d412a885b1392))))) (q (q (q (q (w 0x1cdc3b3876f0ef2 0x1c741c083190ee2 0x15d636f855d0eda 0x91420386390c15) (w 0x27064e085a290b7 0x22c436b84670906 0x1b4c42286c30ca2 0x11143b58971103e)) (q (w 0x1db438e87710aea 0x1b7c2ae858b0ee6 0x2c06488928aeb 0x272640f86288daf) (w 0x14024ebc8390a69 0x16b43bc49fd859e 0x116427d85a6940b 0x21e445e88af05ae))) (q (q (w 0x161424a88808b4f 0x16162d887650906 0x11bc17385a70bc1 0x1c0438f81211302) (w 0x12643b5816102f6 0x1d941f48585088a 0x15bc2d785b10eea 0x1c742c58773140a)) (q (w 0x56a2c2c5a90aba 0x16142ba471d869e 0x1dd22bac76d0dbe 0x15d22c2c3e90b5e) (w 0xdac4e345758b1a 0x193e32783b48dbf 0xed4505c8cb02b5 0x283e02a837c941b)))) (q (q (q (w 0x14f2508c3c3077a 0x1a8c3694a138a52 0x28563b987751326 0x171250bc3c70a69) (w 0x268c22c42eb85d6 0x1c7c50dc1191433 0x28761b084670902 0x4642d2887d08b1)) (q (w 0x20c250fc2e708de 0x194c24d83af063a 0x25e450ac845142a 0x144c50f871f13e6) (w 0x1da450e83610eea 0x15d418d858d0eda 0x19ba510c58b0ee6 0x1c7c380846f01d2))) (q (q (w 0x18d2511c16102f6 0xec231ac325063e 0x12641e383f3140e 0x5845118982940f) (w 0x207c3298629140e 0x1dac3808779108a 0x2874510843f12f2 0x162c3b9876906c2)) (q (w 0x281e2c6876d0636 0x1b163ba85130d89 0x169250ec23b13ed 0x11bc08c89810bbe) (w 0x5ec38f870105ce 0x285c24c45df82c2 0x5842ef8982942f 0x207c314869d142e)))))) (q (q (q (q (q (w 0x162c3b987750a26 0x177e3bc858d0eda 0x130c14b828d1371 0x8ec359855b0b02) (w 0x16343b6898f103e 0xf8c24c8a1309a6 0x1dac38087790bbe 0x10942118979084e)) (q (w 0x15d42c58a07087e 0x10fc4b845df8636 0x177e18d858d0bbe 0x265241cc8390a61) (w 0x2724180497188de 0x105606484149307 0xfac4c7c1790931 0x22243b449958906))) (q (q (w 0x16024dcc35b06c2 0x134c40bc301102e 0x3439c49c98a7a 0x133a39cc0110026) (w 0xec2503c4d3033e 0x21141b0865300ea 0xfac1eb86e10ed2 0xec250bc773078e)) (q (w 0x282e03a83cd1416 0x2212510c06d02b5 0x5843a84a2583ba 0x1dcc4dc895a8ea3) (w 0xe5c513c5750b16 0x1b1636287729453 0x119c50c8a290bbd 0x177c241871f0232)))) (q (q (q (w 0x1da41b08a149433 0x15d41e383e907ae 0x28562c587730bbe 0x289e50a8a270bbd) (w 0x1d8c16a830712a1 0x19d407080e70b9e 0x11bc17384590cde 0x5840bd871f0242)) (q (w 0x1c037815a9453 0x101c4ca865d0dc2 0x11a423780bd0e3e 0xb5422c845b03c6) (w 0x58439b876705ae 0x201c413866d0242 0xb8415982fd0c52 0x10ac3808a290eca))) (q (q (w 0x12640b08a27089a 0x14fc3bc8a19142a 0x177c18c858b0ee6 0x162c50b85de800f) (w 0x285627289968cbb 0x120c38f82e70d8a 0x236a50bc49908ce 0x1b43b5816101d2)) (q (w 0xf041de831d0e02 0xd6c1b089b90ed2 0x181a4dcca170ee6 0x100414f82a9055e) (w 0xb5422d82fd03ba 0x21e445e862905ae 0x215c2f088070242 0x1c04511876505c2))))) (q (q (q (q (w 0x5844dc84450ed6 0x1dbc003865d142e 0x15d42c587730a7e 0x144c4eb40078bbe) (w 0xabe1fb84308553 0x1db22efc1c90519 0x10f2003c0070b1a 0x122c3b6465d8826)) (q (w 0x26e619c843c90af 0x1e003858d10ad 0x1d6600387590635 0x1dd42d68a150ef1) (w 0x16142ba858b0b5e 0x169a4ebc0070eb2 0xb9c2c485e10aba 0xc1c3a8812108de))) (q (q (w 0x11140bd876b0e3e 0x1dd43bc876509ca 0x1db42d785ad0b62 0x16144eb858d0932) (w 0x15d400385a90eb2 0x115a003c58b0ee6 0x22fc218458590fa 0x169e1ff80e908ae)) (q (w 0x1ce23acc2970611 0x115a43ec2c5058e 0x1c0408a8981069e 0x16142d149d782c2) (w 0xf0a2c2c2e70232 0x285e02a8009067e 0x168c3aa854308ad 0x1b0c43c88bd1433)))) (q (q (q (w 0x464173881f1366 0x1c7c00387771447 0x150e2a185a2944f 0x1db42408467144d) (w 0x1db4245831b08ee 0x1dc2513c31b08ee 0x144c4de4a2993ca 0x8ec42749bd8abe)) (q (w 0x1d941598986909f 0x3a40b489a69457 0x28be0748430945b 0x4542f3c0750bcd) (w 0x28c60b0817b0e3e 0x10bc27e86a30ccd 0xffc1b08323093a 0x26f64de87749467))) (q (q (w 0x127440d868f1325 0x41404f468f8abe 0xc8c03a8156813f 0x28d603a8a2c82af) (w 0x28de07481631355 0x260251cc3c70931 0xe1c1b44a3b82d2 0x1c7c0898a02870f)) (q (w 0x5840be817b0dc2 0xb844ec82fc947b 0x17a451eca3d0eca 0x58440f85ab0c52) (w 0x16162378584947f 0x1b543b583ff145d 0x1ddc18d843f0e02 0x146c4424a2f800e))))))) (q (q (q (q (q (q (w 0x15e429b451b8a3a 0xc240fc82368af3 0x1acc2bc85809483 0x15e6359857b0d3a) (w 0xc22521c4ab1061 0x14644424a4585b6 0x1dc42d084db0a2e 0x134c18489e505b6)) (q (w 0xab415a857b0eca 0x1acc36182970566 0x1d9c3b7881f1042 0x1c3bb855f0e6e) (w 0x5a44d54a478ef2 0xedc232810f01d2 0xf8c37089bd1062 0x1dcc2558a4707ca))) (q (q (w 0xf1c517876d0b1e 0x1de4513841b0932 0x1dac21180070eee 0x26f618d8701087e) (w 0x5ec38f8113146d 0xacc1708894944f 0x157c5138765145f 0x1dac38089bd02c2)) (q (w 0x1ddc3bc831b087e 0x10fc46849bd800e 0x275a4dec31b137a 0x275e0bd871f08de) (w 0x288a513c0e911e9 0xb843654a2388de 0x11bc08c8a18946f 0xc6c22489bc9433)))) (q (q (q (w 0x4542378456948f 0x1b5e06686d69493 0x5e43708a350e01 0x50406080de946b) (w 0x506016843c8183 0xacc2d18a450ec9 0x26cc4c388af052e 0x2212522c4670abe)) (q (w 0x168c2d084690a3a 0xab426f830905b6 0x15e44578297056a 0x28ac4d9881f130e) (w 0x12641e383e90eea 0x1dbc2af8701148a 0x291c1c087370ece 0x1db400387770ef2))) (q (q (w 0x2916289859e9457 0x132248cc4d31231 0x3ec4dc4a4b8956 0xe341c284fc9373) (w 0x1a362e2868c949b 0x132a522c55f1489 0xc02527c4d1069a 0x32c1474a518c52)) (q (w 0x2956492849894a7 0x152422b82cd0b45 0x26cc35588bd115e 0x295252bc4670da2) (w 0x28fe3bc8319147e 0x2706233847b1381 0xfb452cc3551425 0xfb62c78a3f137a))))) (q (q (q (q (w 0xb9c38f89f30a69 0xfb43ba85130b42 0x22bc3bc87770abe 0x1dcc36986a11366) (w 0x22bc4e083ed8b1e 0x1de43bb855f1366 0x28ac52b8968937b 0xffc2c2871f146a)) (q (w 0x1ddc2af89bd0eda 0x28f22c2c76b0ef2 0x1ac24dec77902c2 0x16342c249c18562) (w 0x28d62c5858493e7 0xc5c492831514b1 0x28f651a8585000e 0xd8428989fd08b1))) (q (q (w 0x1db451a87730d8a 0x26cc4a088bd13e6 0x25a2362ca3d0eea 0x17a44de86c508ce) (w 0x161400385ab0c62 0x1b16191842e8b0b 0xbea4dec9d9130d 0x15ac2b4851b0562)) (q (w 0x2952158c5a50b46 0x26f43b249d9887e 0x1a4f9c7790eee 0x16144f989fd8886) (w 0x28d617082fc93e7 0x28f618a84e71425 0x152611d83f70a91 0xfb43b68a311455)))) (q (q (q (w 0x291c4f989850dc2 0x11e424a8a2a87db 0x15121f6ca4707da 0x110c1f649f3893e) (w 0xfb62c289fd0b0a 0x27e22c2c11508ad 0x1ec0af49f987fe 0x11fc23e831a93fb)) (q (w 0x132401981bc88fb 0x994129447f8996 0xc6a515c2950526 0x1322220c4470882) (w 0xd2c4f24a3189d6 0xe5c4004a3f8992 0x148429e4397884a 0x19262e186489003))) (q (q (w 0x295e36886ab0a89 0x22e42dc811f13f9 0xc9418f83fb0806 0x1dbc07489b50862) (w 0x1c041c087370ece 0x25e442286691162 0x1ddc1f684450ed6 0xc5c18c8a4687f7)) (q (w 0x1d9e09084568e6f 0x1b123b7c03112e9 0x249440046c587fe 0x27f636a86c49003) (w 0x56252dc3511479 0x7ec0a24a5d81ce 0xfec225800694bf 0xb9c50c43ed87da)))))) (q (q (q (q (q (w 0x28660a3845687f7 0x271a530c3330991 0x12ea531c3bd0696 0x3e44ce4a65893a) (w 0x29a6189864094cf 0xc22535c0f702b9 0x1ab42b64a6d8582 0xe4c4b746ad8c76)) (q (w 0x29be26984ce92df 0xaba503ca070b01 0x17a440742af81c2 0x20461b6881094e3) (w 0x133a539c3950a79 0x252e18e82971296 0x248a53ac36d0779 0xf7c4b043d987b2))) (q (q (w 0x258618a89ec9247 0xccc4448a0f0785 0x281e503828093db 0x2842507c0f7101d) (w 0x29e618a8a77865a 0x284a294c3950a51 0x14a44b64a7394e6 0x29ee1ad83c48a53)) (q (w 0x284a416c82d0b01 0xdac25d8a7d89a6 0x29fe1e183c1063a 0x10f4540c3bb08c9) (w 0x2a1619b83c49507 0x2a1e1708243112d 0x279a544c1e30a05 0xd5441849e78376)))) (q (q (q (w 0xcbc5184a8b8992 0x28860878a209463 0x10c2546c1c90379 0xffc2174a8f87fe) (w 0x2a4e513876a9523 0x2a2c3bb855f1105 0xef43bc858b0a16 0xfb43b487370252)) (q (w 0x2a4c0b587650466 0x1c0450883c300da 0x25e44b9847b0696 0x4a44ca8499148e) (w 0x5e41f687690e6e 0x22562af8894952b 0x157c19989c91105 0x1c043bc844d0566))) (q (q (w 0x291c1ca80070eee 0x4a41e083c30696 0x2a5e1f687690e6e 0x11143b586d51369) (w 0x4a41e1831d152e 0x1b561f687690e6e 0x269e07483ff134d 0x1dac22289bd0ef1)) (q (w 0x110c54949b5934e 0x26d44dec777000e 0x1c043b686d500da 0x3a418e88da936b) (w 0x11141b5876b077a 0xb8444a4a9792f2 0x1de454dc2b31533 0x5ec3b28161152e))))) (q (q (q (q (w 0x1cdc09484990e02 0x26d436a806d137a 0x5840bd87650e02 0x1da439b81290932) (w 0x207c48146d587da 0x25cc54987009207 0x291c1a583c300da 0x1cdc09486d50906)) (q (w 0x1c040b483ed0ed2 0x1db236aca950dc2 0x1c7e36a871f1446 0x28824dac62305ad) (w 0x58421b8465108e 0xdac24c83bd0782 0x1cdc094897308f2 0xef24dec3ed0ed2))) (q (q (w 0x291c1a5845f88be 0x1da439b812908f2 0x2a5a510c71f07da 0xdac38083c100da) (w 0x1da439b812912f2 0x1132511c16107da 0x292a54ac737062a 0xd541a583bd06ea)) (q (w 0x157c4418a95148e 0x288424c8a230ef2 0xfb43b487370252 0x220e38f89bd0a7e) (w 0xd541a5897d1425 0x25f639b8129148e 0x12640b08a970e01 0xdac1e0806d08f2)))) (q (q (q (w 0x25f418a844d1443 0x1cdc09489bd1106 0x1c7e38f83ed0ed2 0x117a441c0e111e9) (w 0x1b4549445f865e 0xd2c0b087010786 0x4a424284990886 0x1b541f687690e6e)) (q (w 0x1c7c3bb8007062a 0xfb638f87770b1a 0xa3236ac34b1421 0x26bc24c471f8476) (w 0x198c2f488bd0ea2 0x1dac1ff86c50cd6 0x1ddc3b88979088a 0x1d9427784e50aea))) (q (q (w 0x1dd42d687790b62 0x1da43b683ed0b5e 0x12ac5198a2889df 0x20043b587770ee6) (w 0x25e422284490ade 0x21f439c85890896 0x14f42888229045e 0x1dd43b4876d09de)) (q (w 0x1d942d687790b5e 0x2492277c3ed0b62 0x16b43bc85758892 0xfb42d7877509de) (w 0x1cde07388a289df 0x14f238ec71d12e1 0x1d9239cc31b073a 0x1dac1ff85b113ae))))))))) (q (q (q (q (q (q (q (q (w 0x112c0038777088a 0x1d461f685ad0ef2 0x1dce1ce89ff14c5 0x11143a884990726) (w 0x16b43bc876d12f2 0xfb42d7877507c6 0x139426444ef89de 0xc7419187710ea3)) (q (w 0x58403a80e911b6 0x1c0452a84ab0dc2 0x11e44c2876b0b1e 0x25e42228449000e) (w 0x1dd43bc87650896 0x1da42d785ad0b62 0x25e2370c4ef07da 0x13be37084ef1442))) (q (q (w 0x13bc380c3d712f1 0xfb61f68a050dc2 0x15ca277c04900cd 0x1da62c486e1884e) (w 0x16923b8c2710b11 0x15a428d487d85ce 0xacc3c748a38ad6 0x137c270851a91b7)) (q (w 0x26be04683c092fb 0x26f608d811f0b85 0xb84434c86910cd 0x120c240831a93af) (w 0x204e1b68812940b 0x288600980110e79 0x288e01582111519 0x1c0a510c00d1441)))) (q (q (q (w 0x2341e24a2981d2 0x267c0e082129467 0x2a441ff88c0933f 0x291e48b82129183) (w 0x25e246cc0e911b1 0x132a546c4491002 0x108c20a41af835e 0xc8c32786c4882b)) (q (w 0x116c45f842e8c9f 0x2a4e1f28498917f 0x9a54ac2ef0611 0x2882013c0ad03a2) (w 0x205a54bc2f105de 0x208c25f481789aa 0x7340e048238b02 0x4fc0ff80688383))) (q (q (w 0x46447d41ff827a 0x1ad614b86b4953b 0x2a7e08a848b02b5 0x249a550c19f0425) (w 0x24b44a6492785ce 0x822496c2e711f6 0x29642944aa3833e 0xe5c0288464954b)) (q (w 0x2a9e1bb83bd078a 0xef2554c2430a8d 0x22ac5514aab87be 0x13442c784aa955b) (w 0x2ac6121827e955f 0x244640d89110a89 0x2102302c6050411 0x225a420c96303c2))))) (q (q (q (q (w 0xc0244bc5a9053e 0x31c0c648999132 0x21b643683c29567 0xcf255ac5190b41) (w 0x7c44864ab78822 0x2aee0db82929573 0x2af60c581890425 0x6f244cc29f1131)) (q (w 0x6f626484d1039a 0xbfa0e6c91b05ad 0x25da0b9c2df02e6 0x246c1694abf8846) (w 0x1a44280491b840e 0x24a430982828d23 0xccc2684613834a 0x72c129828e9583))) (q (q (w 0x2b0e51588f10332 0x143a2a2c49d0a89 0xc9a562c58b0952 0x812534c30b14d2) (w 0x90c13e4ac79156 0x259c436899c9593 0x10dc41a486d8666 0x12b44864acb8846)) (q (w 0x19241b34acd8622 0x2b0c0158a2a8c93 0xac01684d0959f 0xc541a88a7695a3) (w 0x2b4e0cf871e94ef 0x22ac2e7820505a6 0x2b5e25584d095ab 0xf0a198c3311285)))) (q (q (q (w 0xd361ef8a13069a 0xb4a1efc4e50995 0x12624a1c23d05c6 0x19641e94a1392de) (w 0x1c0424c4ad98626 0x2b7628985a095b7 0x243256fc34b067d 0x4ca030c05f00c2)) (q (w 0x151a08bc11701a6 0x1cc3744ae1893a 0x233c1f64ae38102 0x2b9e222889095cb) (w 0x14da574c3230765 0x22a41054aeb879a 0x2bbe04088f495db 0x1c92578c0f70861))) (q (q (w 0x44c3984af38226 0x14c62d7853095eb 0xb844a3c9470b55 0x2be6040879295ef) (w 0x2bee37b82210f41 0x2bf6008800d0cbd 0x2bfe10d82150019 0x2c0610d82150ec1)) (q (w 0x34008801310fd 0x2c161b087969607 0x134219dca4f0675 0xc8c3ca4b07894a) (w 0x79c5234b098f36 0xd8450f4b0b8426 0x2c3e1aa84f4961b 0x2292588c2650529)))))) (q (q (q (q (q (w 0x1a040ce40eb81d6 0xd841d748a58b8a 0x243601b890c9627 0x120c24c839b0289) (w 0x2c5e0da8294962b 0x1f0258cc1b50425 0x157c3f94b1b8abe 0x2c7e2af87da963b)) (q (w 0x1212590c49d0f0d 0xd744374b23884a 0xc5c242435d86c6 0xc6a592c969062a) (w 0x27c21f7c3eb07de 0x1b844f8c58906aa 0x2ca626a8532964f 0x1162595c43d1121))) (q (q (w 0x144c41c4b2d86c2 0xd5427b48398b5e 0x2cc62c381d5165f 0x2062599c1e109fd) (w 0xf0240cc3550696 0x22c1e04b3586ea 0xb041464b3787ca 0x127441486d29673)) (q (w 0xd4e1a984f69053 0x119259dc2690519 0x62259ec47906e2 0x31c1294b3f8022) (w 0x2b8a5a0c293051a 0xd325a1c3e307e6 0xdf4401434d862a 0x58c52e4b45862a)))) (q (q (q (w 0x1dce4b7877294bb 0x2d1e11782291441 0x28825a4c1130e41 0x1c0a510c227045a) (w 0x10fc0944b4b82d2 0x9ca5a7c499169b 0x3445a8c23b0aba 0x22bc09982d50b46)) (q (w 0x2d4e17385dd10f2 0x1052514ca290f01 0x16c44334b558872 0x27d624589f490cf) (w 0x1d824b1c5af12c5 0x16b431247618026 0x25362d7894c8c4b 0x2a3a578c48f15e1))) (q (q (w 0x3ec58b4a8f890e 0x29262458a48962f 0x25c2501c4911405 0x122c42849718912) (w 0x1b1624486c490a3 0x29aa3a1c1630e85 0x61c5664a6b891e 0x2d5e2d98b28959b)) (q (w 0x169a46ec31911b9 0x12cc35645a7890e 0x27f624489fc8d5b 0x20ba496c5af1259) (w 0x16b44c3482f8b66 0x1b7e18a86de930f 0x28b2505c4911415 0x12c428d4a2d891e))))) (q (q (q (q (w 0x22fe24388be8a37 0x228a4bec4af12f9 0x122c4d348a38962 0x137625784dc934f) (w 0x55a46cc48f11b1 0x40c04f4157891a 0x40e2d98578813f 0x4022bcc5b51391)) (q (w 0x2a4207fc0ff0016 0x16cc5224101890e 0x275e2d889d69393 0x193a460c4871181) (w 0x16c451b464f891a 0x29162d88af6946f 0x210240bc5b7102d 0xa40a048418b5e))) (q (q (w 0x2a460da8a2a8283 0x40435dc55f0d75 0xb143b8830895ef 0x145628a888496b3) (w 0x70601984c50381 0xa3a250c6810941 0x2c478488584ce 0x99c5adcb4104a6)) (q (w 0x2d7e014829296bb 0x27c25b0c58d0f2d 0x7940c94b63836e 0x64e124824d1606) (w 0xa4a0f2cb45067d 0x14342554b4596c6 0x132c52784f696cb 0x134c18e88de949f)))) (q (q (q (w 0x174c30c82b696cf 0x7ae0fb81ea856f 0x2d02271c68d09c5 0x13942c445d38392) (w 0x1a36123828c8c33 0x2da62c48269051d 0x1fea5b5c58f0fb9 0x2af25b6c7ed09aa)) (q (w 0x2bfc0088abd8026 0x18fa5b7c2150436 0x85457f80110026 0x2dc615d8aff8436) (w 0x4c34c4b738f36 0xb045bac00d0022 0x2dde0e782150576 0x116a19dc33b09a1))) (q (q (w 0x157c3e74b7986c2 0x2df61b0850296f7 0x25ca1acc3590079 0x11bc2d34b7f8906) (w 0xf461e8851a9703 0x4c34c855f15f9 0x63a5c1c00d0022 0x2e1600680110026)) (q (w 0x6225c3c1b7149d 0x2e2e0088b898026 0x2e3637b83cd0f81 0x1f725c7c55f0fed) (w 0x1f6a5c8c73508de 0x1e3a5c9c73308de 0x125c5314b958abe 0x2e6626a857c972f))))))) (q (q (q (q (q (q (w 0xf0a542c08f1509 0x3540304b9b8066 0x35609a813301a6 0x3f25cec44501f9) (w 0xac5af4b9f8876 0x2e8607c828e96bf 0x18925d1c1b70519 0x2e125d2c5ad0d9e)) (q (w 0x1c2a5d3c2bd0586 0x117c18d4ba9891e 0x2ea222fc47708f2 0x16425d4c47912e6) (w 0x122c3864bab8a7e 0x1c225d4cba9175b 0x223417d4baf8922 0x4400986fe9763))) (q (q (w 0x3434d46ff801a 0x20f25d9c0130022 0x340c5483d80ea 0x343a24bb58026) (w 0x1dfa5dbc0130022 0x1ef25dcc7bb034a 0x44c3944bbb8782 0x2efe0ad8851177b)) (q (w 0x1a444294bc18b9a 0x139423f469183c2 0x151c35482049787 0x2f1645588528d53) (w 0x2f1e2a386ab0bc5 0xb540f081130e5d 0x2ef25e4c87905a6 0x39c13f4bbd8242)))) (q (q (q (w 0x2f3603b87c09797 0x2f3e07b80e70e15 0x1a25e8c1e10f11 0x1a60a2813f0096) (w 0x28a25e9c4910765 0x21244284a29979e 0x4400a4bd5840e 0x4c006863e97af)) (q (w 0x4c57e4bd98022 0x2f6e153871695fb 0x21de10388770761 0x7845eec0730de5) (w 0x2d765ae89d297bf 0x8ec4e94be18612 0x5840398bd497c7 0x2b1e56385aa97ab))) (q (q (w 0x28325f2c07310a5 0x16bc3694a0d8922 0x2fa607b828097cf 0xd25f5c11314b9) (w 0x5ac17e4035863a 0x9840c84bed853e 0x23b25f7c4b30386 0x12dc5644bf18102)) (q (w 0x16ac35986170afa 0x1834357457d903e 0x97612e82450ada 0x214c3c481a50fd1) (w 0x1ac43ce456d8412 0x16dc2da87f88c1b 0x2fce2898b328d5f 0x260a5fac16b0e21))))) (q (q (q (q (w 0x66c0cb49838542 0x16bc1e682a8832f 0x26d64da845897ef 0x56a5fcc19f149d) (w 0x2ff60908bfb80e6 0x2d02174c2e905d5 0x19fc0ce42eb8a7e 0x157c2b588a497ff)) (q (w 0x81c00e81aa9803 0xa6c2e241ab840a 0x5ac385429b854a 0x1f3c5bd8aa89807) (w 0x301604488f89553 0xcea603c6a309fd 0x23c5234ad195a2 0x302e1bb83c09813))) (q (q (w 0x2fb43854c0d810a 0x47c2dc4c0f8c52 0x304e51489aa9823 0x16c43c0881f181d) (w 0x44c3934c1585c2 0x144c6038be6982f 0x13fc48085a09833 0x2ac40a782d49203)) (q (w 0x22441ba88d6829f 0x306e211844c86eb 0x18cc314814705f9 0x1f3a60ec81f13ee) (w 0x209c0a74895912a 0x307460782430c1e 0x90c3ca82e10b62 0x53e48a87810f9e)))) (q (q (q (w 0x1e542c688d71829 0x24562c787c48c1f 0x27da0a7c60f029d 0x183e3e288d70242) (w 0x53e3ca814f0f01 0x303e2d284fb08b1 0x1b7a60ac2f10e91 0x16bc6094c1d87ae)) (q (w 0x304e09082230f9a 0x163446b858d0f8a 0x235c6094c1f829e 0xbbc60a4c138f8a) (w 0x30860bd8308982b 0x11ec184826d027d 0x44c3938c1502f6 0x16243e84c23821e))) (q (q (w 0x134c14b82a70aba 0x1b0c2998ab10b42 0x187c41386a10b92 0x28a461182d50c42) (w 0x1d242d785130e16 0x88c10d82150f9a 0x1f2c3e787810486 0x9b41eb80688c3f)) (q (w 0x26ac18484991122 0x16bc611817b08f6 0x88410a87cd0e92 0x1c9c16d82230436) (w 0x163c30f8a2905ce 0x187e0a78c1f1826 0x304e37581690e15 0x187e0a7861f0442)))))) (q (q (q (q (q (w 0x16e260fc6a117cd 0x163446b4c2381e6 0x4842c687c4984b 0x1c9c0b1870a984f) (w 0x30ae2248a549853 0x27da616c4290289 0x16cc5cc4c2f8486 0x30c60f082049733)) (q (w 0x30ce08d82411375 0xa0a618c1a11861 0x2b3261ac20b029a 0xb9461a81a30342) (w 0x30cc4dd82d3023e 0x173c30b88ab1286 0x163c3074c338b56 0x3bc0798acc8c1f))) (q (q (w 0x6942be8283054a 0xa9612185ab0c2e 0xa6c2e281a11591 0xb8c152849f0d02) (w 0x1d1c3e384f90c1e 0x76c0ef85ab0c2e 0x57a14dc2431866 0x304213dc20b04f6)) (q (w 0x162c3e542a58236 0xa942df42e383c2 0x30d417281a30342 0x22ac4dd82d31286) (w 0x15f62d585cf0c2e 0xb5c43c8c251365 0x17163e885ad184e 0x1e403e8c311215)))) (q (q (q (w 0x22ac2c587cb04f6 0x21142d589bb1162 0x1e043a387c70f4e 0x16b4613861f0ed6) (w 0x9ee2e282e50fa2 0x1cc564c8410f95 0xf943e686eb0b1e 0x11ec24c83c707c6)) (q (w 0x5ec13d889111ae 0x1dac2e282e70e4e 0x308a13dc14f0c3e 0xb8c13d45c581de) (w 0x1baa13dc61f0ed6 0x1f3410380730466 0x21e444589b30b5e 0x28a40af4acd8c42))) (q (q (w 0x81c30188b11823 0x30c64ca89789847 0x1c9c61180730dd6 0x309c56682d705ce) (w 0x308e23c8978959b 0x2b6a619c17d15b6 0x73256dc17b08f6 0x1cc393820705ce)) (q (w 0x235c61986eb15b6 0x2b366138acd1122 0x1ed4375881112f1 0x2046036808100e6) (w 0x1dac13d82e31599 0x246a13dc61f029e 0x163c56442e38486 0x12641e383e30f9a))))) (q (q (q (q (w 0xb9c393817b08f6 0x24c430842e385c6 0x235c171815302a2 0x1e9c2d6857d1122) (w 0x1f3c12187470f8e 0x1884445820682a7 0x5ec23d8c2a85c7 0x48408987c50e4e)) (q (w 0x5f450983c08c23 0x2d0c3da86eb069a 0x1b404080731022 0x1f3430882d905c6) (w 0x246a171c7810486 0x1c9c37582e700e6 0x224446b8adb1866 0x1f4417185af0afa))) (q (q (w 0x1d1c3e387a702a6 0x54e3c087cf0486 0x1b4414d86ab1551 0xa6e5bd85ad0f9e) (w 0xa6c171c58f11ad 0x183c1678c108537 0x1f3c12188451162 0x1d64558460f8f02)) (q (w 0x1c9c0bd87811452 0x172416a82db05ce 0x30442f085e310f2 0x183c2d787cd0c22) (w 0x1f4440887cf0486 0x7843e587810536 0x1f2c171876b02a6 0x1dac13d815303c2)))) (q (q (q (w 0xc220a7c14f0c3e 0x7844a34153858a 0xa6e241897884f7 0x158c2a3460f8932) (w 0x184633f8191093e 0x187e03e80790b81 0x263a310c3f30931 0x5f4549467f87e6)) (q (w 0x204642482068f03 0x3062424c1e105a5 0x9a4593491b893a 0x213c16a493193e2) (w 0x251e24e854a909f 0x25224f1c1d513c5 0x247444a43f187e2 0x207c3148944912b))) (q (q (w 0x24763ca82e10b62 0x2526133826b0519 0x235a48ec91d0fa1 0x245648e8915089e) (w 0x293428c84dd0af5 0x18942d0841d047e 0x22bc40a854515c2 0x18ac316852b0d9a)) (q (w 0x2dec4a2849d0c52 0x1f2c46b858d0f9e 0x1d1c3d387c9122a 0x1f443ca82e10b62) (w 0x134c2bd452b923a 0x16345bd84ab0cee 0x18b440a82e311ae 0x1dac48e852b10ce)))))))) (q (q (q (q (q (q (q (w 0x1f443ca85b1029e 0x309c0f089d68a57 0x247623d898e922b 0x1e542c589150f95) (w 0xb8444a452b8a56 0x14ae3e8852b0f2a 0xb8c44aca370f29 0x2456040885085c7)) (q (w 0x183a4a2c4e51519 0x219a4c7c3e502f2 0x30744bc4a4d8c52 0x233428985329553) (w 0x2aa425a867709a6 0x1e542d8862f0d42 0x53c2c684ab0f96 0x1e5444888d710ce))) (q (q (w 0x14ae295889505c6 0x209c16b815110a5 0x78417086290bf6 0x14ac3b588670f96) (w 0x5463ca82e3112a 0x24f2171c5b51651 0x6b45a0452b86c2 0x54460187948c5f)) (q (w 0x1204492860e82a3 0x7840e688528ed7 0xafc1138748839b 0x22560a781510576) (w 0x2254184822d1829 0x88c4e9489582a2 0x24f616084e5119b 0x133a564c55f0e65)))) (q (q (q (w 0xc3c21a4acd863a 0x1cc4384adb8616 0x300e047821290e3 0x2922608c0730db5) (w 0x236c3814c2787fe 0x254c38248db923e 0x67c566491f923e 0x3a4040815c92a7)) (q (w 0x2ed60088bb4959b 0xa321b4c38506d1 0x119c0a143858312 0x1cc408a87d89867) (w 0x2ab65568292986b 0x2ab261bc5e9153d 0x2ab647a85ab01c2 0x30e63db81190e49))) (q (q (w 0x15ea61dc1b31681 0x1e0a61ec4b3095e 0x2f5a61fc7c501ee 0x1d125ebc00d0026) (w 0xe12620c1250246 0x24843fa4385831a 0xc2c1868a0c9243 0x1ab61a386ac9887)) (q (w 0x14da2dac5b51305 0x2424141498392fa 0x31162db86ca9213 0x63a569cad30411) (w 0x1302623c4a70376 0x144c3df4c498646 0x4c33e4c4b8f7a 0x19e233ec011001a))))) (q (q (q (q (w 0x3136008800d0026 0x162215cc8b50571 0x7844ea48b58ade 0x7844f549d58476) (w 0xffc50c8a8e93d7 0x313e0fb8bb49433 0x56a628c0810f79 0x30dc33a4c538226)) (q (w 0xd8408a8a0a986f 0x31565fe86f29417 0x1cd462bc11311f5 0x316e42987bc98b3) (w 0x25c262ec1e10fe1 0x66c11b4971986e 0x44c5014c5f8332 0x315662a87d698c3))) (q (q (w 0x168c058841f04b9 0x4cc3aa8a4907f6 0x177443c88bd115e 0x1cc0b28a9f0bc2) (w 0x1cc47a40b185ce 0xaec5ba425d8dd6 0xc24113822d18c7 0x44006874c98cb)) (q (w 0x44c4d54c678026 0x31ae57989aa98d3 0x23d2636c1210fb9 0x2bcc4c04c6f95c6) (w 0x1cc0ae4c718e12 0x1cc36c4c7381d2 0x1baa63ac15b1302 0x3a43894bfb97f6)))) (q (q (q (w 0x31e64c38afc98ef 0x2cb263dc9491681 0x3f263ec15b069e 0x274c146828f0376) (w 0xbc41778afc98ff 0xbc41778c669903 0x31ae5778c6a9907 0xcf2642c32311b1)) (q (w 0x321e149843d0066 0x5740ac808115e5 0x22560bb88949913 0x3e4553818f1515) (w 0x2a9e4dc899d0666 0x2cfa337c35b0cdd 0x89c0bb830905de 0x29dc2a98830967f))) (q (q (w 0x29de2c5899d0666 0x56403981210dd9 0x153c4f84c8b82ba 0x3e407d818e93e3) (w 0x323e0428966991b 0x1fd263ccc7916e9 0xd6c2324c5998b2 0x324e09284649923)) (q (w 0x32561608b690ed1 0x2a2a64bc9870fed 0x206c3964c998666 0x246c3fc4c9b9592) (w 0x1fec3f787f51242 0x2b3c5cd8ac29237 0x66461d4b9b9456 0x325e64b87f89877)))))) (q (q (q (q (q (w 0x224a64ec2bf1875 0x2e2264fc761001a 0x1eda5c4c011001a 0x5640408ca18242) (w 0xccc41a4ca382ba 0x211e4238bbe994b 0x2b020bbc177027d 0x103c5534ca79342)) (q (w 0xc421d8974954f 0x32a62a7858892eb 0x3064563849b17f1 0x260c29a4bf983c2) (w 0x1f7408980b09307 0x3162058c6f90e6a 0x21e447d461d8c3a 0x2c9e5938b409957))) (q (q (w 0x1c32656c26713a5 0xcc4784caf8b1e 0x2d6e5ad89d29963 0x32ce02680570275) (w 0x1bd4594c5131651 0x9ec3794cb58de6 0x32e61248760996f 0x1fa265dc20113a6)) (q (w 0x9ec3fa4cbd84f6 0x1fc45c78ae0997f 0x144c58e4cc18fee 0x1fa42af8adc963b) (w 0x1ca256ec7eb0fda 0xb62661c999101e 0x7840a680e112a2 0x2ab24a8cbbf1986)))) (q (q (q (w 0x74c2654cc580e6 0x21941034cc78366 0x332656a85aa90cb 0x331a665c3790709) (w 0x6cc4ef8ccd8aaa 0x188c3aa41b39482 0x33462e98a40999f 0x1ca4397852b0e49)) (q (w 0x334e2ab82948a57 0x18fc34c89030cf1 0x1fec1fd87dc8c7f 0x1dc3e14cd58e6a) (w 0x2f3437b4cd78df2 0x75e0eb8358979b 0x5421acc18117dd 0x12345744895912a))) (q (q (w 0x2c4e2448b1295d3 0x2da25f7c5b715d5 0x12445f84b69857a 0x33662db830097e3) (w 0x221249ec4f11279 0x12bc271488584d6 0x30060c38c0089c7 0x26a2246c48d1599)) (q (w 0x5b443849a9891e 0x282e0b28a0a90e3 0x2bba485c1851215 0xb043b44acd8922) (w 0x179e24885e695df 0x260a243c4871431 0x2cd453f49838b5a 0x3560b780d49433))))) (q (q (q (q (w 0x2cb2158c5b70561 0x12cc6004a7f8912 0x2ff62458bfc965b 0xaa257bc5ad15ed) (w 0x122441e42a98b5e 0x20f624589d48913 0x27563fc8cc10fd5 0x30063fc8b8f0afd)) (q (w 0x15ac2b482b507a1 0x15ec2c085330a6e 0x1c5463986f487a3 0x289e0398a2698e7) (w 0x31d408986db0df6 0x27263ac5ab0bd2 0x38c15682b500c2 0x261c2ea810501ca))) (q (q (w 0x1bac039881f04ba 0x1f1c3d387270f9e 0x18663a870b0e8e 0x1be438c8a270fa1) (w 0x1c42030c061013b 0x23cc3ea872d1702 0x22c40898bfa820b 0x31d412ec727108a)) (q (w 0x289e2c78cd48f8f 0x31d25c0c0e91331 0x9740be817b02c2 0x9760be817b02c2) (w 0x7325fdc2e70399 0x30ec5204c7580e6 0x336e4fd844c9983 0x214a66ec95b07ea)))) (q (q (q (w 0x1fcc5f38cdf9116 0x317c2e94ce18fee 0x174e100825d1482 0x2e92671c3fb0fb1) (w 0x339e1738ce588de 0x1f1460a8ce50e4d 0x260a672c2db0fa2 0x2f9c15486a10f5a)) (q (w 0x1f745c889f899d3 0x2e0c4108b7493f3 0x27e64fc873499d7 0x272676c4771249) (w 0x27637c871902d2 0x2a3a240c4811859 0x5a43864c2d81d2 0x1d0c3994cef8dda))) (q (q (w 0x1b6a678c7170f9e 0x11bc37d8cf382d2 0x1846778cf1174a 0x18642288b1013a) (w 0x1cc67ac165153d 0x33de37b87db0e66 0x2ff267cc0e91411 0x1c2c37587c502d2)) (q (w 0x1bdc67c87da8e17 0x27438589870e2e 0xafc15d8ceb044e 0x22c412e8309052e) (w 0x804668470b908a 0xa5c15f8cea99a3 0xbbc1788cd119f3 0x1c2c16d825d00c2))))))) (q (q (q (q (q (q (w 0x1c6c4c5872480c3 0x116c05a8023068a 0x2a3c080846f13ee 0x146a011c12107fe) (w 0x1f643d4874b09be 0x71c226841b0046 0xf9461e857b0b42 0x336c4c38ba50abe)) (q (w 0x1acc17a8b2504aa 0x1b44332881f0d86 0x8e16d89b3117a 0xbbc6418c2d0dfd) (w 0x8e36886650046 0x8a080c297130d 0xbc45ba4023844e 0x339401189f905de))) (q (q (w 0x1f6c6408cf08047 0x1c2c030822d0046 0x8e12e88451162 0x1cc2030c1210399) (w 0x89c63c451b82c6 0x8b418482970576 0x27408085d28e17 0x137c3138474813b)) (q (w 0x340088013025a 0x11d22e9c2f5189a 0x3a456d8c8902c6 0x1c1c37e897c8c4f) (w 0xe3425884df0c4e 0xecc18f86268e97 0x1d2c3df87150102 0x1f321d9c38d0962)))) (q (q (q (w 0xecc3a387a71306 0x106c2e9825505de 0x1e041e3844d0af6 0x12c41c6849912d2) (w 0x157c5d285a108ce 0x207c36186b30d3a 0x1b4c32886d10cca 0x7e416d88451162)) (q (w 0x8b4011844f0e16 0x26621d9c25d013a 0xbbc5ba441b82c6 0x1cd4313c2270ba7) (w 0x3194074841b0e8f 0x8b41d987d10e32 0x2114458825d013a 0x1c2c52f8068813b))) (q (q (w 0x33e461d8afc8767 0x2db41d982ef05e2 0xf1c22681030852 0x1ccc23d849912d2) (w 0x1fdc4ad80e90836 0x27438b87cf0ff6 0x22c440f802304ba 0xaec63c4023908a)) (q (w 0xc24114809d852e 0x58c67943b3845e 0x1d2e3e3870b9336 0x2d0c429858f1765) (w 0x2bf23e3c47b0932 0x3a43e38c83151e 0x1d2c60a82ef0dfe 0x8cc0fc825d045e))))) (q (q (q (q (w 0x222c36886650046 0x97401183b30da6 0x6640e98aee8047 0x340098b3e8767) (w 0x2b23a5c2f51682 0x26141cf88dd012a 0x31fc007897907de 0xb04224858903ae)) (q (w 0x274c2c481bb098a 0x1d2c13382711292 0x29b40fc82011482 0x8c12e82c10766) (w 0x9c449e8588812b 0x2d6a0ebc2c104ce 0x2540eb8aef09ca 0x8c1608a6d0766))) (q (q (w 0x31ca011c25d0402 0x25637a871502d2 0x17e21cfc25d12b9 0x14040d583830622) (w 0x144c0f0896317e6 0x6ac2c58bb28357 0x138426a84df0ad2 0x1a8444586a3095e)) (q (w 0x31345f3882d1042 0xa5c011827516ea 0x1b5466d45f98576 0x137c2b481aa8dab) (w 0x208461e84e109aa 0x207c359869d105a 0x1b4c44589b31282 0x144c34a8bf28357)))) (q (q (q (w 0x78456381ab0fde 0x26cc4a0881f0d3a 0x1fd448187e88d2b 0x144c5ab46958d2a) (w 0x217c25688a48f8f 0x217e2898bf310c2 0x6444c183cf0c75 0x15ac2b484e109be)) (q (w 0x1eb43f0857f105a 0x2fe43fa86f30ea6 0x1acc34e82750d2a 0x2543e64695903e) (w 0x25642288b10d2a 0x25234ac3cd15d1 0x17e40f782270b16 0xe7c12e8309052e))) (q (q (w 0x256c36a40958046 0x1b561e688408bf3 0x1d842ad82af0529 0x2b1c2ae8665033e) (w 0x2ecc0f088210da2 0x8a45ba8b850e92 0x162c18482970576 0x8c12e839f012a)) (q (w 0x1a7435983d0812b 0x207c3a987ad0e26 0x32fc65e84d504f6 0x277c11d822d196e) (w 0x333404a82db0392 0x97601181c913be 0x8ec12e827b0fe1 0x25416d81c913be)))))) (q (q (q (q (q (w 0xf1c1d48bba84bb 0x168c1ad856919d2 0x1b4237811908b2 0x67c2c682090fae) (w 0x95417789490e5e 0x60c49081e11766 0x1b0c45e888b15aa 0x207c4d986d30b56)) (q (w 0x804181825d05b6 0x976011809503f2 0xb6c12e8c5d1991 0x8c2c580950606) (w 0xabe239887c84bb 0xe7e0c884730c75 0x286c43e8401070d 0x11bc03b80710b0a))) (q (q (w 0x16340cf87d70412 0x1bcc17789490e5e 0x7840ef87cb1766 0x22f44458ad50306) (w 0x26cc36985ab0d86 0x7e416d8023103e 0x8bc2c580950466 0x254181802304ba)) (q (w 0x44009863e8047 0x4643ea4071801a 0x86c1f640958e5a 0x1a7c40d425d8046) (w 0x1274480438796ae 0x1f343e587c90a26 0x24421d4cb7b0f9e 0x1a3407e4473893a)))) (q (q (q (w 0xc1c5c28abb16be 0x293c28688e1042a 0x1f1c57f463f836e 0x20b44c38b6c8d3f) (w 0x157c67887da90c3 0x24064308c00914b 0x2b72488c1131301 0x2c74417495d85ce)) (q (w 0x260e64d895d16ae 0x1f3438a8af51301 0x1b0c458898313bf 0x207c422869d0d66) (w 0x207c35989009307 0x3a46344901852e 0x1f4438c873513f3 0x5844c1c9830fa3))) (q (q (w 0x163c4524a1b82f6 0x229641788451162 0x1fb43e4858f0209 0x163c6714105914a) (w 0x178443c88bd115e 0x1c5457a87311476 0x4143fb87cd0dea 0x58450d81058fa2)) (q (w 0xfb23e8c17d02f6 0x3f250dc4ab170e 0x18fc1f64a5f818e 0x97401187d11436) (w 0x416082898284bb 0x16942d0846f1591 0xfb231fc5a1163e 0x8c12e87d18446))))) (q (q (q (q (w 0xa5c15d8cea84bb 0xc2250dc2150436 0x2e1c5c285f30576 0x266a2f9c2150436) (w 0x2b7465a898302d2 0xb6c40f869d0d86 0x22940b1872c9307 0x260c082899b0a36)) (q (w 0x17cc50d83090442 0x229612e802307da 0x1c6437c816f0209 0x17cc11088a50e6a) (w 0x41612e802307da 0x31345ba8b83105d 0xc2408282ef15fe 0x17cc10a821b1436))) (q (q (w 0x1f4412e802307da 0x27e433e41058046 0x330a12ec7490dfe 0x3842c688451162) (w 0x97612e8249051e 0x86c183816102f6 0x8c08283ed042a 0x6dc2aa828c8e93)) (q (w 0x1c445c0872c914b 0x85412e49838f92 0x41401183ed0436 0x21f40f7839e84bb) (w 0x1eac39688a300e2 0x137c2b585690e9e 0x16042bf890309c2 0x97414b82bb057e)))) (q (q (q (w 0x207c36186b3187a 0x21f42c68b90873f 0x1fd439a85131147 0x1b0c2c5839f1337) (w 0x2eca1cfc105103e 0x86c10a82ef0d3e 0x240c5b8469f8612 0x8c1f6869f052e)) (q (w 0x174a34fc81f0d3a 0x174e184821b042a 0xe7c34fc69f16ee 0x41401183ed0b16) (w 0x145c157439f8e92 0x15ac2b481ef09ba 0xafc2bf80710b02 0x1cc412e82970576))) (q (q (w 0x1d5c40f86c30d66 0x162c3f887eb0f5e 0x7be1cf87f9020a 0x86c10a82ef1899) (w 0x854038425d8612 0x97414b82bb057e 0xfb41cf81ef00e3 0x10520f7c7490046)) (q (w 0x924147855b0b1a 0xc2410a82f504e2 0xfb42c584a70e92 0x2dca157c1050046) (w 0x162c17b899b1206 0x8c1f6881f0d86 0xabe1578297020a 0xabc1cfc51b0e29)))))))))) (q (q (q (q (q (w 0x1d2434f81ef83de 0x8c08283ed0b16 0x8c1f681ef00e2 0xfb43a485f30e92) (w 0x8c3e840718046 0x2f74556402380e2 0x41666286f880e3 0x32d20f7ccc50de1)) (q (w 0x1a7408281ef198a 0xfb40b0817d103e 0x945344105860e 0x5a437c42af897a) (w 0x2ecc3e38c4c882b 0x146e10a821b15fe 0x1a7e5a081c916b5 0xc2434f81991959))) (q (q (w 0x307c28d4105820a 0x146e10a821b189a 0x1cba3a4c95d0e59 0x1d245ab85131332) (w 0x1a742d585e902f6 0x25760b0881f0d86 0x26cc48789d501c2 0x312c1e38c0a9337)) (q (w 0x13545ab8aeb0a6e 0x1a740bd8749196a 0x6342c8881f0d86 0x266c51581b50422) (w 0x88411d824713aa 0x27e64d9890f0a36 0x12f41a28643064d 0x20a4500806f137a)))) (q (q (q (w 0x1fc43f586f5093a 0x1b4434387f70f5e 0x2574037c9ab11ea 0x3844cd819f030a) (w 0x5844fc828f051a 0x8c08282210856 0xf1c605869a864f 0x2bac29b85131896)) (q (w 0x1ba321c4d516ae 0x3843218757073e 0x67c1088cb50b22 0x2b7458b828f1742) (w 0xb6c13382ef1292 0x1a7436183270612 0x884215851b103e 0xd9a037c023020a))) (q (q (w 0x17ac2c88647089e 0xf3c0ee81e309b2 0x1a74351853309fa 0xaa45fb82551832) (w 0x127440f8be70a26 0x1fbc3fa8b750df2 0x1fec3af87e70ff2 0x86c110821500de)) (q (w 0x416480806f820a 0x1bc0828b771235 0x4161778c2080df 0x5840be858d18a9) (w 0x25cc24182f4864f 0xc9c184849903f2 0x32ea1e7c537078e 0xc240fc83cf0332))))) (q (q (w 0x17a426a87c7064e 0xc9e40f869d0b56 0xf3e1478b550ab5 0x1c4c2f5c0e11411) (w 0x163465a828f0fae 0x1f1c28d82210492 0x17a434e832707da 0x1bc01185ab103e)) (w 0x64f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,133604085973038),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(17,9150548936995348938846),(19,7674741838959682371724),(26,6124994650490130194503),(35,126033247002113479417102347),(44,114363102093451),(48,481935191934623758),(52,544755279439118145865691332752),(55,5030636817228811678230245496848478),(56,4746539464502617385326365500629024),(74,1035947771532460059),(78,614091406618911780414843846750),(79,82209907469565501607387150),(88,41210489820906806433622178296437850159),(96,544757697290793403921059717260),(106,3166841946425577600608726120151796729356886022),(117,3122240453370060352856836095339397995703648263),(127,14362787991),(128,101712946683998),(129,1855549574514278480),(130,106115221594269),(139,703177750965524787600633831443),(147,14631010459),(148,14228791503),(160,118211594018951),(167,14362787926),(168,14362869846),(169,1121502422705283232),(171,31133049944347491203989521),(185,1441222253865050129),(187,66498041368780108440174737),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,4929100957977402469016370397888576),(202,99515601338502),(203,136352328261805),(206,194621209362531),(212,10847144907794660253702),(213,316949224232546790406003015727),(215,1044962122311000233),(217,4929219814728800250271368796700816),(222,8523413684433464967302),(223,12885680192),(224,128106460790951),(230,481918148631805966),(235,9187564022333110149301),(242,4746653365566915461945481910894726),(245,11678343306),(246,128654404575370),(247,4665409826088010703628377472229408),(255,544755278406032920444406988938),(290,11289920813158069854226),(295,100067639189650),(296,133053122248883),(297,133052988022930),(302,72542670448848751811600496),(317,4722848419710847303727),(323,101716839293074),(333,16711917725),(338,1751936541212762118),(340,62129588387920),(343,487301631484064890391735115939970007236679),(344,517282369294109227816516188389196844990498),(347,2028399433919380983149711151349784),(348,2434136759790973803798492227059736),(356,136351858475181),(369,13577348635934797389889),(372,15089887047995372142626),(373,828762948831068275),(374,576512433712267293),(393,14499591248083033849922),(403,2765619114574625679293455576009313016355807326),(404,12027736546106405347334),(405,12027736550504451858438),(408,1085481323139809415),(413,8523413693231168536710),(414,8486470663288824971398),(422,1085496166949920910),(423,2842911),(425,1117024664621293736),(428,1819518574713471015),(430,2028466291749516073564784185065478),(435,12175256455500821782538),(436,262471398731836522570574807046),(442,129206979223647),(450,828762946549137542),(451,544999334170427495),(459,1810641),(460,131957301846188),(463,131951865233441),(468,40214015230224041072210711570341658666),(473,1121529361075724457),(487,73753441132045577401852082),(488,62481180045574414073728208634130931729),(490,247613398288011824690650169360),(492,132505379938511),(495,1121528813870399654),(496,116562259992721),(502,11677712430),(503,14228791441),(504,1085497268072161425),(509,940939013525417476617075908637),(514,12470404365078758055954),(515,12470512451469814947858),(522,1116971880478416921),(525,1288081172420829206),(544,16711868620),(559,1040453024655999183),(569,36574286205943719886905426),(570,247616118703174372530829410332),(574,121510733349021),(575,8560329705972183711912),(576,959370085461631116),(579,104584701487576381735493665),(580,576510785384349713),(582,10551929466763308433433),(591,194620672491619),(592,224308023345251),(593,136355079839911),(595,15705358563),(596,16242229475),(597,16242262243),(611,133056142303399),(622,2454431560583041301546289728946210),(625,297137347494716228791800496162),(628,1085494518957400233),(630,1121523315976364201),(631,774704907479539853),(650,153825742750172195952898288667683769876514),(653,594281949503801555360567730270),(655,13429734148749316948012),(657,8670987641972487217325),(660,74962293200719307437859016),(661,896339318646771018263444185116),(664,1657386792527921232),(673,114852675747837181495312435),(674,13651113095330943262802),(676,1666447872617250931),(694,11142887389289425264654),(698,16712081617),(700,72846488431799445993488416),(702,2596396045687462869207213706395682),(706,12765570287955625000989),(723,4243165518152532705305),(725,28992077918),(730,544987236320862240),(732,14351864145614343323654),(733,8486466158039661658246),(734,14499438098204019736582),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,14351864157160289263626),(739,34156102471268039605329946),(740,3449143),(741,1914089222441615402),(742,157783073013774),(743,3547451),(744,14832853192),(745,74960522088078010161012856),(748,3449113),(750,3416349),(751,101167352135849),(755,576504185160417297),(756,3547423),(757,1288112512662970385),(758,3187043),(759,3187015),(760,14647165200672710262850),(761,74962256293700018493579424),(764,74962034874235885373218976),(765,3383599),(768,1364642366287429646),(770,38689795660247136815333390),(771,282280554095039643588122443794),(774,1441280536504778808),(775,136903157612701),(776,549957784193497929607120731413282958934050),(777,31131869222130632009891854),(779,3547447),(780,1121530463808970936),(781,1693423836756598840),(782,74962034594965423569748015),(783,14942159963120948363279),(784,132505916407953),(785,2842939),(786,1711434386572542012),(787,74960522110592159805743224),(791,8929052894624254124201),(792,3547457),(793,4722789852024635015190),(794,16617114724944771795730637837180223498),(795,3285357),(796,3318099),(797,14942313105852063088706),(798,15052993570294320398402),(799,940907577912458742044503670844),(802,3187019),(804,1825610005947136739023415943446534),(805,3023183),(807,34760417753075173089165326),(808,3481935),(809,3514703),(814,1094492920239800467),(815,1089951383434608754),(818,3449175),(820,3514711),(822,3383643),(823,914281307998257174),(825,3514715),(827,1044962122311065775),(828,1080944184179867760),(829,1396163716999209010),(830,810742502202245148),(831,132505916383377),(833,3383655),(835,3449191),(836,3481959),(838,828762948898177171),(839,4464630041924447559754),(840,486447588594540558),(842,100949475365900790123339790),(844,1116972981198831736),(847,8929260060757070348462),(848,3481969),(849,3481963),(851,14832853207),(852,35063091961341453690814502),(853,3449203),(854,2434178864865653283477311055216692),(855,136355549028417),(856,21475369016),(858,1715973171444654196),(859,1288077325875019802),(861,1544805049053372472),(863,391846155748876313),(864,70374583222327),(866,12618090917005437362255),(867,114363102478407),(869,576512433712496672),(870,3383667),(871,25569525854),(872,28186771550),(873,28455207006),(874,4169446089252350861326),(875,1035943925054292115),(879,8486488679886492393677),(880,16443654324),(895,98967590600728),(896,16711819471),(901,10470162465),(910,264947581521495545993851256846),(911,101167352037427),(923,28411823044005510519136270),(924,8892375600151817486536),(926,819735405792378934),(928,132505044336838),(929,1288079527045734425),(930,927821796849270862),(931,74960522110592159000231964),(932,7707914884910832174170938010443878),(933,4908821026067402602249398892429457),(934,981864992377716826),(936,1121528813870399686),(938,172629432877085),(940,106115489857593),(942,74962293200719307437867208),(944,98968060395688),(947,1558297154291458130),(948,1121529363692978356),(949,1121528813198770333),(951,117661570228375),(952,1121523863249158325),(953,616566985499175923570521514184),(960,120960172171409),(995,1657391190910001255),(1000,132504103927854),(1022,196819561537603),(1023,196819561537571),(1024,1085496718383546573),(1025,113813011112078),(1026,166029410254865),(1027,3383583),(1028,2629919),(1029,16107184152),(1030,1058451471387484224),(1031,157236269940758),(1032,157783073046542),(1033,1058459725644292241),(1034,3449209),(1035,4464621029224815722528),(1036,133606435250377),(1037,1693419988130340967),(1038,126458467762203),(1039,27717009502),(1040,576527280542302264),(1041,38690090808164962095530022),(1042,4464634545523806453830),(1043,3383611),(1044,38689869460746878073749542),(1045,1697913690944749606),(1046,576527279736995896),(1047,544999334170386526),(1048,9150666051479267770566),(1049,14228791499),(1050,116562125701262),(1051,96216797241383),(1052,508965588745044048),(1053,954876934080757899),(1054,806214709224890415),(1055,1360143716006092842),(1056,508965587134046222),(1057,202863049785382),(1058,28723642462),(1059,8043483048054286974990),(1060,1414189110893363247),(1061,1080949679992610877),(1062,119852807938071),(1063,11585384041230375272471),(1064,157236269940750),(1065,166033436827662),(1066,113812742217870),(1067,119858445148206),(1068,936862535705477259),(1069,282276323961615250046836957202),(1070,136355885252793),(1071,517290349550164463064450039035319344791586),(1072,614091407983714102601770057784),(1073,544997684500291640),(1074,3468199578131773997070),(1075,21475368992),(1076,4722659249833591963674),(1077,132506990739663),(1078,1040449725315334286),(1079,2028466291749516060052333485178886),(1080,38689094508320955268513809),(1081,963850593868234838),(1082,8634112159971199967296),(1083,28412708595820634780811278),(1084,3416379),(1085,2580767),(1086,1711438234393477149),(1087,864771402066083904),(1088,869295895233167516),(1089,680113918785617934),(1090,103916131229846),(1091,121510733422799),(1092,1040449725382910154),(1093,3481903),(1094,176474770685966),(1095,120410953343179),(1096,14362984543),(1097,8486326530506415587462),(1098,117658281451606),(1099,235228254722648004269512531990),(1100,38688024552116588206301206),(1101,2810167),(1102,1292563883072208918),(1103,2810143),(1104,3468379737510031605782),(1105,940909392223525367673676202013),(1106,8966158076143683952815),(1107,1292596318665228310),(1108,20335034462),(1109,3547439),(1110,1040432131183337622),(1111,3416445),(1112,3514655),(1113,136905573728425),(1114,1121529913448792245),(1115,824241204979908742),(1116,14315123807345938333762),(1117,2213857014314992615446),(1118,3416411),(1119,3357699279667662995482),(1120,4243165518152533065754),(1121,1400637078043279374),(1122,16644571265),(1123,1040449725382910094),(1124,16644055086),(1125,2744607),(1126,72846267003351209604432040),(1127,113261375381550),(1128,117659421892654),(1129,7674777888649368436870),(1130,7822356349788219818144),(1131,14631485535),(1132,391851652635893774),(1133,136351656190009),(1134,113813212414112),(1135,1044962120432017583),(1136,1040432130981970062),(1137,8929260079443331440723),(1138,136354072559711),(1139,13208413754460270542886),(1140,136353267253343),(1141,136353804124255),(1142,3468199575932750708750),(1143,1085495067505434797),(1144,1035923583082487942),(1145,126454307012635),(1146,576512431497592846),(1147,36574175489444982246998072),(1148,1040445877024571527),(1149,1414189110020775962),(1150,8634058125027579117706),(1151,8486484158686758821927),(1152,614091408353108386423331823710),(1153,4722911480553876996152),(1154,4243021383169959215126),(1155,38688024574644483155820570),(1156,16624574905800796888285198),(1157,247607957162471252242194317318),(1158,136123913954134861145157962233594213646345),(1159,3416435),(1160,1288077324331491353),(1161,1360145914492403726),(1162,1288079526509010976),(1163,15704875146),(1164,132505110683753),(1166,120410483171473),(1167,136352327213111),(1168,1117021362126258219),(1169,1085485721589465289),(1170,16174973137),(1171,3984978658960615907354),(1172,11142297321521912561678),(1173,119857237147709),(1174,4169446096399176540186),(1175,927808048926761015),(1176,75264561576132708304052391),(1177,1666395090623021111),(1178,36572035410388215885144078),(1179,136353804820680),(1180,3984978658961488429082),(1181,1414193508939915290),(1182,9187564044323611140274),(1183,3984978645767348936730),(1184,3416427),(1185,172627016982570),(1186,136905372819687),(1187,13651108587333000773682),(1188,103916131229862),(1189,93700311349817185785012246),(1190,1711429987989159996),(1191,129205501902912),(1192,52178000143502066857554700177672364064),(1193,127558851551271),(1194,1080969475833266320),(1195,968389382498779286),(1196,105563585773629),(1197,16644751565),(1199,936862535235461255),(1200,8671005660219488985293),(1201,202317723689040),(1202,106115221528736),(1203,1040449725315760270),(1204,14765596832),(1205,968389932321726666),(1206,9150670557827942711496),(1207,14832722120),(1208,3948013102772791779342),(1209,1761484),(1210,13826056343),(1211,968389382498336903),(1212,2040012),(1213,1670905838619754552),(1214,299615645683329272013247643682),(1215,819750799357165583),(1216,1288077324331466777),(1217,86446682568575981395361824),(1218,120960037953681),(1219,66528171769912),(1220,4722789871818260496410),(1221,2028466290842674116885172300431366),(1222,157783945461786),(1223,136903090479249),(1224,130307833176236),(1225,1630365194696540234),(1226,13758603409),(1227,1085496168627806416),(1228,1288081172622188566),(1230,1040449725517127830),(1231,8486322025257252274310),(1232,7674777888649368625296),(1233,23287824478),(1234,1544765462205054998),(1235,4243161012350191083534),(1236,391851654179455002),(1237,576512431497625622),(1238,126455515504774),(1239,936862535503962251),(1240,576512435457097750),(1241,27918336094),(1242,28413151371721600210911258),(1243,576524531226361948),(1244,1040449725516931207),(1245,576512432705716250),(1246,1842008533760172038),(1247,38690090763120168722120729),(1248,175929981149225),(1249,13577744960948678787176),(1250,576520132240310301),(1251,8486466158589753508040),(1252,14020070494803673833564),(1253,132505044336775),(1254,14765654049),(1255,1950088878576943126),(1256,109413756493959),(1257,8486331036855090659496),(1258,916150591401302634678472015922),(1259,35736946737178),(1260,132505916858528),(1261,13208413754460270772294),(1262,100616656699542),(1263,10552618591730646515744),(1264,950360688727310483),(1265,1040455771153162409),(1266,8560329705974331457736),(1267,1040455772629557383),(1268,576512433376804890),(1269,1414189112973738031),(1270,70730683825120790760251596),(1271,8671005660219757420744),(1272,75264598469620855723155623),(1273,111838699131638170830815314),(1274,190221686366282),(1275,576512433376870426),(1277,14295892128),(1278,4722884453457749270607),(1279,1121528814205984976),(1280,4722789864667475001361),(1281,1288072926284955665),(1282,14832697501),(1283,7626953603620156585099904277733398),(1284,1288079522884927505),(1285,4169446095851568209937),(1286,2914918868503589240846),(1287,1288079527045947424),(1288,8634058125577939419334),(1289,114362834026656),(1290,9187564044875917402320),(1291,69521130771167260804972683),(1292,886437913989574825051809439842),(1294,806214708352221210),(1295,4722852923312555245597),(1296,869294795721416758),(1297,12215181455),(1298,17780452892580513814275791073520713762),(1299,63145348291007674442215004116096057438),(1300,14362787863),(1301,1089971726278901906),(1302,391858249235832846),(1303,544999330948579353),(1304,1121523315976560841),(1305,932356186829086859),(1306,1441222253865271328),(1307,6308765728),(1308,14765260881),(1309,1288077323928805393),(1310,1085496168560591049),(1311,1044962122311319758),(1312,72542670448848202592682128),(1313,74962330121231253187920070),(1314,51681408991274),(1315,1053938531213361290),(1316,190221619183645),(1317,1089999768255258822),(1318,27649384480),(1319,9150666051479267508390),(1320,1855553419583356960),(1321,828762947153215635),(1322,132505916833952),(1323,4722888963654916227154),(1324,1085496167017054409),(1325,132506856513737),(1326,10551960978765352484889),(1327,117659757895814),(1328,1044962122311327951),(1329,1035945575999725770),(1330,13208386729564038815814),(1331,8523364151436311453843),(1333,1288077325875019790),(1334,1121502422705299616),(1335,127006881923177),(1336,238050374582294),(1337,1085496168627699915),(1338,1058460275534569670),(1339,614091710584567811828033904790),(1340,8634058129426297249993),(1341,113812742193227),(1342,1085496167017054313),(1343,12765628834750780792858),(1344,66499000698578623949652111),(1345,544759813907237043329574289551),(1346,1040445326933483655),(1347,38689869271569852583378966),(1348,1630361895557480459),(1349,1117024664487215302),(1350,136905372819688),(1351,1540294300586926102),(1352,8929048386624566739079),(1353,120960171901073),(1354,869295895300276381),(1355,7121294492848293650486),(1356,544998781192962080),(1357,544998781192765465),(1358,1414189112973713437),(1359,1288079523354746894),(1360,96218677100583),(1361,166037463359502),(1362,74962293200719307437867211),(1363,614091710584567812377789718711),(1364,1121522765751042255),(1365,1085481323207401670),(1366,55617339787116352236683278),(1367,1089998118115131558),(1368,1396179110161997846),(1369,98416425255046),(1370,14020102020550418202669),(1371,69521315270132641979064454),(1372,16616688737389691836617105506075492358),(1373,1040432681274695830),(1374,54408119017795615619891334),(1375,968391031765778567),(1376,1040455773166624934),(1377,73148498413213370851410054),(1378,1062978720112394410),(1379,576512432504389670),(1381,118211661652110),(1382,576504186167099414),(1383,73148498413213370851410063),(1384,8523413693231168536719),(1385,11142662183460742225934),(1386,15975709130773248729130),(1387,1089999768187879590),(1388,277328795044833386145847509058),(1389,1540282755446235158),(1391,126458200121478),(1392,13651113095330943262770),(1393,113259361722383),(1394,13825851438),(1395,16711794783),(1396,12322888959833724805134),(1397,13577380161131920351249),(1398,4722789847075960176654),(1400,188022327492663),(1401,113260167282715),(1402,131951865233435),(1403,4464630029828477206584),(1404,927847080649941007),(1405,1089967324742025232),(1406,1089970077414260850),(1407,1035934029248323686),(1408,869293696142925970),(1409,864790096045736000),(1410,8043645166094993940544),(1411,1094503917571063974),(1412,8486466149785069477952),(1413,788225053686874250),(1414,38689611206324898136449053),(1415,136355080093864),(1416,833266548525547670),(1417,12322906976431257542726),(1418,923341288442667156),(1419,968374537145409671),(1420,824254950485901447),(1421,1089984367642452046),(1424,8486321992267675230262),(1425,121510666272924),(1426,119860257620124),(1427,75264561576132708304085172),(1428,13577380165530571071591),(1429,945869184734249055),(1430,4464639043075850993704),(1431,136355549880488),(1432,16108036281),(1433,1630362445917470767),(1434,1058466322915647630),(1435,113813010899089),(1436,1121502422369714342),(1437,1103483076057931942),(1438,986403780873633931),(1439,477900471950717255278740512902),(1440,1089972277175812262),(1441,132505177284623),(1442,75264635363083714307678358),(1443,1085473625283657782),(1444,100066027552795),(1445,100059182276625),(1446,14430118095),(1447,120960709157024),(1448,6936804533561962962995),(1449,8458230325794783869908322737168410),(1451,1657391190910009447),(1452,1121523863517569184),(1453,73148498417721920294600872),(1454,73148498440240468388593832),(1455,101167351849095),(1456,133603548414016),(1457,75264635363083714307678375),(1458,16242204843),(1459,1040432130981437511),(1460,1121523862846480534),(1461,136355213410394),(1463,106114953109646),(1466,1116991675178483832),(1468,104576031423285595711594522),(1469,1089988765688963158),(1470,13355924648408021327914),(1471,14832820381),(1473,9150675030637351862389),(1474,124806650757288),(1475,74962256293718160435437736),(1476,98967590600871),(1477,810742502202335366),(1478,8929151952371149840465),(1479,1090003059340124272),(1481,1089990967061004381),(1482,1116992770998689846),(1483,1035945575932575905),(1484,13872496542763753201720),(1485,599232499923529774631753007250),(1486,136899332292742),(1487,109411541598342),(1488,968375087236792467),(1489,1040432681274720431),(1490,544998783139414076),(1491,1121521114201645228),(1492,14831837208),(1493,15705260147),(1494,14630510616),(1495,13825204248),(1496,38688024574644482954543118),(1497,1053941280395296874),(1498,98967590625448),(1499,927840490828922958),(1500,8486430115490425069607),(1502,14631010331),(1503,10552519480648845754382),(1504,65892212976512493448069134),(1505,75264524642109965081100456),(1506,238051448446990),(1507,1292596872448065586),(1508,15385638485552504651823),(1509,1396146674501828633),(1510,8929151952371149299727),(1511,14361747479),(1512,1053942371987087403),(1513,1504246261309030414),(1514,725129570940174353),(1515,810742502202146832),(1516,1035926881885814886),(1517,1089937637928017975),(1519,1053921480796364815),(1520,599232499370023869629037084832),(1521,8486331036854822174771),(1522,166033436827665),(1523,28455084126),(1524,1396163716999208998),(1525,1288081174165692441),(1526,11806492703664571342873),(1527,13577312602188029632529),(1528,355810211635920918),(1529,1630365194696540207),(1530,126450682830881),(1531,508965588073832465),(1533,481911000598265870),(1534,1288079524361404433),(1535,222109000056931),(1536,113648177718838762169827384),(1537,932341341542989959),(1538,1040445877024596103),(1539,1914089222441812010),(1540,8634008567837344481415),(1542,986402681496150155),(1543,63145347830451359732031829871780257818),(1544,702640709861343247),(1545,117657408552993),(1547,117658213859355),(1548,508965588342390826),(1549,136353804869832),(1550,1035948325181448397),(1552,106115490054301),(1553,16711917787),(1554,16309207135),(1555,1558308699096408093),(1556,117658213859361),(1557,136905372696736),(1559,4722884448507866308634),(1560,16711393425),(1561,6936682921528617173085),(1562,1080983767806246939),(1563,1562799100624347150),(1564,981897978934050843),(1565,1089998115766198441),(1566,206716776947813),(1567,981902378725490711),(1568,8080601732130087682126),(1569,355821206349496334),(1570,508958439301939232),(1571,8634098644228005576842),(1572,13208332681419566997542),(1573,1080992567254687822),(1574,1080962878159519856),(1575,12080996520),(1576,1053955569616281615),(1577,1288081172622188558),(1578,708172432675113965813150113824),(1579,172630506594333),(1580,11585672299650516713519),(1581,11142887376088306409486),(1582,1080992560945946667),(1583,131953543463056),(1584,1288072926284980241),(1585,74960522092586008640290936),(1586,74960522106096806716907640),(1587,981883686357368922),(1589,62265435670816832381779990),(1590,136354072559643),(1591,62264992948959063352541206),(1592,10552465437452847923232),(1594,481918148631805969),(1595,128649974702103),(1597,1089975026022015142),(1598,264947581558443103175523385358),(1601,8043649714780571410522),(1602,3800421135784605851662),(1603,69521167673662056447795350),(1604,86445796863617576397438998),(1605,86446239531432149898231830),(1606,1022435325195247754),(1607,8523364149786708156555),(1608,990912328638873675),(1609,8117553796212875042955),(1610,9187568547373482696854),(1611,9150675063618673557560),(1612,9150666051479267893455),(1613,113647956303820502168641564),(1614,1089998116370178217),(1615,69519986946915757223903382),(1616,119860592492571),(1617,86446239810655326795202582),(1618,1040449725651345550),(1619,571996610391690727782109003920),(1620,1121529913448792243),(1621,1878059871639937050),(1622,69520208325863988654358696),(1623,15771320344),(1624,1035937327380496551),(1625,6936745975222539288715),(1628,1094475326778867880),(1632,4908937405125148579847421545414800),(1633,10552519480648845754390),(1635,127008761110697),(1637,71032029768737871476441222),(1639,190771374735389),(1641,1094490720210043030),(1642,63145348291007674442138442922430759006),(1643,9150512881256066572303),(1644,1441214007528063008),(1645,1117010369292337312),(1646,74962256217145972794589328),(1647,233653401935886),(1648,73148867577745436930596878),(1651,544998783139405853),(1654,132505984000209),(1655,119856431841313),(1658,1288079523153321998),(1659,86447125308448151752818735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78442f82e515a9 0x1f542f587108c87 0x9242c686f1051e 0x190c1f68aff0442) (w 0x1b0c2f4874f0a7e 0x16ac40f86a10d46 0x1bc19387e917ce 0x190e0f08ad4864f)) (q (w 0x213c20d469b87da 0x213e396871111e6 0xa3c3ec85eb0e29 0x884124858d0dea) (w 0x5ec39845eb8a36 0x190c16d82e70612 0x17a43f885eb07da 0xc9e03783270b56))) (q (q (w 0xfb448181ab0fd1 0xaec14b82750a36 0x11c42cf41ab864e 0x2f941f6451b8ad2) (w 0x22ac11386f5042a 0x6ac3f88c4d0b56 0x6ae19382bb057e 0x1a6a193c8a30e69)) (q (w 0x5ec18485d305b6 0x12dc563459f8b56 0x14cc1f6892117e6 0xaec15f8b75042a) (w 0x1a8c36183270b3e 0x144c5f3881f0d42 0x6ac3f787f90fea 0x317c34f406f80de)))) (q (q (q (w 0x1bdc1fd86ec8357 0x4645a98afc864f 0x12de45e83fb08de 0xc9c25b83d10e19) (w 0x86c45e8be70d42 0x326c0b08305042a 0x1ff43ff81ab0b1e 0x173c5f3868909aa)) (q (w 0x207c36186b30b56 0xb9c42741ab9366 0x173c0be81ab0e5a 0x6ae03785ab0bd2) (w 0x143c0ca837312e5 0x207c361863f0a22 0x274c58b820d0b1e 0x72417a82671742))) (q (q (w 0xc2416d8c7b03f2 0xc9e254806f0046 0xdce57a8a030de9 0x2e94237858f0fb1) (w 0x1fdc39882e70e62 0x1bc19381ab07a3 0x21820d5c06f0b16 0xf440d58327852e)) (q (w 0x5f41b941ab80de 0x162c0d5437382c2 0x66431741ab80de 0x2e0c4178bd887a3) (w 0xbc4177869f0436 0xc9c0d5817b0612 0x12de177869e864f 0x24040bd830904ba))))) (q (q (q (q (w 0x2c520d5c1ab064e 0x3064b984830182 0x6ae037858b0355 0x16ac2e78a2700dd) (w 0x26cc45e881f0d86 0x12dc184425d8356 0x21445b543278ba6 0x1be41f6807302d2)) (q (w 0x2dd438c8227042a 0x5ec19382bb057e 0x1bc2d585e904ba 0x1be037858b0356) (w 0x32640be8ae31559 0xef20d5c1610956 0xccc64c850b092e 0x12de571884684bb))) (q (q (w 0x6ac2c7817d04ba 0xfb40b0806f0046 0x2b8c4c38ce08357 0x6aa12ec4ab1932) (w 0x220c55d41ab860e 0x1434470806d060e 0x5840d58b870956 0xb520d5c06f193a)) (q (w 0x234a285c2e70226 0xccc53b80fb092e 0x5f42c684b70b1a 0x1bc0d583ed02c2) (w 0x86c52744b78046 0x14360db828d0aaa 0x1bc0d584b7060e 0x190c62882088357)))) (q (q (q (w 0x58c39944b79156 0x12dc2d5459f8e2e 0x174e1f684ab1932 0x32646658c8f1919) (w 0x1c941fd87b68bd7 0x1b0c45e82090102 0x207c4d988ab0b9e 0x17ac635859f0b56)) (q (w 0x2e8407085d30b1e 0x67c0dd8267110a 0x33041f68c7b05ea 0x8c18482db03f2) (w 0x7322e9c1ab00de 0xb9c08985eb8102 0x89c33e8bb3176e 0xfae1f589728c5f))) (q (q (w 0xfb415f82bb0c5d 0x9742558c990c5f 0x8c2e9829700de 0x23744b9425d87da) (w 0x1c2c423463f8666 0x190e2c7863f15c6 0x19f457e8ce718cd 0xafc15d82270cfb)) (q (w 0xfb412e858f0c86 0x6ac03780230ba6 0x1e0446e8b2284bb 0x32ac3de45d38666) (w 0x44c6448bf10bc2 0x1c4c2f587088c87 0x17ae089864302c6 0x1a5c29585130e61)))))) (q (q (q (q (q (w 0x174c2f5872f096e 0xa3c2c6819f01c2 0xbd4124894918be 0x162c18482db03f2) (w 0xa2453b44b787da 0xa261998aa7099e 0x38414a8555149d 0x67c5e0452b98de)) (q (w 0x18bc571870b0a56 0x110c27b82890b1a 0x162c1f684b7057e 0x6ac037802304ba) (w 0x6ae03781ab0be6 0x1204060425d82f6 0x2e1417880c183f6 0xaec240caa3149e))) (q (q (w 0x22a41f68c9d1982 0x9741f6863f15c6 0x14ae011806f0356 0x327418482ef0e95) (w 0x2e0c41045eb844e 0x89c2f582970576 0x6ac0378c9d0a56 0xc544f6452b84ba)) (q (w 0x2a9c14484f706a6 0x1845d942898b16 0x18616d82f11906 0x8da27bcb1512e5) (w 0x2b8c15d80610182 0x6cc15f82890b1a 0xfb4037858b0046 0x2cfc3b0828c8183)))) (q (q (q (w 0xc2407d80f905de 0x8b4553828914ee 0x163403041b3844e 0xc241778bb70102) (w 0xd843484061844e 0x2edc63385130102 0xaec2c68c4d1766 0x8b411381b300c2)) (q (w 0x974295858b0182 0x6ac037802307da 0x6ac0bd85f280c3 0x17ca030c06100de) (w 0x289a060c50d060e 0x178443c88bd115e 0x1cc432815b1242 0x5f439a86f90226))) (q (q (w 0x1843bc816102f6 0x119c1f584988357 0x31943a38113125a 0x1f0c04086d50df2) (w 0x1fe425587f51932 0x33520d9cc9d0ef2 0x22f4457888b0902 0x56c2f085e510f2)) (q (w 0x1cc38c812102d2 0x327466086f90576 0x6ac0d9858f0fba 0x184011806f0ef2) (w 0x211c0b18718846f 0x1cd42e987c30102 0x189c030802300de 0x6cc2c7823718ca))))) (q (q (q (q (w 0x1bc0118c9d0356 0x1f0a0d5c0610ef2 0x1b541e3835b1112 0x144c03988410d22) (w 0x12dc144862e8367 0x6cc37c817d045a 0x1de43fc858b0fea 0x8c03781ab00c2)) (q (w 0x5f4632822d0c4e 0x162c3fa81b30df2 0x1bc01187790356 0x33520d5c0610ff2) (w 0x21e445e88af02f6 0x17cc0b088510bc2 0x163c47087dd00da 0x6dc52784ab16ca))) (q (q (w 0x1bc0d580610436 0x18603781ab0182 0x3841478549190d 0x26cc4878ae311ea) (w 0x1274038406f8abe 0x26cc487855f0a8e 0x1c4285873280e3 0x8bc4e9823b03de)) (q (w 0x1c61f685ab0b9e 0x3063998c570fe5 0x173c0388297130e 0x5f40bd83ed0b56) (w 0x91c5cd41ab82c2 0x274c0378b5b07c6 0x322c0708cf7045e 0xfb40b088451162)))) (q (q (q (w 0x5ec18381ab0b1e 0x1be011806102fa 0x1c20d5c2bb1529 0xfb4060870b0202) (w 0x1c62d585cf0466 0x8a433e82bb17c1 0x18411780710b1e 0xbbc5ad407180de)) (q (w 0x1c4114809d0612 0x1be030806f045e 0x211403988b118a5 0x5ec0be87350df2) (w 0x289c30e407182c2 0x8a46318326813b 0x1b0c33985cf013a 0x8bc40f88450b56))) (q (q (w 0x184037877900e2 0x2d0c4638ae280df 0xa5c410407180da 0x5840d9c55f155a) (w 0x173c060817d00e2 0x163c5df41ef8b56 0x58442288b103de 0x216a0f7c17d00e2)) (q (w 0x29242d185690ad6 0x163c3ed846f022e 0x22f445780c10a16 0x56c2f085dd10f2) (w 0x1c5c39982e70226 0xccc1f18ca68183 0x1bc0f78022846f 0x7be0bd83ed00c2))))))) (q (q (q (q (q (q (w 0x21e445e88af0139 0x1c4089815b0bc2 0x1de40bd817d0e6a 0x1bc011816103de) (w 0x6cc060409d80c2 0x10ac13a80710e16 0x184011806f0466 0x6ce23d89d88183)) (q (w 0xc2414782db1439 0x22c40af80e10202 0x1c2080c121108a 0x6cc63340718466) (w 0x1c411481ab0202 0x30411481ab15fa 0x184037809d193a 0x296c18d40c18046))) (q (q (w 0x163c080c47708f2 0x9d411980b08367 0x8c4ec81b308ce 0x6ac5ba40b180c2) (w 0xfb406080b10452 0x1840378c9d013a 0x3154183895080df 0x21142d588b10b9e)) (q (w 0x2ff204ec17d02c2 0x163404e40b190f6 0x5ec03783ed0b16 0x53447d86da813b) (w 0x31546458bbf00e6 0x21142d588b10b9e 0x16341f682330e16 0x30603780610b16)))) (q (q (q (w 0x67c1e1843b0529 0x2b1c0368b4315c6 0x27ac11d823310a6 0x173c45581e100c2) (w 0x319a011c0230b56 0x6ac5d980230b1a 0x27411780c10452 0x184037858b07da)) (q (w 0x147c31b86088047 0x76c1c78263048a 0x4cc08b85a50b46 0x142c23782d7026a) (w 0x1be397871305ce 0x299a04eccdf0bc9 0x88c01140c18826 0x177c4e9402380c2))) (q (q (w 0x45e0cf8a4680c3 0x24520a6c17b06e5 0x2e820f7c081013a 0x3a438a425d849a) (w 0xf040fe839884c7 0x7a41bc808d158a 0xa540668a2a8513 0xdce1598716864f)) (q (w 0x4a1bcc9b10f6d 0x2de43c9438f8d1a 0x152a1ccc79d0f2e 0x1c321f5c185030e) (w 0xffc4a344818566 0xc541ca896c896f 0x2782286ca11077a 0x1b5c561451f819a))))) (q (q (q (q (w 0x152658487928a57 0x11922b5c3d90779 0xf9c60645d386d6 0x28ac0148a468bbf) (w 0x2c004858d0b1e 0x163451545eb836a 0x182624787ca8be7 0x54230ec36b12f1)) (q (w 0x2aa44484627891e 0x16342c784ab13ce 0x18be46b84451122 0x18de24584910f6d) (w 0x14a2317c4450c5d 0xcc64e583e30662 0x16a439382e70751 0xa5c47b43a98b1e))) (q (q (w 0x6ac24c869f078e 0x7841d4847b02f6 0xcc424787c90f9a 0x1824468862f11d6) (w 0x163444886270b1e 0x163c2c684ab13ce 0xa42f943319122 0x17ac00583310056)) (q (w 0x11ec0bd84988663 0x17ce28983868753 0xf5c1b58acf077d 0xcd42c6800b12e6) (w 0x302231fc33101f6 0x2431f8643836a 0x1efc58d85f28c7f 0x1eea2f9c4910f7a)))) (q (q (q (w 0x17cc474467d8922 0x1c222f9c67d0c5e 0x18fc2f9469b82d6 0x12443df45f38b1a) (w 0x1a7e0058a908c7f 0x3ec4bb84611395 0x23ec39246d78662 0x21e424887bd15e6)) (q (w 0x5ec57182090bfa 0x1ec426e4747930a 0x60c2b4855f03b6 0x2054102857f0b02) (w 0xc04314862d0bf6 0x9543a381bf0566 0x6c44b68525193e 0x2c2d48a2b033e))) (q (q (w 0xe0418a867d11d2 0x163452a816107d2 0x11e418c8baf0c5e 0x233c19880fb12e6) (w 0x15a62f585f30dae 0x26e419c840f15ad 0x163c19885690376 0x171a2b4c8d70663)) (q (w 0x1f643eb8729177a 0x122c3ea45c78916 0x3ec66989768bd7 0xac56545f38ad2) (w 0x15a407d89770be6 0x2afc00589770832 0x15a407d83310c6e 0x1f6443187d68663)))))) (q (q (q (q (q (w 0x15a619a850c8833 0x1d322f9c4910e89 0x122c3ec45fb8916 0x1bb45de8c748c5b) (w 0x18be24587d70eda 0x10fc21d81290779 0x1d1602a83c28daf 0x5f4245892b0c5d)) (q (w 0x21644b9462f82f6 0xcc407c85fb0876 0x235c31b8b4d0c6e 0x120c2e347478b1a) (w 0x171e42b862f0932 0xf5c094840b12ad 0x111421f885c8c5f 0x934209825d0ab6))) (q (q (w 0x224c1b789ae84bb 0x102e20585570636 0x6fc159848b0831 0x2eb41e0808d0b8e) (w 0x255c222836f11ca 0x129c12e85fb0816 0xcc42f5862f0b16 0x163446b87470886)) (q (w 0x21ca12ec58d0c6e 0x123c3e4440b891e 0x155e24787cc8833 0x16a436488150af5) (w 0x122c3ed45c789aa 0x1d1e24587d68c5f 0x1f023a5c5c71391 0x12443de476d8922)))) (q (q (q (w 0x23a42af84728ef3 0x157c3a54473888a 0x298c35089c28e97 0x1a3c40d835b0d72) (w 0x1f3c26a85130b52 0x1824475848f16f6 0x97444884190aae 0x67c41144198b1e)) (q (w 0x32c1478295052e 0x10dc2328051116e 0xf0436b83bd063a 0xcc42d4897306d6) (w 0x1ae621f812909aa 0x5544c980e50c91 0x1a2c34285e91282 0x67c49c84c103c6))) (q (q (w 0x32c39a829505ce 0x14434c80af0246 0xc7421b8465021e 0xf0436b83bd00da) (w 0x12641c0836b02c2 0x144c0948973093a 0x1d7c3d987fb0e32 0x113c19886b90fea)) (q (w 0x174421f83a50b1e 0x20ac2bf46498886 0xa3c14a8297033e 0x2a0c02888b70196) (w 0xef436b831d086e 0x16a44b9836b0782 0x12742e881290662 0x1fe43f88b8f0fee))))) (q (q (q (q (w 0x110c21f858f0c92 0x1d2435a828e8c93 0x14445b81230196 0xef436b84371506) (w 0x16a44b9836b0782 0x1fb42af858f0662 0x1fbc2e8812904ba 0x97421f84430c92)) (q (w 0xb9c39246498832 0xeac1ad84651882 0x11cc412868f07ee 0x119c2d0855f093a) (w 0x157c3a585130b8e 0x18fc3bc876d11d2 0x16a420c86490cfa 0xeae2c7825d0662))) (q (q (w 0x2b9c1d584451552 0x3e42fd43ab8756 0x235c1988859087a 0x29d43a344198c6e) (w 0x235c1fb84370a8a 0x2a640df443d8c6e 0x2442918013057e 0x11ce00782970662)) (q (w 0x11cc0be8817037d 0xa5c1328a2b0782 0x1d1c149829506da 0x2094473849d033e) (w 0x10f420c831d0876 0x15ec35986830d9a 0x4a424c81610abe 0x12a42d4843f12e6)))) (q (q (q (w 0x1354317863711ae 0xeac12e862d0bd6 0x10f638584728833 0x99421e8b3703d5) (w 0x239c0cf8293052a 0x2b1434180530316 0xf0436b86b3063a 0x15ec46e8483073a)) (q (w 0x124c24a897312de 0x157c26a83310b52 0x1064233874b0e8e 0x18bc31685eb0952) (w 0x97446b86370886 0x111447240538756 0x14e1d588d700a6 0x25e45cb83751549))) (q (q (w 0x7ae46b83e30dbe 0x298c2e8837514b1 0x235c1f186df0932 0x1d720f5c05303d6) (w 0x1434196896d073a 0x224c108829484bb 0x14445b80cb0757 0xf0436b84371506)) (q (w 0x1d7429484790e82 0xf8c19884450886 0x10662c781eb00a6 0x1644124822f193d) (w 0x148429282231126 0x110c4b683950dae 0x14c4b9844507c6 0x10f60f583310832)))))))) (q (q (q (q (q (q (q (w 0x2140bfc14302fd 0x17ec17980df00b2 0x1264198824d0492 0x157c4bd8ae085e7) (w 0x16a411d82f30c5e 0xeac5d681bf0566 0x1d1c1e086d7087a 0x14941ce83950742)) (q (w 0x25cc472896d0a42 0xf8c222843f0886 0xcc42f581eb00a6 0xbce44881eb8832) (w 0x5521d5c0f9156d 0x1c9457988fb10f6 0x834108805c8833 0x2cf421c8ac31456))) (q (q (w 0x124420c405d86e2 0x1de40b0817d15c6 0x2a6c3b6420d83d6 0x88c10688ce86e3) (w 0xcf40708371037e 0x14c02e8463024a 0xeac2f9897311d2 0x16345d781610662)) (q (w 0xe8417981eb0c6e 0x110c4b9896d0a42 0xbcc02984450932 0xbcc0f586370d4e) (w 0x1c94237887c80bb 0x25cc17941eb8f6e 0x14e029805d07d2 0x305c39382e7127d)))) (q (q (q (w 0x2e1c468805d891e 0xd6c3138c9d02f6 0x3f421180c508ca 0x144c46b8331089a) (w 0x2244545832f0aae 0x164232420d80a6 0x5ec313405986ee 0x189a02ec35b00ba)) (q (w 0x1741e042f382fa 0xbcc44888d10122 0x2aec4f18b8680bb 0x83460d805900ba) (w 0x18245458513065e 0xcc42c7858d0956 0x235c44880530aae 0xb845d8405d8932))) (q (q (w 0x67c0db81bf11a2 0x147c14a82970582 0x16a420b80c9019a 0x14c46b858d00da) (w 0x6fc4468cd8841b 0x6dc14b82c111a2 0x32c14a828f033e 0x164232840b018a)) (q (w 0x12640b08331041a 0xdac1e0806d0892 0x224402988d712f2 0x235c22f855700ba) (w 0xe3a02ec0531122 0x13143138229060e 0x234c04883c114e6 0x102c25584e905e6))))) (q (q (q (q (w 0x163c51e8c1b00b2 0x14c02e858d0932 0x836198889111ae 0x17410682230c4d) (w 0x3c20b8058841b 0xbce25586770122 0xe541e080a50b1a 0x13942248979151a)) (q (w 0xcc424c820d13fe 0x174029889111ae 0xcbc1ba8aaa841b 0x11e423b831b14b6) (w 0x224446b805d041a 0x323432e405d80a6 0x8da106c4ab031e 0x2b040db8237814a))) (q (q (w 0x29d4106883113b2 0x1114221897312de 0x222419983c300aa 0x83602e80530662) (w 0x12445798bfb0e49 0x290a19ecae30ef2 0x2b921bac40f086e 0x12ac64e833d170e)) (q (w 0x14c0bd817d0b1a 0x2a643b6438f841a 0xe3c0df82b30b1a 0x2ebc24c816111d2) (w 0x174353858f041a 0x7aa1c7c05d088a 0xe3c31b41eb9896 0x142c392438f841a)))) (q (q (q (w 0x8ec43c84910743 0xc1c104828f0bfa 0x67c0db88cf15c6 0x6fc0be800f1456) (w 0x5845d788e906e2 0x83402e89d9088a 0x1192207c38f00a6 0x1044539830714a6)) (q (w 0x13141838292887b 0x17cc2088b2b087a 0x23a41b881bf081e 0xcc45d789d902c2) (w 0x18dc2c7805d088a 0xdc61c78053041a 0x2b8c0f088ab0415 0x6dc2bd88cf0d7a))) (q (q (w 0x132426884d3033e 0x5ec0be83710876 0x1de42558a2f037e 0x27640b085a90b1e) (w 0xe3c029855f175e 0x17422288e90c6e 0x18dc2c6820d0eda 0xe3c31b81b3041a)) (q (w 0x224202ec053041a 0x1741f183e912e6 0x83624b805c8417 0x18dc19e84911881) (w 0x19dc5988aba867b 0x10ec232833d15ca 0xdd4545883307de 0x8344b48445087e)))))) (q (q (q (q (q (w 0x174029858f0956 0xcc431b88910416 0x17424986370b1a 0xcf602e8b4d041b) (w 0xdc60f0884312c5 0x238451588d1033e 0xcc4007805701fa 0x155c02e83c700a6)) (q (w 0xdc446843758416 0x32c14a819f036e 0x11941ba840b018a 0x2a2c21183b9076e) (w 0x14c1e383310e02 0x4a4105855711ae 0x1824255820d00ba 0x14e19e88d70b1e))) (q (q (w 0x14e029849300b9 0x14e029833d1849 0x1c8202ec9e31875 0x12443bf40cb91f6) (w 0x39c558420b80a6 0xa9c2bf86bd0c2e 0x1114474855f175e 0x1db410588910b52)) (q (w 0x249c11187628417 0x48c5178721037e 0x1cf43818787093a 0x43c2c780530f12) (w 0x24d4388420d8abe 0x5f411180908663 0x39c389433d923e 0x185c3668ab115c2)))) (q (q (q (w 0xcf42bf86bd0d66 0x157c10682430662 0x1b40b0858f0b52 0x230c558420d821e) (w 0x1e3c38c833d01ce 0x1b40b08053041a 0x77426e420d821e 0x205416b851b0b02)) (q (w 0x178c1738879115e 0x55411e87330bc2 0xa9c07389350246 0x1fcc3c687fb0cbe) (w 0x1fb438b87b10eb6 0x163c02985a9041a 0x1194087806d02c2 0xf044e5849900b2))) (q (q (w 0x14441c084370416 0x22241de896d0eba 0x11142c7820b111e 0x7f429341558886) (w 0x2840fd8066841b 0x11944b983a3026e 0x16424c888f0782 0x163c1058155041a)) (q (w 0x164230896a80b3 0x123c0a740598416 0x16602980590143 0x14c02c8b4d0141) (w 0x14c05040598416 0x2b045118ca48143 0x14c2458782826f 0x17ac1218ae082ab))))) (q (q (q (q (w 0x15fc35986cd026e 0x16a421f8bad054e 0x55431b88d700a6 0x1d1c31788e50abe) (w 0x25ca105c4ab00b2 0x14844b9420d86da 0x110c106888912da 0xcf610688888663)) (q (w 0x19c1d18511070d 0x58451781bf02f6 0x23429188130932 0x239c0d288570782) (w 0x1acc18e868312e6 0x83440d8bad077a 0x12a431b815511ae 0xcc4316833d0bd6))) (q (q (w 0x23942af863711ae 0x19e02c820b0c5e 0x19c1eb897311ad 0x235c22280590c6e) (w 0x19e2c6805980b2 0x2940df822311a5 0xe542a981410af2 0x22241998137194a)) (q (w 0x10fc02c863700a6 0x23945d682a712e6 0x19c0aa88d7088a 0x42029c49902c2) (w 0xc1c2bf827d16a2 0x20542e4822f060a 0x3c49480dd0bfe 0x215c04881a503c2)))) (q (q (q (w 0xa9c21f87470b52 0x1b40aa88d7175a 0x2394111817d02f6 0x235c31b85690bd6) (w 0x8ec073889681bb 0x28bc170855d0ab6 0x14941e080dd037e 0x14344b68529086e)) (q (w 0x110c31b8053094e 0x11144728bad12e6 0x12640b0815511ae 0x281a029c06700b2) (w 0x1a4c0708617102a 0x154c4c9899d0d2e 0xccc545835b0936 0x17aa06ec5a91112))) (q (q (w 0x18b406e813790c6 0x1d1c02c863700a6 0x11144728bad054e 0x2d34033815511ae) (w 0x162c03388d70c6e 0x284353805380b2 0x22241c989ec80b3 0x14c1f1825d00cf)) (q (w 0x28602c863711ae 0x18b464c874b0bd5 0x119c3a384ab0142 0x235c31b862f11ca) (w 0x25b206ec05900a6 0x25cc1c9839d1112 0x18dc02988d707c6 0x185c5e5414180b2))))))) (q (q (q (q (q (q (w 0x206c5d486bd054e 0x90c02c815500a6 0x18b42f5855f02aa 0x504472833d00b2) (w 0x235c31b844301ba 0x14c24980590c5e 0x2224153813681bb 0x55431b896f1752)) (q (w 0x18b43a388d711ca 0x29e402c80530142 0x124c02c863711ae 0x162c06e405380a6) (w 0x16446b844500a6 0x16603b86d480a7 0x1c52000c00101d5 0x1aa050c6f502ea))) (q (q (w 0x1e22035c0ad03f6 0x139451f40cb8196 0x13940e484ca81bb 0x14c40f40eb9786) (w 0x50648f877a826f 0x209c31485b105f9 0x24543de415585ae 0x18a40f088070fae)) (q (w 0x5d62d882ff13ae 0x1e4c28985af1619 0x1e7c39187970f3a 0x242c3aa41bf80a6) (w 0x310c3f087d70e5e 0x68c0d081db03be 0x8244328c5b10a6 0x222c2f08879177a)))) (q (q (q (w 0x82e0298bbf0bca 0xbfa12ec8071499 0x1bc3eb427d8b62 0x2b9449081e10b5a) (w 0x16bc3fc406f977a 0x14c011833d8b5a 0xdd62d787be86e3 0x144c58641eb83d6)) (q (w 0xe7c38987090e1a 0x7aa1c3c05302c6 0x7ae029833d0d9e 0x26c447a80750dd9) (w 0x4843cb438f80a6 0x14c1c78378876f 0xe3e029876686f3 0x54a205c0531089))) (q (q (w 0x22bc607440f85de 0x28d4314862b0cda 0x28141598c3902aa 0xb842d887c30e12) (w 0x1edc3c984450886 0x55602984670f7a 0x1b9221ec053146d 0x280c1f6845f844a)) (q (w 0x4844338723153a 0x18c42f485cf00a6 0x118e0908a7f0cea 0x280c1f682250dd9) (w 0x2ef4170825d02ea 0x1bca239c0530f2e 0x5d450183ed044a 0x118c3ce82e104ba))))) (q (q (q (q (w 0x110c50284730242 0x162c0aa805308ce 0x281421e81be82ab 0x5560aa858b0886) (w 0x281438481710e49 0x268a0bac7930886 0x28140df425d80a6 0xd8409089b4837f)) (q (w 0x59c394446380a6 0x118e170846308e7 0x122e39181630e09 0x1cba231c1e108c5) (w 0x2b94245846302ce 0x110c502870b044a 0x1bea0bac17508ce 0x28141c3846382d6))) (q (q (w 0x111422181bf0d5e 0x5562c5815502ea 0x14c08c82e71369 0x9720dfc36102eb) (w 0x144c4e2425d867a 0x14c19e87d90e52 0x22bc105806e891f 0x178443285dd10f2)) (q (w 0x2b940388bbf177a 0x2814117822309ea 0x124c2228443132e 0x14b40aa858b0a7e) (w 0x29fc247406f80a6 0x26c2038cbbd04ba 0xcf41b8878901ce 0x7ac03887d70e26)))) (q (q (q (w 0x11142218a0500a6 0x5542c5806f08ce 0x82e119870a80df 0x1cba12ec443140a) (w 0x7ac19e8071070e 0x119c2228443140a 0x162c0aa806f04ba 0x14c0d28aec80df)) (q (w 0x5b40b586d880e3 0x7ae063828682ab 0x9762d785b10f3d 0x118a143c17b0c1d) (w 0xd844c9438782ce 0x1e4c0b686e888c7 0x14c44e8158891f 0xb6643d82d882b3))) (q (q (w 0x118a248c84b0f3d 0xe1c24544a98936 0x122e61b8a48870f 0x13a639281630e11) (w 0x1b941b080770769 0x13d602987930f3a 0x1c72286c5b10f2d 0x146e02987f1186a)) (q (w 0x148e37881a50dc5 0x13422a2c05318f9 0x1b420dcc3390372 0x14c2da433980a6) (w 0x155e02989888aa7 0xa5458b80f90315 0xa5c11d89068317 0x15760db8abb052a)))))) (q (q (q (q (q (w 0x10ba0aec05302b9 0x14c0ad442f80a6 0x57e029815e82b7 0x115a22cc05308b1) (w 0x14c22a445780a6 0x10ce029843288ab 0x10c221ac0530869 0x14c22d443180a6)) (q (w 0xec602983b088b7 0xed21d7c053075d 0x14c30043b580a6 0x15e602988f48ad3) (w 0x261a2d4c05311d9 0x14c4cc45b580a6 0x17ae02986328b8f 0x16aa2f9c053137d))) (q (q (w 0x14c4d945ab80a6 0x180602986d28bf7 0x26aa304c0531375 0x14c1fd462780a6) (w 0x18ae0298a1e87f7 0x29121f6c05307d9 0x14c2c2462d80a6 0x18be02988388b0b)) (q (w 0x295a319c0531051 0x14c176463780a6 0x18fe029882e85db 0x21da324c05314b9) (w 0x14c4db465d80a6 0x19d60298ba48cdb 0x2faa33ec05313ed 0x14c5fb468380a6)))) (q (q (q (w 0x1a2e0298be68d0b 0x303a347c0531831 0x14c13d469980a6 0xaa602982a884f7) (w 0x15f2353c0530d95 0x14c563457d80a6 0x1ad602989e88d5f 0x21c235cc05315b5)) (q (w 0x14c50046cb80a6 0x1b3e02987368d9b 0x30ba368c0531889 0x14c43246d380a6) (w 0x1b5e02989028dab 0x330a38ec053192d 0x14c645473780a6 0x1d1e02989828e7b))) (q (q (w 0x1f4220dc0530835 0x14c416474980a6 0x1d760298c6a8e97 0x328a3b3c0531911) (w 0x14c011476d80a6 0xe6602983988047 0x26c23bcc0531141 0xa458c405380a6)) (q (w 0xd6c1a784588f93 0x4543e789c70e86 0x11143b989788fa3 0x1b446c477387c6) (w 0xef43f0c3c1063a 0x5841f183950ffb 0x1ccc23787d09027 0x27fc36f87db02f6))))) (q (q (q (q (w 0x12643e787171026 0xf8c3b9844512f2 0x1b7c2d887a08dbf 0x3a43bc46df8896) (w 0x132454684aa8ee7 0x55c18e87ed09ca 0x5f437b807511b2 0x1c5c07486df0f82)) (q (w 0x55e08985b10f42 0x55a3bcc4450f9d 0x32120abc77902c2 0x27fc3bb87ed179a) (w 0xe7438b82330446 0x1e843e0849912f2 0x55c36f87790b62 0x55c096859e82af))) (q (q (w 0x8a42078afc82af 0x55c399817b045e 0x55e2ba85b10f42 0x66427882c70ed1) (w 0x1b7e3348432881f 0x10c433585e90ecd 0x1de62d887948ecf 0x11141f1861d14c5)) (q (w 0x204e2d8877a8fa3 0x1c1240bc9a50861 0x205c076881f8b62 0x1e6a409c7791026) (w 0x32e41e748218b62 0xb042c484f10452 0xc1c52a48238b1a 0x209e29d8498904b)))) (q (q (q (w 0x15b403683c315c5 0x19944458433063a 0x1c39b85e30bca 0x5f40bd8a290446) (w 0x16244138161092e 0x129c411814f104a 0x162c2c6844b088a 0xf8c5c280dc904b)) (q (w 0xc1c16284990452 0x11144128619045e 0x199c16885ca904b 0xfdc21788bf1026) (w 0x2c0c13282bd0ab6 0x14f40fe81cf0a22 0x11143bc82970b0e 0x11bc0ba45cb924a))) (q (q (w 0x19ac2f48a0e82eb 0x58407684331027 0x1dc5e286549053 0x1b9410c800709ea) (w 0xf3c12487610456 0x162427888290ef6 0x1e4c2a483610b96 0x143422287790896)) (q (w 0x129c2d8879d0e0a 0x2d7c4e883c28457 0x13d61e7824d031a 0x22ac2e5c1e1107d) (w 0x10cc601866b000e 0xcfe18e833f0066 0x23c127819b0469 0x784309424f8016))))))))) (q (q (q (q (q (q (q (q (w 0x92c0098219000e 0x1dec11d824f10fe 0x204c218424b80da 0x294125855b07ee) (w 0x1dec076833f0786 0x245c278858709ea 0x8ac5318a1714e6 0x1de422584a71042)) (q (w 0x584492850d088a 0x8ae2d8879d0e0a 0x10ca125c1610ff9 0x185c332828112a6) (w 0x126c27e86970d26 0x92c3c980dd06c2 0x2c0c15e877b01da 0xa5c0e785110a4a))) (q (q (w 0x139430c89ff14e6 0x16c4382879d0456 0x143422287790b16 0x29544bc89250b1a) (w 0x1dc348422b904a 0x298c288879306c2 0x29cc29e80070dca 0x2c0c492821f0462)) (q (w 0x2f52118c50d0f3a 0x1c52a801503c2 0x319c5d980130022 0x8cc1178223001a) (w 0x23bc4bc40078462 0x7245c54015924a 0x3743a884cb066e 0x15342d88015000e)))) (q (q (q (w 0x112c222858d0b16 0x1e11585830ade 0x1a00ac5b10f25 0x1e4a003c1570892) (w 0x5d40df835b138e 0x12fc0368aa08457 0x19c43288689076a 0xfb42a4836114fe)) (q (w 0x46411581d903c2 0x54410879d0e46 0x8c62c5879c8457 0x134c286858b0455) (w 0x119c5028a630a7a 0x27fc225896f02ae 0x16c40038979073a 0x308c0038493088a))) (q (q (w 0xb9c396422b800e 0x93e20c87bc8497 0xfdc514870b0ecd 0xc2444082670ab6) (w 0x88c50283ed029e 0x160c2c388230466 0x265c4b78a63094e 0x55c115858b142a)) (q (w 0x124c24a844b088a 0x15a42b64007800e 0x12640b08a2915c6 0x163c222844b0ba2) (w 0x3ac3e885750466 0x1c29f858f0956 0x7343f4415787da 0x2cca125c24b11e6))))) (q (q (q (q (w 0x21e44a082d30b2e 0x12740f088530bfa 0x1f2c6428712866f 0x3a41274337866e) (w 0x92c19b87b50e12 0x8cc0b0817b15c6 0x274c5ae823b0612 0x163c255840f01ba)) (q (w 0xb041f680070a7e 0x8cc179424b82ae 0x132c0d981bb0782 0xf8c3e8861d09ca) (w 0x55c22484450496 0x1c29f858f0956 0x21ec54f41578446 0x92e3e287270eaa))) (q (q (w 0x1394127ca8d0b21 0x1e0c160822f119a 0x21e4285893b0476 0x1c3448882e70bc2) (w 0x1c5de853f0e52 0xbce0ab816102f6 0x1c29f8157049d 0x1994547424f89ca)) (q (w 0x584003880f0bc6 0x292411d8cce866f 0x3a416086fb051e 0xffc19b80e11452) (w 0x1c0bd842b05e6 0x92c039874885e7 0x53c160828f0476 0x5f40bd81610dd6)))) (q (q (q (w 0xcde22282f302ae 0xcfe16b859908ad 0xb04117824f17c5 0x2b8c222814f0496) (w 0x5f40bd81610402 0x92e3a482f302ae 0x93c4e3846f0cdd 0xf8c222844b0e4e)) (q (w 0x58419b80e10496 0x1f12125c2f302f6 0x55c179824b088a 0x92e03986ea82af) (w 0xb14127c5af1899 0xffc24542f3858e 0x16bc3ec87310f9a 0x103e03a815c866f))) (q (q (w 0xe61518039020d 0x14dc29a81f509c5 0x133c18e8bd2820f 0xd840f0865c8547) (w 0xa4c070840e8833 0x1814352819f0bd2 0x56a245c08115d6 0x5ce08981731012)) (q (w 0x1b404088550f81 0x138e04283c2897f 0x56a278c8cb17a5 0x73c1e844f58226) (w 0x1cc408815c8a4b 0xaf459d86188a9b 0x2400780fc8ad3 0x840e18ab88b07)))))) (q (q (q (q (q (w 0x82410380b30082 0x17a4455815d02b6 0x10444ce402184be 0x7f60fe89fe8167) (w 0x18c4180802105fd 0xbbc1168afc8043 0xc0c09d430185e2 0x4e405640a38146)) (q (w 0x2ac0a241398926 0xd5c09c40ab8932 0x10a40554139940a 0xc040b0849907de) (w 0x197a055c1610272 0x72c06786c1006a 0x2a41778afd04a2 0x108c09e817700c6))) (q (q (w 0x1f3c24c83ef0852 0x16cc011878d12e6 0x26540b089790ff6 0x18e090815e806b) (w 0x12fc054c40b1162 0xd2c3ed82210eee 0x2ac01a8a0508f6 0x16cc01180ff0592)) (q (w 0x1c5c4b987cf01d2 0xd64ca89790ff6 0xd601a82330fed 0x28c458810f02bd) (w 0x8b457e826d0816 0x1b438b87cf01d2 0x16cc01182c9006a 0x1fec4b982330fee)))) (q (q (q (w 0xd64ca816112f2 0x57c051c5e90b55 0x8b454a8afc8157 0xd60b08035044e) (w 0x1c5c01a81690ded 0x1b0c15840358b3e 0xb842d581370c62 0x22bc2fd41398b62)) (q (w 0x5de31885aa8277 0xd43d0816b0e2d 0x72e0f08608806b 0x632158ca8f0f2d) (w 0x3a4382418d811a 0xc060b487048593 0x1b92249c8bd08b5 0x3ec43f44bf80ea))) (q (q (w 0x165e1f18a188b23 0x13422cfc6bb151d 0xffc2ab4605836e 0x18761ff845a8c27) (w 0xb5c22d81e310dd 0xc7c2368879117a 0x28342a285e1064a 0xd8408a80751406)) (q (w 0xd3e1a7845a88db 0x12fa2a2c7e10e81 0x11bc24c872302f2 0xfa4327845508ce) (w 0x1b1433188bd07fe 0x112c22489ef002a 0x16c454684e50f36 0x974115858f0a1a))))) (q (q (q (q (w 0x2314222877912f2 0x764090833e88ab 0x22f422a835b158a 0x1b1433586630b9e) (w 0xffc3cd89ef002a 0x2a34290850d09ca 0x1124225822b0b1e 0x23144bc84450ef2)) (q (w 0x1e6a19fc5b104ba 0xc7426984e514ca 0x1e4c1e083c314e6 0x1b944d3840f00da) (w 0x1c8c307899502c2 0x199c2f486890e86 0x8ac0748a8f0cd6 0xfa440f84450ef2))) (q (q (w 0x1e7412e88c512f2 0x151222ac5b1067e 0x1b9225fc3e906d6 0x44c03a8723132a) (w 0x3742a4877311b2 0x11143bc84bf002a 0xcfc25585b1103e 0x12640b0822b0a7e)) (q (w 0x112c22a850d0ba2 0x974462897907d2 0x37610483ec802b 0x36008800d1579) (w 0x8ae03a84f1081d 0x10c212ec35b0c39 0x19cc53f433f913e 0x69412186a887d3)))) (q (q (q (w 0x1c14076877a88ab 0x7d40f982d6897f 0x50646d814089e3 0xe8a286c243102d) (w 0x19da2a2c04d00b6 0x1fac3c58abb0b0e 0x12360b5848c8c9f 0x1944218835d0761)) (q (w 0x1794192831f0cca 0x1d40ae822b0bc6 0x1976062887e8457 0x14f232fc67707d9) (w 0xd3c4284663924a 0x4dc52846678242 0x19c60368a468cdf 0xce20bbc17705f9))) (q (q (w 0x226217ec5470d56 0x1a72348c0e702d6 0x1a9629b8693826e 0xd264f283490991) (w 0x10c2354c3210975 0x112c27946bb81d2 0x1d0e0b485788d8b 0x10d23a8c16b1301)) (q (w 0x4ec2d047558cd2 0x57c21683b48ecf 0x61c28147798ca6 0x5ec0d547e18306) (w 0x2046040815e8ffb 0x116c0af83ad0869 0x205e0b285e69027 0xa4a40fc6510c01))))))) (q (q (q (q (q (q (w 0x2254614476f8ede 0x9ac3b848219826 0x1dc616288b484d7 0x1d9a411c6a30c01) (w 0x1aca3b3c5130b5e 0x28c0ad4825826e 0x4ee09d85a49053 0x5ec3718c610e41)) (q (w 0xef2415c16102fa 0x222c300482d8726 0xd9e1c18366905f 0x313a419c9db0f35) (w 0x21061848839839e 0xc8c421c6df0815 0x4ee170813a908b 0x25ba336c55f0cd9))) (q (q (w 0xf041e1834b8696 0x1bd41108774908f 0x1dd600a80750102 0xf041e1834b0931) (w 0xd2e03687750f7e 0x1f343bac4450679 0xc7457a87731097 0x1c5403a87bf0786)) (q (w 0x5840be817b0dea 0x1b400a83c70696 0x213e307833c8697 0x215e2e8844b0679) (w 0xe7c46e831d11b1 0x1f3419e89790e2a 0x1fda427c84f0eea 0xe7c19b851b0b16)))) (q (q (q (w 0x1cc424c88570fb2 0xf1c1a5884f0f7e 0xf1c30743378856 0x5219bc33d066e) (w 0xffc286451b92ca 0x1dd419b87cc8a1b 0x213e14a878a866f 0x215e06b841d0261)) (q (w 0x58409ac2e70269 0x216600a817b0e62 0x1f642c781e30fe1 0x17c088885908de) (w 0x5f437a817b0e62 0x17842ee8047002a 0xd2c088805f02b6 0x1cc40be86f502c2))) (q (q (w 0x11e00a833702f6 0x422088c34311b1 0xb9c099485981d2 0x1cc4099c47101ae) (w 0x17842ee871502f6 0x541a5816102b6 0x217622287cc90b7 0x26c0988599025d)) (q (w 0xc942dc80d310b2 0x19641e98a0d1096 0x1d5c3d783131172 0x1cc40be86f50fc6) (w 0x1774023871502f6 0x56c2f185d90bc2 0x216c00a834b02c2 0x44442e4047866e))))) (q (q (q (q (w 0xe241c581348137 0x17842ee809b008e 0x1cc40b0834b02b6 0x5419b871502f6) (w 0x35c42c4047867a 0x196c2dc85f1006e 0x2bd402340378cae 0x11e00a833702f6)) (q (w 0x5419b817b15e9 0xe9c3b9885c81a7 0x34c023833d0e2a 0x292206bc33702c2) (w 0x4441e980370802 0x1ebc06b836710ba 0x5f437a87e30eae 0xcf438a817b0e62))) (q (q (w 0x178445e80470706 0x34c0ad85e30bb2 0x5419b834b02c2 0xf2c09985f0806f) (w 0x177439887e30f5e 0x35e1a5815b0bc2 0x195c06b809b07a5 0x5f437a86470c8a)) (q (w 0xe0c19e871502f6 0xd2c0b080d3008e 0x10c204dc015066e 0x3a40888ad910ae) (w 0x1f8c3d787750f9a 0x177402383830e2a 0x56c2f186650bc2 0x17c1a5816101a6)))) (q (q (q (w 0x5ec398809b006e 0x5419b817d0dea 0x1f642c787f080bf 0x11c02f836306ca) (w 0x8e201bc09b006e 0x1c52023c2130106 0x3ec33c405f82d6 0x542fd409b81f2)) (q (w 0xa3c222858281a7 0x35e1b882bb1262 0xc8c18e88350f7d 0x26c34387cd0982) (w 0x1cc420d80d70bc6 0x29b4108817b0e2a 0x24c4147827101c2 0xb045938b630ae2))) (q (q (w 0x1fac3fb849d06e2 0x140a06bc7f1033e 0x59c3ce41119046 0x26a43c6412f8e5e) (w 0x4ce4fa87288263 0x67c09ac82f0411 0xcde09087d88627 0x18221a5c9cf0b55)) (q (w 0xa9c37c43678486 0x21ec28543838db2 0xe9e12186830717 0xc3418884fd0f59) (w 0xf4e14f87168797 0x1c3fd45998cde 0x17762d785ad0fee 0x14a2f8c6830e2d)))))) (q (q (q (q (q (w 0x1cc36a464581ce 0x195e04083b48c8f 0xf3a32cc0730b51 0x8643b043cf8b1a) (w 0xbf624e82fc8cb7 0xac63d082b10f29 0x102a394c4970785 0x1dd636f8773802a)) (q (w 0x572411c0e10af1 0x28c428482f81d2 0xa3c11d867c8147 0x2b8c2d4484b81c2) (w 0x48404e815a90af 0x7f62ba81fc813b 0x186242cc3cd17a5 0x10ca42dc2bd0ade))) (q (q (w 0x21761f283c3063a 0x28aa42fc0ed0865 0x2e7c39448618b16 0x2aec2a7893090c7) (w 0xb04149828f168a 0x5ec392454f8046 0x102c45881610b8e 0x2d8c5db827114da)) (q (w 0x38401182c1035a 0x2e720d6c2150a9e 0x13cc2688b650f92 0x9a44ba858906aa) (w 0xb0410d8b011972 0x6b40118b39018e 0x20d20d6c54f042a 0x2e84431486595be)))) (q (q (q (w 0x9c42b88a6d10ca 0x6dc5b18211164e 0x8c160802f0516 0x1ca4018886290cb) (w 0x218c014818c90c7 0x2ce463d80c714da 0x63601182c110ca 0x2d8c108856f16dd)) (q (w 0x8540c68cb91672 0xb042a781ad0436 0xe441e1418d8046 0x131439441ad878a) (w 0x153e01182c10b12 0xc74421824b0b51 0xfb42138729194a 0x277a125c16101c2))) (q (q (w 0x102c34e88b10a6e 0x92c2a74427826e 0x2e2c0fc822714da 0x8c16080610392) (w 0x92e145802f033e 0x1e022a7c1130c4d 0x317c2d4c3e5108e 0x3c5ce424b8496)) (q (w 0x29b2394c02f0122 0x284c1de4863814a 0x13140be80a710cb 0x664478826b06aa) (w 0x92c3948863005e 0x7e45c540a78046 0x218c0538871845a 0x8c017824b0e52))))) (q (q (q (q (w 0x31ec0fc8cb8814f 0x2ce4160822d14da 0xe2e1c585c68497 0x11245af80311069) (w 0x31c2e3c2c1173a 0x29e05380231672 0x31e06385c70045 0x171e1028bdf0411)) (q (w 0x218e2e38bc90bf9 0x724439c1f90ec1 0x21ee222802290ef 0x1bec3938073105d) (w 0xb9c431482f8db6 0x171c30188b1105e 0x29b40b0817d02f6 0x171c13388768b8f))) (q (q (w 0x8ec149819f07da 0x21ec01182c1051e 0x72452045c7814e 0x234c1e3842690c7) (w 0x5840bd84d3098a 0x32540dd887b10c6 0x171c147858b1262 0x8c16080a70526)) (q (w 0x5f41f288648377 0x13ac26281bb084f 0x171c2c58931192a 0xb04053828f0526) (w 0x99c43940a78046 0x2d020ddca6d045a 0x1ef4104819f0b16 0x1b542f281e11116)))) (q (q (q (w 0x1c945798ae309ea 0x8c160816102f6 0x171e0c683ed014e 0xe6c33e810f0279) (w 0x37c17a8a05050e 0x934224844b12f2 0x218c16d8c7b03f2 0x63416085c714da)) (q (w 0x63462f823b0046 0x218c0b0885681bf 0xa3c59c80e1033e 0x29c01182c101be) (w 0x184a06fc18d07da 0x119c23c87b71872 0x11144c287c10f6a 0x9ac4bc84c3079e))) (q (q (w 0x1845db81ab04e2 0x92c11681bb03f2 0x29c06f817d14da 0x29e01182c1031a) (w 0x112c13584c5084d 0x5f4536887100c2 0xb04147802f0442 0x37e05383751672)) (q (w 0xcf406f817d0375 0x74c65440df814e 0x72459c81991682 0x29c09ec33d057e) (w 0x6ae19e80a6831b 0x11bc4fa84c514f5 0x162c39487d90ed2 0x2ce44e9828f0b1e)))))))) (q (q (q (q (q (q (w 0x142c47d823b0fe2 0x56c2f08879117a 0x1bd416083ed00e6 0x5ec3988af5042a) (w 0xb040cd851b02c2 0xf0c04d8ade8377 0x35c09482890422 0x9a42b78571051e)) (q (w 0xb045b181b7036a 0x8ec070838a8137 0x35e1608b390526 0x5bc06b809b18bd) (w 0x1c5437a87fd0e62 0x29c3df81bb189a 0x16bc0d5818d01be 0x55c536409b814e))) (q (q (w 0x1d82053c09b1292 0x26c59c80a70452 0x316405887dc814f 0x162c2c685ad0df2) (w 0x8ec183828c8163 0x13d42f088790a16 0x16b437c873500e6 0x37e0bd817d02c2)) (q (w 0x63615d89490611 0x6340d5c5ad16e9 0x26c05380df0452 0x2ce40638292814f) (w 0x29e05380230582 0x2da430c853b1735 0xa2c123824904d2 0x10ec46940c78582)))) (q (q (q (w 0x29ca06fc3d901fa 0x2440ddc3c10a12 0xf644ff80df001e 0x24f401786190ae2) (w 0x8cc063828f00c2 0x8a45c440c78582 0x131429e40c7818e 0x2c9424288d5073a)) (q (w 0x26b45c581b30ffa 0x27ec24c88470056 0x20ba06fc22907c6 0x82430188b109ea) (w 0x6cc03681ba8367 0x128c6588a610a7a 0x5ec05889a1098e 0xfb411980df02c2))) (q (q (w 0x31c01183e3033e 0x29e04d83ed014e 0x2c64788cb112bd 0x29e04d822f014d) (w 0x1f0a063c1130c8d 0x6ee01180df8b5a 0x29b40eb8229176d 0x25144e9424b845e)) (q (w 0xe8447d823b0f7a 0x2b8c27a85e110f2 0x5ec392822f15e6 0xb04125816102fa) (w 0x29c1f6809b0376 0x6ee4258626814f 0x26e04d8223014d 0x1e82053c3e50dc9))))) (q (q (q (q (w 0x543ce879b05fa 0xa2614f87128497 0x234a15fc16b0e25 0x6c405842f589c6) (w 0x19ac2f4815e8163 0xbf618c88008363 0x24420abc1570029 0x2c1d5430782c6)) (q (w 0xe862d88a348737 0x6fa179c2f30029 0x16b430d41bf88de 0xf3e1cf89de8757) (w 0x167a198c3e30661 0x59c0b944278b5a 0x10ee2d88a8682e7 0x300217ac00905e9))) (q (q (w 0x16dc17f4485867a 0x6001800085ff 0x6ca001c16508d9 0x18a413e41b38e16) (w 0xcf213ec15d100e 0x16cc36b42f385e6 0x128e2d6866c88db 0x20f209dc5b10275)) (q (w 0x1400044c3802a 0x161728ab48003 0x20427a81131319 0x32b444044c582c2) (w 0xb6c2628303098f 0x8bc52d83ed0136 0x6aa271c023067a 0xc2415d85098452)))) (q (q (q (w 0x16b40114571867a 0x138c26285708b3f 0xc6c117892105ce 0x26c1f6859f0e6a) (w 0xcf423c847b08ee 0x8c19e82230046 0x316446444c58b1e 0x163c27a85e110f2)) (q (w 0x5f439a86f900ea 0x8c04d816102f6 0xc0c3fe84c689c7 0x8a43a48b750402) (w 0xcf4271822f0ae2 0x14ec4f243038046 0xc0c2c7858d0956 0x138c4ec849912d2))) (q (q (w 0xcf4262809b074a 0xc0e01185ad0046 0xcf2262c5ad0fb9 0x142a263c0230452) (w 0x179443c888b15a6 0x16b439a8a9f0bc2 0x13140b0822307da 0x8bc0d582bb0606)) (q (w 0x131c011817b067a 0x138e2d686f8898f 0x8c2718075098d 0x138a263c09b02fa) (w 0x20403a83ed0442 0x8a2cfc0230136 0x16b439a45b18356 0x57a2dbc4c50232)))))) (q (q (q (q (w 0xa3c070819f0b9a 0x131c15d859f031a 0x15c40d582670e92 0x8a4263822f0b6e) (w 0x16c2011c3030046 0x8a411780230ffa 0x1bac41084888047 0x1a543ea41ab8f8a)) (q (w 0xaee3e286ed0fb2 0xa32011c02306e1 0x8c16087611712 0xdc65b284d08607) (w 0x1f62263c14d0135 0x31428f822b08ca 0x111424a8b9d0f9a 0x1f8c01182c10136))) (q (q (w 0x5f437a81610eae 0x8ec147802f01c2 0xec41ad80d70a16 0x17842f288790ca2) (w 0xdc37a8075098e 0xb0404d816102fa 0xf3a017c5af0046 0x20410486031162)) (q (w 0x67c5b1844507da 0x29b4440818d04e2 0x26c09685af005e 0x1cc2017c0230582) (w 0x146c18140c58b5e 0x3140bd87fd027a 0xbe01182c1005e 0x2d8c1f680810135)))) (q (q (q (w 0x7e41818271031a 0x4d40118a6d0582 0x67c1388b6307da 0x29b40fc8303031a) (w 0x35e01780230582 0x4b63e688450fd5 0x19a41d884530861 0x1a2c205867d0ca2)) (q (w 0xf343f4858f0faa 0x2114378807700b2 0x26c0118a6d05b6 0x1f2c2c781aa826b) (w 0x8b409a86eb00b2 0x4b411d821b07da 0x74c2c4855109da 0xa4c07083b31672))) (w 0x35c22282c10392 0x16604d802f0046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679322300001981650488344075968519),(1,2170465443104858296936333092036625),(2,1711438234930470957),(3,136905371951218),(6,810744151738220686),(8,98967590600843),(9,98967590600851),(10,1572993),(16,8782600301256811104262809595412494),(17,16644579511),(19,7674741838959682371724),(23,131954348843137),(26,16241279009),(27,131950053294161),(28,693263046242609798072292769809),(35,594269253753459172555980325003),(41,70374851346454),(44,131954348843168),(46,1089998118584770729),(47,131948912058401),(48,1035929081647349934),(49,157236269858830),(51,70730683838633239379574991),(52,544755279439118145865691332752),(53,515044717463179285298995609736),(55,1094496220117393614),(56,4722830383870988599310),(74,1035947771532460059),(77,12953509966),(78,481935191062085646),(79,82209907469565501607387150),(80,1080943082922844193),(81,70374851346446),(83,941366134459334672),(84,70374851264526),(85,70370489188366),(88,69520909405721580577022087),(89,8523382168583599734931),(96,8966158069548157690003),(98,131951865372700),(99,211692274378317841),(101,94909310735715783997251610),(105,3408064),(106,3166841946425577600608726120151796729356886022),(110,166037933047822),(111,136353267327054),(117,9187564043226314096814),(127,14362787991),(128,1085496168560697563),(129,1855549574514278480),(130,106115221594269),(131,500916914189722934589693033385873897750562),(136,576519582752784426),(139,1053938529602715687),(147,14631010459),(148,14228791503),(151,1053947876390813729),(152,73146727214986086320439322),(153,12766128769493858074652),(155,3383424),(156,299615645351229325294250237986),(157,7248511041),(160,136352328237113),(166,10552618580186109968463),(167,14362787926),(168,14362869846),(169,1121502422705283232),(170,9664208929),(171,136905372213377),(172,2066283055127843782678),(173,157232310468622),(174,157232310435854),(175,157231907782670),(185,576496488377622542),(186,50032745463837),(187,576496490458316832),(191,544751652661609759083127242892),(196,91819019944070),(197,64986515114354248252702858),(199,124804368777350),(200,14905419600110310195234),(201,4929100957977402469016370397888576),(202,99515601338502),(203,136352328261805),(206,194621209362531),(212,10847144907794660253702),(214,113813212414094),(215,1044962122311000233),(216,188567989174286),(217,7895909104257549516814),(220,1040455773166362759),(221,6789226048229694767130),(222,8523413684433464967302),(223,481935193209651229),(224,128106460790951),(229,576519579531337754),(230,481918148631805966),(235,9187564022333110149301),(242,4746653365566915461945481910894726),(245,12416606359),(246,128654404575370),(247,481935193209692192),(254,136905372786861),(255,544755278406032920444406988938),(261,132504104435745),(262,129207046365387),(280,133603548545088),(283,596756922740532746383950880911),(290,11289920813158069854226),(293,73148646198845036336513074),(295,1080962878159519873),(296,133053122248883),(297,133052988022930),(302,12766061192959392145434),(305,131948912238615),(309,136904768463029),(317,576519580202450991),(318,292766963275579406),(323,136903157883037),(324,1053900591283511351),(333,16711917725),(337,100953866267494516076961806),(338,1751936541212762118),(340,7584178256),(343,487301631484064890391735115939970007236679),(344,103372086783084849256726550),(347,2028399433919380983149711151349784),(348,2434136759790973803798492227059736),(349,6774919088359793276237139554197518),(351,128649974521889),(356,105558955261975),(364,157783274373146),(369,13577348635934797389889),(372,15089887047995372142626),(373,828762948831068275),(374,70373106515997),(377,131953811882113),(378,936862535235518603),(382,132506923630797),(383,1441214007528095776),(384,105557411504145),(385,869295345477451944),(387,157236001480729),(393,91817811238926),(403,1089987120582672534),(404,12027736546106405347334),(405,12027736550504451858438),(408,1117025214511374543),(411,131956025983003),(412,3440768),(413,8523413693231168536710),(414,16644964481),(415,157785757728790),(420,8560329705974331482318),(421,576490992228941846),(422,1085496166949920910),(423,1292583126337929242),(425,1117024664621293736),(428,1819518574713471015),(430,2028466291749516073564784185065478),(435,576523977913352218),(436,262471398731836522570574807046),(440,1089998116705624230),(441,1089937637928083513),(442,131955220815950),(444,8043708236834030223382),(449,1116971876250738704),(450,828762946549137542),(451,12886179873),(453,27489938415638),(455,190221686366290),(459,1810641),(460,856725237389638869256136818714),(461,8486488680436113793171),(463,131951865233441),(464,175926222979104),(467,63225609822233),(468,120410483466397),(469,206716307136568),(471,1504246261309063238),(472,1504246261309063182),(474,1504245711217672206),(475,119859652853787),(485,199027308986435),(488,1089972277175771305),(489,1089933786348986423),(490,247613398288011824690650169360),(492,132505379938511),(495,1121528813870399654),(496,116562259992721),(500,15827788350986566361114),(501,203417369329699),(502,1425454),(503,14228791441),(504,1085497268072161425),(509,114860719424489438063583261),(514,12470404365078758055954),(515,12470512451469814947858),(517,3506304),(519,1288072926284922897),(522,1116971880478416921),(524,3948013103325701857294),(525,157232109133846),(531,4464630029828477091862),(535,188022327492678),(536,188022327492630),(537,188022327394326),(538,1540278906820018198),(541,4243043901718992781334),(542,532512),(544,16711868620),(554,35063091983885840643645482),(555,1558296054712647706),(556,1558296054712582170),(557,1558295504352788506),(559,1085473075057131536),(561,13355951674954057736271),(566,66528037625912),(569,981870486714064929),(570,247616118703174372530829410332),(574,121510733349021),(575,8560329705972183711912),(576,981851245260578873),(578,13873068569194184704056),(579,104584701487576381735493665),(580,576510785384349713),(581,30575955900957339381219707117434568721),(582,10551929466764516515865),(583,927847086018904097),(584,1080969474155085885),(585,1878051077896093722),(591,194620672491619),(592,224308023345251),(593,66528171884636),(595,15705358563),(596,13356465088610716835919),(597,16242262243),(603,111829881547431942942285874),(607,864791189852258327),(609,864789541927215151),(610,136354072633434),(622,2454431560583041301546289728946210),(625,136349106577424),(628,113260167282721),(631,774704907479539853),(632,172630640795674),(634,157232310493198),(635,968377284716372116),(644,9150670534185086943361),(645,21072592925),(646,4243161012351801942038),(650,153825742750172195952898288667683769876514),(657,8486322008206566809616),(658,133053189316777),(660,74962293200719307437859016),(661,73148498539319109830754438),(664,1657386792527921232),(673,114852675747837181495312435),(674,8707854109071897878667),(676,8486466157489234174016),(678,211692274378260497),(679,70370891898902),(681,66524816007200),(683,576511335945879578),(686,4685689757393953524971057843535898),(692,9187564043223428407462),(693,1085484072322023622),(694,11142887389289425264654),(698,16712081617),(700,70370891841550),(702,316942875637765659303654801442),(705,14362534027),(706,1558296054712647709),(712,64986847178252377344000064),(715,108207753172554966517997666),(716,8928800655104251715616),(723,4243165518152532705305),(724,113812406673550),(725,3539072),(730,8121114680),(731,1117012564825350171),(732,14351864145614343323654),(733,8486466158039661658246),(734,14499438098204019736582),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,14351864157160289263626),(740,3449143),(741,1360145918250639407),(743,3547451),(744,14832853192),(745,8117553796213210980506),(748,3449113),(750,16241401970),(751,1085487920612253835),(755,576504185160417297),(756,3547423),(757,576491542320398358),(758,3187043),(759,3187015),(760,1288162541985783837),(761,4722911466257004249113),(764,74962034874235885373218976),(765,3408000),(768,3473536),(770,1040455772025577647),(771,282280554095039643588122443794),(772,70372099964954),(774,1441280536504778808),(775,136903157612701),(776,549957784193497929607120731413282958934050),(777,4722884447410435317786),(779,3547447),(780,1121530463808970936),(782,12765664862997775466522),(783,14942159963120948363279),(784,132505916407953),(785,2842939),(786,1711434386572542012),(787,70370891874326),(789,576520132038836253),(790,4362485802),(791,62129588469840),(792,3547457),(793,4722884455657577693222),(794,16617114724944771795730637837180223498),(795,576524531696156754),(796,3318099),(797,14942313105852063088706),(798,15052993570294320398402),(799,66528239034471),(801,8634008572235994972295),(802,576510783773736985),(804,1288059731944095769),(805,3023183),(807,616566683452012788372642512950),(808,3481935),(809,3514703),(811,1504245711217672239),(812,211690075355004945),(813,1085466478256709800),(814,7084247865269100265536),(815,1044962122311065646),(817,132506990739668),(818,3449175),(819,409872651033772046),(820,3514711),(823,70373106712608),(824,1053938531213328399),(825,3514715),(826,66528171753532),(827,1044962122311065775),(828,1080944184179867760),(829,1396163716999209010),(830,70372771119130),(831,132505916383377),(833,157233853997081),(834,62129588264977),(835,3449191),(836,3481959),(837,3473521),(838,828762948898177171),(839,62129588420650),(840,576496490122625049),(841,3022976),(842,100949475365900790123339790),(844,7708172342584394489531290641326106),(845,113254932684833),(847,1089971726882881671),(848,3481969),(849,3481963),(850,70376328331344),(851,70373106745376),(852,13208337187768711700553),(853,3449203),(854,2434178864865653283477311055216692),(855,70371898638374),(856,21475369016),(858,70372771053594),(859,1288077325875019802),(860,188022327369750),(861,188022327492633),(863,391846155748876313),(864,70374583222327),(866,1121528264248836264),(867,114363102478407),(869,4722659249833927426065),(870,576504185160384529),(871,2066283061724913541134),(872,62126769537056),(873,576523978249003034),(879,235851083202582),(880,16443654324),(895,98967590600728),(896,16711819471),(901,10470162465),(910,1117025764601888824),(911,101167352037427),(923,1288149350664634390),(924,8892375600151817486536),(926,10552519474048621871126),(928,132505044336838),(929,576474497675304974),(930,936862535571259531),(931,10552573555734372728864),(932,16174817326),(933,70376865202232),(934,981864992377716826),(936,1288077326546059289),(938,1932092074401251350),(940,106115489857593),(942,7600761190282103619606),(944,98968060395688),(947,63779258589244),(949,1121528813198770333),(950,10552519508133482332182),(951,7896134314484682907814),(952,1121529913448865973),(953,3506368),(954,105558955311126),(956,1062238995113066032879649374222),(960,120960172171409),(995,1657391190910001255),(996,824254950485975175),(1000,1121528813803233487),(1008,199018785882147),(1023,196819561537571),(1025,113813011112078),(1026,166029410254865),(1027,3383583),(1028,2629919),(1029,16107184152),(1030,1058451471387484224),(1031,157236269940758),(1032,1288072927291588630),(1033,7018560560291902968519433935601686),(1034,3449209),(1035,576504184959090705),(1036,133606435250377),(1037,1693419988130340967),(1038,126458467762203),(1039,2744448),(1040,14362001441),(1041,83021718093838),(1042,3088512),(1043,132506789314720),(1044,70370891874318),(1045,10552406904956309332022),(1046,995409880751382726),(1048,9150666051479267770566),(1049,886434588447054839993682411584),(1050,116562125701262),(1051,96216797241383),(1052,12416614571),(1053,954876934080757899),(1055,1360143716006092842),(1056,869298094256513184),(1057,70374583222294),(1058,576517382991372310),(1059,121509995208846),(1060,1414189110893363247),(1062,119852807938071),(1063,8855238887383789076534),(1064,157236269940750),(1065,166033436827662),(1066,113812742217870),(1068,12322933991431280402446),(1069,9187573055923462529205),(1070,12618505271264322183190),(1071,1540278906014588953),(1072,1058446528887308434),(1075,21475368992),(1076,4722659249833591963674),(1077,132506990739663),(1078,1040449725315334286),(1079,2028466291749516060052333485178886),(1082,8634112159971199967296),(1084,3416379),(1087,864771402066083904),(1091,121510733422799),(1092,1040449725382910154),(1093,3481903),(1095,120410953343179),(1101,2810167),(1106,8966158076143683952815),(1107,1292596318665228310),(1109,3547439),(1110,1040432131183337622),(1111,3416445),(1112,3514655),(1113,136905573728425),(1117,2213857014314992615446),(1118,3416411),(1120,4243165518152533065754),(1124,16644055086),(1130,7822356349788219818144),(1132,391851652635893774),(1133,136351656190009),(1134,113813212414112),(1135,1044962120432017583),(1136,1040432130981970062),(1137,8929260079443331440723),(1145,126454307012635),(1148,1040445877024571527),(1150,8634058125027579117706),(1151,8486484158686758821927),(1154,4243021383169959215126),(1156,16624574905800796888285198),(1158,136123913954134861145157962233594213646345),(1159,3416435),(1161,1360145914492403726),(1162,1288079526509010976),(1164,132505110683753),(1166,120410483171473),(1168,1117021362126258219),(1169,1085485721589465289),(1170,16174973137),(1175,927808048926761015),(1176,75264561576132708304052391),(1177,1666395090623021111),(1179,136353804820680),(1181,1414193508939915290),(1182,9187564044323611140274),(1184,3416427),(1185,172627016982570),(1186,136905372819687),(1188,103916131229862),(1189,93700311349817185785012246),(1190,1711429987989159996),(1191,129205501902912),(1194,1080969475833266320),(1196,105563585773629),(1197,16644751565),(1200,8671005660219488985293),(1203,1040449725315760270),(1204,14765596832),(1206,9150670557827942711496),(1207,14832722120),(1208,3948013102772791779342),(1209,1761484),(1210,13826056343),(1212,2040012),(1214,299615645683329272013247643682),(1215,819750799357165583),(1216,1288077324331466777),(1218,120960037953681),(1221,2028466290842674116885172300431366),(1223,136903090479249),(1224,130307833176236),(1225,1630365194696540234),(1226,13758603409),(1227,1085496168627806416),(1230,1040449725517127830),(1231,8486322025257252274310),(1244,1040449725516931207),(1246,1842008533760172038),(1248,175929981149225),(1254,14765654049),(1256,109413756493959),(1258,916150591401302634678472015922),(1260,132505916858528),(1261,13208413754460270772294),(1262,100616656699542),(1267,1040455772629557383),(1272,75264598469620855723155623),(1273,111838699131638170830815314),(1274,190221686366282),(1277,14295892128),(1278,4722884453457749270607),(1279,1121528814205984976),(1281,1288072926284955665),(1282,14832697501),(1284,1288079522884927505),(1285,4169446095851568209937),(1287,1288079527045947424),(1288,8634058125577939419334),(1290,9187564044875917402320),(1296,869294795721416758),(1298,17780452892580513814275791073520713762),(1300,14362787863),(1301,1089971726278901906),(1302,391858249235832846),(1304,1121523315976560841),(1305,932356186829086859),(1308,14765260881),(1309,1288077323928805393),(1310,1085496168560591049),(1312,72542670448848202592682128),(1315,1053938531213361290),(1317,1089999768255258822),(1319,9150666051479267508390),(1322,132505916833952),(1325,132506856513737),(1327,117659757895814),(1328,1044962122311327951),(1329,1035945575999725770),(1333,1288077325875019790),(1334,1121502422705299616),(1335,127006881923177),(1336,238050374582294),(1337,1085496168627699915),(1338,1058460275534569670),(1342,1085496167017054313),(1343,12765628834750780792858),(1344,66499000698578623949652111),(1346,1040445326933483655),(1348,1630361895557480459),(1349,1117024664487215302),(1350,136905372819688),(1351,1540294300586926102),(1353,120960171901073),(1355,7121294492848293650486),(1364,1121522765751042255),(1365,1085481323207401670),(1367,1089998118115131558),(1368,1396179110161997846),(1369,98416425255046),(1373,1040432681274695830),(1376,1040455773166624934),(1382,576504186167099414),(1383,73148498413213370851410063),(1384,8523413693231168536719),(1391,126458200121478),(1393,113259361722383),(1396,12322888959833724805134),(1397,13577380161131920351249),(1400,188022327492663),(1402,131951865233435),(1403,4464630029828477206584),(1404,927847080649941007),(1405,1089967324742025232),(1406,1089970077414260850),(1409,864790096045736000),(1410,8043645166094993940544),(1411,1094503917571063974),(1413,788225053686874250),(1415,136355080093864),(1416,833266548525547670),(1417,12322906976431257542726),(1418,923341288442667156),(1424,8486321992267675230262),(1428,13577380165530571071591),(1430,4464639043075850993704),(1431,136355549880488),(1432,16108036281),(1433,1630362445917470767),(1434,1058466322915647630),(1440,1089972277175812262),(1441,132505177284623),(1442,75264635363083714307678358),(1443,1085473625283657782),(1444,100066027552795),(1445,100059182276625),(1447,120960709157024),(1451,1657391190910009447),(1452,1121523863517569184),(1455,101167351849095),(1456,133603548414016),(1459,1040432130981437511),(1463,106114953109646),(1470,13355924648408021327914),(1471,14832820381),(1475,74962256293718160435437736),(1478,8929151952371149840465),(1481,1089990967061004381),(1482,1116992770998689846),(1484,13872496542763753201720),(1488,968375087236792467),(1489,1040432681274720431),(1491,1121521114201645228),(1493,15705260147),(1498,98967590625448),(1500,8486430115490425069607),(1502,14631010331),(1507,1292596872448065586),(1511,14361747479),(1512,1053942371987087403),(1513,1504246261309030414),(1515,810742502202146832),(1516,1035926881885814886),(1517,1089937637928017975),(1522,166033436827665),(1524,1396163716999208998),(1526,11806492703664571342873),(1527,13577312602188029632529),(1529,1630365194696540207),(1530,126450682830881),(1535,222109000056931),(1538,1040445877024596103),(1539,1914089222441812010),(1544,702640709861343247),(1550,1035948325181448397),(1552,106115490054301),(1553,16711917787),(1555,1558308699096408093),(1557,136905372696736),(1560,16711393425),(1561,6936682921528617173085),(1566,206716776947813),(1567,981902378725490711),(1571,8634098644228005576842),(1572,13208332681419566997542),(1574,1080962878159519856),(1575,12080996520),(1582,1080992560945946667),(1590,136354072559643),(1592,10552465437452847923232),(1595,128649974702103),(1606,1022435325195247754),(1608,990912328638873675),(1609,8117553796212875042955),(1612,9150666051479267893455),(1616,119860592492571),(1618,1040449725651345550),(1623,15771320344),(1625,6936745975222539288715),(1635,127008761110697),(1639,190771374735389),(1643,9150512881256066572303),(1645,1117010369292337312),(1646,74962256217145972794589328),(1654,132505984000209),(1655,119856431841313),(1658,1288079523153321998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9a06bc38b0e59 0x35e06b88450716 0x4b604d86cd0dd5 0x1cb437888f3102d) (w 0x584017812d108a 0x111404d817b02fa 0x24c2096c0590046 0x384147829313e2)) (q (w 0x4b601182c1025a 0x44c09ac2e70375 0x2bd409a413d8db6 0x8c01782c10e62) (w 0x4d602c817b02c2 0x2aea0c6c4450045 0x6ae01182c11046 0x134c0cf876f099d))) (q (q (w 0x6ac1f6848b0366 0xb041d2818d00ea 0x5f40b08023005e 0xf34096805902f6) (w 0xb0409e809b026a 0x5f40b08023005e 0x292a017c05902f6 0x18449e885b12ea)) (q (w 0xb0404d83a5051e 0x8a411783030046 0x75c1814059805e 0x8c536822f03f2) (w 0x2a3402c4061805e 0xbc1118023127a 0x15a422280d680b3 0x58404d80e10516)))) (q (q (q (w 0xc0c0bd802302ae 0xbc030822f0452 0xa4a02cc0590476 0xfb457180590626) (w 0x8cc04d83a50446 0x18401181570582 0x4fc1c34023805e 0x39c3c1402f82c2)) (q (w 0x12c0a240598e1a 0x6ba025c12b024e 0xa9c3ee406183a6 0x35e0e489dc8137) (w 0xbe0b0804b005d 0xdfa025c0510255 0x3c049412780aa 0x454390412b8016))) (q (q (w 0xd840a483b0822b 0xa843fc412d94fe 0x1ad209ac78b0f3e 0xa841d0413d8242) (w 0x6365388696828b 0x1e5c3c984890dc9 0x39c38241ab802a 0x6ce04087be835f)) (q (w 0x126024804b0285 0x10ba025c21f0cb5 0x110c4b641438646 0xa0c44d843483af) (w 0x10941cb87388457 0x544011814e845b 0x11e0f4804682a3 0xcb41ec87451245))))) (q (q (q (q (w 0xa2e1c6847484e3 0x1a62147c99512e5 0x17ec09e86c3117a 0x24ea09ec121026e) (w 0x1e22160c5850c46 0x1e2c39086e31416 0x1ecc28a87f48607 0x135426c84d70ebe)) (q (w 0xc4e29b8535095e 0x14c2196c3610761 0x191438b437f8a26 0xece0f087bc871b) (w 0x1ad21e7c8b10ef1 0x229c20d43d983c2 0x1c3414f8796884b 0x1226090878288eb))) (q (q (w 0x5437a816d0041 0x1e7c3ab87e30f5e 0x59e0b387308917 0x34c3b983cf0925) (w 0x175a249c08106c2 0xec06c83290bde 0x42c086841f04b6 0x28b42f180bd0bb2)) (q (w 0x1764086403b82ba 0x57401d85e30032 0x6615380e70d9e 0x12ea01dc1570189) (w 0x8c39140bd855e 0x36615382b30e42 0x1ba085c69b0f25 0x36437d410d8b1a)))) (q (q (q (w 0x71c0e184bc81b3 0xabe590878884b7 0x1e7a194c0150b55 0xc0437240a18142) (w 0x22442a441f82aa 0x28aa257c02310fe 0x12bc019c0330062 0x2d82257c02310fe)) (q (w 0x13e452383ed0986 0xc411882950046 0x8c04483e50786 0x8c40da80b08463) (w 0x12bc04483e511f2 0xfb2044c02310fe 0xc042bc40b18c86 0x8c118c01501c2))) (q (q (w 0x18044458be48603 0x1b94011879d002a 0x8c43f80b10046 0xd6c01983c48163) (w 0x162c3d083ff08b6 0x48400a840b0ce6 0x2182019c0230f2e 0x163c01980290056)) (q (w 0x224011887f0162 0x183a019c0230f2a 0x1cc37a40898e02 0x12be0b587188163) (w 0x12f619b87510e29 0x130e1d08809101d 0x2260b08089070d 0x190a194c0230651)))))) (q (q (q (q (q (w 0x107420344c78012 0x1e84613872289af 0x13b6011838689b3 0x293a28ac19912a9) (w 0x1842265c4cb03aa 0x3642bf425784ae 0x16cc412855f0b66 0x187c5ff40d98e6a)) (q (w 0x2fcc0f08853107e 0x19c40c896e8a37 0x147e0378333077a 0x39c4074397872e) (w 0x49c27783a28a63 0xe8e1e38918824f 0x13be03682110545 0x9fa2a8c64b15d5))) (q (q (w 0x8f41d0867d028e 0x16ac30b86310532 0x1ab4299414785c2 0x250c27f862d0a82) (w 0x173c34586a30d42 0xb843b384210b56 0x8f6289813b0712 0xe2411e83471449)) (q (w 0x1ac41548533053a 0x16ac318868b0d42 0x4ec17087670842 0x1f9c3d9875f0a26) (w 0x51c3fa852d067a 0x1e8a09dc52d067a 0x1d41964147895e 0xa660ee8b2c847b)))) (q (q (q (w 0x210214ec0e70a99 0x64098415382a6 0x4c616d87588033 0x8c3c680350719) (w 0x30aa196c7db0bba 0x17742d543899846 0x1cc1c6c15d0bd2 0x8c3c6877701ce)) (q (w 0x46c28d4421806a 0x1804313888b0d46 0x1d6c3fb80e70b5e 0xd4011878d0f62) (w 0x1bdc2c782330fe6 0x1c5c19687770842 0x1e8401a843c865b 0x1e32196c32d0843))) (q (q (w 0xa9c14043d387a6 0x150621e87a0895f 0x1e8401185f10f19 0x5842d5843d0bd2) (w 0x5ec2b8c7330bba 0x16262ee86b48aff 0x622cfc5e70f81 0x25cc03687cf08da)) (q (w 0x1a450283dd108e 0x1fec2cf83a5162a 0x2bf438b82c504da 0x86c57d82970fee) (w 0x88439982150446 0x162416d82e70612 0xbdc011878d0afe 0x1ad200cc5dd065a))))) (q (q (q (q (w 0x177400c87a105c2 0xf761f183c08033 0x162620080f11025 0x23f22cfc2651159) (w 0xe822d8c3c500b6 0x1fea2e3c2a1006a 0x1e843378373088a 0xd41968223002a)) (q (w 0x72426743738f9e 0xf5c53a41c983a6 0x13de13684f68b9b 0x86c57e82ef0612) (w 0xcb4210821502f6 0x406a45d78f9e 0x40c2ec85db09c2 0x1d6c5c68339026e))) (q (q (w 0x1e3415387e50f62 0xccc46e40018046 0x111438b87fb0002 0x88457d89730702) (w 0x1fdc3e7832d05ee 0x464173842106e6 0x175c39985711726 0x62ee858f0fb6)) (q (w 0x134c1108a611719 0x1a7421e85330f42 0x1fcc09b82a90a26 0xd419680010956) (w 0x17741b987f70f9e 0x1f6c01a86448003 0xb8417f40d58bba 0x1e3401187a105ff)))) (q (q (q (w 0xd409b862901aa 0x3562c787170bba 0x1fda1b9c57f0a81 0x67c5f440d581aa) (w 0xcb4111854089c3 0x153a06ac0d5006a 0xd417787330bba 0x15042bf83088a83)) (q (w 0x8c3c6800101ee 0xcb410d821515fa 0x1b41c64571852e 0x1e3400080f7006a) (w 0x20dc0ac438d8046 0xcb401a81130032 0x1e3400080f70ae2 0xe340bd87330046))) (q (q (w 0x185c27084cc8033 0x16cc42185ab063a 0xc2416287fb165e 0x407b80190a82) (w 0x2bf4011878d0956 0x88c3fb821b042a 0x662b880d5065a 0x134455d89d114bd)) (q (w 0x10ac19681b7051a 0x19bc14b84ab0002 0x5401a87a101aa 0xd433783d30032) (w 0x600c87a1002a 0xd417b80150b31 0x3561e382a88033 0x1e820acc0190f41))))))) (q (q (q (q (q (q (w 0x6619680190446 0xdca154c2a708d9 0xaa438b4035806a 0x643fb89790ff6) (w 0x6600087ed062a 0xdce000846d0fd9 0x1e8409b86290b8d 0x88c196438d802a)) (q (w 0x2f6c1b987f7071a 0x13cc5ac8afc86e7 0x88c10d8215006a 0x1fec00c8001065a) (w 0x1082000c15906e6 0x6000878d0046 0x12200cc0510cb9 0x2524136858316fe))) (q (q (w 0xd65d188ad036e 0x2bac0acc4d309dd 0x2c0c10c879f079a 0x19441fd8723006a) (w 0x21e445e88af0d42 0x4840af85e10bca 0x162c000858f0f2e 0x23404187930dca)) (q (w 0x73c070801510fe 0x22b4470806d1746 0x7ec61940358046 0x4c26c838f03f2) (w 0x1e8c2f082bd117a 0x1e5c090842702be 0x162c2c7880d0002 0x6c2009c2970046)))) (q (q (q (w 0x6c63cb82b10242 0x3e405f80130f29 0x73c0368019006a 0x3845d1802311c2) (w 0xc7457b4013915a 0x8c2c783710f2e 0xaf43d1858b0002 0x62c3ca81cf176a)) (q (w 0x6dc00981e703d2 0x4e5d182970046 0x134c5d3874b0f45 0xa458584cf09a2) (w 0xa5c00980090062 0x8c00a88ad1746 0x543a54013836e 0x1b9403a83008033))) (q (q (w 0x16fa01ac023044a 0xa9429982d303ea 0x16ac304869d0b9e 0xad401a879f026e) (w 0x133c0ec84d30032 0x5c01887c90f26 0x28ac43f803304aa 0x1e4439f801504a6)) (q (w 0x4c11d81b70f32 0x73c16540178046 0x6dc01182471682 0x160c00b40198026) (w 0x15dc0db80191456 0x6640f8858802f 0x1a7432881590a6d 0xd61e681370c02))))) (q (q (q (q (w 0x1b42c780e90361 0x2d041618b031616 0x4c0db800f048e 0x8c00b87a30f2a) (w 0xb4c2ce8546817f 0x1a742e7890f0a66 0x126c09b85ab0bf6 0x133c26881d909a6)) (q (w 0x11c43f80310f92 0x6640cd85690f3e 0x1e8c05f82531456 0x8ec0db8015002e) (w 0x1c1401180010026 0x2d0200bc0230eca 0x2fe0cd82191662 0x11c02a85390a1d))) (q (q (w 0x2fc3b08247032a 0x6dc01186770372 0x23842c585250026 0x5742af8bc680ab) (w 0x15a437281690f46 0x2acc02380830e0a 0x9945158b5f01c2 0x8ec0db8761048e)) (q (w 0x8c2c580010026 0xd43c9404780da 0x1b940f580cd133a 0x85c5a082530f3e) (w 0x126c023819b0432 0x6dc00a88e100aa 0x162c29280230026 0x91c2c88a2a806b)))) (q (q (q (w 0x149401a81e9189e 0x162c00981b70046 0x8c3b2858b002e 0x8c10787648027) (w 0xd64ba8604802f 0xd456088430f29 0x12ac302831d002a 0x8c3b281b70026)) (q (w 0x5a4207403581c2 0x3c01a8a2a808f 0x4c0db8017148e 0x216200bc0230eca) (w 0x3a43a140558aa2 0x1543c98ac10f2a 0x85c3cf86e50e0a 0x22b41328b030096))) (q (q (w 0x18403680351576 0x134c18e801711c2 0x5425586770c0a 0x8c0098765036e) (w 0x93411888ac802f 0x5c047808d10fe 0x10ca01ac0230eca 0x25c4391405596ce)) (q (w 0x163408687970092 0x9b4382858302d2 0x24c10c80111292 0xa43c986e50256) (w 0x99402540498046 0x1e740ea8049115a 0x5c37280350026 0x1260118765036e)))))) (q (q (q (q (q (w 0x4412489751159 0xb4049821f0432 0x1d9400b804911be 0x4601186e5006a) (w 0xb65d182490095 0x8c00b87650022 0x134c3498aea8023 0x126372879f002a)) (q (w 0x12446f831d0031 0x443cf8765002a 0x8c37280350f26 0x331c0e788a48023) (w 0x23840fb80170472 0x6601187650022 0x3c004896701f9 0x5fc4ec403580b6))) (q (q (w 0x442024c023021a 0xcec24d858d160a 0x13401a87930092 0x1e7400a800900ae) (w 0x4c136894903b2 0x2c0c12488ad005a 0x23840fb8019043e 0x1d9400b81b70022)) (q (w 0x6dc0088a470046 0x4601180130eca 0x10ca00cc0750f25 0x126c3348111075a) (w 0xd43c9833b0816 0x7643ce801501c2 0x23840db86710012 0x4c3b2801100da)))) (q (q (q (w 0x64a016c0230f2a 0x238400b88ad01ae 0x2401680230eca 0x4403680130ce2) (w 0xb60118765036e 0x74c46f83330031 0xd400c40498046 0x2c0c12488ad0316)) (q (w 0x23840fb802d0092 0x6dc372801100da 0x4600b80230eca 0x1e4c017818d16f9) (w 0x16344b3810d0f2e 0x20c47081d900b6 0x4c3ce80f9191a 0x9b445680e11292))) (q (q (w 0xaf40db84cb0936 0x2c0c00b82491746 0x1d941128217043a 0x152009c0110046) (w 0x1e54205874b0cd2 0xa5c15e87a30026 0x9244568ba301c2 0x5410b821d1606)) (q (w 0x4400b80230eca 0x1c642af863e8023 0x662c580008027 0x2224009c7110026) (w 0x1c24222897306da 0x4dc34e8b28805b 0x1c6438985ad005f 0x25b438a4035888a))))) (q (q (q (q (w 0x110c2228395006a 0x10fc384812912e6 0x58442840358e22 0xe742c689d90e1a) (w 0x110c1e0896d00da 0x10fc384812912e6 0x1c642d685ab0bd2 0x1c5201ac035088a)) (q (w 0x4dc34e80351652 0x1c6438887130b5a 0x1b1c4ed4035888a 0x4a42d986010d12) (w 0x111438c843f0e12 0x97c0f884dc8093 0x1a8c2bd85a109fe 0x180420e86b30d86))) (q (q (w 0x16d42518637026e 0x25b4288855f0b5a 0x1c641c087070dfa 0xc4a025c711093a) (w 0x276c27e81f30686 0x1a2435180bd0222 0x158c2b0835b0d3a 0x18fc02481370c02)) (q (w 0x12c38a85b309aa 0x1c4401a8001093a 0x1c64221842b0e1e 0x4a44b98381088a) (w 0xd6389843f0e12 0x10f442987490e09 0xe4c4ec81610e26 0x16ac4558ca500da)))) (q (q (q (w 0x10fc09480351112 0x264a024c9730e12 0x12438a8a8b0936 0x1c4c22286010d46) (w 0xd4444835b0666 0xd6384843f0252 0xd4024c5ad0e31 0xb438a4035888a)) (q (w 0x1c2409480350662 0x4a016c43f088a 0x14840eb4013888a 0x11140098715124a) (w 0x15ea009c43f12e6 0x42af85ad104a 0x134c22287190b16 0x27ca01ac97305fa))) (q (q (w 0x25f42df83fd0bda 0x1c12025c55f03ea 0x1bec31e82e91842 0x12c251846f08d2) (w 0x1c1c37e82db04be 0xce435582970e1e 0x12e26f81c70b66 0x14744be863b04ad)) (q (w 0x12c2d185a108d2 0x157c38787070dfa 0xce435581370d86 0x32bc26f81c70b66) (w 0x16d409b86b30af6 0x25cc1c080010abe 0x16cc00984b509f2 0xd438a84450e32)))))))) (q (q (q (q (q (q (q (w 0x144433140138b16 0x1d9c2d084d30e2a 0x163400040358af6 0x10fc01a855f0097) (w 0x1b0c35984450e32 0xd60098713026e 0x1b6452a86850e29 0x1bec382828f02f6)) (q (w 0x10fc01a82e705c2 0x17440098713005a 0x111438c85ad0886 0xc743288b12806b) (w 0x16cc1e688310c02 0x1d44b8404d8a5a 0x26140bd86d90df6 0x10f4382405582c2))) (q (q (w 0x25cc4ec816100aa 0x1c4c01680350e1a 0xb9c33a405b8026 0x147c37d800100c3) (w 0x249402d8467140a 0x111438c843f0886 0x1a8c254405b806a 0x1b642d68601009a)) (q (w 0x144c31586fb051e 0xd842d6805b0e2a 0x1c6422180350e1a 0xb40098713088a) (w 0x1362af8766806b 0x16cc009802f0e25 0xd438884450e32 0x10742d1402f8e2a)))) (q (q (q (w 0x8fc15b84dd05c2 0x1412d85470486 0x1b0c34386ab0af6 0x4dc19c86370d66) (w 0x12742d685b50abe 0x1c3c38386fd0002 0x1638c87110702 0x58402a88670e09)) (q (w 0x1634386806f13b2 0xe942d685ab0c62 0xd401780050e32 0x25cc0098713005a) (w 0xc5c1384005888a 0xb611d8ba28027 0x10f2017c81f1625 0x8c514405582da))) (q (q (w 0x6b4032802680b7 0x7842be402787b6 0x90c120851a80cb 0x180403288ab0d46) (w 0x1d43bf408f8b56 0xb1413940938dc6 0x1c54076878a817b 0x35e004833a817f)) (q (w 0x3f62bc854f1821 0x111445d80ed029d 0x1dac397811905ce 0x1c4c3f481a51856) (w 0xe2425587d701d6 0x1c0ab853f0486 0x5401187890402 0x16b4490410d8fe2))))) (q (q (q (q (w 0x7842d78201021a 0x1be03789d88257 0x1e2a0acc5af0de9 0x5fe00a80230b5e) (w 0x1e3a0c5c5af0fc5 0x1534073818d8b5a 0x5840ab804909c6 0x120c9c0150046)) (q (w 0x594063419581ce 0x1cc367818c818f 0x58401184e30092 0x9420cdc01502fa) (w 0x8c0c641b18a7e 0x16b43f7418d802a 0x74e222814e8373 0x1b43dd835b07b9))) (q (q (w 0x1cb40e681bf02ea 0xc2416d82ef012a 0x8bc5ec82c50fd2 0x8cc0c983890452) (w 0x14fc25580eb0256 0x80400a8023000e 0x64c1c488ff03ab 0x14fc25580eb0256)) (q (w 0x8cc1008023000e 0x1b41ee41d7802a 0x5d40e6877f06b6 0xbbc3908119037e) (w 0xb1447f830905b6 0x6943c48b470712 0x4ac119819303ae 0x1c29f84ab01d6)))) (q (q (q (w 0x5d610080150046 0xd8418e87410efd 0x140c260878306b6 0x1e243c382af0712) (w 0x6fe00380150046 0x127427f859308a9 0x8142fe8941000e 0xe240ea87d483af)) (q (w 0x1a1c0df810d03ae 0x8142fe85ff1282 0x14fc25580eb02ea 0x14b41008023000e) (w 0x4ac00a82330326 0x5d62d687f4821b 0xf8c58789970931 0x4037814e837f))) (q (q (w 0x2df41da849d0646 0x54011844f06c2 0xf1c574814e80df 0x54011849913b2) (w 0x26441aa853c83ab 0x13140ea8ced0ba2 0x6fc06f807700de 0x17f430189410ca6)) (q (w 0x64c11781b9107e 0x138c114818d0256 0x4340ba80150466 0x13142db8a7e80df) (w 0x6fe23385d1140a 0x11fa0eaca390831 0x126429d858d0956 0x22f40df81d5098a)))))) (q (q (q (q (q (w 0x8c03b82070bfa 0x4ac0c9822f0402 0x5d400a823309c6 0x1de0378a5b021a) (w 0xc6c2e8806712b5 0x37c1f189fb0932 0x4340378a5b00ee 0x4ac00a82330326)) (q (w 0x1de2d787f080df 0x2fa086c5af0fb1 0x5d600a80230b5e 0x31a0c9c11305b1) (w 0x5ec06281590256 0x6fe00a806f02fa 0x1b404085a906e9 0xbcc18482db039a))) (q (q (w 0x44c0638159044e 0x1bc03b812b002a 0x5a414e40c7837e 0x1bc0bf812b0e2a) (w 0x4ac61881588257 0x1bc06380c5067a 0x1b7c30a406f8b5e 0x3b40d283230506)) (q (w 0x31e00a8023029e 0x1cb404a8ccf08ad 0x112c6158a0508ce 0x1c9204ac7d511c6) (w 0x19cc233876b0b0a 0x1edc30a83ff1856 0x2540d280c70506 0x42c780ed0486)))) (q (q (q (w 0x8c0a7806f0b16 0x4644604095802a 0xc8c233876b0e42 0x1dfc3c187871856) (w 0x162c000858f012a 0x54011814f00de 0x31e4a2806e812b 0x2541f1896112f1)) (q (w 0x25622280c700de 0xb6c16a81190189 0x290418485cf1862 0x143454782970cd6) (w 0x31e0bf8243002a 0x66416385731165 0x5d40868449018e 0x404a8445029e))) (q (q (w 0x54011858f0b16 0xda04ac06f0402 0xb9c1604037879a 0x119c3b586fb0232) (w 0x1c341ff87031856 0x8c002814f0712 0x202c04a8007002a 0x55c4054007812a)) (q (w 0xe9c0004095800e 0x1bc062858b018f 0x1c0ab801502f6 0x1c0ab817f012a) (w 0x39c0b48658800f 0x5419e823309c6 0x256003818d0092 0x11fa095c2330029))))) (q (q (q (q (w 0x5401185050a72 0x6940dc806f0402 0x55e0038095031a 0x66c39a82790715) (w 0x63400a816102f6 0x1cd450288268333 0x1240c68007074e 0x139c1218199000e)) (q (w 0x6940dc858b0002 0x126003806f031a 0x6442e080bb05a9 0x151c0ed81df0b2a) (w 0x173c48782070a96 0xa8c32a864d1156 0x63400082430936 0x67c12a802308fe))) (q (q (w 0x1ecc0d181a10302 0x6940dc858b0fce 0xf1c00a8201031a 0x14f41f18cd701be) (w 0x55c09580950092 0xcf42d6800700de 0x142419e4049800e 0x12600380150092)) (q (w 0xcf4024822f0029 0x2040314007800e 0x18e0ca8bce8093 0x2322037c0750d29) (w 0xdc0ac4095800e 0x1c1f682230442 0x1c3a44037802a 0x109401d40bb802a)))) (q (q (q (w 0x202c031803b82f6 0x9ac3b883090002 0x93c179817f012a 0x5410d80bb042a) (w 0x5fa06fc00707da 0x8c2228a290076 0x2ec04a880b002a 0x31408989048077)) (q (w 0xec18482db05de 0x85412782f302fe 0x28a400383ed0436 0x8c04a80bb088a) (w 0xdc11e403b802a 0x6b42f283750ca2 0x162c08680771412 0x202c01d80010b1a))) (q (q (w 0x56422289791452 0xfb410880bb0442 0x5401181c1000e 0xde04a819f01be) (w 0x2ec40580c702fd 0x93c17981048077 0x5410d80bb042a 0x312063c00707da)) (q (w 0xee05d80c70076 0x4240f981e31219 0x1f8427e85030072 0xef405e835b01a2) (w 0x125424b81270aaa 0x954179818b0612 0x17642f0894112f2 0x134424d84010616))))))) (q (q (q (q (q (q (w 0xc74583852700ee 0x10c40b2880b11b2 0x43467a85e30cca 0x31411081590b1a) (w 0xdc109806d018e 0x53c0bf856f00c6 0x93c04a8023088a 0xfb400a821b042a)) (q (w 0xe605d803b000e 0x23740c1800306e9 0xe416d83050d7e 0x236418e8b0700ee) (w 0x11144bc880b029e 0x1b401d858d021a 0x25401180370426 0x31c06281650316))) (q (q (w 0xfb400a822102b2 0x1dc2001c0bb000e 0x85412780950d8a 0xfb400a821b0176) (w 0xe01d8003000e 0x76412181930835 0x1afc06240378006 0xc0ec82db05de)) (q (w 0x202c00a8023029e 0x7b429385448073 0x54c24a84970b16 0x8545da89790072) (w 0x1c1f682230436 0x11140018095002a 0xdc062403b812a 0x5fc01d800102f6)))) (q (q (q (w 0x11140a781751016 0xfb41118023012a 0xc2201bc015000e 0x86c5da80370072) (w 0x111410a82f30006 0x1c1f68223012a 0x1e2d58003802a 0x1343cf40158c2e)) (q (w 0x59c35340378f3a 0xe6001879f0922 0x19f42ab86c30a85 0x14da01dc003026e) (w 0x4dc34e84df0792 0x204414404d8006 0x12f43cf40778006 0x2ee001840a812b))) (q (q (w 0x1b3205ec0030d49 0x15437640c58006 0x6140c08908818f 0x157c31b40d18306) (w 0xb5206fc00307fe 0xec2082c12105c2 0xc7c1ae886f00f6 0x4742c44109864a)) (q (w 0x476419879e821b 0x49e1bb847d1925 0xd9c12182030695 0x15bc000412b8006) (w 0x55e2ad800082a7 0x12aa0acc4a50001 0x156400041658a7e 0x5d6001858082cf))))) (q (q (q (q (w 0x105a0bfc0030af5 0x104c000418b8a7e 0x64e00185a4831b 0x168a0ccc0030b41) (w 0x934000419b8006 0x6fe00185788373 0x17ca0e0c0030bd5 0xc36041cd8006)) (q (w 0x4de001813683ab 0x17ea0ebc0030671 0xc30041e78006 0x7b6001862683d7) (w 0x27f20f9c00307f5 0x14fc56741f58006 0x7e6001863283ef 0xbb20fdc0030c6d))) (q (q (w 0xc33e42038006 0x83e0018bec840b 0x1a62108c53f0dc1 0xc13d42178006) (w 0x87600186a68433 0x30f2113c0030d5d 0xc56642298006 0x8e600186b48463)) (q (w 0x1b4a11ec0030d95 0x14fc242423f8006 0x91e29f871c8483 0x1d2a124c53f13a9) (w 0xc3ae424d8006 0x94629f83d0849f 0x14a129c53f0a55 0x14fc19340538006)))) (q (q (q (w 0x17629f805c84ab 0x1c212bc0030ab9 0xc2ab40718006 0x9c6001837884d7) (w 0x184a010c0030041 0xc08342738006 0x9e6001866e820f 0x5ca13dc0030d21)) (q (w 0xc32241738006 0xa8e0018844853b 0x442158c7710001 0xc05541118006) (w 0xad600188428157 0x92a0ddc0030375 0x304000424b8a7e 0x5de00181768183))) (q (q (w 0x72a09ec0030279 0xc05141cb8006 0x61cb80008147 0x2a2160c00307b1) (w 0x14fc34f40a98006 0xb1e00182fa858b 0x21a2165c0030a69 0x14fc00b42d98006)) (q (w 0xbe001802e802f 0x192174c003103d 0xc04740658006 0xbb629f8aae811f) (w 0x2ea001c00301f9 0xb5a07ec46f07d2 0x46423782e7042e 0xb5e12181c0842f)))))) (q (q (q (q (q (w 0xbce0f5849d180d 0xa0a17dc8ab000d 0x30fa17ec24301ee 0x7aa180c0e1115a) (w 0x19a405d43058d46 0x1dec121824a8627 0x1e2c14f82d6862f 0x72a18dc79f0e2a)) (q (w 0x1fc0af431f8486 0x119c030878e864b 0x16d2193c4450e42 0x1dea196c78f11b6) (w 0x5bc0b886e3130a 0x5c6222832c82df 0x25cc390832702dd 0xab44be416f800a))) (q (q (w 0x16d40cc817f08e2 0x1cec1738b9500c2 0x1acc3c787210efa 0x29543c581370d86) (w 0xc9c2228005087e 0xabc0ec811080c3 0xd6c1b6899f0f12 0x21b40d683c1066a)) (q (w 0x13d4070806d12fe 0x125c415877f0836 0x5bc193898500c2 0x25cc00280bb1162) (w 0x1860b8877b0e42 0x22c4390841b0e05 0x1860308a290176 0x157c312828b0331)))) (q (q (q (w 0x5a404f815c82df 0x1e2c371897f0a5e 0x6645a38a210436 0xc2416d82ef152e) (w 0x5fc381814102f6 0x175435986c31162 0x16d409b80bb052e 0x27e03085770abe)) (q (w 0x11c08785d30efd 0xfdc61886e31476 0x19a454784310f06 0x120c38180bb1162) (w 0x11144bc814f1452 0x186030809f0f1e 0x1c8204fc313151d 0x1b8a0b8c70302c6))) (q (q (w 0x11ac084428b9696 0x1e240258783025a 0x28a435d84330032 0x2ec32986690ce6) (w 0x184381873b0f0a 0x53c1f2877f078e 0x4264e68171051e 0x4b63bd81410d61)) (q (w 0x112c09b86291442 0xa2c0b88109140a 0x126c5e8868e8213 0x1aec3c483f702ae) (w 0x53c05d86690032 0x9bc1328061051e 0x8cc3c581610612 0x5a437182210ec6))))) (q (q (q (q (w 0x1c0c0b5877b05de 0x6fa084c1710212 0x40a0abc1091452 0x4dc3c7878709aa) (w 0xc7424d88308207 0x1e0a017c02f08c6 0x1e2401781718096 0x1a2c35181030032)) (q (w 0xf943bf878b00c2 0x30c41e3835107e6 0x4245148052805f 0x126423d87830207) (w 0xbe0bc828f005e 0x12a0bcc1410741 0x40c3c1826f80c2 0xa2e08482788207))) (q (q (w 0xab65bf817b169d 0xab43bd81410515 0x28c3c141038206 0x1b8c03a826f0212) (w 0x40e081877f005e 0xa1a0b8c12102e1 0x24c0ab42878e02 0x1dea017c445005e)) (q (w 0xbc1438157887a 0x2aa017c1030212 0xd642a341038256 0x133c3cd412b893e) (w 0x134c06e88590972 0x2ec05e88ab0ca6 0x37637283cd000e 0x5fa145c33f02b9)))) (q (q (q (w 0xd1c35442af94fa 0xc9e18e88588627 0x75a133c2670361 0x1d5405d432d8d56) (w 0xde01b87a28663 0xbaa19ac2e112b1 0x4c45584339852e 0x4c60038617047e)) (q (w 0x4e009883b0ad5 0xcf64078121069d 0x5440eb86650861 0xcfe21c83f701c2) (w 0x1bbc36e808f0de5 0x2b8c05543438dce 0x90c025434787da 0x3b607684ae8697))) (q (q (w 0x264a1a7c43715bd 0x7840884305860a 0x88c188830d07da 0x154c4ff87b286a3) (w 0xf2c1e380990a22 0x194c4a083b5075e 0xc3418580bb03ce 0x1b9c1a8879109f2)) (q (w 0x194c32b4099844a 0xfb4186830b0ee6 0x2663d283510132 0x83c3a882cd0cf5) (w 0x17a430b8707053e 0x3dc35c866b0c62 0x1d02107c3510f22 0x39c19e87a9111e))))))))) (q (q (q (q (q (q (q (q (w 0xc3c186870702d6 0x1e9c19983510f22 0x24ca04cc099041e 0x1eb2107c30f0622) (w 0x83a04cc0990032 0x26604c820f865a 0x13f2107c20f0031 0x1a8c25d83af0746)) (q (w 0x75c0f586870ca2 0x1eac188830d0616 0x89610787ad0132 0x1a1c25d84d310d5) (w 0x13f4288830b03ae 0x1eb418881eb0d46 0xc3404c87ab041e 0x1c1a04cc2250f4a))) (q (q (w 0x17344b9422582d6 0x83c18287ac865b 0x2643d78311061a 0x83e17483b48133) (w 0xba6199843f1069 0xc2c05d8669085d 0xacc13c4305861e 0x1e9c22287b30e0e)) (q (w 0x1df40118791060a 0x8943c842b38132 0xacc04c877d0046 0x56c40483a08133) (w 0x1ae1ab806a844b 0x5561c3828f02a9 0xc7419981d5029d 0x3e607c80b28567)))) (q (q (q (w 0xd6c23284110b75 0x2c25a849d0222 0xc164c289728223 0x5fa185c0e110d9) (w 0x13540ba430d89b6 0x61c624874e861f 0x17a400343118302 0xd4604c8634867b)) (q (w 0xe2175c68d05d5 0x39c3c583578046 0x48c1ab436783da 0x22c4324871486af) (w 0x48c398810f0176 0x7b21abc3570f16 0xe2a1b8c39f15ea 0xc221b9c731073e))) (q (q (w 0x2ec458814d829a 0x2fc132831b0f7e 0x1f3402582670362 0xa1433883b4817f) (w 0x145c27d8b4506a2 0x18940c985650ff2 0x1f8c3ab80af0336 0xb84005800f1566)) (q (w 0x1fc40f180230f3e 0x2d1414b8176815f 0xc6424c844d02c2 0x11941bd8391062a) (w 0x18b417080af08ce 0x2ec36186530b1e 0x2acc11d8357026e 0x12c066800b001e))))) (q (q (q (q (w 0x8c3cf87cd0f7e 0x22c424640af817e 0x1e7c05783ed0ee6 0x1f3438a80bf0046) (w 0x193c5c340af8f7e 0x1743168c5d07da 0x1e7c25a858f02ca 0x12c13a80230736)) (q (w 0x2c0078ab30476 0x111409a8246817f 0x1e7a09ac04b05ee 0x2ec4588135029a) (w 0x99c0d882650f7e 0x2be02580af017e 0x8ec05984450491 0x2bc2c781e7121e))) (q (q (w 0x12c005800f1566 0xd640d385c0817f 0x26407b867b0506 0x291c23e8a80826b) (w 0x6dc3028b8709d6 0x594007805d0cee 0x17c0bb414d8b1e 0x243c1248b45052e)) (q (w 0xe4025814d03ce 0x1e7c170821907da 0x3c559823b0fe2 0xd5c057858f0016) (w 0x22c28a414d819a 0x67c13d87148337 0x1e2c0d8819b148e 0xb8410c83ed029a)))) (q (q (q (w 0x3c11d804b0f3e 0x2be057858f0fe2 0x1f3407b817b06e5 0x99418480230f16) (w 0x2bc01182670362 0x2be11d804b017e 0x1f3438a81690515 0x291c0cf822a817f)) (q (w 0x53607b83c5063a 0x16ec456878b0486 0x2c036858f08c2 0x3341fb804b001e) (w 0x66e06484110f9a 0x16ec456814d0f15 0xfdc007800b08c2 0x32420887cd019a))) (q (q (w 0x78e1a5814d8b1e 0xc7405083e10785 0xb4445881f902b6 0x291c08880bb033e) (w 0x1e2c01188ad0fd6 0x11743f8814d03c6 0x1034025800f0b1e 0x66c0648357019a)) (q (w 0x28413181be8223 0x66c20887cd0046 0x2fa0a6c1110116 0x22c37a819b07ee) (w 0x5343c580f70222 0xfb205fc4110f9a 0x214a058c0bf0162 0x163c1f687f105f6)))))) (q (q (q (q (q (w 0x213a058c0b1017e 0x244c21a819f01ee 0xf041de806d063a 0x19a444583f708c2) (w 0x3243f880bb03d6 0xfb420887cd019a 0x103405883e1017e 0x263c05040b18b1e)) (q (w 0xa5c01c82410742 0x8ec113819f051a 0x3174011879f0c5a 0x4dc359862907da) (w 0x19201cc04b0b1e 0x90c04c87e30eae 0x12c1f680390f16 0x10ea01cc58f0fe2))) (q (q (w 0x6c2032c0e702d6 0x28602580af04d2 0x1e7c38a829f00c9 0x86c62640658096) (w 0xd5c06780db042a 0x19413a80a10162 0xdac22040398072 0x1fe4223847d08ca)) (q (w 0x2c438a80ff054e 0xb5c01c827506ae 0xe6025803901c2 0xe7c38a8af506cd) (w 0x10f43cf40398072 0xe43c5802300cb 0x1e2c011879f00be 0x9a410840398072)))) (q (q (q (w 0x1faa050c04b015e 0x592057c7bf0546 0x2c60db833b0b1e 0x1f340748039015d) (w 0x8c41f680b10e2a 0x2c38a80e902d6 0x1f3402580390f7e 0x1bd2057c0230f3e)) (q (w 0x22c43fc80471862 0x1efc07b80bb039a 0x1c541b8878b0486 0xe4057878b01ee) (w 0xe82057c7cd0096 0x1e7c5d0829702aa 0x18a405780a10046 0xa3c37a40a1826e))) (q (q (w 0x39c34180470e62 0x1e2c05d88b10e2a 0x2bc01c87bf0142 0x11e0d980aa8073) (w 0x1702050c06303d9 0x2642e140af8132 0x2fe04c85b88163 0x26f2064c0990b79)) (q (w 0x26430f40cd8132 0x36e04c85c4819f 0x8207fc0990549 0x26409c40218132) (w 0x4e604c83d48223 0x5ba047c099011d 0x43c0f640998132 0x5563b58c2a829b))))) (q (q (q (q (w 0x5be391833d09e9 0xbd20cdc2cf040d 0x14ec1e041b1865e 0xf720d9c08d0cee) (w 0x1b410341cd86ee 0x22ac1f681e1039a 0x78e1bb81b3000e 0xb8411e8c7702a1)) (q (w 0x4a108c0230f3a 0x844199899d0812 0x1e74170823d01c2 0x6cc1f6802303c6) (w 0x4e1bb804b02ca 0x214a0f1c3f70661 0xf7400388ab00da 0xfb42ef80130de6))) (q (q (w 0xddc02581650366 0x57407081f68027 0x23405d88b1083e 0x12c011800f00da) (w 0x163c0e680130bbe 0x8c368816e8027 0x1cc40b986f482df 0x1b4042816f0f3e)) (q (w 0x8c19a84ed0026 0x1e7406a83c0810b 0x35601183350da2 0x1e7a0b7c1130471) (w 0x4c1bb80d5043a 0x163c011833509da 0x242dd4085810a 0x6dc1a740d586ee)))) (q (q (q (w 0x200c093833f04aa 0xddc004808d1466 0x25ca0b9c0850096 0x94a0d9c127062a) (w 0x12c00481b3067e 0x3542c181f6839b 0x356025800f039a 0x28c41de83530991)) (q (w 0x108c0c541cd865e 0x1740e681270317 0xddc007858f02ca 0x2140b980d50096) (w 0x108c09440138026 0x35400988890366 0x4e1bb808502e6 0x21610e823f0ef5))) (q (q (w 0x259c0048057133d 0x15e009808d06ee 0x1744094840908c9 0xddc04683c11006) (w 0xcd4042405780ae 0x4940878387010b 0x7b206ac0130096 0x354110870b1452)) (q (w 0x15c009810f024a 0x119451481e281ab 0x28cc18e88030ba2 0x53c046837701aa) (w 0xcc202bc01300ae 0x53c1e2831d1452 0x11dc23283f70812 0xf0206ac3770026))))))) (q (q (q (q (q (q (w 0x3561bb80d50252 0x6c2093c3430de9 0x5ce02b85d1110e 0x15b20d8c47b0e15) (w 0x6f40d9c0071156 0xfb400980090772 0x59406a806d00ae 0x62a0dec04b0b1e)) (q (w 0x12c0de82f5086e 0x15c1bb800f08ca 0xfb42c781b2801f 0x5cc009806d00ae) (w 0x32a007c0d5001e 0x1c2e78125021e 0xfb42c78013001e 0xc7c38940cb80ae))) (q (q (w 0x12c0f680cb01ce 0x163c02b83ed021e 0x52c2b640cb801e 0x12c00388ab0206) (w 0x4c2c780cb0212 0x3c087805707da 0x4941f2870a8197 0xddc00780510782)) (q (w 0x1c84173823881ab 0x7b20b9c3ed17a2 0x43c02b817301ee 0x259c0a780d5024a) (w 0x3c02883770196 0x26e2007c58f0026 0xfb2009c4a702ce 0xb740834051948e)))) (q (q (q (w 0x9e410e869d038e 0xb1202bc137017a 0x32014c0190052 0xa4a05ec293039e) (w 0x2c2c05e8b11036a 0x2f60da80290012 0x1e4c00882a30f35 0x2c00480230066)) (q (w 0x384100843d02a2 0x1c7a005c0bd01f6 0x18a4358862d052e 0x15243ba40cb826e) (w 0x107c42a80cb0022 0x76410080230016 0x54401880e10426 0x6d401480bd01f6))) (q (q (w 0xa61b28a888017 0xc6169804105a9 0x7b2020c05f0f3d 0x64a02fc20504ee) (w 0x1e7205ec2e509e2 0x24bc3e140cb83c2 0x3ee05f85be81ab 0x41e17882ef17ad)) (q (w 0x2aea092c323041d 0x38c05741678b3e 0x2fc25985be81c7 0x90c0ed81df0a8e) (w 0x222458740bf8306 0x1114116896f045e 0x5ce1f189d90886 0x2f5a083c21b020d))))) (q (q (q (q (w 0x41c184821b09ee 0x140b0821502d2 0x620c5c2210e16 0xa3c002816301b2) (w 0x1c6c047810881b3 0x8c0c583ed0e56 0x36400281630e5e 0xe7a06cc445051e)) (q (w 0x36614780d90466 0x64e06c8b7f0e15 0xcac02180c90c81 0xec423684df0346) (w 0x9fc14080b917a6 0x2ac36e86e90dea 0xa9c126816901ce 0x1c30b80bb0ca6))) (q (q (w 0xf1c20a8ae30856 0x64c24c89d9088a 0xfb406c870b055a 0x4240b080050316) (w 0xa3c20f40438046 0x84a021c043070e 0x74401e40b99072 0x2ef411f403d815a)) (q (w 0x8fc17c82d6815b 0x62e04583ec81b3 0x64e0cf8a6f0499 0x185c03681170505) (w 0x5d208bc007037e 0x1af41d54175902a 0x134c0ba85e28367 0x1e0c08a81ec82eb)))) (q (q (q (w 0x12841894115805e 0xfb20dac35d0162 0x2bc2fb41bd843e 0x67c06b41c78352) (w 0x1745c340d7822e 0xe601c8678839b 0x84372832701b9 0x67c05d86530916)) (q (w 0x1c45583ed0412 0x1e0c61387208043 0x2e455d40dd805e 0x12602487d48173) (w 0x1f5a0e7c2290fcd 0x59c05c41d1811e 0x38403680b9836e 0x2ec45881ed02b6))) (q (q (w 0xba0efc12102cf 0x14c04281e380c6 0x1b41f680b90242 0x14c051807701c2) (w 0x119c24340858242 0x2ec24c88bd0cd2 0x208420f83f301a6 0x21604281610086)) (q (w 0x4b20fbc0e104ad 0x1b41f680b900c6 0x14c051891501c2 0x2ec00388b10c62) (w 0x126452d8a04825b 0x58420f838707e6 0x2160428019025a 0x1c31884810741)))))) (q (q (q (q (q (w 0x1e5c0b5870c825b 0x8140968796840b 0x83e14b83a0825b 0x216042812d0fb9) (w 0x130c08282970059 0x7dc40785e110f2 0xc2a016c12105c2 0xfac1b4412d80da)) (q (w 0xffc13980f10c3a 0x1e403e886d02a2 0x19cc48780e100da 0x2ec06980530146) (w 0x8dc17440798242 0x21421e879280fb 0x77c03c83ec83ef 0x1e60fb808509f2))) (q (q (w 0x10fc03e806714a9 0x1e45d5406787c6 0x1f0c0a2877e80f3 0x4b4051407d8f26) (w 0x283c06e412d80a6 0x18c403e812d02a2 0x2ec00388bd1162 0x1e6042807901a6)) (q (w 0x182a016c02d07d9 0x2b0203ec245019e 0x20b450840cf8312 0x2342d888e081bb) (w 0x4b62638605031e 0x32340cb80130521 0x72405282350122 0x19c4ec82f5188e)))) (q (q (q (w 0xccc00c83e305d2 0x30409680010182 0x1e40fb80190666 0x4e16480528003) (w 0x60008151087a 0xba403681410449 0x5d429840678242 0x1d04002814114e6)) (q (w 0x19c3bd87a307c6 0x7dc03c83330032 0x11bc09e40058002 0xb843c4802f0e42) (w 0x3dc46d84c280cf 0xc74508406780ce 0x1c14226885f0632 0x1dec50785e30cca))) (q (q (w 0x40a88a5b00ce 0x1e40fb80050032 0x5fa000c1f707c6 0x132436484d3102a) (w 0x157c28885070332 0x421e8796800b 0xfc40028aaa8003 0x17e466d82e1065e)) (q (w 0xf9c0218161028e 0x4042810b083e 0x1c1423385a6800b 0x58400283b70932) (w 0xf9c10280431042 0x4042810b083e 0x58400c85f8800b 0x1420f83e70086))))) (q (q (q (q (w 0x604280010216 0x1dc002c16707d9 0x1e606d85be80cf 0xcb2042c06300c1) (w 0x9740a840918666 0x19cc03682e90782 0x29609080bb0146 0x2c4340849f01bd)) (q (w 0x73424d80de8183 0x214c02280c081b7 0x52c07a80f1040e 0x51c06d83ed013e) (w 0x19cc487845b07d6 0x1c05d80d31156 0x208409083ff0002 0x1c3425a843d0086))) (q (q (w 0x362060c43d02d6 0x10c41080f70242 0x1f7415082d681b7 0x30408480f701b6) (w 0x30621e80431042 0x17a43bd85310e09 0x1e5c3c9800700ce 0x1cc0534067876e)) (q (w 0x29600b80a3014a 0x1b407b82e902a1 0x29e3bd80a300a6 0x19e3cb8067014a) (w 0x10c41082c9013d 0x19e060879700ce 0x291a04fc0630f11 0x62052c0b90b06)))) (q (q (q (w 0x643ce40c180ce 0x36e3cb801103de 0xe6453f866109ad 0x3bc07b809f0162) (w 0x19cc03f807b0032 0x1dec05d80a300a6 0x1cfc033879301b6 0x27e21e83b70f2e)) (q (w 0x27406dc06d05d1 0x4464c81590f3a 0x37c009815081bf 0x421e879700ce) (w 0x1e5c04f80a7013e 0xa643b34013887a 0xb8423189c10472 0x1c3188121091e))) (q (q (w 0x29204fc0d31282 0x6e414a40a5836e 0x21c0af818f01c2 0x2940368ad10106) (w 0x12d40db82bf013e 0x51c00385e90086 0x19c09080190082 0x42a041c0010026)) (q (w 0x20c1f682bf0926 0x10c41081210032 0x5ac386801300ce 0x18c435840838026) (w 0x10409d82a1000e 0x20c043c0c10212 0x292041c0010026 0x13c1be409f8116)))))))) (q (q (q (q (q (q (w 0x9c1e0832f007a 0x1c4c429806d10aa 0xfb460280071156 0x30420f809f07ca) (w 0x5ac1c3804302c2 0x4c04380830026 0x67423140278002 0x1fc03d80b10d02)) (q (w 0x1e741cc8361079e 0x19cc4a0810d0032 0x2ec06985e90cd2 0x19c25a8793000e) (w 0x1e7c1db87970e7e 0x10c41080270002 0x100403e40018026 0xb040a582590862))) (q (q (w 0x9d400888530396 0x1c45580431042 0xf639f80bb0cd2 0x215418e885f0e09) (w 0x3dc055806d083e 0x2ec334803d0212 0xedc00080c10f3a 0x10c41080270f2e)) (q (w 0x163c000c0670026 0x584310841e8027 0x5c57c8852804f 0x62200bc0071156) (w 0x279c0078ac101f2 0x6dc1758384807b 0x19e079815c809f 0x2b8a041c2d10505)))) (q (q (q (w 0x22c40ae824f051e 0x5c3ce40878176 0x40258013087a 0x27e0808026802f) (w 0x82404083b3044d 0x293a040c0071156 0xfb4040819f00ba 0x404f8165039a)) (q (w 0x402580170026 0x1acc49b82ae802f 0x10f43d181370abe 0x41f18a5b007a) (w 0xf600b801302ca 0x201437283e51239 0x1e7401b81e1066a 0xfb400388ab087a))) (q (q (w 0x594000803d039a 0x1bca01ec0170026 0xf1c1f282cb0a26 0x13b423d816d0932) (w 0x279c0b0809f0072 0x4dc34e800f02ca 0x14040618c9080bb 0x48c28982db027e)) (q (w 0x1e74019803703c2 0xfb4069894100ba 0x11ec04f81cd0072 0xf40b0804309da) (w 0x3c009816513ce 0x402580170002 0x50403182d68027 0x4025801300c2))))) (q (q (q (q (w 0x584549841e8003 0x5e07f85be8027 0xce0ee851909fd 0xada01cc0631561) (w 0xb3c0f881ed00f2 0x96c27e82f3008a 0xf612f81d70d0e 0x7b40c880e501c5)) (q (w 0xf402282cf03e2 0x1a1c12d84fd05e6 0x1e5a01ec25f03ae 0x163c1db40458146) (w 0xf8c10683c080bb 0x26040a8828f0356 0x1e5c0f987230e0a 0x173c33981370d86))) (q (q (w 0x22c40ad806d000e 0x117c1f640798176 0x56c3c98af91406 0x2041f18b348103) (w 0x1740ad806d00f2 0x17621e80bb1162 0x1e6c02e863f0f3d 0x421e87a30abe)) (q (w 0x19d420e809880bb 0x1e60908113059a 0x1b45d585970101 0x1acc186807902b6) (w 0x7ec3cd81d70d0e 0x157c02e824b10ea 0x1e643d181370d86 0x421e80bb1162)))) (q (q (q (w 0x2e64289803c80f3 0x1e7403c879f006e 0x1acc4a0805d10ea 0x1e6439f813701a6) (w 0x1e8c2af80010f36 0xa5c0dd4037887a 0x17626383ec807b 0x5da03cc0370031)) (q (w 0xf40bb40818902 0x26629483dc807b 0xb8409080810fb9 0x262040c2e1007a) (w 0x5e204cc3e3069a 0x12c04081370c52 0xdc0254081806e 0x12cc2588198813f))) (q (q (w 0x19841648406814f 0x1ec05b841d0162 0x1cfc3c9839914fe 0x28c00d879d076e) (w 0x2ec339879700a6 0x2643e3879e8037 0x4dc036869d0036 0x1e5c03c879d0146)) (q (w 0x2043cd87a3006e 0x1c1201bc09f0002 0x2fd401b40798d76 0x7d438640818002) (w 0x10c0b588210102 0x26601b810b006e 0xdc0b581210e19 0x9cc2338012813f)))))) (q (q (q (q (w 0x27c38680431042 0x26601b816b0132 0x2084092814b0545 0x11440a1409f8086) (w 0x208405d8669013e 0xd8404f40b18086 0xf0c036815e813f 0x2d5a05bc31d085a)) (q (w 0xb1a060c81b0b36 0x51c01b40c38556 0x494229843481bf 0x6d457440e38646) (w 0xa8c1b1814b01ea 0x2ec3298311013e 0x208420081d70d0e 0x298c085409f8086))) (q (q (w 0x11640e7835b013e 0xfcc33f846704d6 0x4dc3598387083e 0x39602180bb0ce6) (w 0x19cc22c809f04d5 0x12c4171409f8176 0x10c04a882081df 0xc840ea8606812b)) (q (w 0x41408880bd0186 0x9ac20082e11382 0x173c09b86c30c52 0x1a1c26a87ff000e) (w 0x1a7441080c103ae 0x3bc02181370d66 0x37c09080e5012a 0x4dc34e80810132)))) (q (q (w 0x401b80bb1162 0x1340608110812b 0x13609b86b30d3a 0xdc0b580950e19) (w 0x29c0268040812b 0x1b0c410831105c2 0x10c0eb8687026e 0xdc1c3847b004e)) (w 0x20406f8001012a 0x9b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644890816),(1,702640709861376022),(2,1040432122323795994),(3,432),(5,129204898619527),(6,810744151738220686),(7,14698537099),(8,127005874454574),(9,120960172163105),(10,311),(11,30225064149929771279802374),(12,1925234),(13,70730204155719028090339360),(16,4868253726445072753705894751240206),(17,1581239),(19,132505916669985),(20,1630361895557521419),(22,8523219970817763164192),(23,12215099446),(24,172627352502283),(25,199018786078765),(26,15503908888),(27,16644571168),(28,170432020283447),(29,517964540789882906),(30,824194469963497498),(32,131954281152545),(33,1761313),(34,981890276178264078),(35,8855364958479628582934),(36,86446682586560691547004950),(37,1794162),(38,136352327393345),(39,69822255308818908292628595),(40,1053933581800390702),(41,6107168790),(42,532497),(43,297139765346391497843694387232),(44,119858981978135),(45,14362877975),(46,1053956124540198958),(47,270247317414871066),(48,12214755382),(49,450583),(50,131954281152544),(51,1288059732145324039),(52,544755279439118145865691332752),(53,515044718975830319789203636362),(55,12322934004626561294353),(56,463901001343385614),(59,43433863675930),(60,1540336631516119104),(62,282266651374322593258453221391),(64,136352327581761),(65,11437229047321477734422),(66,12214755351),(67,968387172736696342),(68,136903090765857),(71,4169446100797760069666),(72,129208120172751),(73,927841588460568591),(74,136354073149505),(77,9150566894760553275417),(78,481935191062085646),(79,4665236490302370882483186754134042),(80,3691249690),(81,6107168782),(82,8634116675670019268750),(84,6107086862),(85,1745010702),(86,981870488391745591),(87,1823976541990764550),(88,463921895017406497),(89,8523382168583599734931),(91,86445870880273606357082138),(92,1040432130981806222),(93,428),(95,61479127524809651412527141993708666886),(98,43432856961041),(99,119856431841345),(100,1769933346462318598),(101,1053947870216314923),(102,224852409802758),(103,69823804979453880693768326),(104,247723820377620494),(105,3408064),(106,1117005962520502327),(107,318542681480731162275776706859407010693142),(108,4243043901167760523286),(109,127008023109647),(110,8634071641874446803142),(111,16644571256),(113,846782120068754462747490697230),(114,5030634338324868509463890186477594),(117,9187564043226314096814),(118,11437526309087280939033),(125,247603725516224686323537100806),(126,481935193209544730),(129,517944196871700502),(130,172629432999986),(131,7121294488999264649232),(132,12214255649),(134,104584702257691367991533587),(138,981884777949036566),(139,70728617429408593565974550),(142,886437612163876186140134916160),(147,8855491076861918044176),(148,14228791503),(149,67133519155187911042231414372339908647),(151,1053947876390813729),(152,7121163851617876000790),(153,12766128769493858074652),(154,51509958133631061579194132508990128138),(155,413),(156,30226244908204568443682832),(166,10402136086),(167,14362787926),(168,1753174),(169,136905640812658),(170,136905372205213),(171,105565330522144),(173,157232310468622),(174,157232310435854),(178,15705333875),(183,4026875933),(184,100063208980507),(185,1085485721589391520),(187,35738154893344),(197,113809185431598),(198,118211661160562),(199,124804368777350),(200,14905419600110310195234),(201,1040440373694365735),(202,14428856343),(205,1360120625724874766),(212,10847144907794660253702),(213,8043708263223383293984),(214,113813212414094),(215,105557411684375),(216,121510732890145),(217,237502632714296),(220,100617327632498),(222,16174620718),(223,2147663886),(224,30790016974870),(227,252553672137058329290067755014),(229,58827227914266),(232,579421829012141536045621960738),(233,16711598166),(234,5839044663),(235,420),(241,12215099415),(242,4746653365566915461945481910894726),(243,416),(245,424),(246,2147696662),(249,14021083914121373245469),(250,517970588104056911),(252,517972787932479526),(254,136905372786861),(255,544755278406032920444406988938),(257,4362338333),(261,132504104435745),(263,175934276116512),(267,14021083914120836374557),(268,58827899027503),(280,43433863675926),(287,63225945579546),(293,70730646814484620961644594),(295,927827288299667478),(296,828762948495548531),(301,1612345298024603689),(309,50583642456090),(311,14698332214),(312,981897978128367638),(316,4362534944),(318,292766963275579406),(323,136903090774173),(324,1053900591283511351),(327,14429692049),(333,16711917725),(334,50031470313497),(337,56630687948822),(340,544997684231462937),(342,118211393101981),(344,1121523863517569138),(345,1040445326732214327),(346,5839044630),(348,2434136759790973803798492227059736),(349,6774919088359793276237139554197518),(352,58827899002906),(363,63225677144086),(364,292766963946749978),(372,127008023109774),(374,1040451923734741107),(382,1396179112242372646),(383,175929444278304),(384,69823509827029160740732951),(385,594281947732747471301391278134),(386,120960709042321),(387,157236001480729),(391,1693419987928932408),(392,1612415116274950179),(395,70730646814520904912887872),(399,517972784711065626),(402,1288072925882269703),(404,3539127),(410,12886179901),(411,131956025983003),(412,824257698996314169),(419,927837190413828118),(420,8560329705974331482318),(421,14697291827),(447,1657386792460812368),(449,1116971876250738704),(451,12886179873),(452,136905372688544),(464,175926222979104),(468,120410483466397),(475,119859652853787),(495,1121528813870399654),(502,1425454),(503,14228791441),(514,12470404365078758055954),(519,1288072926284922897),(527,12886081569),(537,188022327394326),(542,532512),(544,16711868620),(556,1558296054712582170),(569,981870486714064929),(570,981890277923299383),(580,119858981683227),(591,194620672491619),(603,111829881547431942942285874),(607,864791189852258327),(628,113260167282721),(634,157232310493198),(645,21072592925),(650,131954281717904),(657,8486322008206566809616),(676,8486466157489234174016),(698,16712081617),(705,14362534027),(724,113812406673550),(728,8634058125027579355278),(733,8486466158039661658246),(740,3449143),(741,1360145918250639407),(743,3547451),(744,14832853192),(756,3547423),(764,74962034874235885373218976),(774,1441280536504778808),(775,136903157612701),(779,3547447),(780,1121530463808970936),(791,62129588469840),(792,3547457),(796,3318099),(799,66528239034471),(808,3481935),(809,3514703),(815,1044962122311065646),(819,409872651033772046),(820,3514711),(825,3514715),(829,1396163716999209010),(831,132505916383377),(835,3449191),(839,62129588420650),(848,3481969),(853,3449203),(859,1288077325875019802),(895,98967590600728),(901,10470162465),(923,1288149350664634390),(926,10552519474048621871126),(931,10552573555734372728864),(932,16174817326),(934,981864992377716826),(950,10552519508133482332182),(953,3506368),(960,120960172171409),(1000,1121528813803233487),(1026,166029410254865),(1027,3383583),(1032,1288072927291588630),(1038,126458467762203),(1040,14362001441),(1059,121509995208846),(1060,1414189110893363247),(1062,119852807938071),(1064,157236269940750),(1065,166033436827662),(1066,113812742217870),(1068,12322933991431280402446),(1070,12618505271264322183190),(1075,21475368992),(1078,1040449725315334286),(1082,8634112159971199967296),(1109,3547439),(1112,3514655),(1118,3416411),(1130,7822356349788219818144),(1136,1040432130981970062),(1145,126454307012635),(1150,8634058125027579117706),(1151,8486484158686758821927),(1166,120410483171473),(1184,3416427),(1189,93700311349817185785012246),(1190,1711429987989159996),(1191,129205501902912),(1197,16644751565),(1204,14765596832),(1212,2040012),(1215,819750799357165583),(1216,1288077324331466777),(1221,2028466290842674116885172300431366),(1223,136903090479249),(1225,1630365194696540234),(1227,1085496168627806416),(1230,1040449725517127830),(1231,8486322025257252274310),(1274,190221686366282),(1277,14295892128),(1279,1121528814205984976),(1282,14832697501),(1290,9187564044875917402320),(1300,14362787863),(1305,932356186829086859),(1310,1085496168560591049),(1315,1053938531213361290),(1325,132506856513737),(1329,1035945575999725770),(1333,1288077325875019790),(1343,12765628834750780792858),(1346,1040445326933483655),(1364,1121522765751042255),(1368,1396179110161997846),(1376,1040455773166624934),(1393,113259361722383),(1400,188022327492663),(1402,131951865233435),(1404,927847080649941007),(1409,864790096045736000),(1433,1630362445917470767),(1441,132505177284623),(1444,100066027552795),(1463,106114953109646),(1493,15705260147),(1500,8486430115490425069607),(1502,14631010331),(1512,1053942371987087403),(1524,1396163716999208998),(1527,13577312602188029632529),(1530,126450682830881),(1550,1035948325181448397),(1557,136905372696736),(1560,16711393425),(1575,12080996520),(1590,136354072559643),(1592,10552465437452847923232),(1616,119860592492571),(1625,6936745975222539288715),(1645,1117010369292337312),(1646,74962256217145972794589328),(1655,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x204026863f0f7d 0xe1c23d80270abe 0x12c06f8095006e 0xe1c23d8013012a) (w 0x27a026c095006e 0x1e5c1db81f50162 0x1e4c3cd87991042 0x401b8043009a)) (q (w 0x12c43a811c8103 0x9c0eb86870b1e 0x10c2a4808108f6 0x1341c380010f46) (w 0xffc03c4027806e 0x2ec33487971042 0x1e601b8043009a 0xd7c09c40818032))) (q (q (w 0x9ac22c834107f2 0x2ec3398467140a 0x107c04b837f0026 0x1e7c26a80810f3a) (w 0x4dc34e807901ca 0x10c4108797076e 0xdc1c387a30f32 0xe94000804d0f36)) (q (w 0x11ec009404d804e 0xdc1c38027009a 0xde03f8066804f 0x1d4a026c2c304a1) (w 0x19e0c181870d1e 0xd401c829d0135 0x9c201ac1d70b92 0x1e63b683ed0442)))) (q (q (q (w 0xd403fc15101ee 0x8c03080bb1162 0x1cdc1478270806b 0x20605d88b100c6) (w 0x1e605d88b100f1 0x206040815101ee 0xbc3c480fd0e41 0x2563c1877f0912)) (q (w 0x8c01a80190102 0x70c0c081c6806b 0xa0c03d811b0103 0x21c0df81ed1562) (w 0x172412184b500c6 0x2ec458803703ae 0xdc06a8038806f 0x35201bc1d70b92))) (q (q (w 0x3242fa81a90462 0xbf40c0801d0386 0x7b42e4803f0236 0x90c0e081d7037e) (w 0x12d401b815101ee 0xd4025802300c2 0x1c840898076806b 0x1fa01bc77f005e)) (q (w 0xd405d88b1088a 0x1de01180608073 0xe404a407b8072 0xe6011807b0032) (w 0x111401a407b8096 0x93c6188ae280ff 0x90c06b82fc810f 0x54407b81d70b92))))) (q (q (q (q (w 0x21c1f6858f02ca 0x1fc0a880f714d6 0xe401a80bb1162 0x8c03d806100f6) (w 0x46c0408282806b 0x16201cc2431562 0x21b403680230146 0xd407b815101c2)) (q (w 0x1fe0c780ce80f7 0x2cc03f802b05d9 0xccc436807b001e 0xd407080f702a2) (w 0x10cc00f80388057 0x75c2e480bb0cd2 0x217439e401f807e 0x1b41748151003e))) (q (q (w 0x6fc0f688b10cd2 0xac01a84b50176 0xfe06d81be803f 0x3c2c78243022d) (w 0x1ee015801f006a 0xf0c42a83e3024d 0x1cc2c780818566 0xd401181bf00da)) (q (w 0x1ec1f6802b003e 0x1b44288058803f 0x38407b815110da 0x7e00f80768057) (w 0xfb45428a3300fd 0x634333809d06b6 0x1e0c3c4806d07ee 0x12c00c886d133a)))) (q (q (q (w 0xd4070805b0666 0x7b202dc023003e 0x8c00f805b02e2 0x7e00f804a80b7) (w 0x3b415382b30325 0x1f740eb85c90e1a 0x8c00f803500a6 0x1de02d815101ee)) (q (w 0x1dc02d8195007d 0xa1c5de403f806a 0x54407b807783da 0x7c01f805b006a) (w 0x6fc458802a80f7 0x11040d6806d0176 0x8c02d801f0666 0x7e01a803f00f6))) (q (q (w 0xae1f1817b0bf1 0xa9c55886170365 0xd63ee80f70e1a 0x2fa01fc08b0b51) (w 0x1aac1038853093e 0x16e00388ab03ae 0x16c24f82610a8d 0x684066868110a6)) (q (w 0x22ac06882fd0346 0x52408d85c90d56 0x40c0eb80070382 0x42407b84b50486) (w 0x7c02188210046 0xe401282b480b7 0x4c42e4811f05fa 0x208407b816103ae)))))) (q (q (q (q (q (w 0x9601181090086 0x1ee24c896907e9 0x16c00f84b50049 0x2bc340812a804b) (w 0xb4c08d80cd03b6 0x90c11f88490062 0x1c2e781d70d56 0x66a018c1a30302)) (q (w 0xc4081805b8292 0x3dc0e080071156 0x75c2e482fd0486 0x8c08480431042) (w 0x1fe012804a8063 0xcdc06887d303a1 0x208407b81490242 0x1ee404740878086))) (q (q (w 0x21c023881100ce 0x208405d88b101ee 0x1cc04040478086 0x3dc04380ab00da) (w 0xfb402188210212 0x8c012801f0096 0x11c40887bc80cf 0x2ec45880f7010e)) (q (w 0x13a2023c0431042 0x11a040cbbd1022 0x4241f6806700fe 0x1bfa033c023003e) (w 0x854177810702d2 0x84c1368cb280ff 0x1b40cf800d148e 0x48414b80ab17d2)))) (q (q (q (w 0x88403f8cef0612 0x3dc0b082150436 0x75c2e480250096 0x7c08480431042) (w 0x884385400d8046 0x7c033800d010f 0x2352006c0250032 0xf8c4fd8a3d0566)) (q (w 0x19e011810902c2 0x19fc5a180a919dd 0x208407b8a0519b6 0x296c0b081550086) (w 0x2ec458804b0102 0x42407b83ed00ce 0x9400f80431042 0x341118023001a))) (q (q (w 0xbf2006c0250032 0x20840848031034a 0x23a00fc0230086 0x344012c7eb0fbe) (w 0x92018c1e100e2 0x5240e581850b96 0x42400388ab0062 0x3dc09840258046)) (q (w 0x8c45dc82828063 0x23fc02c828280cf 0x17241f680230242 0x166121800d03ae) (w 0x7a040c10f0061 0x1c200ac3ed002a 0x56a038c1a50106 0x22c405a825900fa))))) (q (q (q (q (w 0x2ec0e582c103da 0x56111801480fb 0x2ef2041c0230109 0x163c04181ed055a) (w 0x1dc0298034810b 0x20c2c7808502a2 0x8c2c78083022a 0x31b4154870c806b)) (q (w 0x7b40298337103a 0xd601a801880ef 0x1b6a041c0830031 0xc240bd8725081e) (w 0x84c0ec82d305b6 0xa0c1108297033e 0x2ec45882431562 0x1c2e781d70b92))) (q (q (w 0x6fc03681ed0226 0x20c2c78078810b 0x3541874035806a 0x1e63df87bb0f86) (w 0x48402c803f19dd 0x4c401a80230212 0x208407b81610b1e 0x8c01a81090086)) (q (w 0x48415d8ca080b3 0xfb401882210292 0x194c30b858f003e 0x58402c80bb000e) (w 0x4240218821001a 0xd400a8023006a 0x16610d807e806b 0x262a01ac0350031)))) (q (q (q (w 0x27d403a83f90dde 0x119c055832504d6 0x48408683110682 0x33bc03c8cdd00f6) (w 0x208407b816112b6 0x19cc33488b10086 0x1a1c09b86b30176 0xa8c024407f83ae)) (q (w 0x2ec45880f700f2 0x12661881370d66 0x10a40f6810f03fd 0xfc03183d700f3) (w 0x11ec24c8129001e 0x214025408382f6 0xbc041808580c6 0xd2c08b40838046))) (q (q (w 0x9bc007803500c6 0x216042808b8046 0x1c8427a82210125 0x22c4041808b010a) (w 0x1a2041c0230176 0x4a410a842900b2 0x30740d884990e16 0xfe0218161007e)) (q (w 0xe4423280810095 0x2bc41fb822100f6 0x16605d86690932 0xfc02c847b010d) (w 0x58402188210212 0xfe00680230106 0x1e044ad80790899 0xa1c156806312d2))))))) (q (q (q (q (q (q (w 0x8c017817b08f6 0x1b42d44059801e 0x1f2034c1bf0006 0x1e2439080610226) (w 0xd403480630e76 0xfc1f680590046 0x49c0b4871280c3 0x3dc0068035004a)) (q (w 0x8c08480431042 0x1b403888f2804b 0xf9442a891d016e 0x754578831d004a) (w 0x10c410810901ee 0x2ec33488b100c2 0x3401180070c2e 0x19a012c03f07da))) (q (q (w 0x1c30b80630696 0xfc1f6800d0046 0xfb40118037004a 0x12a012c025007e) (w 0xfc1f68025003e 0x174200fc0070c2e 0xf943c0847900d6 0x6fc001806d02fa)) (q (w 0x265a001c059001e 0xe2424c8cdb06aa 0x13d2007c3e302e6 0xc031872112fe) (w 0x3c0be83e30752 0x88c05d88b107da 0x1c2c0118035003e 0xf8c1d4800f02fa)))) (q (q (q (w 0x352001c01f006a 0x5416b8383018a 0x554031867f0096 0x8c017817b08f6) (w 0x56a007c003003e 0x93c57180631692 0x7c119822307da 0x8c00180bb1162)) (q (w 0x7c007820b001e 0x5ec1f285f88007 0x16c4004899e801f 0xa02004c02311fa) (w 0xfb403985230706 0x484055806d0012 0xc7403b800f19de 0x54400381d50c2e))) (q (q (w 0xbc14382ad00c6 0xd400680030046 0x1e0c10b87208013 0x173c36180a10f12) (w 0x2ec00381370ce6 0x3e5de8023006a 0x1c3200ac0090006 0xd6c22c813302c6)) (q (w 0x119c0ea831d077e 0x2ac03683e50f02 0x42407b8003177a 0x10c05d86731042) (w 0x2400a870b0046 0x30c451480768013 0x8c0178003051e 0x8c0f14015801a))))) (q (q (q (q (w 0x24001801504e2 0x12411083ec802b 0x208400680090006 0x8c01780150086) (w 0x2b8c038881c803f 0x1c30b83ed068e 0x2dbc27982b0804b 0xc4036844b0436)) (q (w 0x33bc03f81210156 0x208407b801f004a 0xbc0bd80150086 0x2400680030046) (w 0x7e5de80a0802b 0x28a2012c003002a 0x19cc53f8467060a 0x1dfc08a80230176))) (q (q (w 0x8c01287890f06 0x545de8009006a 0xc0c3bf40318006 0x8c01880250f06) (w 0x540048003006a 0x88402383ec804b 0x2401a80230212 0x9438580250006)) (q (w 0xab40154009802a 0x328200ac17b02aa 0x20840a4881d01c6 0x2b8c3a440258086) (w 0x33bc01280ab0057 0x5405d866904e2 0x3401780630466 0x240018023006a)))) (q (q (q (w 0x961198008802b 0x37442383bb14c5 0xc61f181730932 0x7e0018015003d) (w 0x7c3c180930145 0x240188023004a 0x7e00680350006 0x3dc05582330055)) (q (w 0x7c02188210212 0x8c01a800d0062 0xc00a8bbd0012 0xc00a800e8013) (w 0xfb2001c00902c2 0x6dc1f6400983d2 0x3e04683ec801b 0x3aa00ac8e107d9))) (q (q (w 0xc041f6401f8402 0x8610080208047 0xfb2005c00b07d9 0x2e41f64025809a) (w 0xc602783ec8057 0x208201ac0a507d9 0xec00c40378086 0x163c3c1846f0232)) (q (w 0xee017872105ce 0x2ac201fc003004d 0xa743824047835e 0x12b42a340498f2e) (w 0x60400b404d8966 0x29ac17e86b7003a 0x6bc029894e802f 0x30c420f404f8006)))))) (q (q (q (q (q (w 0xc027838700a7 0xa6c009404f807e 0x30c409080c68027 0x163c170823f015a) (w 0x122027c04f007e 0x13c00c40498006 0x1666188386809f 0x362030c0030111)) (q (w 0x70c09a82b9023e 0x3dc17e867b0302 0x13401b80070c2e 0x159c0eb86ab0486) (w 0x79c4a0855f0066 0x12742a584030a8e 0xdc12181d70d56 0x1194031814c80cf))) (q (q (w 0xd6c39183f708f6 0x21d44c9850b0a96 0x173c001879f0f3a 0x25040eb86ab000e) (w 0x10f4121804f03ce 0x1a625b81d280c7 0xc5c034855f0f45 0x1aac3cd87970f3a)) (q (w 0x18c121843d03ae 0x18e027800304ea 0x9a034c445007d 0x1c6001806b8112) (w 0x100c0e281a701f5 0x152c2b381f90976 0xc5c2a480330052 0x1e6c3c9879d10ea)))) (q (q (q (w 0x250434382750e7e 0x1aac121804d03ce 0x30c4379402983ae 0x19a03bc12f02da) (w 0xa403b8bf502d6 0x1c401f8043006e 0xde001804f00c6 0xe2000c0030002)) (q (w 0x29ac35b811f003a 0x9c0e982fd01ee 0xdc25a82750006 0x7600386170bd2) (w 0xf1c1a484d30c5d 0xe1c01380130c1e 0x584001879f0f3a 0xfbc20f40138086))) (q (q (w 0x253423384990892 0x403b804105c2 0xdc0b280030026 0x4dc361801d02c2) (w 0x23c3ce4001809e 0xc39f87990f3e 0x10f4009c04f0002 0xc144860c803b)) (q (w 0x4c02781370c52 0xc7c02d82188027 0x1c455801d0026 0x1e5a000c0010486) (w 0x1c14000829d0096 0xfa000c43d0006 0x4001838700a6 0x1e8c2af824a8003))))) (q (q (q (q (w 0x7b408d84048027 0x644073829d0c72 0x11c12d82b9002e 0x15942b380330a96) (w 0x1e74125879b10ea 0x1c30b85e90e7e 0x15dc0f389410d0e 0x75c3558243009a)) (q (w 0x1114014814e802f 0x1c400b401d84ea 0xc1218013003a 0x5e21e8013809e) (w 0x414618838908e5 0x4001803f083e 0x58400980070b9e 0x11d2009c243002e))) (q (q (w 0x48400980030096 0x5e1d082e100be 0x9c00087d10091 0x12c00d401d8006) (w 0x4c0278003003a 0x4dc31480168027 0x55401340138026 0x5840008003070e)) (q (w 0x12fc0e940138026 0x90c1ef819f0506 0x10ca00bc27502ca 0x54c25f86191296) (w 0x6f42228b03029e 0x139413a801703fa 0x1c30b8013007e 0x400180bb0cd2)))) (q (q (q (w 0x15d44ff4017809e 0x7c24d8b330a22 0x1e740f38941002e 0x13c00082750006) (w 0x5e21e803f0026 0x58461585751429 0x4c027803f002e 0x28c06340018002)) (q (w 0xc2009c06d0316 0x540048c4f057a 0x160c0284009804a 0x340b28ac10056) (w 0x5e000803a802b 0x11142dd836d12f1 0x7600b803f0016 0x1b400180130089))) (q (q (w 0x1ac2c7801d0027 0xc0ab401d8006 0x1114554401f8002 0x9600e803f1756) (w 0x25e2013c1e511f9 0x1a42dd802706de 0xfc00e804b00ba 0x12c009801f004a)) (q (w 0x4e001806b004a 0x201c0ae88511099 0xc414b83a10c52 0x64004806d001e) (w 0x2c008803f0b1e 0x4c00f809102a2 0x3c2c380308013 0x1740b280150cbe)))))))) (q (q (q (q (q (w 0x4c01f801f0012 0x6e4011827c8017 0x4401682e10e9a 0x12c01a806d001e) (w 0x4c01f84450016 0x1c400f800900ba 0x2e00180ca8013 0x44c00b8bd105b1)) (q (w 0x424017872105be 0x2400080030ef6 0x1b944c787228003 0x173c03988bd03e6) (w 0xca405180d30d86 0x40018797026e 0x163c21e8009007e 0x601f80610032))) (q (q (w 0x263c19a816f0e45 0xc00588050dca 0xfc00480071156 0x409b862910ce) (w 0x80c397400180e2 0x1c1407482a28013 0x2e00080030f26 0x5da007c00118e1)) (q (w 0xc1498297066a 0x5607082a28027 0xc8c0fc819f0026 0x17a46188009001e) (w 0x2600f858f000e 0xa4a007c0550dd1 0x1bcc0fc819f041e 0x4007832300de)))) (q (q (q (w 0x1c31881eb0ca2 0x24000800f002a 0x163c03481510016 0x1d1a004c03f003e) (w 0xd1402b400b9862 0x1d41e68bef10b2 0x1d3c3dd800b0de2 0x15dc00180090f36)) (q (w 0x17a40f586510d42 0x401f8069000e 0xedc4c087048013 0xb7c37d400b8006) (w 0x1cdc5de80e9007a 0x2c00385e91862 0x1c2f48151003e 0x2e004803f00d2))) (q (q (w 0x31c09082e10079 0x7c001800b0356 0x192004c0090002 0x12c004c0090006) (w 0x4001801a8017 0x2400c800b087a 0x2be427a87228013 0x9e2005c0010006)) (q (w 0x3400185150672 0x36004801f0022 0x4409b862905fd 0x32007c009003e) (w 0xcdc57a804b1862 0xfc00f8009000a 0x30c40104005801e 0x1e643c98af90016))))) (q (q (w 0xc3b988b10e7e 0x10f40008005007e 0xfc0018058800b 0xc20f4009800a) (w 0x1b92002c009000a 0xc1c20787231862 0x17a4034815101d2 0x1c143c9803f000e)) (q (w 0x621e80030002 0x40b08155070d 0x28003007e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h62 h76 h79 h88 h95 h97 h108 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,Z2077,Z3540⟩,⟨(R u15 Z320 15),(R (R Z1366 u31 31) u59 59),(R u112 Z2368 112),Z3774⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1631 u24 24) u31 31),(R (R Z2724 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R (R Z3096 u44 44) u59 59),Z4039⟩⟩,⟨⟨(R u1 Z102 1),(R u88 Z1216 88),(R u34 Z2134 34),Z3594⟩,⟨Z381,Z1401,Z2512,Z3829⟩,⟨(R u29 (R u15 Z634 15) 29),Z1754,Z2782,Z3944⟩,⟨Z922,(R u98 Z1950 98),(R u62 (R Z3199 u61 61) 62),Z4076⟩⟩,⟨⟨(R u1 Z211 1),(R u29 Z1247 29),(R u108 Z2252 108),Z3644⟩,⟨(R u65 Z437 65),Z1427,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z721,Z1799,Z2921,Z3988⟩,⟨Z967,(R (R Z2008 u111 111) u119 119),Z3325,Z4111⟩⟩,⟨⟨Z261,(R u18 Z1303 18),(R u125 Z2319 125),Z3706⟩,⟨Z512,(R u62 (R u29 Z1504 29) 62),Z2665,Z3900⟩,⟨Z777,Z1866,Z2968,Z4014⟩,⟨(R u29 Z1038 29),Z2044,Z3462,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1154 u24 24) u31 31) u55 55),Z2091,Z3559⟩,⟨Z333,Z1375,(R u63 Z2396 63),Z3789⟩,⟨(R Z587 u44 44),(R (R Z1655 u95 95) u128 128),(R u125 Z2734 125),(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1223 88),(R u108 (R u98 Z2158 98) 108),Z3614⟩,⟨Z392,Z1406,(R (R Z2538 u97 97) u114 114),Z3835⟩,⟨(R (R Z668 u79 79) u93 93),Z1769,(R (R Z2804 u114 114) u126 126),Z3951⟩,⟨Z940,Z1962,(R u63 Z3235 63),Z4083⟩⟩,⟨⟨(R u65 Z221 65),Z1265,(R u112 (R u108 Z2261 108) 112),Z3670⟩,⟨(R u65 Z447 65),(R Z1444 u76 76),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u15 Z726 15),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨(R u88 (R u82 Z997 82) 88),Z2017,Z3333,Z4118⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u62 Z2335 62),Z3722⟩,⟨(R u15 Z519 15),(R u62 Z1513 62),Z2680,Z3906⟩,⟨(R u15 Z782 15),Z1875,(R u62 Z2977 62),Z4022⟩,⟨Z1065,(R u112 Z2051 112),Z3467,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u88 Z1161 88),Z2103,Z3574⟩,⟨(R Z347 u79 79),(R Z1391 u123 123),(R u63 (R u15 Z2402 15) 63),Z3803⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1669 1) 34),Z2753,(R Z3934 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1227 88),(R (R Z2193 u44 44) u59 59),Z3619⟩,⟨(R u1 Z414 1),Z1412,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z693,Z1779,(R Z2880 u55 55),Z3957⟩,⟨Z951,(R Z1982 u55 55),(R u63 (R u62 Z3268 62) 63),Z4097⟩⟩,⟨⟨(R u65 Z231 65),(R Z1283 u93 93),Z2281,Z3684⟩,⟨Z459,(R u29 Z1464 29),(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨(R u15 Z739 15),(R u108 (R u98 Z1836 98) 108),Z2947,Z4006⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2030,Z3341,Z4122⟩⟩,⟨⟨Z306,(R u82 Z1332 82),(R u62 Z2348 62),Z3738⟩,⟨(R u15 Z525 15),Z1540,Z2691,Z3912⟩,⟨Z789,Z1887,Z3007,Z4028⟩,⟨(R u18 Z1081 18),Z2056,Z3495,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u88 Z1212 88),(R Z2115 u97 97),Z3582⟩,⟨Z362,Z1395,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3814⟩,⟨(R u29 Z628 29),(R u98 Z1739 98),(R u62 Z2762 62),(R Z3938 u76 76)⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R u62 Z3193 62),Z4071⟩⟩,⟨⟨Z158,(R u88 Z1234 88),(R u108 Z2200 108),Z3635⟩,⟨(R u1 Z423 1),Z1420,Z2604,Z3862⟩,⟨Z706,Z1792,(R u88 Z2898 88),Z3982⟩,⟨Z962,Z1991,Z3317,Z4106⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1293 18),(R Z2300 u61 61),Z3690⟩,⟨(R Z484 u2 2),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2654,(R Z3895 u76 76)⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1841 98),Z2958,Z4010⟩,⟨Z1023,Z2040,Z3434,Z4129⟩⟩,⟨⟨(R u15 Z314 15),Z1349,(R u112 Z2357 112),Z3756⟩,⟨Z554,Z1618,Z2700,Z3916⟩,⟨(R u112 Z818 112),Z1894,Z3086,Z4032⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2065,Z3506,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1141,Z2080,Z3542⟩,⟨Z329,(R (R Z1367 u31 31) u59 59),(R u112 Z2370 112),Z3784⟩,⟨Z571,(R u88 Z1643 88),(R (R Z2726 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R u108 Z3111 108),Z4040⟩⟩,⟨⟨(R u1 Z103 1),(R u88 Z1217 88),(R u108 (R u98 Z2145 98) 108),Z3595⟩,⟨(R u88 Z382 88),Z1402,Z2513,Z3830⟩,⟨Z651,Z1763,Z2789,Z3946⟩,⟨Z934,Z1955,(R u62 (R Z3200 u61 61) 62),Z4077⟩⟩,⟨⟨(R u1 Z212 1),(R u29 Z1248 29),(R u112 (R u108 Z2254 108) 112),Z3651⟩,⟨(R u65 Z441 65),Z1429,Z2624,Z3873⟩,⟨Z722,(R u34 Z1800 34),Z2922,Z3991⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3327,Z4112⟩⟩,⟨⟨Z275,(R u18 Z1308 18),(R u125 Z2321 125),Z3718⟩,⟨(R u15 Z513 15),(R u62 (R u29 Z1507 29) 62),Z2671,Z3901⟩,⟨(R u15 Z778 15),Z1867,Z2969,Z4017⟩,⟨(R u29 Z1043 29),(R u112 Z2045 112),Z3463,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),Z2093,Z3560⟩,⟨Z336,Z1381,(R u63 (R u15 Z2398 15) 63),Z3792⟩,⟨(R Z588 u44 44),(R u34 (R u1 Z1663 1) 34),(R u125 Z2743 125),(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),(R u127 (R u125 Z3161 125) 127),Z4046⟩⟩,⟨⟨(R u65 Z126 65),(R u88 Z1224 88),Z2170,Z3615⟩,⟨(R u88 Z395 88),Z1407,(R (R Z2539 u97 97) u114 114),Z3837⟩,⟨(R (R Z670 u79 79) u93 93),Z1770,(R (R Z2805 u114 114) u126 126),Z3953⟩,⟨Z941,Z1969,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4091⟩⟩,⟨⟨(R u65 Z225 65),Z1271,(R u112 (R u108 Z2266 108) 112),Z3680⟩,⟨(R u65 Z449 65),(R Z1446 u76 76),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨(R u15 Z729 15),(R u108 (R u98 Z1827 98) 108),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u82 Z998 82),Z2018,Z3335,Z4119⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R u62 Z2337 62),Z3724⟩,⟨Z520,(R u62 Z1515 62),Z2681,Z3907⟩,⟨(R u15 Z783 15),Z1880,(R u62 Z2978 62),Z4023⟩,⟨(R Z1070 u93 93),(R u112 Z2052 112),Z3488,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1181 u95 95) u119 119),Z2106,Z3575⟩,⟨(R Z348 u79 79),(R (R Z1392 u95 95) u123 123),(R u112 (R u108 Z2472 108) 112),Z3805⟩,⟨(R u29 (R u15 Z621 15) 29),(R u34 (R Z1729 u2 2) 34),(R u62 Z2755 62),(R Z3935 u76 76)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u62 Z3188 62),Z4067⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1228 88),(R (R Z2195 u44 44) u59 59),Z3620⟩,⟨(R u1 Z417 1),Z1413,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z694,Z1789,(R (R Z2881 u24 24) u55 55),Z3958⟩,⟨Z952,(R Z1983 u55 55),(R u63 Z3269 63),Z4099⟩⟩,⟨⟨(R u65 Z232 65),(R Z1286 u93 93),Z2294,Z3686⟩,⟨Z460,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2647,Z3884⟩,⟨(R u15 Z742 15),(R u98 Z1837 98),(R u125 Z2955 125),Z4007⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2032 u48 48),Z3363,Z4125⟩⟩,⟨⟨(R u15 Z308 15),Z1337,(R u62 Z2349 62),Z3739⟩,⟨(R u15 Z529 15),(R (R Z1548 u93 93) u126 126),(R Z2696 u114 114),Z3913⟩,⟨Z791,Z1888,(R (R Z3016 u114 114) u126 126),Z4029⟩,⟨(R u18 Z1083 18),(R u112 Z2057 112),Z3496,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1213 88),Z2117,Z3589⟩,⟨Z366,Z1398,Z2488,Z3823⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2767 62),Z3941⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R u62 Z3194 62),Z4073⟩⟩,⟨⟨Z159,Z1235,(R u108 Z2205 108),Z3639⟩,⟨(R u1 Z424 1),Z1421,(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨Z718,(R Z1794 u97 97),(R u88 Z2904 88),Z3983⟩,⟨Z963,Z1997,Z3318,Z4108⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1296 18),(R Z2302 u61 61),Z3691⟩,⟨Z491,Z1500,Z2655,Z3896⟩,⟨(R (R u15 Z748 15) u31 31),Z1852,(R Z2962 u123 123),Z4011⟩,⟨(R u29 Z1025 29),Z2041,Z3451,Z4130⟩⟩,⟨⟨(R u15 Z315 15),Z1355,(R u112 Z2359 112),Z3763⟩,⟨Z558,(R (R Z1628 u24 24) u31 31),Z2710,(R Z3918 u76 76)⟩,⟨(R u112 Z819 112),(R Z1901 u97 97),(R (R Z3092 u44 44) u59 59),Z4035⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2067,Z3536,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1151 u24 24) u31 31) u55 55),Z2086,Z3543⟩,⟨Z330,Z1369,(R Z2380 u126 126),Z3786⟩,⟨Z573,(R u88 Z1646 88),(R u125 Z2731 125),(R Z3925 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u108 Z3113 108),Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u88 Z1218 88),(R u108 (R u98 Z2154 98) 108),Z3596⟩,⟨(R u88 Z387 88),Z1403,Z2525,Z3832⟩,⟨Z653,Z1764,Z2795,Z3949⟩,⟨Z935,Z1958,(R u62 (R Z3201 u61 61) 62),Z4079⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R u112 (R u108 Z2255 108) 112),Z3661⟩,⟨(R u65 Z443 65),Z1433,Z2630,Z3874⟩,⟨Z723,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3994⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),Z3328,Z4114⟩⟩,⟨⟨Z288,(R u82 Z1316 82),(R Z2324 u111 111),Z3719⟩,⟨(R u15 Z517 15),(R u62 (R u29 Z1509 29) 62),Z2678,Z3903⟩,⟨(R u15 Z779 15),Z1868,(R u62 Z2971 62),Z4019⟩,⟨Z1052,(R u112 Z2046 112),Z3464,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u88 Z1156 88),Z2097,Z3561⟩,⟨Z342,(R (R Z1389 u95 95) u123 123),(R u63 Z2399 63),Z3800⟩,⟨(R Z590 u44 44),(R u34 (R u1 Z1666 1) 34),(R u125 Z2744 125),(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),(R u127 (R u125 Z3162 125) 127),Z4047⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1225 88),Z2185,Z3616⟩,⟨Z401,Z1410,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z671,Z1777,Z2859,Z3955⟩,⟨Z948,Z1971,(R u63 (R u62 Z3265 62) 63),Z4093⟩⟩,⟨⟨(R u65 Z226 65),Z1277,(R u108 (R Z2273 u76 76) 108),Z3682⟩,⟨(R u65 Z452 65),(R u29 Z1453 29),(R Z2643 u119 119),Z3881⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),(R u125 Z2943 125),Z3998⟩,⟨(R u82 Z1000 82),Z2021,Z3337,Z4120⟩⟩,⟨⟨Z300,(R u82 Z1328 82),Z2338,Z3733⟩,⟨Z522,(R u62 Z1516 62),Z2682,Z3908⟩,⟨(R u15 Z785 15),Z1881,Z2989,Z4024⟩,⟨(R Z1074 u93 93),(R u112 Z2054 112),Z3489,Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u88 Z1210 88),(R Z2112 u97 97),Z3578⟩,⟨(R Z352 u79 79),(R (R Z1393 u95 95) u123 123),(R u112 (R u108 Z2474 108) 112),Z3806⟩,⟨(R u15 Z622 15),(R u98 Z1735 98),Z2756,(R Z3936 u76 76)⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u62 Z3190 62),Z4068⟩⟩,⟨⟨Z139,(R u88 Z1229 88),(R Z2196 u59 59),Z3632⟩,⟨(R u1 Z420 1),Z1414,Z2594,Z3860⟩,⟨Z695,Z1790,(R (R Z2883 u24 24) u55 55),Z3959⟩,⟨Z960,(R Z1984 u55 55),(R u63 Z3271 63),Z4103⟩⟩,⟨⟨(R u65 Z233 65),Z1288,(R Z2297 u61 61),Z3688⟩,⟨Z471,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2652,Z3885⟩,⟨(R (R u15 Z745 15) u31 31),(R u108 (R u98 Z1839 98) 108),(R u125 Z2956 125),Z4008⟩,⟨(R u82 Z1011 82),(R Z2033 u48 48),Z3392,Z4127⟩⟩,⟨⟨(R u15 Z309 15),Z1341,(R Z2351 u48 48),Z3741⟩,⟨(R u15 Z530 15),(R (R Z1551 u93 93) u126 126),(R Z2697 u114 114),Z3914⟩,⟨Z794,Z1892,(R (R Z3017 u114 114) u126 126),Z4030⟩,⟨(R u18 Z1094 18),Z2060,Z3500,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 Z1214 88),(R u34 Z2122 34),Z3591⟩,⟨(R Z374 u24 24),Z1399,Z2499,Z3826⟩,⟨(R u15 Z631 15),Z1746,(R u62 Z2768 62),Z3942⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1948 98),(R u62 Z3195 62),Z4074⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u29 Z1236 29),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u1 Z426 1),Z1424,(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨Z719,(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z3984⟩,⟨Z964,(R (R Z2005 u111 111) u119 119),Z3319,Z4109⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R u125 Z2308 125),Z3703⟩,⟨(R (R Z507 u66 66) u76 76),(R u29 Z1501 29),Z2656,Z3898⟩,⟨(R (R u15 Z749 15) u31 31),Z1854,Z2965,Z4012⟩,⟨(R u29 Z1032 29),(R u112 Z2042 112),Z3452,Z4131⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1363 u31 31) u59 59),Z2362,Z3765⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1629 u31 31),(R (R Z2721 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨(R u112 Z823 112),(R Z1903 u97 97),(R Z3093 u59 59),Z4036⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2070,Z3538,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1153 u24 24) u31 31) u55 55),Z2088,Z3553⟩,⟨Z332,Z1370,(R u63 Z2394 63),Z3787⟩,⟨Z586,(R u88 Z1649 88),Z2732,(R Z3926 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u108 Z3117 108),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u88 Z1222 88),(R u108 (R u98 Z2157 98) 108),Z3613⟩,⟨(R u88 Z389 88),Z1404,(R (R Z2537 u97 97) u114 114),Z3833⟩,⟨(R (R Z667 u79 79) u93 93),Z1768,(R (R Z2801 u114 114) u126 126),Z3950⟩,⟨Z937,Z1959,(R u62 (R Z3202 u61 61) 62),Z4081⟩⟩,⟨⟨Z218,Z1264,(R u108 Z2257 108),Z3665⟩,⟨(R u65 Z446 65),Z1438,Z2636,Z3875⟩,⟨(R u15 Z725 15),(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R u18 Z985 18),Z2011,Z3331,Z4116⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1319 82),Z2329,Z3721⟩,⟨(R u15 Z518 15),(R u62 (R u29 Z1510 29) 62),Z2679,Z3904⟩,⟨(R u15 Z780 15),Z1874,(R u62 Z2972 62),Z4020⟩,⟨Z1053,Z2047,Z3465,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 Z1158 88),Z2102,Z3572⟩,⟨Z345,(R (R Z1390 u95 95) u123 123),(R u63 (R u15 Z2401 15) 63),Z3801⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R Z2749 u119 119),(R Z3932 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1924 34),(R u127 (R u125 Z3164 125) 127),Z4048⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1226 88),(R (R Z2191 u44 44) u59 59),Z3617⟩,⟨Z406,Z1411,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z692,Z1778,Z2871,Z3956⟩,⟨Z950,(R Z1979 u55 55),(R u63 (R u62 Z3266 62) 63),Z4095⟩⟩,⟨⟨(R u65 Z227 65),(R Z1282 u93 93),Z2276,Z3683⟩,⟨Z455,(R u29 Z1455 29),(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨(R u15 Z737 15),(R u98 Z1829 98),(R u125 Z2945 125),Z4005⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2027,Z3339,Z4121⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1329 82),(R u62 Z2339 62),Z3735⟩,⟨(R u15 Z524 15),Z1538,Z2690,Z3910⟩,⟨Z788,Z1882,Z2995,Z4026⟩,⟨Z1076,(R u112 Z2055 112),Z3491,Z4156⟩⟩⟩,⟨⟨⟨Z88,(R u88 Z1211 88),(R Z2114 u97 97),Z3579⟩,⟨Z353,Z1394,(R u112 (R u108 Z2479 108) 112),Z3809⟩,⟨Z625,(R u98 Z1736 98),(R u62 Z2761 62),(R Z3937 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R u62 Z3192 62),Z4069⟩⟩,⟨⟨Z146,(R u88 Z1231 88),(R u108 Z2198 108),Z3633⟩,⟨(R u1 Z421 1),Z1415,Z2598,Z3861⟩,⟨Z699,Z1791,(R (R Z2884 u24 24) u55 55),Z3981⟩,⟨Z961,Z1985,(R u63 Z3273 63),Z4104⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1290 18),(R Z2299 u61 61),Z3689⟩,⟨Z472,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2653,Z3886⟩,⟨(R u15 Z746 15),(R u108 (R u98 Z1840 98) 108),(R u125 Z2957 125),Z4009⟩,⟨(R u82 Z1012 82),(R u112 Z2039 112),Z3412,Z4128⟩⟩,⟨⟨Z310,Z1344,(R u112 Z2356 112),Z3745⟩,⟨(R u15 Z531 15),Z1606,(R Z2699 u114 114),Z3915⟩,⟨Z817,Z1893,Z3071,Z4031⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2064,Z3505,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u88 Z1215 88),(R u34 Z2126 34),Z3593⟩,⟨(R Z378 u24 24),Z1400,Z2511,Z3828⟩,⟨(R u29 (R u15 Z632 15) 29),Z1751,Z2776,Z3943⟩,⟨Z917,(R u98 Z1949 98),(R u62 (R Z3198 u61 61) 62),Z4075⟩⟩,⟨⟨(R u1 Z205 1),(R u29 Z1242 29),(R u112 (R u108 Z2250 108) 112),Z3642⟩,⟨(R u65 Z434 65),Z1425,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z720,(R Z1796 u97 97),Z2912,Z3987⟩,⟨Z966,(R Z2006 u111 111),Z3323,Z4110⟩⟩,⟨⟨Z249,(R u18 Z1299 18),(R u125 Z2310 125),Z3704⟩,⟨(R (R Z509 u66 66) u76 76),(R u29 Z1503 29),Z2664,Z3899⟩,⟨(R (R u15 Z750 15) u31 31),Z1860,(R u62 Z2966 62),Z4013⟩,⟨(R u29 Z1037 29),Z2043,Z3460,Z4141⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1364 u31 31) u59 59),Z2364,Z3773⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1630 u24 24) u31 31),(R (R Z2722 u55 55) u61 61),(R Z3921 u76 76)⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1904 u97 97),(R (R Z3094 u44 44) u59 59),Z4038⟩,⟨(R u82 Z1119 82),Z2076,Z3539,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
