import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2403990 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100065759117336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 5436448785) (lf 132507191877809)) (node (node (lf 122891) (lf 11677769774) (lf 122891) (lf 122891)) (lf 8929061901273753084066) (lf 1777753) (lf 2007277)) (node (node (lf 7969822190145161576596) (lf 128657491050586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32439015923739) (lf 15101305045) (lf 3309875)) (node (lf 1876149) (lf 6912794631) (lf 66528037642343) (lf 3539303))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 35737416622125) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 114908697043081) (lf 128655075131446) (lf 114908697043081) (lf 114908697043081)) (lf 1482901) (lf 123709622395033) (lf 3227907)) (node (node (lf 85232590957988797898440714) (lf 16241279077) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1532077) (lf 1585337444088905808) (lf 3350935)) (node (lf 819750800901554310) (lf 15638012103) (lf 58830516477995) (lf 3457393))) (node (node (node (lf 109960827576454) (lf 12214255651) (lf 109960827576454) (lf 109960827576454)) (lf 132504104607919) (lf 63228026183699) (lf 13724918087123332661300)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 122610379350219) (lf 3277077)) (node (lf 19193348110) (lf 1441222253865271344) (lf 1013430876934635680) (lf 3457359)) (node (lf 90067113590792198824411146) (lf 120410282221707) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 15436374118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 14564368595) (lf 66528305946681)) (node (node (lf 117108525703317) (lf 1597541) (lf 117108525703317) (lf 117108525703317)) (lf 94300641405253634983526424) (lf 51133398294557) (lf 3309861)) (node (lf 1008911880453062800) (lf 1646787) (lf 1941733) (lf 3539291)) (node (lf 1417261) (lf 14832771277) (lf 16040943791) (lf 102264245534736)))) (node (node (node (node (lf 1597575) (lf 119856968712216) (lf 1597575) (lf 1597575)) (lf 1360113478899417126) (lf 7584096337) (lf 132506789224625)) (node (node (lf 3154239495) (lf 131953073193006) (lf 3154239495) (lf 3154239495)) (lf 3825639475) (lf 6510288969) (lf 3129472)) (node (node (lf 1269787) (lf 15033213024) (lf 1269787) (lf 1269787)) (lf 1414162721943142426) (lf 15101304989) (lf 3424567)) (node (lf 56628003282983) (lf 126457193447558) (lf 108807456308923179341512744) (lf 3342697))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 132506252353681) (lf 134706483716275)) (node (node (lf 7674566190327676371080) (lf 105565599039546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146674501828646) (lf 1117015867454554264) (lf 3350935)) (node (node (lf 120409073868939) (lf 128658296356966) (lf 120409073868939) (lf 120409073868939)) (lf 12953428125) (lf 123710025212065) (lf 3522881)) (node (lf 7046766631) (lf 14027399305) (lf 1630361895557480490) (lf 3424627))) (node (node (node (lf 5033287691) (lf 12885426211) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 133604958691475) (lf 16443662549)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 122610245001371) (lf 3391773)) (node (lf 19193348110) (lf 106115288670369) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 96218878664843) (lf 1053954476615417994) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 16107462768) (lf 86321394720907) (lf 86321394720907)) (lf 92487031319405306755432466) (lf 16443449557) (lf 13872528070710125199416)) (node (node (lf 100615582834823) (lf 15704342595) (lf 100615582834823) (lf 100615582834823)) (lf 106115288719513) (lf 12839366271999406669900) (lf 3326247)) (node (lf 417827) (lf 1745097) (lf 1612345848116297798) (lf 3318163)) (node (lf 3288702989) (lf 8707854109071898132620) (lf 62129722695729) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 53331750395921) (lf 1085498367650955440)) (node (node (lf 79174434898054) (lf 105565330604086) (lf 79174434898054) (lf 79174434898054)) (lf 7852204085) (lf 5973286937) (lf 8658034785)) (node (node (lf 6107144219) (lf 131956428636256) (lf 6107144219) (lf 6107144219)) (lf 102816283967642) (lf 15101321435) (lf 3211577)) (node (lf 56628003266567) (lf 7047028807) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 13356032135) (lf 15369207836) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 6107603027) (lf 134156727763122)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957927) (lf 51133398278219) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 131957099724906) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1417373) (lf 123709890961617) (lf 3227973)) (node (lf 1400875) (lf 1663051) (lf 130307900334251) (lf 3178869))) (node (node (node (lf 80396297311661228071944203) (lf 1597603) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1466419) (lf 1744981) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542169) (lf 999920078253867162) (lf 3440927)) (node (lf 106113677893777) (lf 614467) (lf 8929278099347788546210) (lf 3473751)) (node (lf 102816082649227) (lf 7315497035) (lf 16175177933) (lf 3506559))) (node (node (node (lf 918828891648401546) (lf 16644333688) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816485367955) (lf 16443416725) (lf 136905641238713)) (node (node (lf 1261056275853246472) (lf 16241279043) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 136902151184565) (lf 123709890977997) (lf 3326251)) (node (lf 1466531) (lf 1876181) (lf 131407277777123) (lf 3514795)) (node (lf 15906218155) (lf 5033746447) (lf 13577380161132188991536) (lf 128652524994576)))) (node (node (node (node (lf 4764803079) (lf 136349643374616) (lf 4764803079) (lf 4764803079)) (lf 1071953480082866318) (lf 62127843385361) (lf 64329148555315)) (node (node (lf 10035389090457605750792) (lf 123157516910646) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12148170901) (lf 136904298930389) (lf 8657838145)) (node (node (lf 3959644171) (lf 15704342629) (lf 3959644171) (lf 3959644171)) (lf 1581243) (lf 70925010280529) (lf 3440955)) (node (lf 100617059360903) (lf 7047159881) (lf 1117020816129425608) (lf 3309933))) (node (node (node (lf 9740205152083120300038) (lf 133051376877596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106114751783085) (lf 63227623530515) (lf 66528306159701)) (node (node (lf 5570207763) (lf 128655343566906) (lf 5570207763) (lf 5570207763)) (lf 101167352135830) (lf 1558296054712647706) (lf 3457291)) (node (node (lf 10805813403) (lf 136355548954736) (lf 10805813403) (lf 10805813403)) (lf 175926222979120) (lf 1013431976714764496) (lf 3342667)) (node (lf 32438747488267) (lf 6107521035) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 6241853525) (lf 2039929)) (node (node (lf 46731190542357) (lf 14631329882) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 1810525) (lf 3178789)) (node (lf 123705863905425) (lf 1663171) (lf 893029) (lf 3391835)) (node (lf 6862972516324592599178) (lf 7315628109) (lf 16175194347) (lf 9663963152))) (node (node (node (lf 3154255887) (lf 11677491246) (lf 3154255887) (lf 3154255887)) (lf 133603213631667) (lf 188022394601542) (lf 136905573990584)) (node (node (lf 119307280507017) (lf 123159932829786) (lf 119307280507017) (lf 119307280507017)) (lf 1116998273120780468) (lf 121510733455517) (lf 3457327)) (node (lf 10773348927599370633250) (lf 6912811079) (lf 1044962122311188646) (lf 3408231)) (node (lf 1417357) (lf 183623408467982) (lf 132507192107241) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 6510223433) (lf 132507057856721)) (node (node (lf 3154239499) (lf 15369355310) (lf 3154239499) (lf 3154239499)) (lf 8929043885775664726162) (lf 6510288981) (lf 2007261)) (node (node (lf 7969822186296669536392) (lf 131956025983066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 172627285393450) (lf 123709890928797) (lf 3326259)) (node (lf 125356406571170) (lf 6912794631) (lf 62129454243881) (lf 3178857))) (node (node (node (lf 10134560903) (lf 102265050841116) (lf 10134560903) (lf 10134560903)) (lf 26941189365777) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 114910844559501) (lf 131953610063926) (lf 114910844559501) (lf 114910844559501)) (lf 2007221) (lf 136904298930329) (lf 3260675)) (node (node (lf 120407060603027) (lf 16242221170) (lf 120407060603027) (lf 120407060603027)) (lf 1532061) (lf 1585337444088873040) (lf 3375425)) (node (lf 1035923583015338118) (lf 13490512009) (lf 1630362445917470794) (lf 3482023))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 102158438020455122562727954) (lf 16712114419)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 35737953558581) (lf 121510733439179) (lf 3424537)) (node (lf 2342938) (lf 12953526449) (lf 1859683) (lf 3490127)) (node (lf 90068884478223274941366282) (lf 129206375243915) (lf 13429720636300764741676) (lf 3219847))) (node (node (node (lf 15944059559947) (lf 15704342563) (lf 15944059559947) (lf 15944059559947)) (lf 63225878437907) (lf 14832804051) (lf 70926621024345)) (node (node (lf 117110136316053) (lf 1876163) (lf 117110136316053) (lf 117110136316053)) (lf 106115288719541) (lf 51133398229021) (lf 3326245)) (node (lf 1335331) (lf 1679555) (lf 2007269) (lf 3244381)) (node (lf 3288703019) (lf 15906513101) (lf 16040911023) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 123155503644696) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 6510223377) (lf 1085498367919587536)) (node (node (lf 385039) (lf 133052584837166) (lf 385039) (lf 385039)) (lf 3557187605) (lf 8120967257) (lf 1958111)) (node (node (lf 1946378259) (lf 15369764960) (lf 1946378259) (lf 1946378259)) (lf 12550824107) (lf 14832803997) (lf 3473719)) (node (lf 56628540153895) (lf 1646665) (lf 108807751488355205353373736) (lf 3391851))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 1008921229187940496) (lf 134706483585203)) (node (node (lf 7674638247921714299016) (lf 12482797626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 170428060852274) (lf 1117012018828214424) (lf 3449251)) (node (node (lf 837755303000948874) (lf 131956831289446) (lf 837755303000948874) (lf 837755303000948874)) (lf 1581229) (lf 123710025179345) (lf 3547567)) (node (lf 3825606697) (lf 15638143177) (lf 131407546245347) (lf 3473779))) (node (node (node (lf 2885902347) (lf 12886237248) (lf 2885902347) (lf 2885902347)) (lf 132504104607889) (lf 133605361344659) (lf 16443662517)) (node (node (lf 12013756563) (lf 15369502784) (lf 12013756563) (lf 12013756563)) (lf 66524816023607) (lf 120410684874907) (lf 3522845)) (node (lf 88521223381137) (lf 106115221553312) (lf 133606435250403) (lf 3359063)) (node (lf 129204361732267) (lf 1679437) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 112709673787531) (lf 16241279011) (lf 112709673787531) (lf 112709673787531)) (lf 102816619602099) (lf 14564368533) (lf 13872528070710125068344)) (node (node (lf 83573018345606) (lf 15705071722) (lf 83573018345606) (lf 83573018345606)) (lf 136902151184567) (lf 12839352759550854397980) (lf 3162411)) (node (lf 811043) (lf 1876169) (lf 1612345848116297766) (lf 3375457)) (node (lf 7315267629) (lf 5436432455) (lf 70926084153425) (lf 9664503824)))) (node (node (node (node (lf 1597587) (lf 128653061865496) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 62127843418129) (lf 1085497268139327664)) (node (node (lf 95667109314694) (lf 12214362166) (lf 95667109314694) (lf 95667109314694)) (lf 11363716797751741530132) (lf 8120901657) (lf 8658034753)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 12953542837) (lf 15034212570) (lf 3326265)) (node (lf 56628540137479) (lf 5973352521) (lf 136905372803273) (lf 3539307))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446953) (lf 7718215763) (lf 1099011914909499570)) (node (node (lf 1204243) (lf 12483076154) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 51133398278171) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 133056611369066) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 864793395117523100) (lf 123709890961569) (lf 3293509)) (node (lf 32438747504683) (lf 6107537483) (lf 129207851638955) (lf 3277173))) (node (node (node (lf 11476770955) (lf 14630469667) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 5973385299) (lf 136905641074869)) (node (node (lf 15944596496403) (lf 133053792796736) (lf 15944596496403) (lf 15944596496403)) (lf 66524816023605) (lf 999920078253801626) (lf 3473695)) (node (lf 123705863938193) (lf 680003) (lf 1876069) (lf 3490135)) (node (lf 129205167055019) (lf 6241787981) (lf 16175177901) (lf 3539327))) (node (node (node (lf 918828892453707914) (lf 100067235512366) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213615283) (lf 9003002018649834406036) (lf 136905641107641)) (node (node (lf 1261056277933662228) (lf 16241942642) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 136901614280857) (lf 15101305051) (lf 3359023)) (node (lf 1859747) (lf 1026937276964864194) (lf 128108608643239) (lf 3162467)) (node (lf 1450157) (lf 183623811153990) (lf 13577312604388730732592) (lf 131951059927056)))) (node (node (node (node (lf 2617368583) (lf 10469269532) (lf 2617368583) (lf 2617368583)) (lf 1071953480082833550) (lf 101553901350691461164236816) (lf 64329148424243)) (node (node (lf 88520417992841) (lf 12214640694) (lf 88520417992841) (lf 88520417992841)) (lf 16443154611) (lf 123709622493337) (lf 3162371)) (node (node (lf 6107127819) (lf 15705350250) (lf 6107127819) (lf 6107127819)) (lf 12550840477) (lf 12987084341976316444752) (lf 3473723)) (node (lf 127005875364007) (lf 5973286921) (lf 1117024664621449416) (lf 3342701))) (node (node (node (lf 9740205152083657170950) (lf 136349911810076) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524526737) (lf 7718264915) (lf 66528306159669)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3375377)) (node (node (lf 121506572181645) (lf 136355683172466) (lf 121506572181645) (lf 121506572181645)) (lf 1441222253865271344) (lf 1013431976714764448) (lf 3359055)) (node (lf 58827831894059) (lf 7181262859) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 11476885643) (lf 1335397) (lf 11476885643) (lf 11476885643)) (lf 63225475784723) (lf 5973385237) (lf 70926621122665)) (node (node (lf 10182981059645553156114) (lf 15033172035) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023577) (lf 53332555817045) (lf 3195173)) (node (lf 123708011454617) (lf 1728707) (lf 958565) (lf 3440987)) (node (lf 8633859947400709554314) (lf 14027432139) (lf 16175194343) (lf 10939924496))) (node (node (node (lf 139279) (lf 13087653934) (lf 139279) (lf 139279)) (lf 133602945163411) (lf 22951952466) (lf 136904768684216)) (node (node (lf 119307280490633) (lf 14630559834) (lf 119307280490633) (lf 119307280490633)) (lf 1116994424628740248) (lf 14832853197) (lf 3522863)) (node (lf 1417379) (lf 6912811079) (lf 1071984270166769830) (lf 3424615)) (node (lf 1941677) (lf 1712209) (lf 132507192107217) (lf 10200834072))))) (node (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 7583965257) (lf 132507057856689)) (node (node (lf 3154239495) (lf 126455514972206) (lf 3154239495) (lf 3154239495)) (lf 8929061900174174208146) (lf 8120901717) (lf 1941725)) (node (node (lf 7969822190145161576584) (lf 133055537627226) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 172627285393434) (lf 15101305037) (lf 3391797)) (node (lf 1368103) (lf 127007083520135) (lf 66527500754985) (lf 3211625))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 114910844559497) (lf 133053121708086) (lf 114910844559497) (lf 114910844559497)) (lf 1499191) (lf 136903761928345) (lf 3293443)) (node (node (lf 120407060603019) (lf 16643981413) (lf 120407060603019) (lf 120407060603019)) (lf 12953493661) (lf 123710025212121) (lf 3440961)) (node (lf 1035927981061849222) (lf 14564335817) (lf 1630362445917470762) (lf 3506545))) (node (node (node (lf 1812062219) (lf 12482723875) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 133605361361107) (lf 136905641320661)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 122610245066955) (lf 3490073)) (node (lf 19193348110) (lf 12953526433) (lf 63229100089443) (lf 3539279)) (node (lf 90068884532266470469812234) (lf 129207314768011) (lf 13429734148748914294828) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 15704809578) (lf 24740957921293) (lf 24740957921293)) (lf 92484965266054652776169490) (lf 16443416787) (lf 66527500640313)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107974297) (lf 53332555767837) (lf 3211559)) (node (lf 319523) (lf 1745091) (lf 1892455) (lf 3293533)) (node (lf 3020251149) (lf 14027432077) (lf 1080995317913796782) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 7583965201) (lf 1085498367919587504)) (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 6510288921) (lf 1949918)) (node (node (lf 1946378251) (lf 126458870415456) (lf 1946378251) (lf 1946378251)) (lf 12550824091) (lf 14832738461) (lf 3506487)) (node (lf 30239724199943) (lf 5436416071) (lf 136905372803303) (lf 3441003))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 1080978823225868432) (lf 134156727894226)) (node (node (lf 7674638256168252850316) (lf 13087752250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 170428060852262) (lf 1117015867454455960) (lf 3482023)) (node (node (lf 981870491076804746) (lf 133056342933606) (lf 981870491076804746) (lf 981870491076804746)) (lf 1581213) (lf 123710025179297) (lf 3178821)) (node (lf 7046832169) (lf 15638012041) (lf 131407546245323) (lf 3506547))) (node (node (node (lf 5033385995) (lf 1597475) (lf 5033385995) (lf 5033385995)) (lf 1080969475564880044) (lf 981901281160872082) (lf 134706483601589)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 31339772715033) (lf 999920078253867210) (lf 3359007)) (node (lf 106113677893785) (lf 1597507) (lf 8634112179769926238370) (lf 3408215)) (node (lf 129205167038635) (lf 5436448843) (lf 15906726093) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 16241680498) (lf 95118293082253) (lf 95118293082253)) (lf 100617462112403) (lf 16443482325) (lf 13872528070709319761976)) (node (node (lf 100065692762246) (lf 16107044931) (lf 100065692762246) (lf 100065692762246)) (lf 136901614297241) (lf 12839366271999003951132) (lf 3244331)) (node (lf 1368227) (lf 1745101) (lf 1612345848116068390) (lf 3440993)) (node (lf 11879686315) (lf 5436432399) (lf 62129454063665) (lf 15369109520)))) (node (node (node (node (lf 873787397950750854) (lf 131951596797976) (lf 873787397950750854) (lf 873787397950750854)) (lf 1071953480082866342) (lf 62128917192777) (lf 1990771)) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (lf 12416622771) (lf 66526963769429) (lf 8657969249)) (node (node (lf 3959644179) (lf 136354475212896) (lf 3959644179) (lf 3959644179)) (lf 12953542829) (lf 1843297) (lf 3359035)) (node (lf 88858040197222780681601030) (lf 7047094345) (lf 1117024664621465828) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 128653330300956) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446929) (lf 5704933395) (lf 133605831098546)) (node (node (lf 1812111379) (lf 15369453626) (lf 1812111379) (lf 1812111379)) (lf 100617327796375) (lf 51133398212635) (lf 3211529)) (node (node (lf 1279072873654468628) (lf 136355146301546) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1581121) (lf 123709890896033) (lf 3342661)) (node (lf 58827026571307) (lf 7181279307) (lf 1071986469458690250) (lf 3309941))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 6241820755) (lf 16443416757)) (node (node (lf 46732801122323) (lf 136352327729216) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119897) (lf 990912328639266970) (lf 3490079)) (node (lf 123708011454621) (lf 811075) (lf 827491) (lf 3539287)) (node (lf 129204361715851) (lf 7315529805) (lf 15906480301) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (lf 133602810945683) (lf 5973368903) (lf 136905574121688)) (node (node (lf 1261056277933662216) (lf 16643981379) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 136902151184537) (lf 123709890977949) (lf 3408175)) (node (lf 434217) (lf 1630279) (lf 1071984270166999238) (lf 3309923)) (node (lf 11879686285) (lf 183623811153934) (lf 13577380161132188794928) (lf 133050571571216)))) (node (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (lf 1071952929991475342) (lf 132506252353741) (lf 63228563054643)) (node (node (lf 114908697059465) (lf 15369420854) (lf 114908697059465) (lf 114908697059465)) (lf 1515701) (lf 136903762026649) (lf 3187075)) (node (node (lf 6107389979) (lf 16107044965) (lf 6107389979) (lf 6107389979)) (lf 1532085) (lf 1585320401323098192) (lf 3506491)) (node (lf 127005338427527) (lf 14027399367) (lf 1925227) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 11677319203) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849709) (lf 6107586579) (lf 66528305913909)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 1558295504352788506) (lf 3457297)) (node (lf 14832345237) (lf 175930450911288) (lf 1013431976714698912) (lf 3408207)) (node (lf 58827026554891) (lf 99740291233316286277107722) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 13624369291) (lf 1876131) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 7852499029) (lf 70926621122649)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 66524279021593) (lf 53332555817037) (lf 3227941)) (node (lf 123708011454609) (lf 1859779) (lf 1876195) (lf 3473755)) (node (lf 8633913990596238000266) (lf 14832738507) (lf 16175194287) (lf 95667175669776))) (node (node (node (lf 3154255887) (lf 119858445107246) (lf 3154255887) (lf 3154255887)) (lf 133603213598867) (lf 22951952454) (lf 1121530463204868280)) (node (node (lf 6789122479188201341064) (lf 15369715802) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764056) (lf 121510733389981) (lf 3211569)) (node (lf 1482925) (lf 843847) (lf 1071983720075411622) (lf 3457383)) (node (lf 15906218125) (lf 6510223437) (lf 132507192074449) (lf 10939990040))))) (node (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 25841409253391) (lf 5436416017) (lf 132507057660081)) (node (node (lf 122887) (lf 128654538260526) (lf 122887) (lf 122887)) (lf 1482805) (lf 5973385241) (lf 16376496348)) (node (node (lf 7969822190145161560200) (lf 136354072559706) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 172627285327898) (lf 123709890863261) (lf 3408183)) (node (lf 30239724216359) (lf 109964519030918) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 132505178546321) (lf 134706483716307)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 31339772796967) (lf 1008925627771322520) (lf 3326211)) (node (node (lf 120409073868947) (lf 16644874360) (lf 120409073868947) (lf 120409073868947)) (lf 1581237) (lf 123710025212113) (lf 3506497)) (node (lf 3825541159) (lf 15638077641) (lf 1630362445917274154) (lf 3391859))) (node (node (node (lf 2885804043) (lf 12483584058) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 120410819158163) (lf 136905641320629)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 122610245066907) (lf 3244315)) (node (lf 2342926) (lf 12953460897) (lf 106994141352965631956762658) (lf 3244369)) (node (lf 102816082665643) (lf 981896882577490058) (lf 16175177963) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 16107044899) (lf 42333143965709) (lf 42333143965709)) (lf 92487031301390908245950482) (lf 14832836821) (lf 13872528070710125199448)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297269) (lf 53332555702301) (lf 3309863)) (node (lf 352291) (lf 1679561) (lf 57731273252903) (lf 3342685)) (node (lf 7315234859) (lf 15906611405) (lf 1974385) (lf 119856431841296)))) (node (node (node (node (lf 1597579) (lf 15369175064) (lf 1597579) (lf 1597579)) (lf 1360112928808026126) (lf 62128917192781) (lf 1085498367919390896)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 3825639445) (lf 8120901705) (lf 8658034801)) (node (node (lf 3959660571) (lf 128657893703776) (lf 3959660571) (lf 3959660571)) (lf 12550758555) (lf 8265136760400524181660) (lf 3522871)) (node (lf 56628540203047) (lf 5973286983) (lf 132506789404873) (lf 3457387))) (node (node (node (lf 13355901063) (lf 10469810204) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 1728595) (lf 134156727894194)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170427993702438) (lf 1794139) (lf 3514795)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 1482909) (lf 123710025113761) (lf 3195205)) (node (lf 7046897705) (lf 8560262142083443769480) (lf 130307900334283) (lf 3539315))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 1080961229026328720) (lf 1089987672217763986) (lf 16712114389)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 8191345281055680184474) (lf 3408159)) (node (lf 123705863938201) (lf 581699) (lf 8929260084949279064226) (lf 3424599)) (node (lf 129204227498123) (lf 6241755211) (lf 15906726061) (lf 3473791))) (node (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 14832803989) (lf 136905641238745)) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 123709890978005) (lf 3309867)) (node (lf 1400995) (lf 1876173) (lf 1612345298024710182) (lf 3490145)) (node (lf 1417387) (lf 5436399631) (lf 13577380161132188991568) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 8781442908838841073806) (lf 53331750363153) (lf 64329148555347)) (node (node (lf 44533509398541) (lf 119858981978166) (lf 44533509398541) (lf 44533509398541)) (lf 1482931) (lf 66526963769417) (lf 8657969217)) (node (node (lf 6107127827) (lf 15436914790) (lf 6107127827) (lf 6107127827)) (lf 12953542813) (lf 53332555800657) (lf 3391803)) (node (lf 88859811084653856798556166) (lf 5436416009) (lf 1080992019110461640) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 91882494582086001678942224) (lf 63228026200147) (lf 2007157)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 101167352135846) (lf 1558296054712647754) (lf 3326217)) (node (node (lf 1279072873654468620) (lf 133057014022256) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 70922862534705) (lf 123709622460577) (lf 3162443)) (node (lf 58827831877675) (lf 7181393995) (lf 1071986469458690218) (lf 3342709))) (node (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (lf 32439150206995) (lf 7852433491) (lf 9150688575524852891828)) (node (node (lf 29139004497941) (lf 14630469699) (lf 29139004497941) (lf 29139004497941)) (lf 35737953443865) (lf 999919527894007962) (lf 3522847)) (node (lf 106113677861009) (lf 1630403) (lf 860261) (lf 3359067)) (node (lf 129205167022219) (lf 5436448781) (lf 8855504637150434525356) (lf 85771570872336))) (node (node (node (lf 1140973575) (lf 105564793733166) (lf 1140973575) (lf 1140973575)) (lf 102816619585683) (lf 188022394601542) (lf 136905574121656)) (node (node (lf 119307817394327) (lf 16644595832) (lf 119307817394327) (lf 119307817394327)) (lf 864792845495992472) (lf 14832853205) (lf 3440943)) (node (lf 434221) (lf 598087) (lf 1071984270166999206) (lf 3359079)) (node (lf 15906250925) (lf 183623811121166) (lf 13577380161131920359472) (lf 136349106503696)))) (node (node (node (node (lf 4765048839) (lf 95667980976156) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 97316510998665) (lf 126456051843126) (lf 97316510998665) (lf 97316510998665)) (lf 16443187381) (lf 136904298930377) (lf 3195139)) (node (node (lf 50031738707987) (lf 16108003440) (lf 50031738707987) (lf 50031738707987)) (lf 12550774941) (lf 1585337444088905816) (lf 3522875)) (node (lf 127005875298439) (lf 14564270279) (lf 59930564976683) (lf 3375473))) (node (node (node (lf 110511187435657) (lf 11678277678) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 7718199315) (lf 13724904574675183108148)) (node (node (lf 10109185075051814354963) (lf 136351925076026) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 100617260679318) (lf 122610379350227) (lf 3424531)) (node (lf 8117288054694580748428) (lf 175930450911280) (lf 1013431976446263456) (lf 3440975)) (node (lf 58827831861259) (lf 129207314784459) (lf 1941613) (lf 3449251))) (node (node (node (lf 13624500363) (lf 15435874339) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 6241820693) (lf 66528306077753)) (node (node (lf 99516339658901) (lf 1876035) (lf 99516339658901) (lf 99516339658901)) (lf 94298575369917379513745432) (lf 53332555816989) (lf 3260709)) (node (lf 864779649611399312) (lf 11953940565911115726914) (lf 1908965) (lf 3490139)) (node (lf 8633913991695749628042) (lf 15906480331) (lf 16040943847) (lf 100065222246416))) (node (node (node (lf 3154239499) (lf 123156980039726) (lf 3154239499) (lf 3154239499)) (lf 6863008549520194945170) (lf 22951903302) (lf 16443613405)) (node (node (lf 7969714099905612644488) (lf 126458467762266) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 14832853149) (lf 3162419)) (node (lf 1876141) (lf 581639) (lf 1908841) (lf 3506535)) (node (lf 1433647) (lf 7583965261) (lf 132507192074417) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f63f4822d10fd 0x21da49fc5590b85 0x1f8a4a0c22d046a 0x25064a087dd0456) (w 0x15a24a1c40907e5 0x15aa4a2c34f06aa 0xdca4a3c16502d6 0x8d43fb4949874a)) (q (w 0x25364a085f69297 0x1b324a7c7c90eed 0x254639186cd8f92 0x245237bc7bf0ded) (w 0x1c8a4a9c90d0b02 0x254419f49558f92 0x255e08e814292a3 0x1ca24acc907117e))) (q (q (w 0x1efc3de47298d62 0x22c24aec72512b7 0x152c2ba495f823a 0x1db63df876c92c3) (w 0x160433347bd8f7a 0x23fc08e88b692c7 0x259e366876a92cb 0x1f1c3444969828e)) (q (w 0x1f243e346b38d66 0x25b6344876b12d7 0x253c3dd496f8a46 0x253e2c089630ad2) (w 0x1df238ac7c90e29 0x25ce2b789718d5a 0x1a244b5c96b0f75 0x1bce4aa86f292eb)))) (q (q (q (w 0x1e7a4bbc3db1291 0x17dc3e389798f92 0x1ac436b497b8d12 0x1cc43dc879692fb) (w 0x8722e1c35f0b86 0x63c104497f83a6 0x3a40cc82bc9303 0x261611583409307)) (q (w 0x261e48184df106d 0x1abc4c4c7d10d11 0x1ac43e9498b8daa 0x1e8c369498d8d12) (w 0xd742da498f8df2 0x4740a2499186b2 0x26562c0894c9327 0x17da4cbc1bb0415))) (q (q (w 0x9f400a49998cca 0x1f0437f499b82e2 0x99e0bc82670db2 0x16e237fc2cb0551) (w 0x51202cc21900b2 0x1c8c19e499d931e 0x268614a827e933f 0x268e46284f3118d)) (q (w 0x25da4d2c5c70c15 0x134429d853d08c2 0x15da4d3c51109a6 0x190c31849a98336) (w 0x26b62e385b49357 0x22a24d7c2ef0305 0x19d24d8c32d0646 0x1dc43b749b38b26))))) (q (q (q (q (w 0x1d024dac7270edf 0xfdc3e789b78f46 0xc0415749b98d12 0xbd4251867c9377) (w 0x26f62af8563124e 0x1d0a4dfc4230a7d 0x1aac38449c18ee2 0x1d5e3e487568d57)) (q (w 0x1c5a38ec6af0e39 0x271636789c38f8a 0x22c238ec71d0ebd 0x23124e3c8a90d32) (w 0x524e4c8f90d32 0x5242ac8d910aa 0x52425c8c31096 0x524e5c85911ba))) (q (q (w 0x1cd2423c8ad108e 0x1b8c1af89cd8d52 0x27463e68688939f 0xdca4c6c98d0e1d) (w 0x8524e9c5050a02 0x1ab437c49d58336 0x3c009812a93af 0x217642e801493b3)) (q (w 0x276e1ac835b0999 0x168a4eec95d0cd5 0x1a1a4efc5550ab2 0x1d3a4f0c5610ac6) (w 0x279636889e38f7e 0x1f243a549e788fa 0x1b424f5c7bb13d3 0x31407649ed8d56)))) (q (q (q (w 0x2254421801493df 0x1be43d187ce9087 0x1ac437d49f18d12 0x27ce4f1873e8df7) (w 0xdca4fac19b057d 0x122c45349f789f6 0x27a43b549f99132 0x1abe35786d493f7)) (q (w 0x226446382cb1229 0x1c443e186da93fb 0x27844d3471182f2 0x2806396835e93ff) (w 0x1aa60bc86a90dc5 0xa3e1af828f0e6a 0x19e2371c0c909a1 0x158c3174a038c86))) (q (q (w 0xcfa503c55d140b 0x74c10a4a09936a 0x28364f1847c9417 0x18ba507c9c30e0d) (w 0x152c2db4a118c86 0x28563e4873a9427 0x1d6250bc3f70ed6 0x286e3a68a198f8a)) (q (w 0x14e250ec54b0c69 0x164c4e98373083a 0x287e33c867b0c9e 0x2352510c6430ce9) (w 0x14f2511c68f0d2e 0x23441b989d3083a 0x1b4a512c8c31196 0x28a61fb8a27936e)))))) (q (q (q (q (q (w 0x28ae34786951229 0x28b6463869111a9 0x28b434c86931229 0x242c1958182945b) (w 0x1bdc384485990b2 0x19e415181828def 0x5c415b470983e6 0x128c4de870902da)) (q (w 0xba40ad834b0cb2 0x11bc09e80e48e13 0x28a40a3413d8542 0x1ab43698146937b) (w 0x279c0a346f98df2 0x306060813c9453 0x15ea517c7bf0e7d 0x872518c19b0bc6))) (q (q (w 0x25543e34a338336 0x8724aac689067e 0xd742be4a3583a2 0x16042b64a3786ae) (w 0x249438882e09473 0x20fc43d801485c3 0x28ee2a2890e8e23 0x4fa072c29901c9)) (q (w 0x44447c429989fa 0x158c3164a3d905a 0x74410c4a3f8aba 0x290e37c820c9483) (w 0x1662522c16d0345 0x291e307860d074e 0x292645b810f1065 0x1b543e8c7710fa1)))) (q (q (q (w 0x29364c581469497 0x28ac48886911271 0x157c2b186769457 0x39c13b82b8949f) (w 0xe941d5861094a3 0x1ab635687a094a7 0x16e252ac48b1119 0xc1a52bc1ef03f6)) (q (w 0x1efc3d44a598376 0x29a52ec71914b7 0x1832029c05300ae 0x1bdc1074a5f8b7e) (w 0x29863e0869a8def 0x298e0bc80010db2 0x1e9a532c1b5037a 0x6ec1074a678f8a))) (q (q (w 0x1e9c3e2877894d3 0x24d416588ce8ef3 0x82c379833e94d7 0x1a7434d80008de7) (w 0x1a760f681dc8d37 0x1c5c536c7c50de9 0xb24165881894df 0x22fc0dd888c94e3)) (q (w 0x21cc165887694e7 0x1ac6358871e94eb 0x153a38fc18f0add 0x16f22a7c1730aba) (w 0x19b253bc05b00ba 0x171c2db4a798b02 0x1cee4bc873a94f7 0xaa24bcc6370d0d))))) (q (q (q (q (w 0x171c3434a0f941e 0x230c16588f694fb 0x27de27b89f694ff 0x25e23d3ca6d0f4d) (w 0x1e3a536c61f0b7e 0x2a0e38d8a818f46 0x862542c2a30d0d 0xc12543c1ef03e6)) (q (w 0x2a0c1834a8984be 0x1f143c54a838b4e 0x113a545c7070f17 0x181c2eb4a8d88ca) (w 0x1ea43df878c8c0f 0x2a3e30f85a30f53 0xaa2548c6b10605 0xd6c26b4a93831e))) (q (q (w 0x15fc2b44a9586b2 0x1cde3e08736952f 0x2a6644482290fe5 0x2a6254dc1ff0456) (w 0xb3c46a4a999282 0x2a7e3df877a953b 0xcca550c5990c15 0x127c1b94aa383e6)) (q (w 0x2a9e0dd88a8954b 0x233a554c4930cd5 0x168a555c8cd0a8a 0x18dc33a4a6d94da) (w 0x2abe2cb8674955b 0x52558ca45057d 0xd2a3fec8070ffa 0x5f41278ab3853a)))) (q (q (q (w 0x4530872c956b 0xdc019872d86be 0x3cc07a80d901a6 0x298614b827e8067) (w 0x2ade2f185e10a99 0x2ae6129825d14c5 0x18ba55dc42306e5 0x9e415f4abd8a86)) (q (w 0x14fc1f0853a957f 0x2b0e13c83109583 0x184a4e7c9cf02f1 0xe9429d4ac5843e) (w 0x11a43434ac78a7a 0x10742fd83731593 0x15362ae854c9597 0x18b2566c39f070d))) (q (q (w 0x1e43ef4acf88da 0x177c5094ad190e6 0x135c1ee84d09427 0x2b5613c863495a7) (w 0x1b3a56bc26d0571 0x27140a24ad98f8a 0x14f256ec30515b7 0x19aa56fc15d083e)) (q (w 0x147a4b5c68912d6 0x28643e54ae192da 0x2b9634484b715c7 0xd601a82dd01e9) (w 0xb761d983b90e59 0x2b9e1d3839d0af5 0xc1a574c54b0c59 0x43c575c143138a))))))) (q (q (q (q (q (q (w 0x133402e83c895db 0x27b40a34aef89a2 0x7ec0c14af18556 0x2bce33c8687053a) (w 0x277634989dd0679 0x14e429d81530859 0x189257ac36d06d2 0x199a180c5a90602)) (q (w 0xc4257bc57f0c6e 0x16343084af98b66 0x11f44fd852295f7 0x2b6656c875895fb) (w 0x47425d8aff92ae 0x10f4218872c9603 0x2c163e786889607 0x1df63be8b078f46))) (q (q (w 0x2c26250849b06e5 0x19b410f857f0c21 0x2a92585c2db0682 0x107455d4aa58932) (w 0xedc08884ba9577 0x1e3c3d1875c961b 0xedc2d484b70f1f 0x5144b38522961f)) (q (w 0x50a588c07b0816 0x12344f34b13821e 0xb043354b158286 0x1a245258144962f) (w 0x1eb258cc08b1497 0x1eb63af861f0ee2 0x18ba58dc5cd0b69 0x10242904b1d84f2)))) (q (q (q (w 0xa6c2e78182963f 0x1134590c62d0c6a 0x1a2c2db838706d2 0x172c2cd4b238a96) (w 0x19343228183164b 0x60c33c8b24964f 0x18bc230826f0562 0x2c961b98b270c5a)) (q (w 0xda4590887b0899 0x15d42be81a1164a 0x1a2c43d8883107e 0xf141e18b230a96) (w 0x220c41f85bd0b6e 0x2c2a5868b10f6 0x75c326827e8787 0x152c1e1862d0c6a))) (q (q (w 0x18c2590c00b107e 0x26341554b2384a2 0x2840e78060931b 0x38c2a08183013a) (w 0x126c0ac810108de 0x11be583874081c7 0x295c4d74b2587f2 0xa5431849af8d16)) (q (w 0x26be4d782f9053e 0x19ac15586371645 0x1f243b887bb0e1a 0x124c23e874b0ea6) (w 0xb3c590888506fa 0x50a591c8730ffe 0x2cae0888b299316 0x2cb61fa8a27028d))))) (q (q (q (q (w 0x1f74597c07b1499 0x1044d780e29663 0xaaa071c883107e 0x9440a189af93da) (w 0x11c440f86310222 0x41407f82c101c2 0x27b40ac8b3093db 0x144c076849b01c6)) (q (w 0x2c8c43986590016 0x172c0c140e390fa 0x19e4557829501db 0x19dc16082aa93db) (w 0x1c343bf85690afe 0x2c8e23e87530ee2 0x12041be825110e6 0x18b4318854313da))) (q (q (w 0x2214441883f0c8a 0x2cd62e388889667 0x1db428f4b378d1e 0xdf452a847d0e9e) (w 0x144426a887f09b2 0x2ccc4468b3701c6 0x51a071cb21110a 0x2cd23b6c47b13ca)) (q (w 0x10242f74b338d2a 0x27b42408b22966b 0x20fc322863104a2 0x2c8e43988851106) (w 0x4244f3c9e70285 0x12ea59dca551673 0x2c0c16e83f307a6 0x21c247843d167b)))) (q (q (q (w 0x1d7c0a4847d08fe 0x1dc436a87430ea6 0x21fc288887d1312 0xdf4591888d1676) (w 0x1144440883d10f2 0x16f42a181090086 0x221434580e300b6 0xdf459146d59642)) (q (w 0x150c36a8b37111a 0x2214071805b0b7a 0x2b0a071c68b1642 0x19340c141d783ae) (w 0x152c1e1862d039e 0x148a1e1c883107e 0x102444446d58806 0x1f243b585c70a46))) (q (q (w 0x144a590c6890f8e 0x27b4552846709aa 0x220c41f86450c62 0x2c8e1e1887b06da) (w 0x145459dc4af0a25 0x135426c8ae0967f 0x2d0652a8b3f10fa 0x2d0e39586d70285)) (q (w 0x2d16344811d0fa6 0x2d0443f851110fa 0x38c0eb8b2310ea 0x21fc58a87fe83af) (w 0x18c44f68aa5093a 0x21ec441883f0c8a 0x22141be810906da 0xdf459c4b238786)))))) (q (q (q (q (q (w 0x295c0c14b3994aa 0x9e4318864d1683 0x2d1443a4b478d16 0x21fc288887d168e) (w 0x2214441883f1672 0x38c0eb8b230786 0x2a94599887e81c7 0x2234322863113da)) (q (w 0xf0c07181d7966e 0xdb443d8883107e 0xf0e3e5868881c7 0x19243164b238f8a) (w 0x38e07185af1667 0x1f4634487d10ea5 0x2d1e1be8b3988fa 0x27b44428b498902))) (q (q (w 0x191431686310a96 0xc425a5c83f1106 0x16c64cd86350b62 0x2cf2590ca551641) (w 0x11fc0408087091e 0x1d3c3a0814908fa 0x1efc3d186d70eb2 0x1f343e7872b0f8a)) (q (w 0x1a2408e87d30f96 0x2c8443f851110fa 0x21e42d8887506fa 0x2cc2288881107a) (w 0x223441f887b002a 0x192431845b1910a 0x38c00a85b10196 0x16c65a5883f10f6)))) (q (q (q (w 0x16f44cd81f103b1 0x75a590c68b0c6a 0xdb443d8883107e 0x152c2d8c5b103af) (w 0x20fc43d80e31642 0x1f3452a8a0c81c7 0x15d2506c37d0d12 0x18b42d88387164e)) (q (w 0x220c41f80e30b5e 0x207a071c68b10f6 0x42458a45b18646 0x21fc59d887d09aa) (w 0x127423387ff06fa 0x191431889ed154a 0xdb443d8883107e 0x1cd41af49ed910a))) (q (q (w 0x258c07688888e6b 0x1a243e387c90f76 0x220c41f86370c9a 0x7f4281807281db) (w 0x56401e80a90a82 0xfec03a807b0fba 0x1ffc16e83f307f2 0x12042478493087a)) (q (w 0x1d0c3a9847d08fe 0x144443e89890ee2 0x22341be8a0d10fe 0x220441e887913da) (w 0x5c001845106da 0xf1a039c88501c6 0x2232326c36d10f6 0x2954316864501da))))) (q (q (q (q (w 0x1914326851110fe 0x221403985af0c5a 0x15da039c0e30006 0x18b459385750062) (w 0x75c03940ed8a96 0x20fc34580e301da 0x150c2de40739106 0x3b63be856881c7)) (q (w 0x19d20ebc8890b02 0x16ac34645af8c06 0x1dc43a9464d8c5a 0x1df604381488e87) (w 0x1ce03986490c99 0x14fa326c1590859 0x1ec4de49ed82b2 0x5641fd87dd1643))) (q (q (w 0x1f4a593c53b0a72 0x2cee34483090d62 0x2632387c72b0e1d 0x2c9c3ff4b3d859e) (w 0x2d2e1768678964f 0x1d3c3df86d10285 0x12042498b268e9f 0x1a54552887e964f)) (q (w 0x21ec4418889155e 0x1e8658387a0969b 0x25d44b14b078bde 0xae40168a44969f) (w 0x47459d4b51856e 0x1f3454f856896a7 0xdca5aac6890afe 0x220c43d80730b9a)))) (q (q (q (w 0x2d5e2328aae80e7 0x220c2e6837308c2 0x2c1a5acc07310f6 0x16042df86950812) (w 0x11da5accb59111a 0xf8c29c4b5b86fa 0x2a945ab4b5d87ce 0x2d7e2e68b5786e6)) (q (w 0x19b25b0c5af0a71 0x1764346497592ea 0x22245ac888496c7 0x2d962c0856896b3) (w 0x10bc5b3c7d108fd 0x22141be807316d3 0x2cdc5af888c96d7 0x220c5ac887f16d6))) (q (q (w 0x11da59bc07310f6 0x171c59b47d18fa2 0x2d660ec85bc966f 0x2d7e323826f0c5d) (w 0xdcc230846315e5 0x1a32579c5cd0c86 0x1cc41af4b6b8bbe 0x21ec57980728e63)) (q (w 0xe1a579c83f1106 0x2db62ba85770062 0x1c5a5b7c59b0ae9 0x2c8e18387179646) (w 0x2bcc43d859b16d9 0x220c59b854b0bbe 0x2dc62c6867495e7 0x15f25acc3c716b1)))))))) (q (q (q (q (q (q (q (w 0x2d6400183870342 0x152c0c1826f04e6 0x1114232862f0bbe 0x2bcc2e585c906e6) (w 0x1cc43d8883107e 0x1ffa039cb370a96 0x25b428d4af382b6 0x2d663218686966f)) (q (w 0x6c45b9c3b10b71 0x1f243b5852096eb 0x2d625bbc6890f8e 0x220c34a887f13a6) (w 0x10245bb4b7990f6 0xefc27884cc96f7 0x1f243a5847c96fb 0xdf43a5c51b0ed6))) (q (q (w 0x1ec3ee4b7f8812 0x191c13786309703 0x12045bf887e9707 0x2d6455784d90a0a) (w 0x150c2b44b7f8c86 0x2e1e08e84ba970b 0x22140398b7916fd 0x2224441887b06e6)) (q (w 0x2e26399835e96ff 0x18dc5c5c5430c59 0x1eec3bd89630ad2 0x1f1c3e687c90f7e) (w 0x1a3c34485810d1e 0xd7c4e686e88f9b 0x27361be80ec8dd3 0x1dac28d84d90d0d)))) (q (q (q (w 0x253c3bb86370f92 0x22142c0868f0ad2 0xcf228dc8890812 0x7ac2e1477785b6) (w 0x1dd42a480ec929f 0x12141af87330ed2 0x21e41be87cd091e 0x167430a8881107a)) (q (w 0x22342c0868f0796 0xdcc5bf88851112 0x162a076c88310f6 0x1cce2b4856f0352) (w 0x2d023e6cb6301d9 0x2d6431883dd052e 0x18c25a0c5d90c86 0x20fc5a04b7f852e))) (q (q (w 0x21ec1b980731683 0x21d25c6c0ed1106 0x16c608e81110b62 0x2234348807b1496) (w 0x2aec210887f0fba 0xdcc0398b8d1542 0x3b42ec888310f6 0x1e8c3698144971b)) (q (w 0x1ec1fb8b8f8e82 0x2d064418b409723 0x1f7403d8a170a45 0x1084245869106fa) (w 0x1444550887f07f6 0x21f45a0888d0f9a 0xdcc07685d9171a 0x2214039887b1106))))) (q (q (q (q (w 0x2abc2338b5881db 0x191403988830bb2 0x285e19f88768f9b 0x1a323afc7710ebd) (w 0x2cfc3e6c0ed0f9a 0x19d42bf89cc967f 0x220c59f887f154a 0x18b42a1836d10f6)) (q (w 0x273644280ed0c8a 0x60c34c832b10ed 0x2d64280829710fe 0x19143188883107e) (w 0x10242408afc967f 0xdf44418889155e 0x1dfc54b4b41910a 0x1d4c1fd87710c16))) (q (q (w 0x1d4e240847d15fa 0x2d043a98b550ce9 0x21f4288887f06fa 0x1f343458b3f139a) (w 0x1cc322862d0a86 0x22223a9c0ed110a 0x192407647cd969e 0x2cfe0eb8884939b)) (q (w 0x27723e6c7cd1109 0x1ffc43b849305b6 0xdb4216815902ba 0x75a4eec53b0a72) (w 0x22340ebc88506fa 0x1d4c2ec862d0a86 0x13dc34349cd939a 0x27364e6868c9683)))) (q (q (q (w 0x16dc2da805f078d 0x1c5e38b830496ab 0x1a1a3bdca2f0ef5 0x2e363248a2f8a02) (w 0xfda5c9c69110fe 0xfec3ee874100f6 0x1f3c55084290f46 0x2e4c4418689167e)) (q (w 0x146a3a0c68b111a 0x22141be862d0a86 0x2a841fd8afc8a37 0x1d0443f8a550a36) (w 0x2e4c442888306fa 0x18b42a1868b111a 0x1d4c4468b93139a 0x26e228dc07301da))) (q (q (w 0x192428d474180f6 0x2b8c25c40ed81da 0x119c29f451b8d12 0x274c34347538a7a) (w 0x26e61be83f28f9f 0x7624e6c37d1285 0x1a32571c30b03de 0x17c5714b3f8a22)) (q (w 0x152c31a85df0b6a 0x20fc03980ed1426 0x2b8e2c6860a81db 0x1f143ac81110971) (w 0x1f423acc6890f96 0x1f3a3e5c48106fa 0x1cc43d88830c4e 0x12043e6462781da)))))) (q (q (q (q (q (w 0xdcc1ed8539172b 0x2d6431b8465111a 0x220c2dd89d30f9e 0x1a2c076807310f6) (w 0xafa313c6270bb2 0x27ac23b41a38346 0xc6453a8b270cda 0x2c06481d90346)) (q (w 0x22342268581000a 0x2d64232862b03de 0xdf431389d30f9e 0x1cc43d8883107e) (w 0x1a2c44280ed085e 0x5120d1c5d91112 0x18ae088862780f6 0x1b5c4ca8155103e))) (q (q (w 0x1f4c3e4872b0f3e 0x107c34487dd0f8e 0x1b5e29c853b07f6 0x1f1e15c802d056d) (w 0xfec442837d0e81 0x13c429c841f0fba 0x1d0424087d08e83 0x68c222837306fa)) (q (w 0x3b4217887b1106 0x22320d1c68b110a 0x68c3a0cb790d1e 0x68e03985d91112) (w 0x3922a7c35d0a9d 0x5cc2a640e58186 0xa160b882848a9b 0x11320d0c16d0341)))) (q (q (q (w 0x158c32b444d86b6 0x15460b985508caf 0xe1a1c4c3570711 0x5c4141438786ae) (w 0x7660b781d88507 0x76a0eec16f03b9 0xd641e341db82de 0x113e1ad844e878f)) (q (w 0xa020d2c16d0349 0x5c413f428182e2 0x77e0b781de84ff 0xf222ebc5610bad) (w 0xd644bb43c986b2 0x16562af85948f93 0x166a41fc55f0b2d 0x157c2cc459b8abe))) (q (q (w 0x25de0b889a08b33 0x2a324cac3351531 0x5bc34e49a186b6 0x27ae0b98ab68d3b) (w 0x70a53ac3571599 0x1a3c4b141c382ce 0x16262ab858892c7 0x148a31fc55b0c7d)) (q (w 0xd441de4a8d8d32 0x7160b381c4877b 0x19022c5c5570b15 0x5a413446418ab6) (w 0x9960b4826484d3 0x17120cac1650329 0xd4c22145c58ab2 0x7060b381c08887))))) (q (q (q (q (w 0x151a0cbc165032d 0x5ac2a4454782d6 0x181e2b086068a93 0x99a530c17114c1) (w 0x21bc170426782d2 0x2a662818af485c3 0xb72532c16714c9 0x14c456542dd86a2)) (q (w 0x2b2e1a98b02956f 0x250fca4f143d 0x1a9c00046a58d4a 0x1a7e34f80008d4f) (w 0x2350c6a10001 0x1ae402840018d46 0x2fe35f80be80a3 0x5e2351c6d902f1))) (q (q (w 0x1b740bc46b98db6 0x1b6636f81788d7f 0xa4a0bcc6e102f1 0x1cbc1af42938e0a) (w 0x1a263e9868886bf 0xa4a364c7c50d91 0x1efc36142938f8a 0x2fe3df80be8d87)) (q (w 0x14235ec7a30d79 0x1dc436240518f46 0x1b2e39586ca8d8b 0x1baa36dc7c10ee5) (w 0x1f0c34f46dd8f82 0x1ae63e186b88d3f 0x1a821afc7c306bd 0x1ee435f46a18f72)))) (q (q (q (w 0x1b7e3dc87308d7f 0x1b62000c79d0001 0x1da43b246d98f3a 0x1a963b486a48dc3) (w 0x1ada375c7691711 0x1c8437846b78e42 0x1c0e39087028de3 0x1a9a382c7210e25)) (q (w 0x5b400a46a78e42 0x5ce0b9801482db 0x520b1c1630029 0x5c400a416f82de) (w 0x5ee0bd801482e3 0x52389c84f0029 0x218400a472190b6 0x1cbe43680148e57))) (q (q (w 0x52398c8690029 0x21c400a4765903a 0x1dc643280148ed3 0x60a00ac7db0029) (w 0x340c14007800e 0x460088182801b 0x151a0c1c8510305 0xd542a4454786aa)) (q (w 0x151e2aa85468a93 0x21722a4c5550a91 0xd742a6477391c6 0x15462ae85508f3b) (w 0x5ca3d1c55d13d5 0x21340b1417386ba 0xd361a6871282c7 0x60a389c8e10e41))))))) (q (q (q (q (q (q (w 0xf8c303418391c6 0x1c86473872a8c0f 0x1cc2395c8f30e5d 0x20a43b2472f91de) (w 0x1d9647b87688e63 0x523b4c8eb0ee1 0x108c55b40158fca 0xdcc23287ce8ee3)) (q (w 0x220c43d807301da 0xdf45b480ec8f73 0x191c00847bf910a 0x150c2db862f03da) (w 0x11fc3a889710ad2 0x183c550860b0afe 0x1efc3a08889083a 0x220c22680cf06fa))) (q (q (w 0x2214076842f00e6 0x2cfc0d187b906da 0x33c22641a38346 0x1efe5b581a28f73) (w 0xae414f81ef0021 0xe1c317857d0342 0x113400280c9019e 0x1efc28883c706da)) (q (w 0x284c2ef85b500be 0x1cc07681a30a96 0xedc4dc41a39106 0x1f0658289b70f7f) (w 0x68c43d854d1665 0x68c3e088868f87 0x17ec44447c5910a 0x19d23e9cb930d1e)))) (q (q (q (w 0x1f4c4468b570bfa 0x119429c83fb0f8a 0xdcc3e1846308c2 0x1f0e43e887b1106) (w 0x18b23e2ca190e79 0x1f4e0d1887b0a9a 0x2bba3e1c7c30d19 0xdcc3e1844509de)) (q (w 0x1f0e0d1887b1106 0x1f6e006800702e1 0x47440ec3b70979 0x1ee63dc862e909f) (w 0xdb40d1887b0a9a 0x2b923e9c7d30f86 0x17443e74851876e 0x220c43d868f1112))) (q (q (w 0x21761db8b0090b7 0x14e420e86d71111 0x1f0c442888d0a0a 0x179620e85e48daf) (w 0xd023e6c41d0f99 0xd1c50b486185b6 0x199c2bf8613043e 0x1a2435987290f76)) (q (w 0x1f3429e8b950ba2 0x223431b87c30a0a 0x21f43e986d70902 0x2ac236bc7d30c86) (w 0x207a3e6c0050192 0x7bc0ed48658222 0x334436c31110d3 0x1acc39148718016))))) (q (q (q (q (w 0x14e42f2868c91c7 0x26e6394833e8bcb 0x21d408e807b15b9 0x18d43ee82510632) (w 0x1a4c43b850515be 0x1f0c43d854d111a 0x5124f5c6430346 0x1ec25e8ab195b2)) (q (w 0xc6443a811d076e 0x21dc2828adf0fba 0x1c0255bc88d0d26 0x190c55b47018d4a) (w 0x1f4c36b89eb085e 0x21f43e181a3110e 0xc3409c812a8daf 0xf6c29e86350196))) (q (q (w 0x153456984cd0782 0x17923e9c4f110f6 0x1f4c21787cb09e2 0x1f0c36b81a3110a) (w 0x1f2e0ad84aa8bcb 0x222420e853d0a72 0x2234349868f10ee 0x1f0c36b84f106da)) (q (w 0x1d0444447d38bca 0x18b24f5c3e3083a 0x1ec0a34ab78c86 0x21dc56f87dd159b) (w 0x2b9627882ab0592 0x2c4c40f81531701 0x21cc13c8875028e 0x14f4317825115ca)))) (q (q (q (w 0x1c3c32184f113d6 0x10bc5ad875512fa 0x120425187ff156e 0x17943e989eb0a72) (w 0x68c43d854d110a 0x17963e186d709e2 0x50a36bc9f307f1 0x174455047c38222)) (q (w 0x118c56747d39112 0x18bc23286349543 0x2d9c2178b32959f 0xe4c23e4ae586fa) (w 0xfe404080871596 0x26244db87430f7e 0xdcc1e58b67160a 0x20f4440888315ca))) (q (q (w 0xdf41db887b0a9a 0x1794288887d110a 0xc12572c1a3110e 0x16c443a84bd0e3a) (w 0x2bd634988770632 0xa5451785d30fb5 0x2bd44468b4d0cf2 0x18b4217844908c2)) (q (w 0xdcc56782510c92 0xedc43d854d1106 0x221c2f2851110fa 0x274a224cae50346) (w 0x1f4a57ac88310f6 0x1f4e44186590d1e 0x444581cb8f07f1 0x5543ee881f00f6)))))) (q (q (q (q (q (w 0x190c4464b2782ba 0x21ec2a6862d0fa6 0x27ac2f281a30d16 0x12f23e9cae50892) (w 0x21d408e847f1436 0x10bc22680cf10e2 0xdf4224836d0fa6 0x1794288887d076e)) (q (w 0x11260d18887110a 0x17964c4875f1619 0x22243e9c5db0d19 0x2b9608f81c090e3) (w 0x2a042d185bf145d 0x2cce1db8543160a 0x223422487d313b9 0x277631b84690c8a))) (q (q (w 0x221c577887d1666 0x21ec44183730a02 0x14044ee4b338346 0x220c1b98b330c5a) (w 0x2b9434d49dd90f6 0xf643758a010dde 0x11c1bf837703ce 0x168c2d484b7097a)) (q (w 0x2a043af83f507e6 0x22045828989136e 0x2b961db883d10f2 0x175a599cad90979) (w 0x2d3651785d783f6 0xdfc02281170d49 0xfd41f984bd0eea 0x2b944db875f0a8e)))) (q (q (q (w 0x20f443c8b051312 0x15944438615076e 0x140429c83fb08a2 0x10bc222846110fa) (w 0x21ec441837313ba 0x2dc24eec1a30892 0xddc3964ae58c8a 0x2e041fa4b5786fe)) (q (w 0x2c2a5b4c3fb0852 0x10bc5c54b0b8926 0x28643c584bd0b46 0x28bc2d885bf0786) (w 0x21ec44183730c92 0x2774288887d076e 0x168a4eec1a3110e 0x67c15e4a2f8a86))) (q (q (w 0x2e060a9853c96f3 0xd025c4c507083e 0x11343164b8b91c6 0x6ac1334b938022) (w 0x2e5e56d8306972b 0x1c425ccc6a70e91 0x2e6e0068011000e 0x2e76128842f0c61)) (q (w 0x21dc3e9899512a9 0x15c45c94b9f82b2 0xd14193868d0cee 0x16c459445718c86) (w 0x2e8620685f49727 0x1ec5c7cb8f07e9 0x2e963ee85b11747 0x2e925d3c2cf12d5))))) (q (q (q (q (w 0x10345c74ba5876e 0x1f0c40f4ba980f6 0x16c40a14bab82aa 0x2af61288abc975b) (w 0x270c3c583050b46 0xc6443a81430d9e 0x19dc2b982b6975f 0x2ece3a1847a9763)) (q (w 0x2bcc5604bb59312 0x14445da84810926 0x2bce4ee8b9310fa 0x17dc19d86651769) (w 0x250435987230f3e 0x22242178af310ee 0x107c1ed841d099a 0x21f4278851107f6))) (q (q (w 0xcee44689dd1726 0x14e429e836d0f95 0x12aa332c51109e2 0x14f41b68449173e) (w 0x199428884f10a72 0x27745c9887d0676 0x42421784d08677 0x1abc3a1814308f6)) (q (w 0x3409546659312 0x1f2e09c83270632 0x134c579c1091651 0x13c419d8b5907be) (w 0x27745c9887d0a22 0x277624c8ae48677 0xedc572c5b1175d 0x21dc3e785bf110e)))) (q (q (q (w 0x2d344ee888d0d26 0x220c1b986490346 0x2e7e224833b10f6 0x21f4288844515dd) (w 0x21ec1b98501173e 0x21c25cfc1a31106 0x112c3e54baf8d1e 0x21dc2b884cd09a6)) (q (w 0x1d0434b83df0baa 0x2ebc446836d1106 0x27ac57a84490a7a 0x1124438833b173e) (w 0x192c1958b9a8ae3 0x220c349885b10ee 0x2b923e5c33b173e 0x1a5c2df88770c86))) (q (q (w 0x21f41db833b0e82 0x68c44385710a22 0x182a0d1c7cb111a 0x68c444858d0ba2) (w 0x15c434587cb111a 0xcec5cf89eb0892 0x187c52d873e8347 0x15c6394833c8677)) (q (w 0x1f7239fca1b08f5 0x10ec3ac4741881a 0x140c40f84d90eb3 0x220c1b984ef10fa) (w 0x13be0d1888b10f6 0x15a425b875f0efd 0x2e6a3e5c3b706fa 0xcf242dc88305e2))))))))) (q (q (q (q (q (q (q (q (w 0x2b6425c487191c6 0x146e21d851a91c7 0x207a4f5c9e50281 0xb6c4cf4ae59656) (w 0x2dbc442499f8d66 0x1a1c2df85ee96df 0x2ebe2408bb4973f 0x1e1a5dbc6370c3d)) (q (w 0x124c3b64bb98dd6 0x2ef635387889777 0x2b925dfca670c3d 0x15c43aa4bc1829e) (w 0x168c54087508ae3 0xedc1be854508ee 0x10b429c4bc38876 0x2f1e5b58884978b))) (q (q (w 0x1936249864d0ffd 0x1344217857108f5 0x1ffc16d8b290212 0x10b40ae815910ee) (w 0x144429d85390c9a 0xdf45b7457189de 0x2232326c88306ea 0x15c65c9887d0ae2)) (q (w 0x4245b7c98b0c4d 0x1ffc03d8bba9793 0x2da25e6c15b1797 0x134c1d889891382) (w 0x14e421487dd1792 0x21f42b8851109de 0x7453145719726 0x98c12c81e3008e)))) (q (q (q (w 0xc1c1fa83f30b0e 0x27042f785f5060a 0x1a244c4879f0d62 0xc642df88750d66) (w 0x20f443c88810d0e 0xfec29e40479112 0xec44cf8877008e 0x14442688109099a)) (q (w 0x5743a0804696d3 0x13341d8899f10ee 0x222428884d10212 0x176459f404796d2) (w 0x144443d8aef0e83 0x126c23487ff008e 0x2e4c43e857108c2 0x13bc43d888306e6))) (q (q (w 0x11e0d1888b111a 0x19322b8c10f0c4d 0x87c2fb4b3f8a86 0x2da6160865f0696) (w 0x93e1a581f3049d 0x1e7c3dd8b690cd9 0x2c1a5b4c7bb0cce 0x1a1c444857f0b7e)) (q (w 0xfec3278a7d0cea 0x11c24c84ef0a82 0x2c1e43d888306e6 0x1d7c2d8c5b10979) (w 0x2c1c44383b71312 0x14ec288887d0876 0x126427781a31116 0x21ec4418373008e))))) (q (q (q (q (w 0x173c14e8b9a960f 0x220c32786790d0e 0x11c24c84ef1727 0x2f2643d888306e6) (w 0x193c34385af0bad 0x11c24c84ef0a72 0x2f3e43d888306e6 0x54c44483ff1299)) (q (w 0x207c2bf858d1402 0x45c0888b6d0d36 0x2eac25e88850236 0x1d7c1bf837d06ee) (w 0x26245b3879f12fa 0x1a2c21d86b30d12 0x221c2a883b7179e 0x20f443c88811792))) (q (q (w 0x21ec441837308a2 0x222c43e8b07008e 0x175c343494d8346 0x22225e7c64f160f) (w 0xfec34685fd173e 0x15fc27785110a72 0xdcc02384990cea 0x1acc3cf887b1106)) (q (w 0x14445e48aef08ca 0x220c1b984ef129a 0x193c343404790f6 0x10bc1d884cc89df) (w 0x2f260848142929b 0x15a25e8c5cb0c19 0x2cfc1fb4bd386fa 0x262452d89c10c3e)))) (q (q (q (w 0x1f7403d897913a2 0xfec20f83e3083a 0x1a2c21d8af50a82 0x68c44580471582) (w 0x1f3606787cc92f3 0x2c32315c62b0fb9 0x2bd61e188871432 0x21dc4a088610ffd)) (q (w 0x1f72430c155029e 0x2cfe0a9814f1796 0x2b9232bc2a30cad 0x223421d8ae5967e) (w 0x21f44bc81a31116 0x21860a9886092f3 0x12da59fca5b0eb5 0x15fc30547ad8f5a))) (q (q (w 0x278c32684769797 0x154429e89d10d16 0x21ec2e685d107c6 0x193602385050346) (w 0x193232bc6570d0d 0x195c0d1888b0876 0x11c28281a306da 0x19364bc848110fa)) (q (w 0x2e6a5eac76f0a45 0x21c3964b9b9106 0x2cde2048b3697af 0x25ac33381af0b11) (w 0x2f6e19e887697b3 0x142e285850d06e5 0x285e10f824b142d 0xfec205860f0fba)))))) (q (q (q (q (q (w 0x16d41d884b697bb 0x3b42a585df085e 0x2f86394874497bf 0x2b225f1c6a90f35) (w 0x2b8443f4ac988ce 0x9245cd4be58902 0x2fa6564865697cf 0x2d525f5c43b0c3d)) (q (w 0xe9c3064bed86ce 0xd0443b4bef8c1e 0x25825f8c21f0496 0x2fb45ef49618bbe) (w 0x12bc43d85df0a96 0x2fb6125861097bf 0x11f25f9cb471109 0x152c2da4bf586fe))) (q (q (w 0x2e6a5fcc5df17ef 0x137c40f8331065e 0x19b4148863e97f7 0xfec5624bfd8cce) (w 0x2ffe325862e958b 0x30061e983cf07e5 0x182c3068be70855 0x6bc31f896a97cf)) (q (w 0x1ed45fe858902ea 0x256c1af86eb0f0a 0x28bc2ba417593a2 0x11dc2c7837507d6) (w 0x5d4228845506e6 0x21e4440888310f6 0x278c44285db0bce 0x5d61e1878b13a2)))) (q (q (q (w 0x78c18186190b49 0x21dc19f82d9046e 0x2e6c18e832710ea 0x18442bf86670cda) (w 0x22041af86fd142e 0x1f742ed85e710f2 0x163c1ba8574846f 0x114422a837308ee)) (q (w 0x5d430a8551046e 0x174c2e385d1110e 0x22142ed888310f6 0x278c34486b10e52) (w 0xf0c3c589d112b6 0xff420583fb0b7e 0x283452a888d0806 0x1ec42bf8bfc82eb))) (q (q (w 0x22142a386db0aea 0x5d429142378a86 0x5d64c4876f14aa 0x16260bc84030dd5) (w 0x1a2439485db17b9 0x26243b78523110a 0x5d60ba8a0d14aa 0x25ba31fc1f30c19)) (q (w 0x1ec644486fd8812 0x283636f876309d5 0x1ec250bc42f0c59 0x21da0baca5502ea) (w 0xefc2da47b1951a 0xc940064a2f8b92 0xfcc02483bc97bb 0x102429143bd87ee))))) (q (q (q (q (w 0x26962ec89a49807 0x17bc2fb83d9129d 0x168a602c581129f 0x2b82603c3d9079e) (w 0x7bc0ec417582ea 0x5d652a81749813 0x15f252ac3b107e9 0x15da0cfc19f070a)) (q (w 0x15a21c2c57d0742 0x20439643a19796 0x2fdc1ee8b549797 0xa5c1414bf78a96) (w 0x2692605c3110507 0x113a606c3a50756 0x2df4607c4d3019a 0x14441b684f1077e))) (q (q (w 0x304655d853c96fb 0x11f2609c43b109d 0x1df45654c158902 0x12ec25c83b30772) (w 0x193429689788efb 0x10bc23b452d8a22 0x22343bb88768c9b 0x2cc23bbc6890e52)) (q (w 0x1ffc3bbc77702ba 0xdf423e4c178942 0x221c4b088849833 0xfd41fb83b706fa) (w 0xe9c1ce87dd00f6 0x41a60dc3fb084a 0x11a060c1050182 0x307629c8423083a)))) (q (q (q (w 0x11c1f1836d0cad 0x26fa60fcac70a7a 0x1d6443e4c21981a 0x136428484f3103e) (w 0x222c0ba887f183e 0x303e60784cc8eb3 0xdb432b8c1f87be 0xdb45e084aa9847)) (q (w 0x2f060ba887f008e 0x25e2612c5d10cad 0x11c611887d1782 0x25e63ac817510fe) (w 0x2cc629c84251661 0x2f064bc817510fe 0x334611c3c909a5 0x309e577844f0016))) (q (q (w 0x1dde0ba877710fd 0x5d443f8c171781 0x153a3acc9790eb2 0x17644d28b550b1e) (w 0x2cac43e49798b8e 0x1424279881f1783 0x5d443f87591853 0x22141d585748eb3)) (q (w 0x13641ba837d0a82 0x221c2a8885116ce 0x1a2c43d842312f2 0x21f421d852d06ce) (w 0x5d443f87590a22 0xa745cd4c2b9116 0x2504195834b185b 0xfec21285f5043e))))))) (q (q (q (q (q (q (w 0x30c6240847a985f 0x195c2a085bf185d 0x219425c4c2f86d2 0x30c461784d90a12) (w 0x2c143a1875f0d5a 0x14b461588891312 0x1d64288887d0876 0x2b94445817510fe)) (q (w 0x1d64288887d0876 0x5d443f888d1116 0x13646108af48a5b 0x13cc43e8509103e) (w 0x21fc29681a3158e 0x1e5449f475982ea 0x15241f986db0766 0x185444681d706fa))) (q (q (w 0x17dc0f588850a5a 0x258444285810bde 0xe9c1ce85e5110e 0x1364446853f07f6) (w 0x13cc43e8509103e 0x21fc29681a3158e 0x2c1435689b702ea 0x22120ebc7591112)) (q (w 0x278c29689611832 0xeac57a854993a2 0x13640eb8481073e 0x13cc43e8509103e) (w 0x21fc29681a3158e 0xdfc5c241d782ea 0xb742da857f110a 0xec42e389a517be)))) (q (q (q (w 0x12ec4438431087a 0x207c0888b0d0972 0x20f444084d90a12 0x144443e868b0716) (w 0x168a2f2c1a30846 0xdf42df83b7046e 0x305430588870862 0xe7c1d58c0d1862)) (q (w 0x1e2c2f285410902 0x278c54f895b1432 0x185444689d10786 0x75c288887d0d16) (w 0x21fc29681a30846 0x306c0d145e582ea 0x46c04081488eb3 0x168c2e08acb10cb))) (q (q (w 0x152411b82dd110e 0x10c421e837d06fe 0xe7c1d58c31182a 0x223441e88810902) (w 0x14b40d1838b0c2a 0x278c288887d0d16 0xf0c3c589d112b6 0x179444489890d5e)) (q (w 0x8de0ba887f03ae 0x142440f81110ef9 0x1d6411b854109b2 0x262450c89b70d5e) (w 0x20f444083c3160a 0x21f429681a30716 0x5d443f81d70a22 0x564315881e83af))))) (q (q (q (q (w 0x21dc58587ff029e 0x256c35787291756 0x22344e889890d12 0x14b40d1842303ae) (w 0x21fc288887d0d16 0x1ddc0eb423782ea 0x8dc60e84a10ffe 0x5d443f852d0346)) (q (w 0x14b459881a2846f 0x305c0ba887f0a22 0x5d443f852d0346 0x218440f8bc103ae) (w 0x8dc44486890e52 0x5d443f888d03ae 0x8de51383f483af 0x5d443f8c2903ad))) (q (q (w 0x75e0d8830282eb 0x13f627e84f906e5 0x70a296c6370ced 0x2e6a0e1c6bf0dda) (w 0x29f42db865103de 0x28022a4c5c70bb2 0xf3c2f2c3bd0e6e 0x10244e6848906fa)) (q (w 0x164c4d2462b88b2 0x1afe1fd84091112 0x1a1a018c0310341 0xec453646ed8ba2) (w 0x1cde26884d3085e 0xc62bb80310ae9 0xafc15e82950509 0xb045f886128eb3)))) (q (q (q (w 0x164c33a867b0cfe 0x102c24088890fba 0x148457083fb0812 0x26243b7817509b2) (w 0x11fa3bbc6890e52 0xff45e5477d887e 0xfcc1fc84330806 0xdf45fa877d08ee)) (q (w 0x148c315852090c3 0x1dbc58289b70b3a 0x21d2315c4091312 0x216c439831504be) (w 0xe7c5b6485b85d6 0x12741b9439f8aea 0xbd41a5493f894a 0x120c0408bd694db))) (q (q (w 0xdf43be886107f2 0x2522430c3fd0806 0xc1a4a4c46707c2 0x7cc5cd4ae5821e) (w 0x1634306865115eb 0x2c2e2ef85c714fa 0x187c42d84750f61 0x15d431b85430c42)) (q (w 0xdd42c886750cf6 0xec41df83f306e6 0x1ec62ef888310f6 0x19d442dc6511735) (w 0x1164244894f0afe 0x21e444085210a46 0x1ab43b787b114ae 0x2c144c48a5b136e)))))) (q (q (q (q (q (w 0x177c2ce888b13a2 0x2c2c44484091726 0x120437e47b182ea 0x1ec4585894f9112) (w 0x2edc33a47b182ea 0x21e4440862a9663 0x15260ba85491112 0x1522315c2f50cf5)) (q (w 0x21fc3d888850a9e 0x91c43b454990fa 0x2fbc10f83411736 0x1ddc4fb47b18582) (w 0x220c43d85490eef 0xe7a2a4c87f10fa 0x2eae2ed8b938b1a 0x2db25dbc37d0e65))) (q (q (w 0x19445cd85d30f62 0x176c2c68b710cf6 0x21841f94bc190f6 0x21861be87431382) (w 0x21841d88bc909a9 0x19d431b861f085e 0x22041be85690afe 0x5d4357883d10f2)) (q (w 0x274452d8a9f1312 0x5d45e088850a8a 0x21d241ec6b30e46 0x19445cd83211626) (w 0x16fc2e08687141a 0x21e4440857f0bde 0x170624484590812 0x19ec16082f517b5)))) (q (q (q (w 0x1ffc0ba88870b82 0x1e7c391887f091a 0x148c29089890d5e 0x154441e88890812) (w 0x1dac445887d10f6 0x21fc2a488870d66 0x15fc3378b9e8b83 0x194417386768fff)) (q (w 0x21ec5d5894e907b 0x1d0c60c486182ea 0x12044308bf290f3 0x21ec2a8887f0b82) (w 0x1e1c39945498a92 0x21ec3bb85488b83 0x152643f887d1106 0x153a3bbc3bf1635))) (q (q (w 0xec460748618bbe 0x11c1f983691103 0x253e2888b7d06fa 0x20404386a70e71) (w 0xdf43be83f7077a 0x1a8c36e81c0877b 0x27044a78bc68dbb 0x13cc29c83fb1312)) (q (w 0x1ce62a4887d0a22 0xdb44a7c3db181d 0x144427985391637 0x187a5cfc54910fa) (w 0x309a5d5c9d114b6 0x1ce45cf804706d2 0x1524288887b09e6 0x10bc569473990fa))))) (q (q (q (q (w 0x14440a1847b0212 0x26243a186af0902 0x21f443d8883154a 0x15262a481750e72) (w 0xafa39cc57f0ae9 0xb9c33c4b9f84ee 0x14844da87b09783 0x19441fd83e117ce)) (q (w 0x2dc430584d90cf6 0x21fc2e38b0b0b1a 0x2dea3d8c5df02ea 0x21fc3d8888917f6) (w 0x2fec43f47b18a92 0x7b442d4b0b8a92 0xf6c1ee860f14fa 0x17642da8b550b6e))) (q (q (w 0x22225e3c87b0b8e 0x1dac5858bc7163e 0x21fc3d8854f0d66 0x1ec62a484af02ea) (w 0x2c2e1b4836d008d 0x187c0f785430b6d 0x1734343863710b6 0x220c43d804713a6)) (q (w 0x150c5aa40478bbe 0x18dc42d861f0b9e 0x11c1b385910cea 0x21ec2ef89d114b6) (w 0x10ec0ba87b1095e 0x11fa023c5491116 0xdf45b347b18e86 0x152421d8047110a)))) (q (q (q (w 0x2aec4d240479116 0x2d562e98b9a90b7 0xedc445843b0b61 0x1d7c2a48047110e) (w 0xbc53a40479312 0x2f2621d8b5a8b63 0x2eba5e5c9890e86 0x152444580470876)) (q (w 0x152652d89d0808f 0x21ec2a585df073d 0x2f063238bc0975f 0x102c30782490fb9) (w 0x112c31a4bd787f6 0x1cc5fb8b5897b7 0x2f7e43d85df0b22 0x1cc5f3c9f716b1))) (q (q (w 0x1332039c88310f6 0x2de25f8c3e707be 0x2f543d24b7981d2 0x222420487ff0f4b) (w 0xdca3ffc4810b1a 0x2ebc5f94bd587c2 0x18b25f9c481008e 0x9cc318464d8c9a)) (q (w 0x25c42b442738c8e 0x11dc31787510a86 0x1184226837d019e 0x2f7c0768885085e) (w 0x190c240857f0756 0x11c0ba84af17e6 0x2d642e78c2c81db 0x22141be874b09b2)))))))) (q (q (q (q (q (q (q (w 0xeac35f8677175e 0x21fc076887d00e6 0x11c0ba86430902 0x1ffc616867680e7) (w 0x2f9426c8b5903f6 0x5d4023864310fe 0x18b421787d081db 0x3b4442854d06fa)) (q (w 0x21ec240864300e6 0x2142039c175008e 0x3b6443854d142e 0x21fa35fc06d014d) (w 0x21ec076474b96f6 0x19d43a588890b1a 0x5d402380730c86 0x17645eb8c2c81db))) (q (q (w 0x17445ac47d18b8e 0x1ffe22289f706e6 0x18b43ff80ed10f9 0x25b429087d10a9a) (w 0x1d2c444858d0b26 0x19d443f888310f6 0x11c03986430cf2 0x7ec61640ed82ea)) (q (w 0x19e407684d916b2 0x5d402380730c86 0x3b63dc862c80e7 0x2a7c1be85690a86) (w 0x9e45a8474b93a2 0xe9c61485388f73 0x68c24f86430cea 0x1f460398175008e)))) (q (q (q (w 0x15fc58585110e95 0x190c33a8591110a 0x11c03981a3093e 0x762023c7d102ea) (w 0x15142b4407383e2 0x1d2e329867882eb 0x1f461b4864f155d 0xdca4b6c58d1489)) (q (w 0x9243074a178c9e 0xbb40184b0b8b96 0x2f3c1b94baf8cf6 0x2f5e1d38674979f) (w 0x2f7e4fb84ef06e5 0x2f961b985cd0cad 0x2e6a3dec7bd0a3d 0x143a5f9c32b064e))) (q (q (w 0x8cc3544bfb86d2 0x4240a24c158462 0x30661448266982f 0xdca60dc97d12ad) (w 0x30762e38c0d1592 0x2eba13ec27d0621 0x1ed2610c68b0b1a 0x1e942f747b58dd6)) (q (w 0x30a624585228f4b 0x175a612c36d1849 0xd022ebc68707c6 0x1c8c291866d0bda) (w 0x2744359876f12b6 0x10ec23d45ed9312 0x30b621d84769857 0xc1a3b6c43b0ed9))))) (q (q (q (q (w 0x13c46074c2f8e3a 0x274c5f24c31954a 0x30ce12882b697cb 0xa3413287030e69) (w 0xa36328867884cb 0x1a64381cbf310ed 0x19d261bc87f186b 0x2ea261cc6871292)) (q (w 0x207c3ee8c3b8222 0x1a5c43b815502ba 0x127c4e94c3d808e 0x1a1a61fc53f0a7a) (w 0xdf44424c418b9a 0x311603d876c9887 0x19d2623c37d1721 0x180c3434c498cfe))) (q (q (w 0x21ec55d864f0a02 0x27043c84c4b9106 0x193c62586748f23 0x312e441887b1576) (w 0x31160ae8c450fb9 0x18dc5dfcbbf0e99 0x221c3438bc90a8a 0x176c2ec85d1110a)) (q (w 0x311443b86971112 0x14cc0d1888b0876 0x21ec61f849f154a 0x311624080471106) (w 0x21dc29e837d164d 0x2c9e023888d0d26 0x10ec3e5865b0f59 0x2e6a3e5c3b70a8a)))) (q (q (q (w 0x192c33f8613048e 0xeac3e5888b01da 0x2c9c26c850113a6 0x2214443854d076e) (w 0x21dc44485db0bb2 0x311444686930d1e 0x30dc346888310f6 0x22122a6c87d008e)) (q (w 0x177c2068111188e 0xedc0ae88870fba 0x14fc34b8c3d10ee 0x153429c8509103e) (w 0x21f40238c370d1a 0x151421d87ac8f97 0xedc31b86431116 0x164c44288870cea))) (q (q (w 0x1f2c44485db0bb2 0x21ec44189d309b2 0x30dc346854d0a72 0x2c323d6c87d008e) (w 0x1ec3e5c1111562 0x17643ee88871563 0x1a3c43b888902ba 0x207c3d6888d0d26)) (q (w 0x14fc29c84d90a12 0x11c61b887d0a9a 0x1ac4183454d8d1a 0x2f242dd87550362) (w 0x222c2ef88850a9e 0x221c1db8ba88f5b 0x21d440f81130f5a 0x107c3ee8319065a)))))) (q (q (q (q (q (w 0x21dc55283e307b6 0x22243478697111a 0x12041d287710346 0x1eb6023888310f6) (w 0x21d60d1864317ad 0x2e4444385df1885 0x207c1db87dd0222 0x14ec0aa8c3d02ba)) (q (w 0x222434b887707f6 0x153443e87ad1896 0x207e0238c370d1a 0xe9c593c6830ce9) (w 0x220c43d881f13a6 0x30dc346854d0f5a 0x221a3d6c87d008e 0x22242ec8429174a))) (q (q (w 0xfec3d6888d0d1e 0x11c61b868d0a9a 0x1184577454d90fa 0x1eb62e885c706e6) (w 0x184a40fcc35008d 0x21dc34b888915ea 0x1a1c328866f17e6 0x12640d18c0f07be)) (q (w 0x220c43d849f154a 0x21fc023854d09e6 0x1eb45f44af5903e 0x13cc441887b0346) (w 0x2bbc2178bcc8f5b 0x1f743d68367181a 0x1a3c43b888902ba 0x14f457a888d0d26)))) (q (q (q (w 0x207c43f84f310f6 0x253a57ac54d008e 0x22225d2caa50932 0x2e9444687ad0d1e) (w 0x13cc57a83a50346 0x220c43d881f10fe 0x14e23d6c54d008e 0x11c61a887f09e6)) (q (w 0x26f257ac7ad0a9a 0x207c43f49bd86fa 0xe9c58d842c903f 0x21d4279853b02ba) (w 0x21d41a2867a90eb 0x222434b887715ea 0x1eb42a684f30a76 0x2f7a43ac81f008e))) (q (q (w 0x1074211864f0b5e 0x207c43a8abb1637 0x1eb42a6888310f6 0x26dc52a481f95ea) (w 0x51c21786d3099a 0x14ec03d83fb179a 0x21dc3d6854d09e6 0x222421487dd0d26)) (q (w 0x1a4443f8af50d1e 0x1536023881f111a 0x1744343866f0c15 0x1d544be8bac903f) (w 0x68c445843b08f6 0x11c61b8481093e 0x223434987028347 0x68e02381a310eb))))) (q (q (q (q (w 0x68c43e8511186d 0x1c0a0d1c54d008e 0x26f2381c0470d2e 0x7ec3064a5580f6) (w 0x1ec43bf4af5848e 0x10ec44385450ad2 0x153c1be888b178e 0x16342c988850892)) (q (w 0x21fc288887d0afe 0x22245f988770d32 0x11262a680470e06 0x194455d8b550c15) (w 0x21fc22486750c9e 0x22245f988770d32 0x11c441887b0e06 0x21d40d1854d0d16))) (q (q (w 0xec44e64047808e 0x112608984b88347 0x7a41eb845b051d 0x7a609b81350356) (w 0x229a147c1b10415 0x74c18843d785b6 0x15362a585bc88b7 0x12ea381c1b10431)) (q (w 0x2ec1334875876e 0x45408c86a684cf 0x88411286a290f7 0x141c281837290fb) (w 0x220e1ea85c490ff 0x5e2168c2d10679 0xc42442c221044a 0x344214887852e)))) (q (q (q (w 0x852444c89d0022 0x1c4444b558482 0x11a4230862c9113 0x2eb6047821a974b) (w 0x2e925e3c2430431 0x8f410c4bcd8a96 0x86c34e821c97af 0x134c06684cc8d3b)) (q (w 0x30d6121821a97e7 0x2f2261bc3b70b51 0xf1a36bc37d0dae 0x30f62de85b707be) (w 0x12a625483690959 0x2222256c7b517f9 0xeac1b947b5913a 0x177c5e68889873e))) (q (q (w 0x7cc3074bfd8a96 0x4fc0fc80709887 0x3116088814480e3 0x13421d0c9710741) (w 0x1de430f4c4b93ee 0x313611e8a468ef3 0x5c2627c3db0855 0x118c5ea4c51818e)) (q (w 0x9fa5eac4d709a6 0x314e31a862d0536 0x87262ac19b0579 0x15f262bc16f02da) (w 0x6ec48741a18342 0x283c1824c599162 0x29be5378302941f 0x1ce2de80730b69))))))) (q (q (q (q (q (q (w 0x6260c8818914c5 0x188a62dc22d0fc1 0x293c4934c5d84be 0x318637d820898bf) (w 0x298a631c25f0551 0xc0a1aac3550aaa 0xd1417b42018402 0x15f2632c679053a)) (q (w 0x1a1a633c0290056 0x6146194c698cde 0x31ae231844e9867 0x244a636c18f1219) (w 0x16342bb4c6f8c62 0x31ce2a2890098e3 0x298e031806514c5 0x9fa63ac5930c15))) (q (q (w 0xf7414b85bb0616 0x16ea63bc5cd0d0e 0x130e34384c30616 0x31e62de868b09a5) (w 0x31ee2d684c50d19 0xc2c342830d18f1 0x19dc4bb84c318f6 0xd6c1b983ab01da)) (q (w 0x18bc31680cf18ee 0x3b2186cba50c86 0x6042b0827f0986 0x18b40678ba5061a) (w 0x1f6a186c6430c5e 0x25dc14a855f0642 0x33c18686790cea 0x190c317862d06b6)))) (q (q (q (w 0x130e2068b90861b 0x17da63bc37d07ed 0x27c41074c79881a 0x31ee1d5883e93e3) (w 0x1e9634a84090f49 0x226263ec08b1499 0x10343f44c6d98da 0x1eb654987ac98ff)) (q (w 0x20da549c6951805 0x20b2601c8bb021e 0x1e944588c81821e 0x172c2db4c839806) (w 0x7ec2db4c858bb2 0x322620483f4990f 0x2cd2645c97d0289 0x2a443444b358d2a))) (q (q (w 0x70435286ee9523 0x1fd411f88d28383 0x34003872a8ddf 0x7bc0ee4c8d9246) (w 0x340038846991f 0x1f141fa4c91916a 0x5bc0b682148f8b 0x324e0c1800d000e)) (q (w 0x324a648c0111921 0x444254c938022 0x32564658007001a 0x325e0cc80e9057d) (w 0x852626c5dd1899 0x1ef43354c998bba 0x1ef60f783108cd7 0x15f264dc385070d))))) (q (q (q (q (w 0xdf44664c9d8a96 0x135c56983c8993f 0x328e0fd86869943 0x329610e81cb0d39) (w 0x321a653c5d31899 0x32a62f08c878396 0xafa655c5e10d19 0x1e8c31742bf82da)) (q (w 0x32b61b6842a8f47 0x208a657cabb0c21 0x1832658c8b109be 0xedc1f94cb38b8e) (w 0x32de1db83f4996b 0x15ea65cc2f1000d 0x176c3ce4cbb8bbe 0x151444f4cbd8bb2))) (q (q (w 0xee41d98aca997f 0x25fe2f0897e8773 0x324a660c1d30b79 0x14f2661c3150626) (w 0x67410d43e587ca 0x10941b94cc598ce 0xb410d4cc7883e 0x31443458cc9804e)) (q (w 0x2f5a665c2bd056e 0x72c6424ccd8bc2 0x19e41d58596990b 0xda465645978cee) (w 0x7c40fb8214995b 0x15c0ee4ccf8d16 0x16042f84cd18436 0xe6c00c803a8be3)))) (q (q (q (w 0x102c04c852307ee 0xee1518a7c8033 0xe6e2c685db0c19 0x2bba669c5d914ad) (w 0xec452b4cd58a22 0x336602e812a99af 0x183c30985db0b31 0x337655d853899b7)) (q (w 0x337e66e868b195d 0x19da670c6510ce9 0x21d2671c651053a 0xdca672c3c31432) (w 0x6c44ea4ce7884e 0x1dee3bd856899d3 0x16923bcc7790ad1 0x259c28e4ceb8376))) (q (q (w 0x147624684df0f86 0x259e2a289731609 0x25ce45f84931005 0x33b645384931001) (w 0x202a677c43b0891 0x2452678c48b0926 0x33c66788819091a 0x10b2679c37d0ad9)) (q (w 0xada67ac36906da 0x178c5194cf78536 0x205c24689129467 0x15e02b821499f3) (w 0xaf415b80c70509 0x33ee1fd8538818f 0x86a02cc1d500b1 0x2c244df405780ae)))))) (q (q (q (q (q (w 0x443b44cfd86ce 0xbc448d8cb9001a 0x33fe2b3820c9973 0xdc42af84a70ce9) (w 0x340e1b585631a03 0x228a682c5e30d19 0x9143da4d078812 0x342627a89a6848b)) (q (w 0x51a083c0df020d 0xbcc0834d0b8116 0xdb42534107927e 0xd742a84d0d86ce) (w 0x181e0fb86068aa3 0x2b8a517c5d9145d 0x19245a04ae38bb6 0x1f6e00887da9683))) (q (q (w 0x3332653c17f194d 0x17646594ccd8396 0xd560b583549967 0x16258fc695163d) (w 0x276c57740598bc2 0x1f461b887d095df 0x2f523ffc35b0ffd 0x59c0e04bd5952a)) (q (w 0x165e52785968383 0x41a5a7c68f169d 0x1a5459b41078302 0x25e61b08978966f) (w 0x309a0c4c1650311 0x12646184c2793b6 0x2da63478b689863 0x16d42db805f078d)))) (q (q (q (w 0x1f6e0c187da9a1f 0x2fda626c17f1899 0xd9c4bc4bf78bbe 0x30c62888c3092f3) (w 0xfda602c68f1809 0x34461be840b00fa 0x1d62648c8b51921 0x140954d138332)) (q (w 0x13642684d158006 0x34661f1842a9a2f 0x77268dc5450ad5 0x347610a805703e2) (w 0x347e00780131095 0x6142bf8d1d0c19 0x15846874d218ad2 0x34962ae8d2386de))) (q (q (w 0x2912693c2e31735 0x1832694c285000a 0x20ca695c55f0ac2 0x66c5234d2d86fa) (w 0x66c2cb4d2f8bba 0x34c606686348b2f 0x9ec64a81c902f5 0xaf268fcd1f04de)) (q (w 0xe142cd45978b2e 0x118c5e2459b8aee 0x7625e2c36906da 0x34ce2db85b500be) (w 0x19da69ac6e50329 0xdec5654d378b1a 0x34e620687e286f7 0x34ee49685811275))))) (q (q (q (w 0x34f626c8cef1345 0x1d9269fc01118ad 0x249c003800d0022 0x326e64d857c9a83) (w 0x350e4898c2b11f1 0x8da6a2c37d1259 0x134a0a0c141076e 0x10bc06842378a22)) (q (w 0x3400881729a8f 0x1f6a6a4c55d000e 0x440b64d4b84d6 0x353e20687f49a9b) (w 0x1a9a6a8cd050f39 0x15d26a9c10d0216 0x17745e34d558bc6 0x355e047821c978f))) (q (q (w 0x21862dc88610b75 0xb60168d4b0571 0x30aa6accc150e69 0xe9433d4d5b8926) (w 0x128c0754d5d874e 0x35860cc821c9abf 0xada6b1c1f300ad 0x10bc68b4d658336)) (w 0x359e1fd83f69a2f 0x326a6b4c37d0add 0xd6b8336 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(12,479173073410974460017327329520702634205198),(22,68915671629080378624761991),(24,8781695141208057626798),(25,381132868086438622484051445136945460682762),(26,10330721665213524025361),(29,132506923532469),(35,1425454),(40,128451098641342737766514699),(41,6494024117452704669832),(43,1071953480082833547),(44,1062978716488294539),(56,544755278406032920444406988938),(57,71939757254709658328088714),(95,15532527832722422530067),(96,8154433759264942268552),(99,8929061902373466046630),(113,1071985917487824995),(114,116560246309013),(118,1099011914909565140),(131,616555801939071663091001532552),(158,14832279698),(160,481935193276629006),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(186,13208386729564038815814),(188,14905419600110310195234),(189,873793445264703622),(193,13087703212),(196,2089335797133173826439968242941962),(202,10846928735012546469894),(203,10847144907794660253702),(207,8781690634857973473415),(208,71939609680754869359984774),(209,1504313883556110433),(210,126456052375686),(224,163425616307353245215308726278),(225,2150183021712667094620374800023562),(226,10994736881380184383498),(235,172634801659954),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(244,3166841946426044148032764345832170247262806042),(256,11584821018158692687911),(283,1013430877135913114),(290,7121262966551994310710),(295,8855306451275415290000),(306,19441987887311658655405553198144315410),(307,282280554095039643588122443803),(308,11289920815357093109778),(313,1121529911972421813),(318,1094477525197996179),(319,837769598330101906),(320,1089973376620331187),(321,133053122240658),(322,1089973376486105234),(326,136903694680245),(327,1360181098931675150),(329,15385107005820423782420),(332,66196252509633430609363084),(351,58639654561363699512197254),(360,1441222253865246745),(366,247615514018863101733507317766),(368,614054529363309102598229131288),(384,7505387856700126030729720984199195),(390,1121529913650462902),(413,1508769654561849426),(422,80273610948675),(426,29922832695026112912244742),(431,14499591248083033849922),(445,2089335804690104027783202842165254),(450,1071983720075436198),(451,13423403142),(452,15436669062),(461,1121528814205984944),(463,8781695141208057913538),(464,1052321879954918158025959948358),(476,30226503171627150095958022),(478,56831271429371022594851248245039448098),(481,3408000),(483,119860459298954),(484,128656552321162),(491,9150404751430072582169),(498,8302034753246612160653),(545,12470512453668838203410),(548,12765561280206010277917),(550,119860996235410),(551,133055135768722),(557,1058448728716075162),(567,2744448),(596,136354476007576),(598,511805949951477851509452113648690531991618),(609,62127104802833),(631,136905037152469),(638,8412710713539151020189),(645,1026942224498704541),(653,576523980396781594),(654,436899197002948633),(662,136904768422005),(675,194621209362531),(676,3039360),(678,8966189605742276329642),(679,16242229475),(680,16242262243),(696,157234122432529),(708,16617317549041412775322158930233458722),(709,13282196226605859799080),(714,136355549880550),(715,75264635363083714307678358),(716,136355080093896),(717,9150666055327894225062),(727,9187577559523492823249),(728,14564253847),(736,8194979881215310306588647251050566),(737,269902968788159846498022473772),(738,1639371844329504812),(747,1099010266179010769),(754,55497419007053436558229601451265015874),(758,38690090848694061415014456),(760,111225898316026438285582384),(771,130307833077937),(787,19193348113),(789,1121523865061171353),(799,1085498367919587501),(800,1675405039931916340),(806,12618671958332241805382),(811,1117025764334338260),(818,999920078253195352),(821,38690090862204860565749816),(836,3539072),(845,14351864145614343323654),(846,71939720181062681064751242),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(857,3383424),(859,3350793),(860,14499591230488700059682),(862,3481873),(863,53199119357155448965939336),(865,3449113),(866,3514649),(868,3416349),(869,3547421),(870,3383583),(874,1585337444088873033),(875,4243215057748501282830),(876,14794739135668052885538),(877,3187043),(878,2028384577127457100133599765872650),(879,14647165200672710262850),(880,3318109),(881,8191345281051921670291),(884,10884029409635961733186),(885,14942313105852063088706),(886,134156593627341),(887,8929021365024385925136),(888,3350827),(889,4722659243236857823246),(891,1400645325454360590),(892,2482190),(893,3547439),(894,70376328274008),(895,11437526296992653131814),(896,11326598117525976858630),(897,1071953480082636843),(898,3350841),(900,1121520015226888345),(903,3547447),(904,783706608773414958),(905,80273610948709),(906,3383611),(907,70372704010266),(910,2842939),(911,13208332681418425950255),(912,1035908187906162790),(916,3547457),(917,1089951383434608754),(918,2028448957264014187361744988487686),(919,1080944184179867760),(920,702641815480746012),(921,7302553858654636807934968194465862),(922,15052993570294320398402),(923,7505387889043061214556849848541282),(924,1071983720075411561),(925,3023183),(927,23287496786),(928,132506923573467),(929,3514711),(933,1121515068766748853),(935,2809882),(937,1013431976244936864),(939,3383643),(940,8929061901822569136274),(943,3514715),(946,1116972981198831736),(948,1053922586415644778),(950,63228026224654),(951,3514721),(952,72846599202393065604653250),(953,125903880405126),(955,1071985919098839245),(956,35063091988392191936053318),(957,1508763056686776390),(958,188024206442515),(965,3416427),(967,2974043),(968,2974031),(974,15705358563),(976,3022976),(977,9003105614084372316335),(978,508966138500882520),(979,3039535),(980,3039595),(982,767589927746594993310368456754),(984,28790374470),(986,100067639132214),(988,8966153550553824026798),(990,102816283992218),(991,1504261106326790224),(992,576519583088468048),(993,19193880605),(994,190770636734478),(995,101167352135815),(996,1026940026280878283),(997,481935743770664974),(998,1035943925054292115),(999,9003074082841747325122),(1000,1121528264047395029),(1001,16175128798),(1005,125356406628524),(1022,684627416971264024),(1023,75264598474123358187970760),(1038,1558304301049856026),(1039,75264524673631866286899405),(1054,136904768413877),(1055,131957033582792),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1063,1558304301049856059),(1064,576519582350270546),(1066,981864992377716826),(1068,123158255796320),(1069,72846451646456524242059458),(1070,58830046847035),(1072,1090000867967975594),(1074,19193880587),(1076,128654538793098),(1078,8633918497494601515146),(1080,8590467128),(1082,1558304301117038618),(1084,28790546520),(1085,15089733922307694616582),(1086,117269494144196338226946082),(1087,8412728729037172129949),(1088,8929224051753676865611),(1089,1639371844329545772),(1090,122105197422654854925770786),(1091,102816485294234),(1092,589329282578656986125404045506),(1137,1292583676697788442),(1182,8264925050529462878257),(1183,9187505488733100589209),(1184,864786795631353905),(1185,1504264404458881094),(1186,196819561537603),(1187,196819561537571),(1188,1026942225639678146),(1189,9150233644884560453681),(1190,999920078252826699),(1191,73148203431966120884183245),(1192,157788509052976),(1193,9150621011627119288416),(1194,8590467120),(1195,19193880635),(1196,1288165847501062264),(1197,3449209),(1198,3088705),(1199,1008908577555570715),(1200,1094503917638443206),(1201,13872496542763753201752),(1202,1035947773545725979),(1203,4722884455657577693222),(1204,2891790),(1205,576527280542253112),(1206,9187564044322335940742),(1207,70375254458448),(1208,3481959),(1209,1116994972370542650),(1210,576527279736946744),(1211,837771247731761298),(1212,8929309628392866971849),(1213,576522881690370096),(1214,3547423),(1215,1058448728514674830),(1216,11142297321521979711530),(1217,828762948495417479),(1218,11806492730053185962031),(1219,8855419025868775497821),(1220,3506304),(1221,2351232),(1222,70372502724658),(1223,2482463),(1224,130857723322563),(1225,157236270161934),(1226,1080959577744744497),(1227,11142315338119512449038),(1228,911162559004888571988586995760),(1229,8965991420966902775942),(1230,20334198798),(1231,70376864882713),(1232,134706416476306),(1233,995401077208334400),(1234,132506923630800),(1235,68917073743779359821660314),(1236,8781695141208057634991),(1237,136905506832562),(1238,1085498367852429514),(1239,157783677132850),(1240,10536615994),(1241,1121530463808848073),(1242,2892097),(1243,3481935),(1244,238052857880624),(1245,11437247068317392617499),(1246,6912868366),(1247,8892344075504450085024),(1248,3514703),(1249,3416379),(1250,2580767),(1251,1008911882130563130),(1252,1008926176184377434),(1253,1008886590141939808),(1254,1504264404861722698),(1255,2028448957264014187371642338213922),(1256,3440768),(1257,1026944424931295426),(1258,8781690611216795689130),(1259,3481903),(1260,107214867234971),(1261,122060556427459),(1262,9187573055923462873301),(1263,199018786103370),(1264,1876188),(1265,3449175),(1266,2810143),(1267,5906153498),(1268,3383639),(1269,23018553358),(1270,8302034751047790174353),(1271,100065961238662),(1272,576486593645559822),(1273,2810191),(1274,1040432131183337622),(1275,1026942225773822146),(1276,1117015865104736310),(1277,2892119),(1278,9150593972441799458873),(1279,8302025745496863408282),(1280,14315123807345938333762),(1281,136905506881720),(1282,133606032556210),(1283,16309330098),(1284,194072392769584),(1285,8781708627814328426662),(1286,247616118703174372530829410332),(1287,2176968032516785356826),(1288,136905506963634),(1289,1094504467595583658),(1290,3383631),(1291,9187582055974079889602),(1292,3416411),(1293,2842967),(1294,1094503917571162290),(1295,75264524615086170575487160),(1296,136905507012824),(1297,136352327802993),(1298,557140120883730048365980680256),(1299,2744607),(1300,5906153486),(1301,136355549806721),(1302,136354475802753),(1303,1085496717980950733),(1304,1044962120432017583),(1305,1040432130981970062),(1306,8781492448434473517195),(1307,130857387450534),(1308,13208413754460270542886),(1309,8634085096041432768608),(1310,1008926173768187931),(1311,16309330130),(1312,8781492448984833310859),(1313,26391433494542),(1314,126455515504774),(1315,74962293218737005958824112),(1316,1035930179346415643),(1317,8590147598),(1318,1048590),(1319,16711983288),(1320,842274297670213779),(1321,1085498366644265136),(1322,6912868369),(1323,130857655943341),(1324,1414189110826229786),(1325,3449203),(1326,3039547),(1327,1085498367650693229),(1328,102266796662930),(1329,16616688715103144019930474951534026758),(1330,2170465435547780508135207559380998),(1331,3416435),(1332,11142315338119445266446),(1333,9150639008432972570679),(1334,1121502421899804825),(1335,166579971440682),(1336,1116976274834137143),(1337,9150422825756194070571),(1338,14564253830),(1339,1071985919098314891),(1340,113643749955255696299327544),(1341,1085498367852429482),(1342,134156593750236),(1343,1116999922856960055),(1344,3481963),(1345,3984978645767281786906),(1346,15839494325),(1347,130853629173902),(1348,1414193508872806426),(1349,2974007),(1350,1585320401054597185),(1351,35063092006408789468790858),(1352,70372704010282),(1353,193521630584920),(1354,122060489121946),(1355,1612416766616289350),(1356,8855450587357031080093),(1357,1080943079768596527),(1358,9150449786876590481433),(1359,3449191),(1360,133605831188693),(1361,864793395117564060),(1362,9187505493132019597506),(1363,7084387452663326171179),(1364,13872528070710124806169),(1365,8634112159971199967296),(1366,136904768684149),(1367,75264635363109006095352008),(1368,481935743770664977),(1369,106115020226720),(1370,8855306449626147848336),(1371,136905506963666),(1372,16616688732438838669006218255830958086),(1373,8892357587952331268290),(1374,134156726853683),(1375,1094477526070509718),(1376,1013431976446238880),(1377,1094477526070542490),(1378,1085497268138287153),(1379,1013431976714641568),(1380,15839469781),(1381,247615513981974117185715519494),(1382,2342929),(1383,133605831123122),(1384,819750799357165583),(1385,999919527894032538),(1386,1094498968359362743),(1387,828762948898046099),(1388,2842911),(1389,21139505166),(1390,32438948675598),(1391,8302034753246612430993),(1392,70375254491224),(1393,1121528814205984976),(1394,172627285327901),(1395,1071983718934585510),(1396,1099011915513651410),(1397,3959767066),(1398,3959767069),(1399,8634076146574324023500),(1400,30790016974862),(1401,1269888),(1402,1085498367650832557),(1403,13873055053439984148568),(1404,8670992143371883397274),(1405,9187564047074940551344),(1406,576514084523606086),(1407,23287521339),(1408,50583642390587),(1409,40686628061198),(1410,3473536),(1411,1099010266179010764),(1412,8412728726838417309849),(1413,8892402629445894381713),(1414,1558304301117038621),(1415,3948044635120968810538),(1416,576514084523163665),(1417,19193618461),(1418,53331011780633),(1419,13872784779737511657560),(1420,8590319642),(1421,5050916747325275228129479150411970),(1422,1099011914909311159),(1423,193521630584924),(1424,5369282577),(1425,70372703944730),(1426,70373710807054),(1427,136904768725208),(1428,1048602),(1429,8590680093),(1430,5369315342),(1431,1048593),(1432,111834825837855774541103186),(1433,1292583126337929242),(1434,1657386792527921249),(1435,62128917282904),(1436,8590655558),(1437,576493191252230170),(1438,576527276448301081),(1439,3039579),(1440,133606502260949),(1441,3547162),(1442,8590680123),(1443,8590778456),(1444,14563672167),(1445,1121530462130856089),(1446,9003092100538791796940),(1447,544999334170386520),(1448,1035929081647349934),(1449,576510784042319914),(1450,8892402606353935581350),(1451,247613398103512853256054390794),(1452,136905507045596),(1453,188023401283666),(1454,1067476821644869837),(1455,1121529913046130869),(1456,616567892931513989629069721816),(1457,16175161566),(1458,13208413754460270772294),(1459,8590606406),(1460,1020120928945452853645913292880),(1461,15772475614),(1462,8781695141208057774274),(1463,8590147601),(1464,1121530463808970968),(1465,1071986469458231371),(1466,1071986469457453099),(1467,70375254491216),(1468,1040432681274515591),(1469,70376328274012),(1470,1090000317541212365),(1471,134156727763125),(1472,8302034753246813462673),(1473,1121529911972389045),(1474,1612413468148555846),(1475,1558296054712582203),(1476,1013431975707648145),(1477,70373106712624),(1478,133606502310101),(1479,43985431379982),(1480,43985162944529),(1481,75264524673637914204905666),(1482,2312442300053332916468614301057042),(1483,32438411804686),(1484,12507189738243388162054),(1485,98967724851246),(1486,134156726722611),(1487,842273746773524627),(1488,13577380161132188532753),(1489,43985431379985),(1490,133605831155925),(1491,4722911482202137485337),(1492,62127373238289),(1493,576524531696156754),(1494,8781442908838572466311),(1495,616566079210716153310124294297),(1496,75264635322574957228515506),(1497,28790423634),(1498,8590655570),(1499,891425031574052344718624047176),(1500,13318999627365622546498),(1501,66525956612110),(1502,13318846477486608433158),(1503,1544798451580813394),(1504,1121529912375042229),(1505,4243237584543737929816),(1506,72543851211628798608564368),(1507,1085463728873414798),(1508,1540294301392265304),(1509,576523981134979160),(1510,1094503917571219669),(1511,616566683747399422821327765698),(1512,8892402629447505019053),(1513,196819561537634),(1514,68916963058805820916039834),(1515,8892402596458196713614),(1516,7627077366491404415415201427030088),(1517,1094498968963268755),(1518,1026926829456564363),(1519,75264340161154582289383618),(1520,2744641),(1521,13466573562360965169186),(1522,614091408168631960482851913922),(1523,75264598451605360051028162),(1524,1117025764334338265),(1525,1666395641519816795),(1526,8892402627796627103889),(1527,1085498367919333552),(1528,1067475172176052429),(1529,999920078253801619),(1530,22951952391),(1531,73450951463264434129682626),(1532,1094504467595583690),(1533,8265136760399987286172),(1534,73450914551760238665105602),(1535,133605830860978),(1536,183624683593798),(1537,1080966175620202523),(1538,500915750973232424705161973518060919259202),(1539,1630361895557636173),(1540,102266259726474),(1541,8929066404872709161106),(1542,132506923507913),(1543,8929224051753676865738),(1544,596756016009306079611418329248),(1545,1558308700170182715),(1546,123616834470152191827386402),(1547,19194404878),(1548,282280554205729115229634494482),(1549,29058883643),(1550,8892389114799325806786),(1551,73148756843296081651073229),(1552,616566985868164856487181926553),(1553,70730351792736861997449354),(1554,1117025764669882573),(1555,73148646162831639393763532),(1556,1585337445699559504),(1557,188024206614616),(1558,1540294300586934342),(1559,190769227186202),(1560,616567287988934789903635005634),(1561,101167351095335),(1562,8892402596457726746766),(1563,1630361895557619754),(1564,75264635345095707097440450),(1565,508956790638223377),(1566,8781708649257623699594),(1567,75264044999740253590274208),(1568,134156190974157),(1569,1085498367919390893),(1570,157236269916174),(1571,56630217752593),(1572,1121526614914212056),(1573,68916963058806370537586842),(1574,9150670557827942441133),(1575,1008921229120831632),(1576,873796744135131270),(1577,8966135548799832473746),(1578,1040432681274695830),(1579,71938244391981243870298246),(1580,8634085135073625366571),(1581,6862837375892594237487),(1582,13651113095329265180727),(1583,15369437304),(1584,1950085030084952102),(1585,11437499272096421175334),(1586,9187577545775906037912),(1587,1071983720074961031),(1588,1121526065225498841),(1589,133055739748498),(1590,8486511180284925698087),(1591,9003020029747459407968),(1592,9187564047074940698790),(1593,8634058074443668545626),(1594,9187564047075276095689),(1595,183625354706958),(1596,13577380161131920097297),(1597,131957033582809),(1598,1048623),(1599,1008885488952279121),(1600,1008892084880891931),(1601,594278925565772367527794114587),(1602,1085496717980590253),(1603,1071985919098478765),(1604,1504264404458881038),(1605,29058351118),(1606,1089970077414080626),(1607,128655344099466),(1608,102266662387770),(1609,8781677098768646135980),(1610,105565197271104),(1611,824256600088977543),(1612,1085464278964977830),(1613,1071983720075149446),(1614,8966189605742276296870),(1615,126456722677824),(1616,8634076146023963771018),(1617,16376365229),(1618,71937949244090909535092874),(1619,1117025214175502509),(1620,129207784300717),(1621,15772401839),(1622,123159598211216),(1623,596759038582136557562832109744),(1624,8264979100320718872634),(1625,132506923630768),(1626,1504261105521393734),(1627,1504261105521393678),(1628,9187532497135450030186),(1629,1058473471284658342),(1630,16175194339),(1631,8486321992267675230262),(1632,8781708649256550097071),(1633,8781677105916209922223),(1634,8781690634856295686279),(1635,8412728724089973784721),(1636,1071953480082710663),(1637,552179897212756986745675104394),(1638,1085496714558021774),(1639,1067475718978773158),(1640,589330187723269991831885406374),(1641,132506923385005),(1642,70730462473201304657821890),(1643,130857655705675),(1644,914332989407846546),(1645,9150670557826466250928),(1646,596756016009306079611686912194),(1647,4888635187575354732396552516026544),(1648,136904768684213),(1649,16712007861),(1650,576519582350270490),(1651,72846193301957052991029393),(1652,8781690611216795689003),(1653,13355929156955920621615),(1654,1116992773347287094),(1655,12765664863547799592989),(1656,136354475475033),(1657,196819561537574),(1658,131955691233424),(1659,1103483076057931942),(1660,1089994265327452249),(1661,1013431976714764369),(1662,596756016009306069164849627289),(1663,91277773661069779199713294),(1664,9187577552925550510232),(1665,136904567423128),(1666,15503966383),(1667,1080963972637270070),(1668,68917073739262014017216666),(1669,2342959),(1670,123159866613912),(1671,8781713157805590659276),(1672,1504258906900520977),(1673,73146875099735434166681735),(1674,102265051635847),(1675,999919524135018579),(1676,1067476271016509584),(1677,13208386729564038815782),(1678,71939831077705953421156518),(1679,601696894284350887331099623488),(1680,487324397251949798099251438078850222309415),(1681,1071985919300223194),(1682,130857656164570),(1683,7121276478999942758446),(1684,73148498426727470214791335),(1685,132507124932784),(1686,126454306758684),(1687,614091105974070521880817033383),(1688,1094498966211616915),(1689,71939794188743396533059756),(1690,14462490573459618586630),(1691,1121530463808970936),(1692,864770300876300352),(1693,9150675058121249792105),(1694,856721307421084549534565490717),(1695,4827778044966555561705352538964102),(1696,136351522848888),(1697,12618662940687089795160),(1698,133056342933575),(1699,6567734527056520831059),(1700,15235186860),(1701,1026923531660058796),(1702,68915929865476964399267974),(1703,1089950282312196177),(1704,128658095980719),(1705,15089733908563463725062),(1706,1044962122311188655),(1707,8781438402490166026375),(1708,18777373889419200718953653516160606242),(1709,1540297600732454937),(1710,136903225057464),(1711,9187491977930661314694),(1712,8781474434036232470663),(1713,1071952930192801931),(1714,1040432681274720431),(1715,183632468164622),(1716,196819494387750),(1717,8781690634856765448326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2403990,get4 s2403990 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2403990 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35226b6c25f0555 0xb9c6a44d6f853a 0x3400887fc9ae3 0x35ce4078007101e) (w 0x25426bac5490c45 0x1c3b449518d32 0x35de48d8011001a 0x35e6008800702dd)) (q (w 0x183430885d10855 0x35f6087882a9af7 0x18826bfc1451326 0x1ea62a28ceb0f52) (w 0x16340184d8184be 0x18843d382089b07 0x15bc1f885a88f4f 0x275c4b88a81041e))) (q (q (w 0x63c0dd83030e36 0x2e6c3908d770a8a 0x97c2ee85db0bb2 0x18842bf852c9b0b) (w 0x63c4b88a5b0ad6 0x1c8438d87190a8a 0x7fc0dd8d830606 0x2e6a296c25f054a)) (q (w 0x29ec6bb852d16aa 0x5bc18c8c911b0a 0x35243ed8a11191a 0x44006800702da) (w 0xcac0c1865918be 0xadc3da452d864e 0x44003816d0a5a 0x196462f800d0fb6)))) (q (q (q (w 0x14b6193832b0306 0x2a0a38cc6430ced 0xedc47c4a838376 0x3616210837296ab) (w 0x1a1a6bec11d1af9 0x2aea6c3c6750a62 0x184c6c385630c9e 0x19c42c987ce9b0f)) (q (w 0xd0c0c18d870abe 0x361e29682f10656 0x2aec66f83490a81 0x2a9433a864f0cfe) (w 0x174c0c185610ba2 0xd2629682f11b0e 0x180c4e983450a81 0x60c55283490b26))) (q (q (w 0x361c2b085d30ba2 0xaa21a4c52d05e2 0x15140c78ceb1516 0x176c0184a8b84be) (w 0xf4422b8bb88063 0x18841c881ad0b16 0x15ac2b785a90c4a 0x15140dd8a8b0412)) (q (w 0x1c2c540897113ae 0x97c154870714ce 0x176453d42a9831e 0x1c2e1548cb90e0f) (w 0x284464683191922 0x5bc389834d0e42 0xb0432c85e702e2 0x60c6a482eb0f6a))))) (q (q (q (q (w 0x32321a6c52d05e2 0x25dc0ec8a110e16 0xb0432c85e705fe 0xbc46a482eb0f6a) (w 0x22d2385c1ff0a5a 0x237c48b870b0632 0xbc41a680070aa6 0xd0c659434d8a5a)) (q (w 0x284464682a91972 0x245c18c8c9112ee 0x342a9855f11be 0xb0432c85e7069a) (w 0xbc46a482eb0f6a 0xdac680434d8a5a 0x442b182f50692 0xd2629682f1069a))) (q (q (w 0xd24018c58d0061 0xbc46a482eb03fe 0x34ac64943498a5a 0x904385c5dd069b) (w 0x14b417883491736 0x223c0dd88a08693 0x2a2e338860c8a5b 0x2dda1a4c32b0691)) (q (w 0x137c42a4b9b8d22 0x272a5dcc7311396 0x32e60068011000e 0x862680c69112dd) (w 0x361e001802903ba 0x526c4c1111045 0x242c65c4d8b801a 0x4400387209973)))) (q (q (q (w 0x32326c6c917001a 0x63c5214d8f8022 0x36463f088b700f2 0x24ba630cc610d11) (w 0xfe26c9c8a7031e 0x365e1be8d958116 0x1bfc2b586371579 0x256c3558a9f0cd2)) (q (w 0x3666115833e957b 0xaba6cdc2c90679 0x19445164d9d84ba 0x36860458a429b3f) (w 0x350a6d1c07f0d49 0x10ec62e4d438e86 0xea404e804098bb 0x158c2af8674813b))) (q (q (w 0x2a6c4a088d09b4b 0x22840c789289537 0x24e26d3c20d132e 0x2e2a6d4c6970d26) (w 0x9e43184dab8596 0x36be0be82fc9b5b 0x16f2617cc2f0975 0x125c36a4db1878a)) (q (w 0x1b5630a80c6892f 0x8622e1c3d90b85 0x319c1c34db383aa 0x29021c2c3850afa) (w 0x2a042d24387811a 0x36d608c869a9483 0x297a6dbc4a30cf1 0xefc2dc4a5f8afe)))))) (q (q (q (q (q (w 0x140c6634db98b92 0x2c246ddc53f0a76 0x8d463c4dbd9712 0x18d4567844c9b7f) (w 0x2b3e0c282ae889b 0x1c0a4eec9dd1575 0x1d410d470380ea 0x370e2ee868c9b83)) (q (w 0xabc03a81850425 0x191c17886789b8b 0x35662078d589b8f 0x25526d5c6931b55) (w 0x2fbc4fb4dc98d32 0x373601481a49b97 0x21c26e7c4bf0c61 0x61464c4dd18592))) (q (q (w 0xf8c5844dd38362 0x375e2e88aa49bab 0x19ea22bc4570c81 0x14442684dd9927e) (w 0x37762c98cae9bb7 0x14ea6efccc70a81 0x331a6f0cc110932 0x378e29d853d0936)) (q (w 0x2fba6f2c25f0e2d 0x379e2c98a531892 0x2dba5cdc4091735 0x270c5444de9821e) (w 0x37b6044869a9bd7 0x15ac2b783910b15 0x294c1f383729bdf 0x4546da4df18c1e)))) (q (q (q (w 0xc2656d83089b6b 0x6e40c681871571 0x6ec5484adb8366 0x14fc2838aa49523) (w 0x17345f345078a7a 0x18926f9c4a5127e 0xc3222bc62108ae 0x2146d14df58a96)) (q (w 0x37de0d982089b47 0x183a6fcc0cf04fd 0x18826fdc5c70bb2 0x10a45c045498a92) (w 0x37fe045820e9bfb 0x2fa26f8c4671be1 0x13cc29e853b1baa 0x38064e9853a9bab))) (q (q (w 0x380e65d85510af1 0x326a4c7c98f0415 0x90c3074e058a96 0x7b40fb85b89c0f) (w 0x339e2108ce69c13 0xc1c18180bb1831 0x15c6648c509833 0x33260cd8c55056e)) (q (w 0x1892665c0571995 0x1641e34e0b8a8a 0x280c63d871880b3 0x20fc1d5867898f7) (w 0x3022706c83d0ca2 0x2ffa02fc5b500be 0x38462a58e0f84de 0x3662709c1850ad9))))) (q (q (q (q (w 0x171270ac6b30e46 0x109c3084be397c6 0x8ac6e44e178b1e 0xf443cd85c49b93) (w 0x1e6e67585a90d52 0x25ea70cc4d9163d 0x129433d4e1b8b02 0x16a270ec2ed0b22)) (q (w 0x151470fc3c30f16 0xa5c14e82b69c43 0x389608e8b189c47 0x264a5c0c4f51701) (w 0xdc04c4e278116 0x2666d18884806f 0x14ea714c6af1c4d 0x10944e94e2b954a))) (q (q (w 0x378e0ac8de29c5b 0x140e2818abb0a0d 0x9a2717c2cb1041 0x8d44aa42698e02) (w 0x282650485228e03 0xafa718c22912a9 0x60c0088007001a 0x1d452642bf9a96)) (q (w 0x38d658f89389c67 0x48635086c70241 0x814350c21b008d 0x1b1e10f8075030a) (w 0x2ee0b480bb04d1 0x11a134c44f09a9 0xdf438f4e3798fa 0x1a8a71cca9f0e3f)))) (q (q (q (w 0x2a1c0234e3b8586 0x20404381209c7b 0x355e0e98d568243 0xe6a71fc93f0cf1) (w 0x2bf2720c1fb03e6 0x2bf61bb84890806 0x2b3e36886ab159d 0x1fca721c48b15c1)) (q (w 0x352a722c40b0812 0x60a723ca4f062a 0x6c40714e498626 0x365c107856f0762) (w 0x11a071c18f06fa 0xeac2534e4b8116 0x19e433b84671c9b 0x394611d82189c9f))) (q (q (w 0x22c1054e53838e 0x29c41eb88009cab 0x29c454e880487af 0x60c0068d7894e3) (w 0x19441798678953b 0x395e32180ec9af3 0x4b272ccd491421 0x30aa096c011001a)) (q (w 0xc7465c4e5b93ca 0x171c49a4e5d8642 0xb9415f4e5f9272 0x12cc23d42bf8572) (w 0x26245708b290e86 0x28fe51f89228967 0x373e3218dcf16b1 0x16da6c7c9231b1d))))))) (q (q (q (q (q (q (w 0x39863458d49153a 0xc32731ce4512dd 0xc7464a4e659a92 0x399e72e86990642) (w 0x25f40a34e699c6e 0x39b61e285b89cd7 0x34737c16d056d 0x10244684e71800e)) (q (w 0x1e963d288d09ce7 0x38da73ac07d0fc5 0x4444814e77945a 0x26d44c24e79906e) (w 0x1a6c3ca4985963e 0x1f6c54e8310936b 0x26764ce820a9cf7 0xc4273ec2490735))) (q (q (w 0x1cd2096ca9d025a 0xafa73fc4e709ca 0x8a44a842bf9a96 0x22c45887e1028e) (w 0x26941ba8d6692a3 0x265c2c6857b121e 0x63c4eb89b7121a 0x8a452186d3030a)) (q (w 0x22643f48911028e 0x254463e86990d2e 0x31724a8c68b0116 0x11a52eca8914ba) (w 0x373a4a8ce6912a2 0xc142e3891304a2 0x6ec4e1890f1512 0x43c5898b970d9e)))) (q (q (q (w 0x226441689110116 0x38dc4e386990d2e 0x11c4a8814b0a26 0x28b463e49519cd2) (w 0x25464a88e7698bb 0x359e023807d1499 0x89c6e7c1b91571 0x3684157820f0446)) (q (w 0xdfc2c6857b030a 0x34441fb88cd06ea 0x1b4c35589d7136e 0x232434581470da2) (w 0x1f420588c11092 0x359c516869511a2 0x224446380470fc6 0x88e73489511152))) (q (q (w 0x325464f85d31cf9 0x120428c8d7907ee 0x373a113c69511a2 0xabc10781e30356) (w 0x15ec0c28da1055a 0xdd41bf8c9f0b1a 0x2344045822713ce 0x26dc71b8a2d0d2a)) (q (w 0x1b4436986ab13ae 0x52c412810f0286 0x231c44888a90446 0x254446488491182) (w 0x88e73480470d16 0x1f6a113c18519e5 0x35e42c68b510662 0x25461768a4f0cf6))))) (q (q (q (q (w 0x2c8a68ccd190735 0x155c3334d678376 0xcbc65c4dcf8ab6 0x25b433d4e7d8662) (w 0xae415b87c701ee 0x43c56e496d85da 0x22c73e882d1d03 0x94473489c7008e)) (q (w 0x1a6434b891112da 0x3a0e1118e37145a 0x39826f9cdf31405 0x3a162e383310076) (w 0x6ec1288a6f132d 0x31a62e88c6894df 0x2544252893f1af6 0x3a144678a6f043e))) (q (q (w 0x232c345816109fe 0x23444b688a91186 0x38dc51688c70d2a 0x11c741808b0446) (w 0x20920b0c5131cd2 0x22c0b0814b1d02 0x94473488a9008e 0x231c34a88d112da)) (q (w 0x88c71b8a2d1d06 0x37ec5f78c4e82c3 0x88e34585c70b72 0xfd24a8c7db1cb1) (w 0xcc464a496d87f6 0x35ee52b8c9494df 0x15d272cc58d0cf5 0x392734c35d06ae)))) (q (q (q (w 0x39608280fd08d6 0x4b2235c31d0019 0x446c5412d8fb6 0x1a6471b4d8b800e) (w 0xc741908e7a9d03 0x3a0e14d87da9cf7 0x1f1c15e802501c9 0x360c390402581d2)) (q (w 0x1c0088d49001a 0x9245e840e58d16 0x4744474bd18d16 0x3a1e32786789d0b) (w 0x24fc1b985930cf5 0x38743ed8b509d13 0x4fa745c2ed149e 0x41227cc4f901c2))) (q (q (w 0x38741d68b51056a 0x19ec33c864f06e6 0x4161768a4f127e 0x35e433c8e8b142d) (w 0x285e1768a4f127e 0x293c738c7db1ce1 0x39ba745c01105da 0x293c7454e6f82e2)) (q (w 0x3a2e198832f05da 0xe6c5f38a45018d 0x1a2c0be85d317de 0xa8c1994a45949e) (w 0x285c27d85d10d0e 0xea522c2ed148a 0x29cc49a4e8d89b2 0x59c0b2820e9d1f)))))) (q (q (q (q (q (w 0xd3c1a88b029d23 0x3a561908cb89d27 0x2c2a74bce811cb9 0xb945a84b0b8d16) (w 0x1bde37b82ae9d33 0xce270ac6971c29 0x3a246f382c1043e 0x1a2c27d84f713ee)) (q (w 0x243a6f3c8dd1216 0x244c0dd864314fa 0x20b40878a89172e 0x270c3918de71cfa) (w 0x1a5c36786cd1222 0x22c63e8147145a 0x30cc1064de79132 0x270c4eb821f060a))) (q (q (w 0x244436786d3148a 0x940878e15028a 0x317474582ed105a 0x144c6f3808b11ba) (w 0x11c7408e971162 0x1d1c20d4c5d82c2 0x30cc107441b8dbe 0x1bec0dd8a910e8f)) (q (w 0x1d1c1814c338d12 0x30861cf8c208e8f 0x30f26f3c68b0709 0xdf45b24c3d8d16) (w 0xbcc32386789cfb 0x33ce0c78cf29d03 0x3a5e00780130e41 0x20ea54bca970cf5)))) (q (q (q (w 0xb2c6a04e2f9c5e 0x1c7c4954e9b8f6a 0x1c00887309d3b 0xcbc6484e9f801a) (w 0x443974ea18662 0x273a751c00d000e 0x273e47d885311ae 0x38fa044c08906a9)) (q (w 0xd5652786810b9a 0x17e345805f0b6d 0x80612f820118c5 0x18b431780cf12ed) (w 0x18b46fc862e92ef 0x24fc03580a69c7f 0x191c69b40a781f2 0x16343458c2081f3))) (q (q (w 0x1f240eb88609843 0x75e61c864f0cf6 0x1c641798e411929 0xdd439c8b349d4b) (w 0x171c61c89a48e73 0x26c44124ea78b1a 0x38245738c4e9363 0x318c072818517a2)) (q (w 0x1a2c12f81d70582 0xe6c2c68df50aca 0x3920ebc5c715c6 0x83a072c5650642) (w 0x22c6cb871f0b42 0x1bec4c489c1031e 0x233c58289710d12 0x1ec43864bd190ee))))) (q (q (q (q (w 0x18b4157842f0f63 0x3aa6508864304a2 0x38a5e8cbd11199 0x2704071c68b0116) (w 0x25c434486fb1312 0x3aae4668891160a 0x1bec4db897101c5 0x2f42071c7550ea2)) (q (w 0x317444888771d56 0x3aae19088a897a3 0x151438f8e6b0f01 0x22c64f8ea911a6) (w 0x233c51688cd031e 0x26f23c0c8910f3a 0x327c071847d0a32 0x231c44888cd0116))) (q (q (w 0x317443b8bd10f02 0x1466323867681c7 0x1e06345839f175d 0x3924dec42f09a9) (w 0x163475240e5863a 0x2f463458d82975f 0x1ebc38786b103ad 0x2f442a1825f0c42)) (q (w 0x22a20ebcea70c6e 0x3a9c6cf81d701ca 0x2ebc4698bd10aa2 0x38dc516869511a2) (w 0x231c465889101c6 0x162a071cc5d1186 0x100c0c881a9177a 0x1df44b385690776)))) (q (q (q (w 0x15141be8d9718ee 0x278c5828971136e 0x230442485e713a2 0x21dc0458659118e) (w 0x102463b40e598ba 0x2c144db80e511a2 0x317443b88c70116 0x6a6045887681cb)) (q (w 0x233c61987b91151 0x39446981a910ee 0x233c46680e305da 0x10cc39640e598ba) (w 0xed4201819103af 0x1df44b384770776 0xdf42458d9718ee 0x27444f18b05136e))) (q (q (w 0x230442488c90116 0x2c5c619419190ee 0x2b5431688a90c6e 0x1eec4f18477085e) (w 0x122c1be86b313a2 0x231c0c888d30352 0x39446a80e30f3a 0x31744668877119e)) (q (w 0x6460dd8b5281cb 0x24fc744874b1929 0x16d446885cb0b92 0x365c1fb83b10812) (w 0xdf446188cb0d16 0x21dc17688c708de 0x23340d48c5d01c6 0x162e2a78c5d01ca)))))))) (q (q (q (q (q (q (q (w 0x2354466848b168d 0x162e62e88c70b16 0x2c2c64a826f1d31 0x1f8c1fd840911a2) (w 0x2c144db8d1118ee 0x22c46388cd10ee 0x21dc07180e50b16 0xdec23e40e598ba)) (q (w 0x122c042807f08f6 0x2b821bdc9d113c6 0xdee245837b09ba 0x87c36989d7132d) (w 0x940878a45028a 0x21dc17f8e8b104a 0x9a22c5c2ed1186 0xdb427d83c10252))) (q (q (w 0xc840128a171096 0x162c4548a510646 0x230c0b0808b0a26 0x38c51682ed10ee) (w 0x231c072869511a2 0x1ffc076402598ba 0x190c252849d0c5a 0xbb446580251406)) (q (w 0x1a5446880e3145a 0x317446788c701ca 0x73450b40258f3a 0x153c53d805f0eee) (w 0x171c176868b1be6 0x230c46580250a26 0x3174463869511a2 0x9607180e5145a)))) (q (q (q (w 0x2cd4107859f1911 0x15fc0c286fb136e 0x1a24582879f11a2 0x1acc61087811936) (w 0x230c43b868b0aa2 0x16fc3d240e5919e 0x2f9c5d784810afe 0x231c4658a030e32)) (q (w 0x144c04580e51186 0x2de470e8877118e 0x3174071802505da 0x2ebc2a88c2081cb) (w 0x231c072869511a2 0x3960128c5d1186 0x326a0e6c4df1049 0x2de43458777020a))) (q (q (w 0xa5c64a426985da 0xadc62883c514ae 0xbb45bc868b057a 0x20f46bd449d9186) (w 0x12740828573077e 0x144c461868b04d2 0x940b08c5d01ca 0x1744571402581c6)) (q (w 0x3962458d0081c7 0x2a72012c0251ced 0x63c68d410583da 0x9a612f82ae82c3) (w 0x51224ec10f1d3d 0xc64012458b821e 0x24c41a489348b3f 0xcb460183088b93))))) (q (q (q (q (w 0x22ec04581bb04be 0x2e5a3a5c3491146 0xcb441d8781821e 0x1d2c45f8a730116) (w 0x1a5434885c9008e 0x24ea3a5c0251c6e 0x1a443a589370692 0x1d2e71b80250d2a)) (q (w 0xcb4416810f0611 0x244c12f81bb0116 0x1d2c48788991162 0x9418c8047004a) (w 0x1d2e1db8c3a8613 0x38fa3d2c97d1a15 0xc9c6a447b9864e 0xc9c6a047ff8656))) (q (q (w 0x29161a48a178656 0x291451586430f71 0x29cc3c047b98ffe 0x11c04588bf1076) (w 0x38dc34887b8948b 0x9418c8309004a 0x1ee63ed844c8613 0x29ce45d81bb1261)) (q (w 0x9453dc32710b1 0x43c41843098612 0x94415c80e71ce2 0x2c2e0c183070606) (w 0x2c2c38d89d71ca9 0xcb46bb8c910376 0xd2c10f832b064e 0x43c588471b85d2)))) (q (q (q (w 0x24d43f888350916 0x2c2e49a86911172 0x2c5e0c180111ce1 0x2c2c71b86911489) (w 0x11c38d81570692 0x29161848025065a 0x22ec5398c03172d 0x29140458e370d2a)) (q (w 0x29160238025065a 0x1b3c4e181bb0e8d 0x22ea3a3c6d313ae 0x167c5224b0b98b6) (w 0x5342b8882c948b 0x1fa404587470ae3 0x1d1e174834b02ae 0x2b9238dc1570e35))) (q (q (w 0xcb437a882d1386 0x1c6c3f4807d132e 0x22c40dd8747043e 0x11c184890f004a) (w 0x17a184c59f148a 0x9418485c70ffe 0x43c6f2872a8b3f 0x440068a2b1c7e)) (q (w 0xd5434080071d3e 0x1ffc648805f0ac2 0xd2c0f982450306 0x9160128327065a) (w 0x1b3a1aac98b1afd 0x91412746f59bd6 0x916012859f0612 0x1a040088e3f1919)))))) (q (q (q (q (q (w 0xcac3ff805f0ac2 0x399449b471b864e 0x51436789c31512 0x28ac45d88a31806) (w 0xcac1938e370d2a 0x914045814d0612 0x1d1e2cf8025008e 0xd1c11181b1060d)) (q (w 0x15fc2f94a459162 0x16e448685bf1976 0x6c40c2818f06ea 0x82c1068b910762) (w 0x244449e8c7f1752 0x270c35689d7148a 0x15c408786cf0da6 0x2264458882d0fd2))) (q (q (w 0x5340ab808b0e8e 0x11c184868b048a 0x158424e420b804a 0x32443da805f1bca) (w 0xcac19687ff0e36 0x167c51582ef0612 0xc64012820b05ea 0x348c54e420b804a)) (q (w 0x9166a4868b187a 0x1ffc02f8561162d 0x5b202fc32b064e 0xae415b87c701ce) (w 0x1f8408787d6893b 0x82c174805e8ae3 0x2d4202fc0250612 0x15845b685b70616)))) (q (q (q (w 0x35240c1836b0abe 0x1a2c1898315162e 0x82c174830900be 0x15146754025804a) (w 0x82e24684b280bf 0x1ee2184c32f1929 0x2152259c0111a92 0x167e008800d000e)) (q (w 0x24aa38dc91f1d45 0x47445f474786fa 0x23f42cf47b9920e 0x1f1e14e8a6e8b3f) (w 0x362a49ec2e70519 0x7c45fc4a458fda 0x1454678454d8a9a 0xe601c80f095cb))) (q (q (w 0x21d25a9c48d1021 0x3b25d7c14515b2 0x13643324bd1974a 0x12b2332c48d15c2) (w 0x1e43b644ad88ba 0x17642e38d3297f3 0x30ce0138abe9843 0x24da5eec32917b9)) (q (w 0x102c3fa4c3b8812 0x316e14b8284987b 0x353262ec6fd0e35 0x32260068183000e) (w 0x22ba646c58112e9 0x10542564cb19962 0x2b845a787bb081e 0x12b62c086b31a02))))) (q (q (q (q (w 0x32ee4118111115d 0x218256bc0e715ad 0x1e8463c4d118b7e 0x2d4469480c68f43) (w 0x1b4c4db8c769a47 0x34ce0878b289a53 0x20aa6a6c8bf1076 0x1cda6bdcb1312ae)) (q (w 0x20c474f4d838a8a 0x379624688149b17 0x2726f5c48d1005 0x7fc54d40218042) (w 0x15362ef854c813b 0x26a254dc3231d41 0x176c70b49a98bc6 0x36fe34b8dbe9be7))) (q (q (w 0x332267ec36119f9 0x1a3c2f84cc98bc6 0x332e3458cca8be3 0x2f12523cd2b148d) (w 0x59c36e4bc588c2 0x37761b48ddc8dbb 0x2b6a2e1c5590b85 0x52c6de4adb82d2)) (q (w 0x2f8e2ac8be29b7b 0x26120b4c1691571 0x14446ea49858d32 0x29e00780a69573) (w 0x125a67ec36b19f9 0x17846ab44978d22 0x2d363248b4c9aaf 0x37c26eac3611bb9)))) (q (q (q (w 0x3dc0534ddd9a56 0x3de2058c76814f 0x113c231836d1845 0x7c454e4c239942) (w 0x16ae2d5879c83e3 0x3b26f8c08b1451 0x43c5c84e1789e6 0x39961ad862c9c7f)) (q (w 0x6ec539822d0fe1 0x14fc3a984aa9cd7 0x1d4e1e388608957 0x39c618a83131a81) (w 0x39de29e87c9181d 0x14ec744c49b1821 0x3a661be88fe9d17 0x27fa74fc47d1856))) (q (q (w 0x103463b49ff89e6 0x3a9624989749d47 0x34008816d1935 0x3524753c183000e) (w 0x3ab624988129d53 0x3abe419811311fd 0x2782758c4f30a79 0x385e2b183711c2e)) (q (w 0x3ace34685e3008d 0x5c275ac11113d5 0x178c2cd4eb784ee 0x122c4584eb98336) (w 0x3af624988109d77 0x11a75fcc030285 0x317465c4ec19956 0x1f546f487f898bb))))))) (q (q (q (q (q (q (w 0x300c5944de98926 0x178c51b8cc89d87 0x370c0234ec58336 0x16da764cc7d1d8f) (w 0x2acc1a64ecb8bc2 0xd3602382410bba 0x3b3645b8b131065 0x50220cc4190dd5)) (q (w 0x13c36e41418222 0x104e2098418809f 0x1d5c1828b9d0891 0x43c18244198e2a) (w 0x1c5603c899c8dbb 0x8523abc5451cf9 0xc9c62e4b9d99a2 0x39fa62ec32b19e2))) (q (q (w 0x69c16f84150e0a 0x147c31d89450ad6 0x258c2c08c8d12de 0x363465c85451b9e) (w 0x363c6bb871b1a82 0x256c4c4876f1b16 0xa9419389d1153e 0x32e216fc32b066a)) (q (w 0x20ea31dcd410916 0x18ea382c8bf1626 0x3bc0a682df064e 0x324216fc32b18ba) (w 0x25161938d8b1626 0x1abc19582df02aa 0x324a16fc3191312 0x398c4858347064e)))) (q (q (q (w 0xb7c1958e370bc2 0x1c1216fcc5d02ae 0x33464c486af0916 0x33444588b131059) (w 0x2442668c9890d5e 0xb7a73ec9390916 0xc6462e814d19a2 0xb7e75a8d5a829b)) (q (w 0xcac4c486af1289 0x5360a6831902aa 0x2d3c1be86370c99 0xcb4326cd4d1d9a) (w 0x26243a186af0f3a 0x1abc0a88ebe928b 0x24444b789891c8a 0x3aec45f4151928a))) (q (q (w 0x544195863a928b 0x19320a8c79d1c1e 0x3b0c4c486af0e86 0x32ac0a881550f3a) (w 0x193618c8e37029a 0x19344b98de91a99 0x5440aa815b02ba 0x38dc18c814d1956)) (q (w 0xd2c11f8e62829b 0x36346a08c8d0582 0x38dc1958cb90e36 0xc9c31d814d064e) (w 0x33bc2cf41518656 0x14f46c584d909e6 0x1d7c5b483fb065a 0x32446c789890d66))))) (q (q (q (q (w 0xb04737464d8b02 0x1c0068011191a 0x35240c1864d1c2e 0x25ea326c32b064e) (w 0xfec174834b043e 0x1204249853f1ae6 0x36342c081510c9a 0xc9c195871b1a82)) (q (w 0x241a0a6c319029a 0x1ec3fb415189be 0x536764814c8c9b 0x5360a68d051c6d) (w 0x18c24b9c08d1b65 0xc84235446d88da 0x2d3e24586fc88d7 0x3f25b4ce15008d))) (q (q (w 0x365a07ec0dd0296 0x317626c84d30762 0x33462f081d51b61 0x33be0e982770621) (w 0x13420e6c1cd1189 0x20744624d4d89fe 0xcbc38d4d5b919e 0x261e57089870662)) (q (w 0x261c268842f16b5 0x26243a18ae109b2 0x2d3c49585151cfa 0x385449c498795e6) (w 0x24e46e4888c969f 0x36c64c3814d11aa 0x11aa5bdc4df16f5 0x37264c38db3924e)))) (q (q (q (w 0x24e45bd83231075 0xb84143801096f7 0xcf411882330cca 0x241c18881c712aa) (w 0xa94359872316f6 0x53446a8939124e 0x261c6e4876504ee 0x1abc4ac42e19b62)) (q (w 0x261c17089890ccb 0x13640d184d285c3 0x1dac4e082e1163e 0x24e449786b31312) (w 0x13fc41d42e1930e 0x261e13d8bda92b3 0xb824b9c5e112e5 0x20c423542e195e6))) (q (q (w 0x2dee1918e4309be 0x2dee5bd88fd08d5 0x390a5e3c08d178d 0x21b25dcc5151772) (w 0x382a436cbb904ee 0xc8c4364bb98876 0x21b61708b6316f6 0xc442de835902e1)) (q (w 0x21b25bdccef03a6 0x11f2436c2e11b86 0x264a5edcc2b1a8a 0xe34565437b86f6) (w 0x11f423d886b0706 0x373c615892d1856 0x34043a1895b09ba 0x10c4c489d115c2)))))) (q (q (q (q (q (w 0xedc6ca43838916 0x351645c837d19df 0x35140c8886306f5 0x1e74005844d04a2) (w 0x27444ad8dcf0d5e 0x11c24589891382 0x2fd408f872c8323 0x11341288b3b15fa)) (q (w 0x239445b89290376 0x10c005819110be 0x373c4c487430f3a 0x137426d89d112b6) (w 0xe0c023848b15c2 0x6461708dc310da 0x32c401d83310019 0x22d428a8ae109b2))) (q (q (w 0xdee1708515128a 0xdec1c1ce25008d 0x26921bdc86d0322 0x13641fd8a7d15ee) (w 0x27445708d0112b6 0x644655837a889b 0x2eac1c682648323 0x1d0c21d8c2d0c4a)) (q (w 0x13744e88a5b1312 0xa9428f852309b6 0x22ac45986b30ed6 0x22dc45c85450166) (w 0x22f44238515128a 0x99643681910706 0x211c13d87cd0c69 0x11c4c48e290f3a)))) (q (q (q (w 0x646436819104ca 0x3084132c1ef0e0d 0xb84245844c86f7 0x370c17041918322) (w 0x1d0c74f41918322 0xe0e24589051312 0xe0a2e5c5cb1899 0x88413343838322)) (q (w 0x2a4418382d305b2 0x24040dd887112aa 0x23ec34486b1089a 0x3b1c2458615115e) (w 0x53417088c5054a 0x64643681910706 0x233a133cb63119d 0x1a146e543839b06))) (q (q (w 0x23341c188d2889b 0x1f3626c8e428707 0x122c268842f1769 0x30aa0c8c7cd0322) (w 0x2bcc0c847cd8e86 0x21b62178aee8323 0x2334454805f11a5 0xa74199405f919e)) (q (w 0x2bce0658d3091cb 0x361257bc545186d 0x14c27c80ad007e 0x3c5e38069011a) (w 0x10fc0eb40ad8486 0x13e61e5803283af 0x2ed61b385cd0f9d 0x33ea5e3c1d10621))))) (q (q (q (q (w 0xdb460f4c2d8902 0x31361238a9c983f 0x2bba37fc18f0dfd 0x2e82658c36d088a) (w 0x35c0794ba1846a 0x247c477837281af 0xd6c0098c5299f7 0x15842da4d0186ba)) (q (w 0x171c6874d318aba 0x360e53888909a8b 0x1f9a68ecd1d0c1d 0x2d146c2ca4d00f6) (w 0x36c608e84b89b2b 0x30ba56cc95715b2 0x63c4f84c2f8226 0x3726124859e93e3))) (q (q (w 0x2aba672cce5121d 0x10244814aaf9b4a 0xc941948d489b97 0x27b621289ec9bd3) (w 0x382e48386931189 0x288e5118da911a1 0x36a66c1898d1121 0x2fba6f9c2431be5)) (q (w 0x2fba712c68b0486 0x2fea714c5c70bb2 0x1a644684bfb86ce 0x6ec5874e378d2a) (w 0x24d43478930961f 0x32e43488d409c87 0x3a3c348890e9cc7 0x3a7e17f80470376)))) (q (q (q (w 0x3ad6347840d0fed 0x247a761c69118f9 0x38dc28f4ec9966e 0x106608984189d9f) (w 0x22e44118ab10fc1 0x12e45a187609563 0x118e231846c9687 0x2af20cec19d1759)) (q (w 0x63c451446d8596 0x2cdc4634abd9256 0x8ac72a4b3791a2 0x3b4603d87e0975b) (w 0x233a5cdcb9b1175 0x12da769c8250f96 0x35823e2c3b70f8a 0x1a2c6b14d61804e))) (q (q (w 0x1a541a489369ac7 0x3b5e40f8aa49dab 0x7dc33a86511b1d 0x127c6ea8c750b26) (w 0xa746c74ed99246 0x174c1b9864f0cf2 0x3b6e47989230ba2 0x1a1c0f982a31b1d)) (q (w 0x23cc4e98edb0c1e 0x3b644e98ed71246 0x1a1a76bc8f31246 0x11a76cc64f1db6) (w 0x1d403e8edb8432 0x193c2d786869dbb 0x2aec24c842313a6 0x16be76b88f31246))))))))) (q (q (q (q (q (q (q (q (w 0x30fc3b884231c01 0x164c5934ed78d16 0x3b5c4e98533164f 0x3b5e49188f30b5e) (w 0x17fc67181f31b1d 0x375c3094edf8b5e 0x3b6266fcabb19be 0x2a926ebc3690932)) (q (w 0x375c66e8cdf18d2 0x16bc3458ed71dbe 0x39922d7c92311e6 0x17441b98dd786ba) (w 0x39964f08b590c86 0x11a76bc7a50ea9 0x36444474ed98482 0xd742ae8aba9b23))) (q (q (w 0x1bde0c786f69dbf 0x3992770c49f1cc9 0x12ca771c6431366 0x164c0fb86750c8e) (w 0x37566d28dd518ea 0x289e6858a271b2d 0x1dee1be877b07f1 0x38f2770cee11dc5)) (q (w 0xa744a84e3d80ea 0xdc45ac85d31dc7 0x3b8424c86450cf2 0x22c0c286a08c8b) (w 0x25c463b856d00ea 0x15b61be83fb136e 0x2e12322c6450b5d 0x279423f46a1953e)))) (q (q (q (w 0x274c5528dd4970b 0x3b42ae8cbd1dbe 0x375c280850509e6 0x2bc444f4dd58c86) (w 0x22e43e588229dbf 0x37543224ee1915e 0x276454a4ee58b5e 0x3ba60dd8aec9dcf)) (q (w 0x3b7a775c37d1451 0x3b7e44f88b704be 0x3bb645b8aed1065 0x3bbe20e86031a1d) (w 0x3bc6183871d0891 0x3bba779c2f11925 0x183c1cd860d0a9e 0x50c4ab8d889ddf))) (q (q (w 0x24b46a78a549b13 0x3a8a6a7c7f5126e 0xa7c17b4ea380f6 0x38e20e80e29deb) (w 0xb0410f8cc9008d 0x332619f8d99067a 0x33de1738cf70cf1 0x85464d81cb0aa1)) (q (w 0x3bde2f1823b033a 0x1e7c29083d90be9 0x2f5a207c40f0ed6 0x263c0a345f58bba) (w 0x2c075498f80f2 0x30f44894bd78006 0x115405e872c987b 0x117c05a872c9df3))))) (q (q (q (q (w 0x117e2ed8afa816b 0x2dc2396c5d31885 0x7dc22f4afb8c9e 0xbbc6c74c4395c6) (w 0x2b6c15642ef8696 0x3bf634286129df7 0x218277fcadb0419 0x3ec0584f0187c6)) (q (w 0x282207dc06f027e 0x2826204822b0d2e 0xb6c781c69310e1 0x150658485409e0b) (w 0x3b5449d4f0782b2 0x27a423d4ed58d22 0x3c2e61588c49e13 0x3c363128b3f0979))) (q (q (w 0x3c3e63b89f31791 0x327c788c19b0af9 0x250c4684f1386ea 0x3c5e09385129e2b) (w 0x3c6671b8d371459 0x3bbe288868b1ddd 0xa7454289490cf1 0x43c5444f1b8546)) (q (w 0x151431087af0d62 0x234c111825f119e 0x18dc327864319ce 0x38dc46188cb145a) (w 0x373410a4f1d918e 0xbdc01285f51b9b 0x3c7434389490cf2 0x232c4618f1b054a)))) (q (q (q (w 0x22a434581f303de 0x38dc72088cd0642 0xcc44128a2d118e 0xbb428e88049e3b) (w 0x27dc4a488c50cf2 0xfec46188cb0d0e 0x38dc34581f317de 0xcc44128a2d118e)) (q (w 0x31da28ecf1d1122 0x15142b5877f1382 0x88c0c28edd119e 0x339c46980c70fc6) (w 0x147432786430ce2 0x23342bf8f1d1122 0x7cc1908e410c1a 0x231c71b868b03de))) (q (q (w 0x232c4618f1b07f6 0x9425340c7945a 0x3c6c0638c948447 0x31e46188cb145a) (w 0x325454289f70a25 0x38dc0638c750e5a 0x1a2c46588c3118e 0x10ec63740c7945a)) (q (w 0x1cfc224451d885e 0x23e414b84d90a3a 0x19e42408699105a 0x142c4e38cb9053a) (w 0x1a1c72e872d13ee 0x1a2c63a88dd1216 0x31c34c86971222 0x7cc65c4449945a)))))) (q (q (q (q (q (w 0x1a2c30784490ca2 0x1a6434b8911145a 0x38fc4e34449818e 0xcc4190837d105a) (w 0x2444516858d121a 0x1fa422483fb0d2e 0x1a2c31f80c70d32 0x31c34c86971222)) (q (w 0x109c2108bde8a3b 0x242c78d8a2c8c7f 0x1124063869911ba 0x193c673851c8eff) (w 0x1a5c48888dd1216 0x1dfc51684491972 0x144a224c0c70d32 0x112434381f3089a))) (q (q (w 0x2374488877f1972 0x31c34c86971216 0xa7433c40c78d16 0x271c64089e68893) (w 0x243418e837d065e 0x1124240829d1a6e 0x28b434b89111b3e 0x24442e98cb9118e)) (q (w 0x147606388c70d2e 0x30ac2a18bff11a5 0x1d6c54089e30b46 0x43c58a477f8eba) (w 0xcbc4548825193e 0x3c6449f8805063a 0x28b46cf829d0cf2 0x38dc46185d10ac2)))) (q (q (q (w 0x2c5628e8699018e 0x1a2c1ba8575193d 0x174c58a8c9498df 0x31c28e8e370d32) (w 0x150c2d188ce818f 0x3b457483b90b7e 0xdfc1bb8b590c86 0x11f421788d3193e)) (q (w 0x1e2c4f1847b1856 0x212446486cf0da2 0x14760638511118a 0x26c608e81111361) (w 0x234c58ac43b0979 0xa5c4d886310efe 0xdcc64a846908c2 0x16fc2e885d3076e))) (q (q (w 0x1a2c6fd860f119e 0x144446288c31196 0x1dfe063852b0902 0x1814542872d1929) (w 0x14ac292868b0efe 0x2092295c3ab018e 0x325428e832f0f86 0x2a9424c86870baa)) (q (w 0x14942958a230cde 0x231446188cb0902 0x1122295c0c70a22 0x7ec64a44498ca2) (w 0x1dfe511852b0892 0x2c60f981f90161 0x44464f84c30fc6 0x149c4128591075a))))) (q (q (q (q (w 0x232c28489d30a52 0x31c28888c51186 0x288c2248c9511a2 0x335c25e41f98a56) (w 0x21da640c8c51ab6 0x233c23f81bb1e26 0x187c44885430b6e 0x278c52d8a89060e)) (q (w 0x32043b0875b0d62 0x18dc46988a90876 0x2d6419081ef1362 0x112464a81f90d0e) (w 0x23143458a230efe 0x7e629580c70a22 0x1b3c3adca191901 0x192446986270876))) (q (q (w 0x1cb42148abb0fc6 0x1a1c54289b1192a 0x231446188cb0d16 0x343a3bfc0c70a22) (w 0x189c76986d10d42 0x2094088868b00f6 0x1a860638511118a 0x3b4c4ce8b751605)) (q (w 0x231441281110d16 0x11c063808b0a22 0x87c35087e31c4a 0x163c5f788cd193e) (w 0x136428489d30a0a 0x232c063868b0efe 0x1a860fc857f1186 0x3b44b8817511a5)))) (q (q (q (w 0x233464f879d0eba 0x19fc412858f161a 0x1364284850113a6 0x144446288c31196) (w 0x171c467857f018e 0x279a0bac1f90d42 0x1f8c78388050926 0x230c4658b0300f6)) (q (w 0x10bc57f8d5a8ebb 0xa8418e84731152 0x327c2c783730caa 0x174446188cb0eba) (w 0x23142e388cf076e 0x235430180c70a22 0x174c64a81750892 0x26c429581f90d42))) (q (q (w 0x5d60638511118a 0x1ebc0fcc97d0f85 0xa8633a86370c3e 0x149455286731881) (w 0x232c30a85510542 0x150c28888c51186 0xa86063817518de 0x19d46ad84810e7d)) (q (w 0xa84469864312c2 0x327c1ba81750a22 0x128c17b42a1818e 0x18c433a82950562) (w 0x10bc21d88d30c86 0xdd464f857b0542 0x31c28888c50d16 0x12044f342a182ea))))))) (q (q (q (q (q (q (w 0x11fc3ad874c88e7 0x190c64a88d30876 0xa8423986750ca2 0x31c28888c50d16) (w 0x1dfa150c82502ea 0x31c345860b0a4e 0xa7464a447382ea 0xa8451184730ba6)) (q (w 0x11fc50d8d5a8543 0x234c2a8843b18de 0x5d40638511118a 0x15ee3c785a28a57) (w 0x2ffc21785431ab6 0xa5c295864b0c62 0x174c4678c95076e 0x231423985bf0b8e))) (q (q (w 0x1f0a295c0c70a22 0x120429284990a3a 0xa842958a230cf6 0x31c28888c5104a) (w 0x194453742a182ea 0xa840ba87c70cee 0x11cc2e9830882eb 0x26c415081751446)) (q (w 0x5d60638511118a 0xa860ba86970e35 0x19d402386051925 0x35dc55283b71506) (w 0x35042df868b0306 0x1a1c648859f023a 0x27842888a7d0dda 0x31c0ba86930542)))) (q (q (q (w 0x11ce288859e8613 0x182c3da8671162d 0x60c08e8abb14ba 0x191432784731536) (w 0xcc428489e10d16 0xc246a086810c6e 0x1a4c19183310542 0xcbc063850902ea)) (q (w 0x12f40fc87608543 0x192c49d843b0613 0x2b2a239c3b70222 0x286418384bd037e) (w 0xdfc1bb84e31386 0x189c5818baf0d9e 0x14761db811100f6 0x10ec2a1862d1275))) (q (q (w 0x1e2c25e85a3085e 0x11cc3e186cf1432 0x2a142df8e5f076e 0x2dcc49a44738222) (w 0x2bb442e8b010362 0x1364342831d117e 0x1444483868b08e6 0x1cb4259897888e7)) (q (w 0x144434589d30a4e 0x18163968d408a57 0x19242a18beb1275 0x14ac34386371a1e) (w 0x2aec20e8511120e 0x249c47b868b0c0a 0xfd41db89348a57 0x1b4c53389b70a56))))) (q (q (q (q (w 0x1fdc03d86270d9e 0x1a2c30283fb0852 0x3502295c511120e 0x11cc295860583f6) (w 0x144441d89070222 0xc22239c6970d26 0x1122184c43b076e 0x23642cf852b954a)) (q (w 0x14ac6bb46458a22 0x171c322830911d6 0x3b942b081fb0ba2 0x31c0ba82a108e6) (w 0xcce09683328613 0xcca295c9e1150a 0x14ac2928da50892 0x147400a43338a22))) (q (q (w 0x238446c88ad11d6 0x240078013109a 0x3bbc343864f06e6 0x149c214841d0846) (w 0x5fc396832103e6 0x1854288868b0666 0x5d415084731dca 0x444322451d818e)) (q (w 0x15840fd85d10612 0x5d415084730a3a 0x2f0c4194309818e 0x112414e84811a6e) (w 0x171c3408d8b106a 0x311a28ec5bf03f6 0x208c41987d71afa 0xc8472083fb0852)))) (q (q (q (w 0x20ac28e83330e5a 0x3b94288868b0612 0x31c0ba82a108e6 0xcce224871a8613) (w 0x10bc2a1862d126d 0x278c25e85a31856 0x1b441db8a190f16 0x17343e189310d9e)) (q (w 0x7ec1998481154a 0x23bc48f85111206 0x175438d43338b7e 0xe8c1ce80aa88e7) (w 0x189c2ba80750fe6 0x24ac4be8591028a 0x2a3c25e85450ec2 0x7f44988551076e))) (q (q (w 0x33ec38d85cf03ee 0x190c49b843b08e6 0xccc31b86510c9e 0x1444481868b0b7e) (w 0xedc52b89308157 0x24c20fec4bd0762 0xec41db85430b6a 0x286453384bd0c3e)) (q (w 0xccc36781428667 0x18dc32189370876 0xce404b8b908667 0x1c8c1be87f3026e) (w 0x1b3449580b10d92 0x16441d682c10d9e 0x19d433c81430e36 0x14a429389d30892)))))) (q (q (q (q (q (w 0xccc34384d90a4a 0x240c48f88ef0156 0xc2473c88371446 0x31c288868b0542) (w 0x50a04bc1750d2e 0x26d42e240ab9cb6 0x31e10680468163 0x34fa0bac0970d19)) (q (w 0x3334150c00d000e 0x325434c8cb88613 0x244434b88c68667 0xaa4448439d9c6e) (w 0x230446688cf11a6 0xaa444c43a39192 0x236c486890f1226 0x1a641d143ad9212))) (q (q (w 0x5fc19943a3875a 0x1a6446143ad8302 0xc84199447391ba 0x22fc34988a88a3b) (w 0x234c349893a8a4b 0x10ec0898ef08a4f 0x14a634c8913105a 0x14ae48686991199)) (q (w 0x175649b869711a5 0x240a322c43b1345 0x38dc32286970876 0x195614e8a9c8c8b) (w 0xbcc54e46718cf2 0x14a461788248d43 0x243c34c88ce8a53 0x151434c89128e7f)))) (q (q (q (w 0x6ec29585a500be 0x224202fc9c70e7e 0xcca3adc8990d32 0x32523aeca850e5a) (w 0x22ea3bfc71b0d2e 0x2ba45a6478f84be 0xe74217843b0baa 0x213614e877e8f8f)) (q (w 0x1a6446948db94ae 0x127c1ce48e19226 0x1a4c46749619446 0x1a4c64a499d926a) (w 0x1a4c42549b59a82 0x25c3e94a6f8eca 0x27964f2847a9507 0xe8e1d182e70665))) (q (q (w 0x1a5c46588c306e5 0x1a5c4544aff99f6 0x1a5c4124b019176 0x1a5c4814b73906e) (w 0x1a5c4024b75918a 0x36b417b4bff902a 0x17543218a0304e6 0x286425c842f0c8a)) (q (w 0x288c26c81430d9e 0xe843a842f796ea 0xdf45e18bc90b7e 0x98c78643a18a8a) (w 0x6dc05842638882 0x1a6446440b1837e 0x47c13144419212 0x98e34c8824823f))))) (q (q (q (q (w 0x5941a9843f1779 0x11dc39980830036 0x278c54f89970412 0x17c3c9878d0df6) (w 0x179c51686590376 0x151417f8441073a 0x14ac1be873f11c2 0x23843218bd080bf)) (q (w 0x28b424089c91786 0x190c33f8c268413 0x284414a83328883 0xb041d1878d945a) (w 0x179c51686590cee 0x11c65e85d90bb6 0xe8e4e3839d0bba 0xe742ec8685184d))) (q (q (w 0x1eb43ad4997812e 0x10bc23b87550e1e 0x28443168b1d04a2 0x19dc1d182c1132e) (w 0x120404b85d30882 0x177465e85d9145a 0xe742ed852b06fa 0x265e0f983a28f5b)) (q (w 0x399c4e3805f0c86 0x8243d68613043e 0xd9c1b4838b0756 0x14ac65e8a2d0902) (w 0x11c2ec873f0bb6 0x17e1ce81750bba 0x1a1c65185f90745 0x11cc1d6839d13ee)))) (q (q (q (w 0x176c2958cbd0412 0xe8e1ce85d90e7e 0x1ea41288b510eb5 0x190c33988e11b02) (w 0x28b44e383a30c6e 0x176439f85db0a56 0xe740ba85dd008e 0x14a202fce6700be)) (q (w 0x27240dd83b71cae 0x136428684fb138e 0xeac3438e6706e6 0xeb451686130cde) (w 0x176439f8cbd08e6 0x2b241ce85dd008e 0x17e0ba805f0b7e 0xe742ff8e67132d))) (q (q (w 0x63c12f87a68747 0x14a4691875a8a53 0x87c02389c70376 0x14a629588e10a8a) (w 0x1f473a86990fd1 0x19cc28e85288bf3 0x18dc51686510c86 0x176439f805f0746)) (q (w 0x5d41ce85db0bba 0xe74300817480bf 0x3c3c4e4417580be 0x2d6431f852b11c2) (w 0xeb41ce8a2d0736 0x14aa1d1c3fb08e6 0x150c104851d9726 0xfd439e878b0b46)))))))) (q (q (q (q (q (q (q (w 0x1cfc1fd89c9076e 0x17ec2df8421183a 0x25240ba8a2d0746 0xe7424083ad08e6) (w 0x118460e8aef00be 0xe7404b8ce70842 0xeb4239805f1292 0x187c64587ae8413)) (q (w 0x10bc08486370a8a 0x13345ea86870e7e 0x313c1d68097145e 0x3994470842b07c6) (w 0xe8e516839d195a 0x6ec1fa87910b51 0xdec39f8545076e 0x14a60ff839d138e))) (q (q (w 0x6c41288c170621 0x1e2c53385a90c42 0xfd43a2873d12fa 0x32cc39f8545076e) (w 0x14a434386370cde 0x14ac2a783a31392 0x39941f188e10736 0x5d41048cad0856)) (q (w 0x25241fd839d145a 0x17c1d283ad08e6 0x17ec5e1851c82eb 0x272439f84810b7e) (w 0x25242108c1d15de 0x11a431688e1012e 0x17c2398ce708c2 0x2b2451683ad073a)))) (q (q (q (w 0x11cc1d6805f19ce 0x2a0c3ce4209873a 0x8262108c1d0412 0x17c1ce81750bf2) (w 0x8220bac3ad08e6 0xe7402f83ad08e6 0x8f467183328413 0xe8e1ce8a2d0c12)) (q (w 0xf8c1d18c690c19 0x11c2ee82090856 0x17c4a483a502ea 0x28b41ce83ad08e6) (w 0x23ac552899c80bf 0x16bc293417580be 0x24bc4738aa48413 0xe8e02f88cd0d26))) (q (q (w 0x24007801314dd 0x108604b8dc2874b 0x180c5e1839f0745 0x30740ba87710b7e) (w 0x2fa4240805f083a 0x30742a88aef1c16 0x25c1b883650932 0x17c104841d0a62)) (q (w 0xe944938c10873f 0x176c734442b812e 0x276c46c451d8b1a 0x1f428e83a31e1e) (w 0x240078013002a 0x10a41fd84811576 0x10ac20e8421008e 0x179c2118a250d26))))) (q (q (q (q (w 0x17c2988537012e 0x54230839e802b 0x17c29889e10412 0xe943b8868c802b) (w 0x278400a86151dca 0x5602f80970a62 0x25c5d28cbd0d19 0x174c18e89b4873f)) (q (w 0x12f408e852517d2 0x5d41db874d1432 0x382c1cf82090876 0xdc41b28c1d15de) (w 0x25c233836d08c2 0xe8a210c05f0932 0x10845e4842b8fa6 0x382c1cf82090902))) (q (q (w 0x11841b28c1d15de 0x17c24c809708ce 0xc1a1b8c36d06e2 0xf5c6c1430783ce) (w 0xf5e2798c26873f 0x28645f484d9096d 0x2f0c21d874d0b7e 0xf5c70583b71792)) (q (w 0x17c24080970746 0x5fc4da43a3933a 0x141461244218302 0x15442ed888888cf) (w 0x10842338c1d0746 0x17c1048371074a 0x15bc1038c368747 0x17744b88a81008e)))) (q (q (q (w 0xe841be85450ea2 0x3a5c1db8bc90dae 0x5d4004851d11b2 0x82400a8481154a) (w 0x2f221d0c05f0746 0x10ec48b84b71436 0x23f457184d9076e 0xe842b089e11236)) (q (w 0x54240809707ae 0x17c1d1820906e2 0x12041be8df08743 0x5440f85dd008e) (w 0xe8402f85050746 0x19bc66f81f31b1a 0x14142e886ed150a 0xe841b7836301c6))) (q (q (w 0xe8602f83a306e2 0x157c33789d314f9 0x171c4d285d91322 0xe8c24f80150742) (w 0x15942cc43a180be 0x17c1d086151dca 0x1a4c46643a38756 0x1cb44da4525925e)) (q (w 0x541d185250bb6 0x2a1402f86151dca 0x7cc4da43a38742 0x5454283a30c26) (w 0x17c1d086151dca 0x28a41be842a8747 0x3b942108481012e 0x22c02f83a10c2a)))))) (q (q (q (q (q (w 0x370c02383a30ba2 0x26dc6cb43a3812e 0x11c23e83b70ea2 0x3b433f860b0bba) (w 0x2a0c3ce852506fa 0x30341d58e0b02ea 0xe8c4e984f30a0a 0x185477283a50842)) (q (w 0x120400a83710742 0x354472b401580be 0x545118499012e 0x5d6257859d00be) (w 0x1f0c4ab8a9b16e5 0x1a5c4954371802a 0x1d544be83708743 0x175421d848108f6))) (q (q (w 0x23320bac01502ea 0x3b5c23d43718742 0x5d402384810876 0x168c3d287928743) (w 0x2d6472b85bf0a86 0x2bfc28283a10baa 0x544b08a230932 0x11c1db84af00be)) (q (w 0x2efc23b417582ea 0x4243a7847a8743 0xf7c5f884d3085e 0x15146aa83708747) (w 0x299c685861f008e 0x1d543a68a7512fa 0x10bc227847b000a 0x16745ac85510baa)))) (q (q (q (w 0xe8c343866f0c6e 0x5d45ba80970902 0x258424c8aff0a0a 0x10ae00a8a2300be) (w 0x1bac19b80d71109 0x61421980471b42 0x15d42bc847b0bc6 0x1b441b886c313c6)) (q (w 0x2dcc1ba837d06ee 0x42409c89e70286 0x39dc337842b15a6 0x2d6434385d50aa2) (w 0x219c476891d0746 0x2ffc24080970d2e 0x14141e5836f0946 0x2584511849915fe))) (q (q (w 0x5d45ba859d00be 0x6f46ff40d7802a 0x4e62f18185008e 0x15d42bc89d70d4e) (w 0xddc64f86d30e6a 0x279c0a1837506fe 0x212446483cb0902 0x16742a880d71182)) (q (w 0x25c60f86870cde 0x2bfc282817516ea 0x10cc21f89610932 0x5402f8a230baa) (w 0x2b4c084814313ca 0x25c4b08aff0902 0x288c0ba8b750932 0x11a19bc05f002a))))) (q (q (q (q (w 0x299c68583831aaa 0x1d443a6897d1502 0x1544240847b0eaa 0x25c60f86870cde) (w 0x258424c8aff0a0a 0x29d400a8a2300be 0x10bc265844f000a 0x141404b8c0f066e)) (q (w 0x2584511849915fe 0x5d45ba859d00be 0x2d6206bc01501ae 0x5d45ba80d70746) (w 0x2bfc2828481012e 0x544b08a230932 0x22c76040d780be 0x2df45ba876d02eb))) (q (q (w 0x24c42e68b590baa 0x141424080970d2e 0x2584511849915fe 0xcde00a80d700be) (w 0x2df446289b10155 0x233c2e68b590baa 0x2bfc28280d7066e 0x5451189610932)) (q (w 0x14ea00ac48100be 0x1d5202fc50902a6 0x279a055cc2b03f2 0x35e5118591193e) (w 0x2abc5ae8b6b160d 0x190c06b89d30f9e 0x44405585d51442 0x5404b805f16e6)))) (q (q (q (w 0x230c465839d1446 0x11ec1dc83f48157 0xdfc1bb89e3136e 0x51c59086d10da6) (w 0x1f8c20680d780f6 0x234442488c90156 0x150c2b483708157 0xfdc72b85eb16d6)) (q (w 0x11d446785d5010e 0x36c442e8d3d0772 0x286454f89b7170e 0x1b3c36886d31602) (w 0xe2c4f687c305ee 0x38dc26c89d30a02 0x232446188cb1446 0x2ac25788d11092))) (q (q (w 0xe7402f8b730222 0x19e20fcc097002a 0xdc42ef82f791b6 0xfd463b88cf0762) (w 0x331c32783fb0282 0x1b4c4db8a230a72 0x232c46181f90f86 0x541ce805f16e6)) (q (w 0xec446d4337812e 0x178c33c8d5b097a 0x193c25780150f8e 0x22c02387d11446) (w 0x1f0c3678a19066e 0x7e429c841f198e 0x25c02f8b730222 0x232c1ce8a23002a))))))) (q (w 0x35e43bf41f99186 0x327c1d885df14ae 0x130c0af8ba9119e 0x288c09781110e96) (w 0x14ec0fc87e311a2 0xcde1ce8097002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,14564196481),(12,479173073410974460017327329520702634205198),(16,14026924169),(18,123160269013145),(22,68915671629080378624761991),(24,9187564043226314096814),(25,381132868086438622484051445136945460682762),(26,10330721665213524025361),(27,82209907541635740163252238),(28,5679728347962234942316563449118726),(29,132506923532469),(35,1425454),(39,247610677356250354299502420008),(40,128451098641342737766514699),(41,6494024117452704669832),(43,1071953480082833547),(44,71335294308874647374266543),(47,1013431976445845649),(56,544755278406032920444406988938),(57,71939757254709658328088714),(68,245127845548352407913040568330),(75,14966849665),(76,2028404388097315963414624241598479),(78,1080969473349263407),(83,5050884557557899726109563908374667),(85,8855301917433647530048),(86,40047618304680856867353801497666265227),(88,18611402988577760685609519626504519686),(90,16617236399593237087901235419493253126),(93,282270278373146871828672757766),(95,15532527832722422530067),(96,8154433759264942268552),(99,1360182748199043086),(107,3689758690691881648145),(113,1121528813870391501),(114,8120967248),(118,1099011914909565140),(123,1504258906900275214),(124,9187573055923462537397),(125,36558171682014199202284711022618157201),(126,55616380669045303061651592),(130,125356406612139),(131,616555801939071663091001532552),(143,4243192539749424783379),(144,222849156487367541195838472207),(150,8412697185146740506780),(156,11142909907836311789579),(158,14832279698),(160,481935193276653582),(166,1117014766332076160),(168,9150566911255912357917),(176,108203104088588605979025455),(177,80273610948643),(180,2028404386284037923462673126735878),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(186,15772401679),(188,14905419600110310195234),(189,873793445264703622),(193,13087703212),(196,2089335797133173826439968242941962),(200,614087780911355058662230925409),(202,10846928735012546469894),(203,10847144907794660253702),(206,8781690607368437637255),(207,8781690634857973473415),(208,71939609680754869359984774),(209,1504313883556110433),(210,126456052375686),(212,105564793733135),(224,163425616307353245215308726278),(225,2150183021712667094620374800023562),(226,10994736881380184383498),(230,8043645193034236928064),(235,2332724717515814161207132285911046),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(244,3166841946426044148032764345832170247262806042),(248,130307430187179),(252,8855301926232290713664),(254,856727051516089391380716732442),(256,777520040665255826518918438959),(260,8929309622893563355250),(261,70375254482969),(273,8265145767050023076014),(275,196823789404263),(283,1013430877135913114),(290,8670974137219241312394),(295,8855306451275415290000),(305,864776899019939868),(306,132506923581613),(307,1085489568872742976),(308,1396179110363324454),(313,1121529911972421813),(318,1094477525197996179),(319,837769598330101906),(320,1089973376620331187),(321,133053122240658),(322,1089973376486105234),(326,136903694680245),(327,1360181098931675150),(329,15385107005820423782420),(332,66196252509633430609363084),(336,71939498856165342952390798),(340,163354646046384696539016463816118745096239),(351,8412557571358731739286),(360,1441222253865246745),(366,247615514018863101733507317766),(367,4464630029824584523790),(368,614090803521227667738425557089),(375,73147133322625620112515186),(379,5050924178592768086658525817208961),(384,7505387856700126030729720984199195),(387,1414190210337841178),(388,596759038692817004960511549582),(390,1121529913650462902),(409,1008911881728262273),(411,72543666609032235747639325),(413,1508769654561849426),(420,16712081601),(422,1085473624612405294),(426,981870489264152590),(431,14499591248083033849922),(440,1080990367292072038),(445,1085496717980680366),(450,1071983720075149455),(451,8781492448984833335435),(452,15436669062),(461,1121528814205984944),(462,131956429291649),(463,1116998272919207993),(464,4280162592939739594822),(466,136352529645697),(470,125909115338881),(476,30226503171627150095958022),(478,56831271429371022594851248245039448098),(481,3408000),(483,119860459298954),(484,128656552321162),(491,73148646176343537787502796),(498,8302034753246612160653),(519,15200693639617891115056),(521,122407908650548009959440401),(524,124830593980743725642899485),(525,2271877492634163252125911457742864),(528,136354811347073),(544,616568195015381428248336040140),(545,12470512453668838203410),(548,16711876789),(550,72846562308902719296389296),(551,133055135768722),(555,112443752355270242096021554),(557,1058448728716075162),(559,1121528813870252208),(561,133605495578802),(563,1117025764669923533),(565,15302353035),(566,8539496120686536751460355525763110),(567,2744448),(569,123158390112385),(587,193522167455817),(590,7158165463548002771082),(596,136354476007576),(597,74961702850853658038632600),(598,2596448045215476163395107301294146),(601,1094500068407804076),(609,62127104802833),(631,136905037152469),(636,381150314447301925309646201818576234618890),(638,8412710713539151020189),(641,5050916747325275241643025536123037),(643,616563056637872157411526312093),(645,1026942224498704541),(652,1121529913448792245),(653,576523980396781594),(654,136905372786883),(658,1117019164311036006),(661,1035951072483483750),(662,8633913996085943459883),(672,564568668108990981562980106393),(675,194621209362531),(676,576524531696156722),(678,1094503917571096749),(679,16242229475),(680,16242262243),(694,15680804434275210166375),(696,837755302261776400),(701,1562808451506913354),(708,16617317549041412775322158930233458722),(709,157234122432526),(714,136355549880550),(715,75264635363083714307678358),(716,136355080093896),(717,9150666055327894225062),(719,119858848432218),(725,131407546204387),(728,14564253847),(736,8194979881215310306588647251050566),(737,32947139713123221101887532),(738,1639371844329504812),(740,1053948423730757738),(741,9150670557278186627245),(746,1090003064104951922),(747,1099010266179010769),(754,55497419007053436558229601451265015874),(758,38690090848694061415014456),(760,13577348635934797389872),(762,1085463729074946190),(770,136355348119672),(771,130307833077937),(787,19193348113),(789,1121523865061171353),(797,1117015864971198553),(799,616566986052641302224039329937),(800,1675405039931916340),(802,72543703619648610645205075),(806,136349106503695),(810,125356742115499),(811,1117025764334338260),(818,1932180594215043192),(821,38690090862204860565749816),(824,9187577552375257596075),(836,3539072),(845,14351864145614343323654),(846,71939720181062681064751242),(847,14499438098204019736582),(848,9187505471138766872729),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(857,3383424),(859,3350793),(860,14499591230488700059682),(862,3481873),(863,53199119357155448965939336),(865,3449113),(866,3514649),(867,130845172359183),(868,3416349),(869,3547421),(870,3383583),(874,6863017558368784269427),(876,14794739135668052885538),(877,3187043),(878,172627285393437),(879,14647165200672710262850),(880,3318109),(881,8191345281051921670291),(884,10884029409635961733186),(885,14942313105852063088706),(887,8929021365024385925136),(888,3350827),(889,4722659243236857823246),(890,1292596318933803034),(891,3800277004654618165262),(892,2482190),(893,3547439),(894,70376328274008),(895,93696215596106098189680687),(896,70376328011793),(897,1071953480081825807),(898,1288165845353332856),(899,132506923581610),(900,1121520015226888345),(901,1085466478055383212),(903,3547447),(904,783706608773414958),(905,80273610948709),(906,216198623455821841),(907,70372704010266),(908,136905507012792),(909,131953476337776),(910,2842939),(911,1612345298024587311),(912,1035908187906162790),(916,3547457),(917,1089951383434608754),(918,132507124760749),(919,1080944184179867760),(920,702641815480746012),(921,7302553858654636807934968194465862),(922,15052993570294320398402),(923,7505387889043061214556849848541282),(924,911195808523720590460904546375),(925,3023183),(927,1053965470992965738),(928,132506923573467),(929,3514711),(931,131956831289415),(937,73148720008353628869181578),(939,13208413755560453562471),(940,8929061901822569136274),(941,1008911881862127670),(942,596759038729692493004951519361),(943,3514715),(946,1116972981198831736),(948,1053922586415644778),(950,63228026224654),(951,3514721),(953,125903880405126),(955,1071985919098839245),(956,35063091988392191936053318),(957,468430992672636942),(958,188024206442515),(959,1080969475766190209),(960,32438411829262),(965,3416427),(966,73450582478821921144537217),(967,8855274888140710928435),(973,4036587345214876296287292840751223722029154338),(974,15705358563),(976,576522881690107921),(977,9003105614084372316335),(984,20871528518),(986,100067639132214),(988,1117012566838542363),(990,102816283992218),(991,1504261106326790224),(992,576519583088468048),(993,19193880605),(994,3948017612972844777486),(995,4949502224333189880535201759322195),(996,1026940026280878283),(997,481935743770664974),(998,235852962422872),(1000,1121528264047395029),(1001,16175128798),(1005,125356406628524),(1022,684627416971264024),(1023,1859777),(1038,1558304301049856026),(1039,75264524673631866286899405),(1054,136904768413877),(1055,131957033582792),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,1080969476101734529),(1063,1558304301049856059),(1064,576519582350270546),(1066,981864992377716826),(1068,123158255796320),(1069,72846451646456524242059458),(1072,1090000867967975594),(1074,19193880587),(1076,128654538793098),(1078,8634076146574323974227),(1080,8590467128),(1082,1558304301117038618),(1084,28790546520),(1085,15089733922307694616582),(1086,117269494144196338226946082),(1087,8412728729037172129949),(1088,8929224051753676865611),(1089,1639371844329545772),(1091,102816485294234),(1133,72544330885513812221829249),(1136,1089994268011929714),(1137,1292583676697788442),(1138,864793395453067420),(1182,136903694672053),(1183,9187505488733100589209),(1184,864786795631353905),(1185,1504264404458881094),(1186,1117015865373171770),(1187,196819561537571),(1188,1026942225639678146),(1189,9150233644884560453681),(1190,999920078252826699),(1191,73148203431966120884183245),(1192,1121529913180324012),(1193,9150621011627119288416),(1194,8590467120),(1195,19193880635),(1196,1117014218320576540),(1197,3449209),(1198,3088705),(1199,1008908577555570715),(1201,13872496542763753201752),(1202,1035947773545725979),(1203,4722884455657577693222),(1204,2891790),(1205,576527280542253112),(1206,183632468197390),(1207,70375254458448),(1208,3481959),(1209,1058442681200550027),(1210,576527279736946744),(1211,9003105606937009922230),(1212,8929309628392866971849),(1213,576522881690370096),(1214,3547423),(1215,1058448728514674830),(1216,11142297321521979711530),(1217,828762948495417479),(1218,4169401060404111015983),(1219,1094498968963309715),(1220,3506304),(1221,2351232),(1222,70372502724658),(1223,26391433527313),(1224,130857723322563),(1225,157236270161934),(1226,1080959577744744497),(1228,911162559004888571988586995760),(1229,8965991420966902775942),(1230,1117021363334291562),(1231,70376864882713),(1232,134706416476306),(1233,995401077208334400),(1234,132506923630800),(1235,68917073743779359821660314),(1236,1044962122311065775),(1237,136905506832562),(1238,1085498367852429514),(1239,157783677132850),(1241,1121530463808848073),(1243,3481935),(1244,238052857880624),(1245,11437247068317392617499),(1246,990912328102002771),(1247,8892344075504450085024),(1248,3514703),(1249,3416379),(1250,2580767),(1251,1008911882130563130),(1252,1008926176184377434),(1253,1008886590141939808),(1254,1504264404861722698),(1255,539769061058762446553242501160),(1256,3440768),(1257,1026944424931295426),(1258,8781690611216795689130),(1259,3481903),(1260,107214867234971),(1261,122060556427459),(1262,616567590700032066023480500418),(1263,199018786103370),(1264,1876188),(1265,3449175),(1267,5906153498),(1268,3383639),(1269,23018553358),(1270,8302034751047320412305),(1271,100065961238662),(1272,4722830383870988599310),(1273,2810191),(1274,1040432131183337622),(1275,1026942225773822146),(1276,1117015865104736310),(1277,2892119),(1278,9150593972441799458873),(1279,1013430325702033562),(1280,14315123807345938333762),(1281,136905506881720),(1282,133606032556210),(1283,16309330098),(1284,508960090112925743),(1285,8781708627814328426662),(1286,247616118703174372530829410332),(1287,2176968032516785356826),(1288,136905506963634),(1289,1094504467595583658),(1290,3383631),(1291,16644579448),(1292,3416411),(1294,1094503917571162290),(1295,75264524615086170575487160),(1296,136905507012824),(1297,136355549544577),(1299,6912819247),(1300,5906153486),(1301,136355549806721),(1302,136354475802753),(1303,1085496717980950733),(1304,1044962120432017583),(1305,1040432130981970062),(1306,8781492448434473517195),(1307,130857387450534),(1308,13208413754460270542886),(1309,8634085096041432768608),(1310,1008926173768187931),(1311,15369650290),(1312,1914089222441812010),(1313,26391433494542),(1314,98967590404112),(1315,9150670558927857172656),(1316,1035930179346415643),(1317,8590147598),(1318,1048590),(1319,16711983288),(1320,842274297670213779),(1321,1085498366644265136),(1322,6912868369),(1323,130857655943341),(1324,1414189110826229786),(1325,3449203),(1326,4280162589089502519322),(1327,1085498363892047977),(1328,102266796662930),(1329,16616688715103144019930474951534026758),(1330,2170465435547780508135207559380998),(1331,3416435),(1332,11142315338119445266446),(1333,9150639008432972570679),(1334,1121502421899804825),(1336,1116998270905163831),(1337,8855491099955487432747),(1339,1071985919098314891),(1340,113643749955255696299327544),(1341,15033966688),(1342,134156593750236),(1343,1116999922856960055),(1344,3481963),(1347,130853629173902),(1348,1414193508872806426),(1349,75264672261105151724953776),(1350,1585320401054597185),(1351,35063092006408789468790858),(1352,576519580135342127),(1353,193521630584920),(1354,122060489121946),(1355,108208048306936699987705926),(1356,8855450587357031080093),(1357,1286202),(1358,125356406571179),(1359,3449191),(1360,133605831188693),(1361,864793395117564060),(1362,9187505493132019597506),(1363,7084387452663326171179),(1364,13872528070710124806169),(1365,8634112159971199967296),(1366,136904768684149),(1368,70729023338891939555270714),(1369,106115020226720),(1370,8855306449626147848336),(1371,136905506963666),(1372,614091407910364029352292909209),(1373,8892357587952331268290),(1374,8855473083357954695207),(1375,1094477526070509718),(1376,1013431976446238880),(1377,1094477526070542490),(1378,1085497268138287153),(1379,1013431976714641568),(1380,15839469781),(1381,247615513981974117185715519494),(1382,2342929),(1383,157791126216754),(1384,819750799357165583),(1385,999919527894032538),(1386,1094498968359362743),(1387,828762948898070675),(1388,50583642456123),(1389,247607957310063223079140941863),(1390,32438948675598),(1391,8302034753246612430993),(1392,70375254491224),(1393,1121528814205984976),(1394,136349643186265),(1395,1071983718934585510),(1396,1099011915513651410),(1397,3959767066),(1398,3959767069),(1399,8634076146574324023500),(1400,30790016974862),(1401,133605830647955),(1402,1085498367650832557),(1403,13355960682153648021546),(1404,8670992143371883397274),(1405,1121528813870317781),(1406,8590729289),(1409,40686628061198),(1410,3473536),(1411,1099010266179010764),(1412,8412728726838417309849),(1413,8855274904080005603375),(1414,1558304301117038621),(1415,32342381650910976496066607),(1416,576514084523163665),(1417,19193618461),(1418,1558308699096301594),(1419,1026921882392625324),(1420,8590319642),(1421,5050916747325275228129479150411970),(1422,1099011914909311159),(1423,193521630584924),(1424,5369282577),(1425,70372703944730),(1426,70373710807054),(1427,1121528813199229129),(1428,1048602),(1429,8590680093),(1430,5369315342),(1431,1048593),(1432,111834825837855774541103186),(1433,1292583126337929242),(1434,1657386792527921249),(1435,8855446067256406769728),(1436,8590655558),(1437,576493191252230170),(1438,576527276448301081),(1439,3039579),(1440,133606502260949),(1441,50583642456090),(1442,8590680123),(1443,8590778456),(1444,14563672167),(1445,1121530462130856089),(1446,8966198612391372693708),(1447,1117024657036812335),(1449,1035911484024823897),(1450,1008926170479853643),(1451,247613398103512853256054390794),(1452,136905507045596),(1453,188023401283666),(1454,1067476821644869837),(1455,1121529913046130869),(1456,616567892931513989629069721816),(1457,16175161566),(1458,13208413754460270772294),(1459,8590606406),(1460,11677868097),(1461,15772475614),(1462,8781695141208057774274),(1463,8590147601),(1464,1121530463808970968),(1465,1080969474155225116),(1466,1080983770222305370),(1467,70375254491216),(1468,1040432681274515591),(1469,4827795385798770404393713549787270),(1471,134156727763125),(1472,8302034752697057648785),(1473,1121529911972389045),(1474,19260915782),(1476,1013431975707648145),(1477,70373106712624),(1478,133606502310101),(1479,43985431379982),(1480,43985162944529),(1481,75264524673637914204905666),(1482,2312442300053332916468614301057042),(1483,32438411804686),(1484,12507189738243388162054),(1485,8855274891438239481914),(1486,71939720181063231424790694),(1487,842273746773524627),(1488,13577380161132188672017),(1489,43985431379985),(1491,4722911482202137485337),(1492,62127373238289),(1493,576524531696156754),(1494,1360149214235320362),(1495,481935743770640398),(1496,75264635322574957228515506),(1497,28790423634),(1498,9003069579242119995586),(1499,891425031574052344718624047176),(1500,13651108587333000847410),(1501,66525956612110),(1504,1121529912375042229),(1506,8855450587356829737104),(1507,842270998598467723),(1509,576523981134979160),(1510,1094503917571219669),(1511,616566683747399422821327765698),(1513,196819561537634),(1515,10201784459),(1516,7627077366491404415415201427030088),(1517,1540364128903454808),(1518,125357278863499),(1519,75264340161154582289383618),(1520,2744641),(1521,33853944681719847509622818),(1522,614091408168631960482851913922),(1523,75264598451605360051028162),(1524,1117025764334338265),(1525,1666395641519816795),(1526,8892402627796627103889),(1527,1085498367919333552),(1528,1067475172176052429),(1529,999920078253801619),(1530,22951952391),(1531,73450951463264434129682626),(1532,517963990832635921),(1533,1008927827197239452),(1534,73450914551760238665105602),(1535,1080969473886789656),(1536,183624683593798),(1537,1080966175620202523),(1538,500915750973232424705161973518060919259202),(1539,1630361895557636173),(1540,102266259726474),(1541,8929066404872709161106),(1543,8929224051753676865738),(1544,596756016009306079611418329248),(1545,1558308700170182715),(1546,123616834470152191827386402),(1548,6368958896100904042723409526079528),(1549,29058883643),(1550,8892389114799325806786),(1551,8929291606847666217165),(1552,8892389113697733558444),(1553,73148646162831085275332746),(1554,1117025764669882573),(1555,73148646162831639393763532),(1556,1585337445699559504),(1557,188024206614616),(1558,1013431976713723985),(1560,616567287988934789903635005634),(1561,8965959893569615552647),(1562,8892402596457726746766),(1563,1630361895557619754),(1564,75264635345095707097440450),(1565,1090003058870198353),(1566,1089994264790581329),(1567,75264044999740253590274208),(1569,1121528813870252205),(1570,157236269916174),(1572,1121526614914212056),(1573,68916963058806370537586842),(1574,8892357570357997478059),(1576,873796744135131270),(1577,8966135548799832473746),(1578,1040432681274695830),(1579,71938244391981243870298246),(1580,8634085135073625366571),(1581,133053390676114),(1582,100953497278563250831335471),(1583,15369437304),(1584,576487143736950822),(1585,11437499272096421175334),(1586,9187577545775906037912),(1587,1071983720074961031),(1589,133055739748498),(1590,8486511180284925698087),(1592,9187564047074940698790),(1593,8634058074443668545626),(1594,9187564047075276095689),(1595,183625354706958),(1596,13577380161131920097297),(1597,1121529913986039992),(1598,1048623),(1599,1008885488952279121),(1601,594278925565772367527794114587),(1602,1085496717980590253),(1603,1071985919098478765),(1604,125356406571175),(1606,4722911480553876947000),(1607,128655344099466),(1608,102266662387770),(1609,8781677098768646135980),(1610,105565197271104),(1611,824256600088977543),(1612,1085464278964977830),(1613,1071983720075149446),(1614,8966189605742276296870),(1615,126456722677824),(1616,8634076146023963771018),(1617,16376365229),(1618,71937949244090909535092874),(1619,1117025214175502509),(1620,129207784300717),(1621,15772401839),(1623,596759038582136557562832109744),(1624,8966171584196203208917),(1626,1504261105521393734),(1627,1504261105521393678),(1628,123157383315552),(1629,981886983817609243),(1630,16175194339),(1631,8486321992267675230262),(1632,8781708649256550097071),(1633,8781677105916209922223),(1634,8781690634856295686279),(1635,8412728724089973784721),(1636,96722588838731329404018753),(1637,67404772608979124358602918),(1639,1067475718978773158),(1640,1058470171944280203),(1641,132506923385005),(1642,70730462473201304657821890),(1644,914332989407846546),(1645,9150670557826466250928),(1646,596756016009306079611686912194),(1648,136904768684213),(1650,70730425165314363635752986),(1651,8892357580805304238225),(1652,8781690611216795689003),(1653,13355929156955920621615),(1654,1116992773347287094),(1655,1504261105521311791),(1656,136354475475033),(1657,1612345848115945519),(1658,131955691233424),(1659,1121515066753458342),(1660,1089994265327452249),(1661,1080980472493310064),(1662,8892344075503443116185),(1663,91277773661069779199713294),(1664,133603750527158),(1665,136904567423128),(1666,15503966383),(1667,1080963972637270070),(1668,68917073739262014017216666),(1669,2342959),(1670,123159866613912),(1672,1090000315997306989),(1673,73146875099735434166681735),(1674,102265051635847),(1675,999919524135018579),(1676,616566985868155841590272065680),(1677,13208386729564038815782),(1678,596759038655833440422230089894),(1679,601696894284350887331099623488),(1680,487324397251949798099251438078850222309415),(1681,73148498426729669506531502),(1682,130857656164570),(1683,7121276478999942758446),(1684,157786831454222),(1685,132507124932784),(1686,126454306758684),(1687,614091105974070521880817033383),(1688,130857656164554),(1689,8590417949),(1690,14462490573459618586630),(1691,1121530463808970936),(1692,864770300876300352),(1693,9150675058121249792105),(1696,136351522848888),(1697,15828396409512551776344),(1698,8892402629447102709964),(1699,6567734527056520831059),(1700,15235186860),(1701,1026923531660058796),(1702,999919527893639322),(1703,1090003066655211634),(1705,15089733908563463725062),(1707,8670811983992216232071),(1708,153824247165813226898073070772647151149090),(1710,136903225057464),(1711,9187491977930661314694),(1712,8781474434036232544391),(1713,1004398935782244491),(1714,1040432681274720431),(1715,576519580135317530),(1716,196819494387750),(1717,8781690634856765448326),(1718,1396179110363332663),(1719,15235227820),(1720,1121521114201645228),(1721,98967590469656),(1722,576524531696025650),(1723,128654941454442),(1724,136903694655641),(1725,157244793782331),(1726,119857236893723),(1727,1288149350664855566),(1730,119856432152666),(1731,589330187723269991831885373575),(1732,157242646298715),(1733,98967590502428),(1734,126455918198886),(1735,133052987965554),(1736,69520097636370898410143791),(1737,9150620988537844391975),(1738,119856432152635),(1739,183625354657839),(1740,1441222257086570543),(1741,1441222253865263129),(1742,1396148323769171987),(1743,1103505066894467201),(1745,14942159963120948363279),(1746,16711983320),(1747,747786514375139103323181146126),(1748,74960485185570016955203634),(1749,66524816007216),(1751,1116998273120706712),(1752,1558296054712647739),(1753,136351992340600),(1754,14351864159359312551942),(1755,1121530462734844057),(1756,8892402629446632841386),(1757,564568668182813981154997411985),(1758,68917073752772812697968785),(1759,1657386792259166225),(1760,1071953480082833423),(1761,16175055023),(1762,93698245062271103771492367),(1763,1121529912375124149),(1764,8892312527214696603738),(1765,1080983763846643793),(1766,71939572589096243238879375),(1767,1693423836756484184),(1768,70373106704409),(1769,1085464278963937319),(1770,1121529914053107933),(1771,16376553667),(1772,75264192587193745604542617),(1773,1013430877135978650),(1774,72846562277375322143342768),(1775,564568668109027014758045581457),(1776,616566985757479887895810031776),(1777,68917073752787108832157841),(1778,1080947480969617497),(1779,1040455773703159951),(1780,15235293341),(1781,837753100084912186),(1782,117570471139428292293156874),(1783,891425031574052344718489354278),(1785,1085494517279613073),(1786,1121529913650503862),(1787,11142099159290017587238),(1788,950361788171845811),(1789,132506923434160),(1790,8892344075504718160017),(1792,68917073752784910211891360),(1793,1089998668676251814),(1794,8966189605742276034694),(1795,8892402629995650211985),(1796,1071985917487882413),(1797,1117012567241269338),(1798,9187559539074112348341),(1799,133605830877365),(1800,1094503917570941109),(1801,1612380482799722566),(1802,7583834159),(1803,133606032556257),(1804,193528878473313),(1805,4722911480553876881456),(1806,1121523314298642585),(1807,576519582752784426),(1808,4722884455657577725994),(1809,12282405030),(1811,157236270161967),(1812,132506923376816),(1813,616563056637872164009267445920),(1814,8412728729037776109713),(1815,9150404801458388541468),(1816,70373106638865),(1817,1171584),(1818,12987624852548561412188),(1819,131954281291873),(1820,1896072074548928559),(1821,960671696029278924051612762146),(1822,130853493915663),(1824,136905372786861),(1825,1117024664687747178),(1826,131951059804241),(1827,9187347846252125937843),(1828,107215337250988),(1829,1425423),(1830,1049461873043996824),(1831,9187577550176569983128),(1832,8781438404139701903502),(1833,8781492448434943303822),(1834,166029477404714),(1835,1121529913046417620),(1836,1121528813870317752),(1840,8707921674062632747180),(1841,1117015864971198593),(1844,130857454854339),(1845,594281947880267333963476230187),(1846,8781713157805120503947),(1847,7158165463545855164550),(1848,136352395387000),(1849,1080969470195408960),(1851,4908907692751887074604536039112864),(1852,1080983767806246939),(1853,15302353050),(1854,1117024664016519257),(1855,123314123386407213708361757),(1856,1121529912375025817),(1857,134705476690092),(1858,837769592356388891),(1859,136903694917816),(1860,4888625283148235404179487732269209),(1861,596756016009306079610210091161),(1862,132506923212893),(1863,9150639005139001606187),(1864,166029410197518),(1865,4496506894),(1866,123157853143136),(1867,126456924520550),(1868,126458467663943),(1869,9150404814659708788793),(1870,108207716328554185244467247),(1871,74962034901235487602073643),(1872,12483534906),(1873,183626025984017),(1874,576527279736684569),(1875,8781690635959162798252),(1876,1071983720209481900),(1877,105564726624314),(1878,1053925883809448025),(1879,8486484144393913065499),(1880,1013431976647590048),(1881,15503966254),(1882,1116971881083052113),(1883,7158178974346951868550),(1884,9150666051479267631279),(1885,1008908579233275962),(1886,1035911485299933273),(1887,1288161447306821744),(1888,15772401710),(1889,8120967215),(1890,1040432681274704047),(1891,16175054894),(1892,1080989811160612952),(1893,1062978719843737770),(1894,1288155949748682854),(1895,12987588797361719836760),(1896,102264245534735),(1897,70729244699792236700237838),(1898,1089977221353717857),(1900,132504104607790),(1901,1071953479747092526),(1903,69520097636354958444396558),(1904,70730204065627242857185294),(1905,1121529913180364972),(1906,136905372737650),(1907,999919526887243932),(1908,58827831894045),(1909,6912933902),(1910,1035930179346415658),(1913,616566079062971041391935086764),(1914,1103487474238668952),(1915,8929264559408224190609),(1916,16617236416925606785221221818539524102),(1917,6287794585089327899152525958701099),(1918,1085495068377874608),(1919,50180385245266858240042181398203031566),(1920,8929282592500579123370),(1921,8120705080),(1922,8120705049),(1924,27716681810),(1925,12618554836696934580288),(1928,8781690634857772146863),(1930,100954161239721376408453184),(1931,1008928924628115603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2403990 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c3b184ed0971 0xfd41d982dd0dbe 0xdfc16eca19136e 0x2c8436786d308ea) (w 0x2ffc2488487028e 0x14ec19b8b73029e 0xe7471b8015012e 0x2ac46088491192)) (q (w 0x1f8c03d88d1081a 0x11d4471433783f2 0x2dcc08884c3188a 0x1ec19b84d90a12) (w 0xe7405581f90fc6 0x177c46d40ab91a2 0x288c00a82f683f3 0xbdc3288c9485ef))) (q (q (w 0xbde51185df14ae 0xfd43a2897d1599 0x232c66387e300f6 0x14e41d883fb1186) (w 0xe7471b80ab1346 0x19e219bc015012e 0xcdc3278ca3109a 0x268c2698a23002a)) (q (w 0x25c0558b751c6e 0x107c17b8bce8707 0x230c4658a23084a 0x5404b839d0a72) (w 0xe9c5ae8bce85ef 0x113c5108b591bea 0x11fc64f82f719ea 0x288c21784cb019a)))) (q (q (q (w 0xe7429c88c31196 0x3192066c015012e 0xcdc3278cf502b2 0x2dd451180cd099a) (w 0x50c36889e30a72 0x38dc05589a30a76 0x4241ce8097002a 0x2dac3e840cd8706)) (q (w 0x1741ed83370792 0x2ac4d185391446 0x5404b839d1c6e 0x328c64a405d8706) (w 0x33d422786431782 0x10bc23f8c9f05ee 0x33402e84cd17e6 0x288c0a186d113c6))) (q (q (w 0x2ac4d1853916ea 0xe7404b80151c6e 0xcea02ec3830212 0x2ae21d87bf0a8a) (w 0x1dfa066c11314b9 0xdc41dc85df03fa 0x24c41be837f06ee 0x28644db83f5076e)) (q (w 0x31145c886cf0da6 0x1fcc5b98e7900f6 0x288c6f1814f1af2 0x247c48e886711de) (w 0x14e41fd805d0d2e 0xe7404b80150a76 0x121c16e41fd96ea 0x35c36786d308ea))))) (q (q (q (q (w 0x57c03d812f159a 0x247447688671c6e 0x5429d853907f6 0x2ffc5ba839d012e) (w 0x1fcc1bb837f03fa 0x24c20fec05d0d2e 0x12f41d883b703f2 0x1f0c33c86cf1432)) (q (w 0x2dcc73c864f0f8e 0x7f402f841f198e 0x23bc511837d06e2 0x14e402e8697123e) (w 0x2dd41ce8097002a 0x1f1c5c287c283f3 0x331c5b9864f0fa2 0x14e4511805f083e))) (q (q (w 0x7f61ce8097002a 0x7e40fe8b210fe5 0x17434b891f11de 0x25c00a853907f6) (w 0x1dfa0fccb75073a 0x31da0fec31d0642 0xdc403e833917c2 0x32ac5b58047132a)) (q (w 0x190c60783db184e 0xb0414e877f1946 0x1fcc0fc83fb1446 0x25c29c891f198e) (w 0x1a5c477839d002a 0x253c21642dd80ba 0x288c16e8a031aba 0x14e448f8cc703f2)))) (q (q (q (w 0x23bc1ce8015012e 0x23920fcc05d0d2e 0x193c651867903fa 0x5404b81f91532) (w 0x1cca0fcc39d1446 0x18b43c383710a86 0x1bac1bf864315d2 0x10c41dc83b30baa)) (q (w 0x12ec498842f0c8a 0x286454f8b0d0972 0x39e40a186cf0da2 0x23b44338a230cb2) (w 0x274c1c584d9123a 0x17434b891f11de 0x14245b984f316ea 0x380202ec39d03f2))) (q (q (w 0x2c1e341f9937e 0xb7600a867483fb 0x28b400a878d1405 0x15145568a8e85ef) (w 0xf743ae4337876e 0x17642da8d4507b6 0x15142bd84b68673 0x23ac46c8e97076e)) (q (w 0x13644e984f30012 0x15842c986030a72 0x264219dc5c70b7e 0x2aea1b8c8eb0bb2) (w 0x1cca1c1cae30ac6 0x1eac1af89710f0a 0x198c1cc8351076a 0xe84547861f0aae)))))) (q (q (q (q (q (w 0xe2e2a2837d0ef2 0x13cc4e9853512f1 0x1fdc34987e2873b 0xec40848b8e8747) (w 0x14921d9c4cd1896 0x2e441be83c796da 0x154421483a30212 0x180c2fd8a7d088a)) (q (w 0x108c1d984650d0e 0x7e429a8abb07f6 0x545168421074a 0xf1a1eec05d012e) (w 0x1e2c53387370a8a 0x134c1d883f50e7a 0x26742fd860307ba 0x29f434382090aa2))) (q (q (w 0xfec1d98465088a 0x540fc85350846 0xe9402e8abb012e 0x8221d9ca2d0842) (w 0x2e3431b854317d6 0x176c2e38a7d1a8a 0x31dc1db8525133a 0x1b4c53389b707ea)) (q (w 0xecc70581470d9e 0xfec20e85351576 0x28b421083a503f2 0x82604b801500ba) (w 0x15fc2a18bd30a49 0xe7442d8d4517ee 0x141428085c70bb2 0x13cc0a386d1153e)))) (q (q (q (w 0xe940fc82090a72 0x5402e8a2d0842 0x1a4c41d43a5812e 0xe944ce8ed3161a) (w 0x382c0a386cf1432 0x14e426c84f30a12 0x25c00a8a2d0412 0x14e4342860e8413)) (q (w 0xe8c2ee84290486 0x824045807b008e 0x17400a8097145a 0xe8e7348b6c8413) (w 0x17404b808b1d8d 0xece6248612874b 0x13ec27b8b2706e5 0x1741048473075a))) (q (q (w 0x26821e3c4f3002a 0x2fcc2668b710c86 0xfd463b83b10a56 0xfec0a386d3136e) (w 0x82402e8015012e 0x11021eec3c7074a 0x163457189a50ba2 0xfe220fcb7115f6)) (q (w 0x278c4db847f129a 0xdf40a386d10da6 0x541ee841f0a56 0x25c1d2820900ba) (w 0x2c6c66e43dd878e 0x276c4f083dd0a72 0x17400a8097078e 0xcbc19943c78412))))) (q (q (q (q (w 0x251c05843dd8662 0x47c2d185a9180e 0x15143c58a9f0702 0x1b447498baf1606) (w 0x35fc08e88e10d9e 0x1e744e383b705ee 0x5f401d831d0e7e 0xf1c4e483a50bce)) (q (w 0x1634295857f07ba 0x1dea01dc20900ba 0xce439f83b70a8a 0x174c5ac88e10a9e) (w 0x1634295803b0666 0xe94104805d0afe 0x28f201dc3c71392 0x47e4e4811104c6))) (q (q (w 0x28844708b151391 0x286410480150076 0xf7408f81450d9e 0x1cfa131c3a5078e) (w 0x98c1d883b719a6 0x98e1e389c900ba 0x271c160825f15e1 0x20f418e867d0eb6)) (q (w 0x238413183331b3e 0x82400a803b1442 0xb74104403b874a 0x16e452b867084c7) (w 0x171c2ec84bb0762 0x2ebc367873f1432 0x164c285811f028a 0x82402e801504c6)))) (q (q (q (w 0x272423983ad074a 0x1a0c01d84d9078e 0x10ec587403b8076 0xc8476f8ab10a8a) (w 0x11c33d82ed0582 0x1424124823d02be 0x33741d98c4309b2 0xda42c98423137e)) (q (w 0xe9400a809706c2 0x5fc104803b1dca 0x1cc208fc59d00ba 0x2400780130f96) (w 0x2ac2131c50913a6 0x10a41908baf023a 0x25c13185390662 0x5fc01d83a5002a))) (q (q (w 0x47e08f859d00ba 0x193c66e80ab11cd 0x1a1c1fd8e410c6e 0x25c08f84d90a72) (w 0x82401d8ee5002a 0x2ae02e85d302fe 0x275c1908da71171 0x11c369815f05da)) (q (w 0x311410f8249143e 0x31d441a83b30bba 0x2aec1ce85931886 0xe94280850913a6) (w 0x7e41048ee50c2a 0x5fc2e980ab06e2 0x25c00a805d0076 0x98e2778cdc823f))))))) (q (q (q (q (q (q (w 0x174c0558371023e 0xec00a809702fe 0x287a055c05d0412 0xb766bb811f853a) (w 0xdc466e864f14fa 0x180c6708d7685ef 0x369417b43338b8e 0x2aea17bc5390666)) (q (w 0x269448d43339b4a 0xe7416e43398abe 0xdc4199853f0672 0xdca16ec2f70a02) (w 0x171c33f88eb1366 0x140428282dd0ac2 0x337216ec61505ee 0x2d8217bc5610d0a))) (q (q (w 0x82401d864f0a02 0xcce04b801500ba 0x239c21d833b066d 0x16fc19982f70a3a) (w 0xec77280ab05ba 0x25c00a805d0412 0x2c0c08e88ac85ef 0x239c0c1837d063a)) (q (w 0x299c59843338a3a 0x1dec1fc857f0e7a 0x10ec1db854506fa 0x4745998992866f) (w 0x363418e88b68673 0x2dc457d83828677 0xcec21d833886e3 0xb741db833306e2)))) (q (q (q (w 0x25c1d280ab1dca 0x174104803b05ee 0x2ac16e8337002a 0x17401d8ee5012e) (w 0x2ae00a8209074a 0x2ac46c811f0411 0x5402e803b078e 0xaa4457411f812e)) (q (w 0xb0417688970642 0x372450f804702be 0x31d41d989010bba 0x274c29a839d0b26) (w 0x185432c85e70a12 0x7e447d88d71dca 0xdc447f809711fa 0x236408f859f0ba6))) (q (q (w 0x5402e82090076 0x174c13183c70156 0x236447e811f0b3e 0x8241e3803b0156) (w 0x5600a809700ba 0x231a01dc43b08fd 0x22ba02ec015067a 0x2a7204bcd7b1b12)) (q (w 0x124c23d40ab8396 0x2e2c3568998823f 0x72c728415f960a 0x98e1518b7e8413) (w 0x1f5a154c68b190d 0xbde0ae82dd959a 0x2552199c3751c05 0x15cc10a4337802a))))) (q (q (q (q (w 0xf405743398c12 0x21fc745403d811e 0x544c4433b99fa 0xe0e160898486e3) (w 0x19ea178c2f10a31 0x8621cec6751dea 0x12844f643a59b9a 0xece6f189d3075b)) (q (w 0x521e3c1d30e0d 0x163c65743dd8632 0xcea20fc9d30a02 0xa9c6f7433b829e) (w 0x108e00a88708843 0x324a215cce70c25 0x207218fc31f0636 0x39ac58544418876))) (q (q (w 0x2332239c20d041e 0x122439a447f96ca 0x29e444f44878906 0x280225bc8a70d1e) (w 0x30da208c411082e 0x1b6c34d8547037a 0xc9c195871a882f 0x336426844b9802a)) (q (w 0x115409944bb899a 0x25407844cb81b2 0x25606c84cb08a6 0x28ca06cc75f1629) (w 0x1c6a078c5e318ce 0x5452644ef85ca 0x2a7c2408a9689ef 0xdf42a289d1168e)))) (q (q (q (w 0x142e00a83c28a0b 0x146645f82cb1151 0x1496481811d1175 0x291a293c32b0029) (w 0x271436e45298ba6 0x26346da8e3a8a57 0xcd400a81691652 0xcde19a833682d3)) (q (w 0x21842e38bc5181d 0xf1411b84cd00b6 0xfec596405b8e56 0x2eec49d42378a72) (w 0x205c11b849f099b 0x10bc223815b06e6 0x23cc49184d1134e 0x13cc5f983b100f6))) (q (q (w 0x2ea45b189368a6b 0xec41df85350212 0x13cc02d84f317e6 0xd24266405b8fea) (w 0x303c1d88236899b 0x1fd403d84cd178a 0x14ec0ad815d102e 0x16a11bc42f09e6)) (q (w 0xf5c73b800502ba 0x248c11b8461089e 0x2b1a02dcaef09e6 0x53c29e4237829e) (w 0xb24578444f8a12 0x40c04d8100899b 0x126c2508be48137 0x14d64a48ddc8943)))))) (q (q (q (q (q (w 0x391a29bc3150fb5 0x54719456f8566 0x8f43ed456f8ade 0x163e2f08cc08af7) (w 0x88a2a4c5450a91 0x299c28545af9abe 0x3ac21d87090c46 0x1746395851110aa)) (q (w 0x175634a834911dd 0x17444e58c7d002a 0x1c442d786790c6e 0xd941b082b304a2) (w 0xd9613b817104f2 0xd9410e81050435 0x1dcc15a826b0d16 0x3aa1b2c56f04ee))) (q (q (w 0x175463e40eb8e12 0x31f2075c0eb1396 0x5c438880eb002a 0x5428240eb84ee) (w 0x1a342f187210a6e 0x9ac075897f0ed2 0x9e439582b50566 0xd942b782770ee6)) (q (w 0xad6190800681d7 0x24321b2c09d1ca9 0x345c23d45059476 0x27444f18ae10a6f) (w 0x2e240a98e2a8adf 0xdf401d45af90fe 0x174678588d28077 0xacc527826b0569)))) (q (q (q (w 0xf6c78040eb81d6 0x3ac527846a84d7 0x176c63840eb8566 0xad66f289108567) (w 0x3a1a235c68b1935 0x31fc48845d58932 0xbb468145eb9c8a 0x74c76545f9949e)) (q (w 0x1a2c1208d2a8bff 0x35047618d268c03 0x19aa301c2e31972 0x12fc07646098d22) (w 0x2c5a305caa10c5a 0x19163458c930686 0x278426c86011d91 0x18ec19583270c8a))) (q (q (w 0xad2300c32b064e 0x17e458b46458812 0x1804193832b05d6 0x317c58b45f994f6) (w 0xcac175c65905d6 0x149c3018b168c03 0x216463e8691124e 0xc9c30085f9008e)) (q (w 0x3a7c34888b08bf3 0x277462146019d1e 0x10341fb460382fe 0x19ae03d87de8cc7) (w 0xd2a07cc2e701f1 0x23ba338c15d047e 0x14ac58946738a3a 0x1c6c3478d408a57))))) (q (q (q (q (w 0x19fe193832b0cfb 0x1b5e19583271cc5 0x43c38a46db8692 0x3ae07582bc8dbb) (w 0x2812014c0291865 0x2b0c0f786551a92 0x2b5215ec29d04f2 0x19560b7817306b6)) (q (w 0xcf446a8aa91009 0x1b44366895b0e46 0xaf415c46ed802a 0x2ee446242bd84f2) (w 0x1c2646788cd11a6 0x233c466854911a5 0x11946134549802a 0x1842388cc2515de))) (q (q (w 0x147a38ac0470bba 0x75c23b472b8916 0x51c040808707de 0x3ae07582b68e63) (w 0x8a4498842b0fe1 0x39da215c8eb0456 0x7c239bc53b08d2 0x111431841f18ac2)) (q (w 0x3b5400a473d8c92 0x1d2e2fc80148e7f 0x523a6c3490029 0xdb45a6474f8cfe) (w 0x1d761728ad68eb7 0x36623b8c4fb1849 0x178c0ce47738d2e 0x1de62888eb0833b)))) (q (q (q (w 0x31f23bdc5d91b71 0x1474301477f8e96 0x1b6e36d80148c07 0x6423c6c55d1c2d) (w 0xdbc5da41918d22 0xf9e1f38c1e8f23 0x103a3c9c2ff1cd5 0x7ec2ff440f8d2a)) (q (w 0x14d669585348f4b 0xa823d3c5e116f5 0x59c0e142a18306 0x107e2ed841e8387) (w 0x128219cc5db0671 0x1a3c70d44a18946 0x1eae2ee8d1c8f53 0x3322184c5d90611))) (q (q (w 0xd4c77c46978d2e 0x3ee0a580fa8f5b 0x17b20ebc35303ad 0x52c05645ed8d32) (w 0x1a6600a8da8815b 0x10aa058c1670161 0x1a4c236442b843e 0xcd400a833e88db)) (q (w 0x64632c81908d27 0x32321b1c3630f21 0xb9c70647918d1e 0x1bf634a86fc8f5f) (w 0x2b23e3c51d1725 0x14441eb40ad824a 0x10ae48d842a87af 0x3c223e5c11d14b1)))))))) (q (q (q (q (q (q (q (w 0x18223e7c7230902 0xc746a446098916 0x4a45e3481d8642 0x21362888cdc907b) (w 0xe8242cc21f1b81 0xdf42798ddb085e 0x292441c882d0a8a 0xe8242dc109106a)) (q (w 0x1514279837d10da 0x22f445c88b1116e 0x244c279805a8743 0x2e5c087885a80b7) (w 0x324c02381bb0116 0x7e429c83470bf6 0x27844ed832b0fa6 0xe2c486485b864e))) (q (q (w 0x1a1c22885bf10b6 0x1c44613842f08c2 0xe8419685e715de 0x216e0a687d30ee2) (w 0x53442d84f30db5 0x2c4a42dc77100b6 0x10bc23b875512fa 0x20d4279837d15de)) (q (w 0xe8442d890f1252 0xe8619687710fa6 0xe84756838b1d79 0x56c21787d30bce) (w 0x11440a6869100b6 0xf5c38886870b7e 0x13cc32c877115de 0x15b43a8847680b7)))) (q (q (q (w 0x2eec408438b86fa 0x16c32d865d0716 0x17ec64980470116 0x1a1c29c8327068e) (w 0x5341eb871108c2 0x10bc4f0832b0fa6 0x19643b884f315de 0x118418c81f902b6)) (q (w 0x276c4f08aef07ae 0x16e32c877109e6 0x20b21c5c6db0299 0xe2c51543a18226) (w 0x17e40a6438b8e96 0x15b6279838b8716 0xdf452a8c2d1451 0x12e22fcc92f00f6))) (q (q (w 0x1a3c3f945fb9d6a 0x19fc0a6465b8fee 0x19fe1c585110cbb 0x309236dc7410715) (w 0x12ee25d8aef130e 0x16c2fcc5f90fed 0x57433f86db0fa6 0x16e1c585110ada)) (q (w 0x47c23b837d1021 0x51c36889e30bf2 0x213402384810116 0x10bc02d8cb11b86) (w 0x1f4c36d879d0976 0x5540ae83190cfe 0x14444ed89e102b6 0x335202dc56d0716))))) (q (q (q (q (w 0x304420e8461183a 0x1de428889db13c2 0x14ec193867d083b 0xe2c288814d0656) (w 0xbda02dc05b0ada 0x295447f44bb82aa 0x2cac3eb456d8fce 0x25f408884ba8bf3)) (q (w 0x12ea33fc68916de 0x19fc2fc44bb988a 0x5740aa805b1b0a 0x66c3d545f98716) (w 0x1b6e21d8ad88cff 0x270c49487cb116d 0x3ab44f347118d9e 0x1c446cb837d076e))) (q (q (w 0x17742ed8ad5008e 0x26dc088868d197a 0x2f6a388cc450da6 0x1c4440b84930fa6) (w 0x311436889e3085e 0xedc5dd88128e23 0x1b3c50c8711097a 0x34b2388c111188a)) (q (w 0x124c3468a290bb6 0x176c74c47418ff2 0x2024249868d1452 0x220a388c7410e22) (w 0x151c2d485a303ce 0x25437587750f32 0x4ca04acba30802 0x1a6c03284e90172)))) (q (q (q (w 0x1b7c50089cf0ec6 0x19647d88d710a6 0x194265843514c5 0xeec1da803305aa) (w 0x235c429868f012a 0xce249803511f6 0xcc6be8319115d 0x1b44364878b0d86)) (q (w 0xddc1be837f0d9e 0x124c5dd8a29028e 0x202441587e71202 0x5540ad805b0a2a) (w 0x106a019c38b02ba 0x50427189df012a 0x286436483b7161a 0x1b4436186cf0f16))) (q (q (w 0x19fa01ac1111d26 0x22e40dc80471db2 0x2b2c03180510632 0x24a41dc80d70802) (w 0xd443189190fe2 0x10c41bb837d06fe 0x1a3c249811f1452 0x44436889e30da6)) (q (w 0x11c76c8ce8806b 0x2044031841700a2 0xdfc21e8acb1402 0x138c270840706fa) (w 0x2c345d18b03097a 0x204c40687d5076e 0x286436980350ff6 0x44474986cf0f16)))))) (q (q (q (q (q (w 0x12ec297868b0a2a 0x5540ae87110066 0xd61c5805b02b6 0x46c3b184ed175d) (w 0xddc2008acb0dbe 0x10c451480d717ea 0x1fe441a8bbb0926 0x209c40d882f0fae)) (q (w 0x12ec36889e3006a 0x5740aa815b0a2a 0x1a3c25c80330716 0x219c24980d68067) (w 0x1a3c32d8815123a 0xc9c52b8e60806b 0x17642e38d2516c6 0x16c1fa83b1006a))) (q (q (w 0xd61c5815d02b6 0xfec2fd83471bf5 0xbda028c38b02ba 0xd43a2897d188a) (w 0xd6028838b02aa 0xc9c5098c4d1bf5 0x171c346856d0a5e 0x23f448189050bb2)) (q (w 0x16c0198051006a 0xce347838b02ba 0x167c6c582df1ae5 0x56c02d832b064e) (w 0x285c019838b02aa 0xd61718d408067 0xe2c019898b0975 0xcc0ae805b1b0a)))) (q (q (q (w 0x66c29440338716 0x9041938c930436 0x1fb42fc865b0bba 0x1d4045807b0fba) (w 0xce1c5815d0066 0x1d3c2ee8a870699 0x1d4019808b008e 0xc9c03d8a4480a3)) (q (w 0x1d40458047150e 0x18e028814d0d16 0x203c48b84930f21 0xd41a6871b0336) (w 0x86c64982c105d2 0x8fc3388a871566 0x534345807503fe 0xcc031838b00a2))) (q (q (w 0x3ba46bb40359c96 0x35240ff8c911842 0xd341938d8b0632 0xce19680330656) (w 0x1a2c1228d250019 0x18e19584b280a3 0x1961c5878d00b6 0xcac33e83551921)) (q (w 0xc64019803500b6 0x1e342594035864e 0x363a04ac3270656 0x1944c483b701b2) (w 0x32442cf8d77023a 0xc943a7832900a2 0xc64019805b006a 0x22ec34788be806b))))) (q (q (q (q (w 0xcc01a865c80b7 0xce195832705d6 0x3b201ac2390305 0x164c29a89f7197a) (w 0x1c645ac8dd71592 0xc8469186431406 0x39040f9817f02fa 0xcc27b406583f6)) (q (w 0x1940f785f500ea 0x2e614b87da80cb 0x35e40182db117d 0xcda06cc1cb0749) (w 0x72410e40ed846a 0x46e023868b0d3a 0x4ce002800b0121 0x3c0a0a0c2890175))) (q (q (w 0x262c04b414d8596 0x72628c888e812f 0x228c46882cb1271 0x245437e8938848b) (w 0x7ee0fd8b5885ab 0x135a16fc23b12e5 0x16f2171c4d318d6 0xaba0f8c5b503e2)) (q (w 0x260c73742e98f62 0x22ea175c2e50eba 0x2d7c18642f78812 0xd562bf8e12869b) (w 0xd461e783510bc9 0xc0c02581e30385 0xe4c0f441e3860a 0x141c21285ae83d3)))) (q (q (q (w 0xee61768db68717 0xf3e0458cff07ed 0x234a200c015012d 0x5452544079716) (w 0x230c46589d2882f 0x20c441489d28837 0x1e3449144258a12 0x10d66be8cba8863)) (q (w 0x324204ac5110129 0x25418c8d8f0db6 0x144419583270b3e 0x1006200809589b2) (w 0x20e221ec5110a12 0xc846c544b99656 0x12e421d8b430222 0x25400a84d9087a))) (q (q (w 0xc8421a41118a12 0x54088859f1652 0x2562888509012a 0x1e3428883210965) (w 0x14442848401012a 0x542888096812b 0x10f418e8094812f 0x1d40458eda812b)) (q (w 0x278403141118d16 0x25404b83270a22 0x2ee459f884e80c7 0x326c390825f0876) (w 0x1ed4648859f1aee 0x1440068011000e 0xcac6c78c891a92 0x2544f0868b064e))))))) (q (q (q (q (q (q (w 0x144403180970066 0x25e0438aca80c7 0x100640482c91189 0x12ca21ec32d00c5) (w 0xcc404a89e10a22 0x11046bb44b980c6 0x14454d8d8f023a 0x10f42858a190b3e)) (q (w 0x12e428880630662 0x32c061813e80a3 0x3a1444b40cb850a 0x1441978062850b) (w 0x24dc6df87f480a3 0x2a6c096406391a6 0x33ea096c2ff13c2 0x16fc1fd83e30bde))) (q (q (w 0x5404e89b8887b 0x1dcc122444191a2 0x4b225cc015067a 0x14404a8511063a) (w 0x4b60458416812b 0x14602883210129 0xb6c41080331049 0xce42db4095859e)) (q (w 0xce6345860d0c1e 0xcf429081e90a3d 0x1b24391876b067e 0x39fa0f4c6cf0d9a) (w 0x105e2908a8d0912 0x79405b828b1729 0x4dc09a833d067e 0x2c8a05bc6cb0e52)))) (q (q (q (w 0x2543fc41378226 0x7961c78734812b 0xb1c43e8df70d45 0x20c4f8428b8586) (w 0xf542d140838372 0x69c2b541b9879a 0x369477141af835e 0x25dc33c43cd9406)) (q (w 0x22e42a288b68977 0x132e65f88a0897b 0x138634583a50049 0x2b34205807b1a51) (w 0x13a63b88c1c89c7 0x38e205ac3970169 0xfe44f889d10b42 0x32721cbc37d08de))) (q (q (w 0x7ec1e644ed8bbe 0x1f943f6833a879b 0x278405c44f78faa 0x26244b78d428173) (w 0x24bc614890c8a0f 0x23fc5fc892c8a33 0x14689452f8fde 0x5434885c88a6b)) (q (w 0x71c11e8c988a8f 0x1441d9456b8332 0x14d607485348767 0xace6448d490565) (w 0x3c422b6cb531219 0xccc1fb45a18bc6 0x31e2108c0750422 0x1dc6da43338e76))))) (q (q (q (q (w 0x26ba03bc1470286 0x921fbc143059e 0x2b7c55245af8a22 0x8b44c745c98a76) (w 0x17d61958d8e8bcb 0xb140bc45f9864e 0x275c77f86dc8bf7 0x222a32dc58b0da6)) (q (w 0x19762fc801518fa 0x234a33ec42311a5 0x1a24394833f867e 0x205a33fc5f9002a) (w 0x17e433e468f9ba2 0x1a4608b8b288cfb 0x1b2e1be848b08f9 0x116a36dccab0cb9))) (q (q (w 0x177461a471198a2 0x1d061798dd88e77 0xcfe10f8241067d 0x29f23a5c5bf1c0d) (w 0x3a34290444d889a 0x1d466fd83fb1b1e 0x2e7219fc33f0cb9 0xbb415c4763830a)) (q (w 0x244c39f8b288573 0x38cc10c477380a2 0x244c39f868b0cba 0x1cfc719477580a2) (w 0x7723c6c0511226 0x8c449b80ad0ea2 0x24144aa808702d2 0x23c443588bd023a)))) (q (q (q (w 0x234c32e89231242 0x1acc3b5814b05de 0x244c3b980450e7e 0xab4163831f00a2) (w 0x197410d81851246 0x27443558a4d0d16 0xbbc46987750f1a 0x144489873f0296)) (q (w 0xfc27e890485df 0x1a4029811d027e 0x37c18d82eb117a 0x248c17788a51b1e) (w 0x1dcc084865d11e6 0x14e3fa87750296 0x86c0c280bb055d 0x29343558075010e))) (q (q (w 0xa1c17588a513a2 0x43445e83871b1e 0x1fd40298839021e 0x1a2c32e88f311e2) (w 0x14448987730e7e 0x244c39f8b2e80a7 0x101a029c05300a2 0x1a633d862b0582)) (q (w 0x161c377807b0031 0x1adc034893b02be 0x17dc2bf83990e6a 0x197449088f1081e) (w 0x1dac35d821f01de 0x2c144db86b30f3e 0x2ddc4b784590902 0x6602889130e7e)))))) (q (q (q (q (q (w 0x1c8c00c833f126d 0x244c39f80530d66 0x14461e401980a2 0x1a41218c3a80d3) (w 0x14448980530cba 0xfbc59c40198032 0x1cfc67c896f149a 0x6600c80511226)) (q (w 0x1a2c32e8e33150d 0x6402889130e7e 0x21c34886a68033 0x2c144db8cb70102) (w 0x2c144db8cb503ca 0x1a600c86da80a7 0x2484478886b00a5 0x2ddc26e896f08b2))) (q (q (w 0x14e03489330e7e 0x273206fc1b10425 0x178c49687d11102 0x2c144db865d0d1a) (w 0x2ddc26c896f0902 0x24142f3873f0032 0x122c49d405380a6 0x14e029873f12de)) (q (w 0x19742ee80190d19 0x14c086c93701df 0x64682865c80a7 0xbbe6e1893683cb) (w 0x30ea146c28d1b1d 0x14c00c865d1b86 0xc6e0f98d6e80a7 0x363a18fc3350845)))) (q (q (q (w 0xcdc4698239064e 0x24b211cc65d043e 0x5743fa81e514aa 0xcfe1fd80531226) (w 0x8e419f8ab30be9 0x10745ed89048473 0x244c29d848103ca 0x25d219fc01900a6)) (q (w 0x126c49d8d3b073e 0x79402989130932 0x1fd21c3c481002a 0x24dc1c38cc701da) (w 0x248c4e9853b067e 0x14c489801911e6 0x26243a188d3054a 0x205a19fc239002a))) (q (q (w 0x244c0acc1591b36 0xe1e359872300a6 0xe1c1cccb2f0fe9 0x8e400a88d3067e) (w 0x23cc49189d28473 0x205a19fc0531226 0x36ac164893b0946 0x5402989131716)) (q (w 0x2d2429c4387866a 0x6419a8015067e 0x244c11c81e5125a 0x3b942cc440780a6) (w 0x1844029891303ca 0x101c46982410bba 0x14e2203c2390cba 0x64479892313a6))))) (q (q (q (q (w 0x103e11c80531226 0x101c0f2815d1a9d 0x244c11c833f0a7a 0x1fd2211c01900a6) (w 0xe1c391823502b2 0x108c00a88d30d66 0x64207833f0a7a 0x24dc11c80531226)) (q (w 0xeb43474159880e 0x56402989130032 0x8de28482368473 0x43411c87010fe9) (w 0x24b43df8904821b 0xd9c49983d703ca 0xfec4c489c106d2 0x566029891302b2))) (q (q (w 0x13cc41c87c31209 0x8e602989130a12 0x56429e815d0731 0x14c489810d11a6) (w 0x1a244be82390032 0x4342fc8014821b 0xb3c3c8406980d2 0x4dc05b8304821b)) (q (w 0x234c49088bd0226 0xcc00a86890d62 0x2de41c8069114a 0x1fd466384990fa1) (w 0x23cc491867f046a 0x234c0f280531226 0x179c03488a50066 0xecc4cf8816826f)))) (q (q (q (w 0x4dc49d8d3b00c6 0x234c47989230bce 0x14c48986b30f3e 0x1a44528033002a) (w 0x6432e82ef03ca 0x18c1d98816826f 0x23cc491858105b6 0x79449680531226)) (q (w 0x1a4452803311a6 0xa3449d40638bce 0x24dc33e82c100c6 0x241405b832101de) (w 0x14e426c850909e6 0x4dc02989130032 0xcc00a86b30f3e 0x2d1a00cc069114a))) (q (q (w 0x1a44528033002a 0x6424081e5125a 0x14e27a853a8033 0xcd400a865f10e1) (w 0x85418d8d6480c7 0x352a034c5e30336 0x178c10a88cb03e6 0x2de01981d30336)) (q (w 0x3146b08a771095 0x2dc4fa845b00d2 0x1a62f1803303a6 0x27aa05bc57f0421) (w 0x3be46285d1023a 0xcc00a8e331465 0x231c4b4872a826f 0x135426b84d90a22))))))))) (q (q (q (q (q (q (q (q (w 0x326c6b885b311aa 0x72c6b285e3002a 0x212c06280c90336 0xcc4fa813703aa) (w 0x2dac6b88de682b3 0xcc0cd849311aa 0x79450e80ee83cb 0x359403488a902b2)) (q (w 0x39c40280c90396 0x27d409b81d51096 0x1d52077c0750066 0x124c46285d11836) (w 0x144459b41e5900a 0x135426b824309b2 0x326c03d85b30fc6 0x2ba424981e502b2))) (q (q (w 0x2a74173829f11aa 0x39c40280ef0436 0x75442580c9018a 0x66c46581370396) (w 0xcc03488a90bc6 0x2352062cd6513ea 0x20142bf8d711d4a 0x32942768e030afa)) (q (w 0xc017802701d2 0x27d46b282c1018a 0x178c0cd8033002a 0x11bc33140c580d2) (w 0x26dc05b85f681df 0x10343598b050f3e 0x28cc11d87e3043e 0x15ec0828c9511a2)))) (q (q (q (w 0x314465801504da 0x31462d803310ee 0x1a6019887700d2 0x3b1410a82950155) (w 0x178c0cd88cb00d2 0x1a60198877018a 0xcc10a8cc51a3d 0x284a055c5e30336)) (q (w 0x2ac0828c9503ee 0xcc465854b04de 0xcc43b8069018a 0x2de2f18d6a80d3) (w 0x178c633803310ee 0xcc43b80690aa2 0x66c2d88cf6818b 0x21dc03485510b42))) (q (q (w 0x2cbc3f141378066 0x1d6409b859b0486 0x86c34e81050016 0x66c4658015018a) (w 0x21dc03485510bc6 0x36ba062c30b0066 0xcc0ee817b01ce 0x27d40178d6a826f)) (q (w 0x1a42a880c50b42 0xbe01988770bc6 0x2da062c3330cc5 0xbc034855101e2) (w 0x2f5a017c03310ee 0x15c11e800d05ca 0xcc01388cb0122 0x12141da8734804f))))) (q (q (q (q (w 0x25d470f887b091e 0x347c2a180171676 0x15ec10a80ab0362 0x27d44548251052a) (w 0x542bf8027157e 0x232446088491196 0xbc03488cf0bc6 0xcc46a88770336)) (q (w 0x388c00640278582 0xac0488057047a 0x178c46580271462 0x9e01988770336) (w 0x3594762826f0af5 0x180c5738d188057 0x3e41598c43047a 0x66c465802b004e))) (q (q (w 0xcc01788770bc6 0x8540f78c92804f 0x21dc2f1819b1196 0x15fc3d040ab8066) (w 0x2de3f188d1002a 0x2dc518837501dd 0x234443b8015043e 0x9e01987e3004e)) (q (w 0x212c0be802903b9 0x9c10a80570156 0xbc09980690bc6 0x9e01988770336) (w 0x28cc0f68e231929 0x178c0cd80270436 0x1f8a013c03310ee 0x9e019802700f6)))) (q (q (q (w 0x8ec64a819b1c45 0xa6013803310ee 0x1a6019829d05f9 0x3b1403481ef1ae1) (w 0x9ec64d89f501ce 0x85402b802f1096 0xa40ce85e30336 0x9e0198877004e)) (q (w 0x2092014c5df1c09 0xec4180402f8226 0x13fc21784d300d3 0x2de08480ab9a9a) (w 0x1b7c12d84390c49 0x2f8c3ca87970d36 0x7ac0d685e90b8a 0x31841c88049003a))) (q (q (w 0x1a2437d8d1b041e 0xf0c5338b0512e2 0x1262a28e1f07a2 0x14ea077c46f1969) (w 0xcac4a840f18a12 0xc0a0accdc701f3 0x1c3c3588c631ba6 0x137450041ad84be)) (q (w 0xc3400c41dd89b6 0x7b6028868c83cb 0x7de1ae83590b1d 0x84648185e50fcd) (w 0x8e615688790e19 0xd24539869518b1 0xfda12dc0470c02 0xa3608782cf1df6)))))) (q (q (q (q (q (w 0x59c3518db515b9 0x6340c382070366 0x6ec474891915b6 0xcc02382ff0a5a) (w 0x1a542a341b3802a 0xbbe3a68930840f 0x13cc028841d03f1 0x1b44355828c85fb)) (q (w 0x22840aa88351626 0x23a448c80150066 0x8e2146c207121e 0x12043e98929031e) (w 0x2284167828d03f2 0x246c47580150066 0x8e6103890f00a2 0x33f40fc89d31d11))) (q (q (w 0x14411c881302b6 0x5445c82ef1d1e 0x243c48d88eb03fe 0x35da11cc931040e) (w 0x8e4146c3150626 0xb140d94239802a 0x196c5218af10367 0x20d43f887930116)) (q (w 0x56c0aa815d1026 0x246401988a103fe 0x179c18c88b911d2 0x54103890f0472) (w 0x11cc3ad8cc685df 0x228412f8adb0032 0x22e447489190066 0xbbc61f80150632)))) (q (q (q (w 0x23ac2f38e431236 0x81c487823900a2 0xabc0d982aa8627 0x1b4c35589d70626) (w 0x7fc04581470da2 0xc6445c80331142 0x93a0d9c813002a 0xbbc0d982f50766)) (q (w 0x243c11c85e71c86 0x54475891b040e 0x96c00a41b383fe 0x1424770420783fe) (w 0x22da11cc4d909e6 0x93e156818f0fa6 0xb3c65b87450e1e 0x126c3f0880300fa))) (q (q (w 0x14f460883fb0852 0xbf4457805103f2 0x3bf212dc8ad116a 0x1f411c42ef8496) (w 0x14c41d582ef0fc2 0x16c0fc825b13a6 0x14b402881ff1d1e 0x22d445680150066)) (q (w 0x1f120fcc1b30376 0x288403e80190876 0x22bc66383a70fc2 0x13cc28089d30a62) (w 0xfec45a88ad09b2 0x32dc4f98c2a8473 0x2d6400c8c0f115e 0x12043e4807d07c6))))) (q (q (q (q (w 0x14ec3f08cf5085a 0xfec11c85c9158e 0x22d40fc8349187e 0x6cc0dd8015115a) (w 0x7e600a831900a2 0x634130825514c9 0x8e615682ab030e 0x540fc8319040d)) (q (w 0x104c01b86ea83f3 0x4c409a806708aa 0x2994069810b017e 0x59c57882c502f2) (w 0x6340c386d1036a 0x1af436786c91486 0xde03c81470da6 0x56424084f91549))) (q (q (w 0xdc15382390032 0x290c36886c30d56 0x1f845858079028e 0x5540ae88031046) (w 0x81c539805b02b6 0x22cc45688b51156 0x5401983dd0a5a 0x6cc0de81bb02ce)) (q (w 0x1aac127403783f2 0xb3c02881470da2 0x200c3f08e8f00f2 0x81c0ad815d0e9a) (w 0x6cc0dd81ff002a 0xde1ee803703f2 0x5401983dd111d 0xde0d981bb006e)))) (q (q (q (w 0x376a02dc5631d05 0x1bdc776406789e6 0x22c37c820e80f3 0x18d400c40bf831e) (w 0x42e37a814281a7 0x1e02098c6d70029 0xc9c6c58c910116 0xdc18c832d0656)) (q (w 0x13cc4ed4037802a 0x1874069413580a2 0x32e20bcc42f0a86 0x17220c3c71b0d2a) (w 0x1440ae8c3f1c5a 0xdf421d82e8831b 0x4d412f818f11b2 0x18d42ef801911ce))) (q (q (w 0x7fc4568a6100e6 0x3c1ad835d006e 0xcc44a83590026 0xc5472441b3802a) (w 0x20fa0d9c1b3002a 0x371c1a6849f0a96 0x3e20dec01505e2 0xcc18681bd0aba)) (q (w 0x1db410840f9802a 0x2a9413581b10116 0xdc07c80190902 0x14461f8015031a) (w 0x2a743a941bd8366 0x3e40de8ac1001a 0x6340288ab5006e 0x6f600a81ff0366))))))) (q (q (q (q (q (q (w 0x173455286850a75 0x6cc0288037037a 0x293a0dec0150656 0x97c0898a0f0582) (w 0x109418c8c91031e 0x22744f088fd122e 0x6f40c0836b02fe 0x1445b580f90032)) (q (w 0x6f601b80150066 0x158c2b084f30d0d 0x33d43e48c3083f3 0x13cc3bc818d0a76) (w 0x7e4288801501f2 0x6cc01b81bd040f 0x2dac01b41b38e9a 0xcc5858d90837b))) (q (q (w 0x1a0c632420f802a 0x84600a80330a66 0x24ac3f78a491751 0x153c2dd83b1144e) (w 0x1e211cc0370c2a 0x6412f82390362 0x1e6045820f16b2 0x31942408eeb0a5d)) (q (w 0x16b4340830d181e 0x55401980790b56 0x175401b808b07ba 0x1d340de8211068a) (w 0x1a340d9801502ba 0xec468885f280f3 0x2ea426183eb079e 0x1b740d8810f006e)))) (q (q (q (w 0x227c44787df045a 0x5620dec0150066 0x5663218363154a 0x227a0dec5650379) (w 0x26dc0ac81bd16d6 0x162c36986ad13ae 0x208456883dd111e 0x1e444e88951146)) (q (w 0x57401b81ff0066 0x6cc3a6801502aa 0xc9c00a407980a2 0x6ce2178bb282b3) (w 0x308203cc0790e9d 0x7fc00a8d490632 0x1e419581bd806e 0x2daa03cc159002a))) (q (q (w 0x6f20acc03700a2 0x33f42cc8af5064e 0x56401b85d902b6 0x14400a80790e9e) (w 0x8c09e8100806f 0x2941d48041000a 0x14429d853f0182 0xbd4251815b14da)) (q (w 0x8e00a8079006e 0x61a01bc9ab0031 0x1d3400a8527064e 0x8e01181310046) (w 0xc9c195836f1925 0x5401180470bc2 0xcac6988c928083 0x8c02385e1064e))))) (q (q (q (q (w 0x13043464079802a 0x11c3428058814b 0x1e405280410046 0x10601180470bc2) (w 0x178402089e11925 0xc9c01180470656 0x1c7458a4041802a 0x641d881131512)) (q (w 0x81c07c81f10b3e 0x362c3da8c91030e 0xd1c01a874f0ffe 0xcc2f080410482) (w 0xcb41958023008e 0x10600a8319064e 0x11c12081ed030d 0x54193832b0046))) (q (q (w 0x1cdc066859e80b3 0x181c4e986870c6e 0x31ec61f80191aba 0x14402c85e3149e) (w 0xd43a78d8b030e 0x11c12083470686 0xc9c196832b0046 0x1e8a01ac041002a)) (q (w 0x2a24182801904a2 0x44c43a87610d62 0x136434184f30b3e 0x35dc0c1832d1b16) (w 0xc9c01180470082 0x84a020c0150656 0x34003818d0122 0x1044f08a9d1912)))) (q (q (q (w 0x60c01a8023008e 0x7b400a83270656 0x11c385874e801b 0x54193832b0046) (w 0x42a006c035001a 0x43c41d4023821e 0x1060068130806b 0x340208349030d)) (q (w 0x3600a83270656 0x1060df83bb0b51 0xcac019800d0f69 0xc646488015064e) (w 0x3600a832b064e 0x6200ac62f0031 0x345a340598976 0x10141ff809680f3))) (q (q (w 0x1c3c6e28a4c812f 0x24e2052c00d0d12 0x84c64c808f1296 0x87c05240c1843e) (w 0x944453800d12aa 0x39c446a8ac30622 0x6640608954814b 0xa0c006803311aa)) (q (w 0x24ba060c005014a 0x296c05280191772 0x336006825113a2 0x2b9410e809b0121) (w 0x2ce416081850902 0x24541be82ab12ce 0x241c650868b0a22 0x644978935019a)))))) (q (q (q (q (q (w 0x23dc6288251014a 0x9dc45380c3019e 0x1a2438780c10eca 0x18142ff409b801a) (w 0x9c4052854f0136 0xc446d980c10eca 0x2960068e328137 0x2342060c27d0031)) (q (w 0x2ca2061c00d12aa 0x21c6a940cd801a 0xff43578487028e 0x3345bb898915c2) (w 0x3446488c11092 0x354c57e8e7e81f3 0x2ca4080c00d010e 0x3446488c11092))) (q (q (w 0x209407c800d149a 0x4c602880f9918e 0x28d209ec00d1631 0x2b3c0a341598d16) (w 0x29b20adc0751bce 0x26ec0a44183847e 0x86410a8075030a 0x31f20a4c68b0362)) (q (w 0x6360238187801a 0x25ea0dec68b13a9 0x1a2c75441ed801a 0x83e0068988840f) (w 0x2cba108c00d1499 0x11fc4684213801a 0x97c16181e2845b 0x284c00c41e38356)))) (q (q (q (w 0x93e2a5834c8473 0x6212dc26f0031 0x191c00c426b84ea 0x9d6325801884df) (w 0x6213bc62d0031 0x18cc00c427d8c62 0xb162a580188507 0x1542174c99b0031)) (q (w 0x18a400c42ef8c2a 0xbd6006834085e3 0x147a182c00d0a45 0x190c00c430d801a) (w 0xc4e32480188623 0x199a18ac00d0cd9 0x34334431b801a 0xcce2228018864f))) (q (q (w 0x17ba19fc44b0031 0x342904341801a 0x9e613c80188687 0x62140c6150501) (w 0x3419e427b84f6 0xd1600685f6867b 0x2b821a3c6150a9d 0x2b5400c4349801a)) (q (w 0xd8e0068b10869b 0x621b4c00d1319 0x3459e438796b2 0xe665c180188723) (w 0x2ce21d3cb8d0031 0x1d6c00c43a9801a 0xed630a8656875b 0x1aca1e7c00d16cd))))) (q (q (q (q (w 0x344b543d1801a 0xf760068bd887af 0x27421f1c00d0d11 0x341e143eb801a) (w 0xfde0068b048787 0x621ffc00d10a1 0x2d0400c44059542 0x103e30a8c26880f)) (q (w 0x62209c615181d 0x345e5441d9782 0x109630a8be88847 0xb42216cbcd0031) (w 0x3437942d1801a 0x1116006896e8873 0x2eaa225c00d12cd 0x3463c446f801a))) (q (q (w 0x11fe508801888e7 0x6224cc00d16ed 0x1c6400c449f963a 0x9ce13980188977) (w 0x62261cc530031 0x3438b44dd97ce 0x13e60068d9a89db 0x2ae2280c00d1649)) (q (w 0x34548451f8c2a 0x148e50180188a43 0x62293ce110031 0x2d7c00c452f9c1e) (w 0x14ce0068e208a63 0x2d1229fc00d18c1 0x346e74547801a 0x153e0068afc8a97)))) (q (q (q (w 0x62105c00d0415 0x34256454d8a9a 0x154630a8d22895b 0x1d4a2bdcae90031) (w 0x3417045878c2a 0x166e4c3801885c3 0x1dc21f3c61507cd 0x2bcc00c459f8c2a)) (q (w 0x16b665880188b57 0x6220cc4190031 0x340400c446d88da 0x16ee0068d948b63) (w 0x26e2233c61508cd 0x3428d45c9801a 0x174630a8e028a37 0x308a2eacac30031))) (q (q (w 0x12cc00c45e58c2a 0x17a60068b8a8967 0x622f7ce570031 0x375c00c45f3956e) (w 0x17de51080188beb 0x3bda2fccdd50031 0x340af46018c2a 0x180e0068e1e82bf)) (q (w 0x34ca131c2630031 0x343e04605801a 0x18a6006872a8c0f 0x1c222b7c00d0add) (w 0x182c00c462b8c2a 0x152630a85488c17 0x62316c6550031 0x185460542bd857a)))))))) (q (q (q (q (q (q (w 0x18c630a87368c5f 0x35d2250c6150941 0x1cf400c4633801a 0x190e50380188c6b) (w 0x62171c61505c5 0x254400c41fb83f6 0x19260068ba08c8f 0x105a325c00d174d)) (q (w 0x18540654417801a 0x7a600681e88197 0x20a21ec00d0879 0x347184083801a) (w 0x195e0068d668cab 0x339232dcbfd0031 0x3428c465d801a 0xe5e00683968a33))) (q (q (w 0x6229ac6150a69 0x185428343cd879a 0x18542744507801a 0x1856006869089d3) (w 0x62062c00d0189 0xa400c402b8056 0x12600680488053 0x3ba231c4630031)) (q (w 0x3a0400c400d801a 0x66127801881df 0x15da063c941018d 0x1a2c3ed8d490abe) (w 0xa660a58298849f 0xc7a0a8c1511229 0xbbc64d465f8592 0x1514520466783aa)))) (q (q (q (w 0x112c45b466987ee 0x160468d466d9172 0x22dc0b0888e8cfb 0x10546ac41619172) (w 0x1a0626c83488cff 0x1a16448825f0a91 0x1a2645d86fd1161 0x1a3e45186fd1131)) (q (w 0x1cc2348c4810691 0x224c420889b092e 0x103a34ac30509ce 0x1a52359caef08c2) (w 0xf8c107897d0e86 0x1a562408821114e 0x2b8c44f84cb176d 0x1acc1f583e7153e))) (q (q (w 0x1ade32c88a31136 0x1aee60e85d9103d 0x100c37587870d6d 0x139427388931136) (w 0xfec45186950d76 0x137c44b8481060a 0x227444a84d91042 0x139603c889e89bf)) (q (w 0xbbc26f868b0f8e 0x227445186950d76 0xc141fd84d9112a 0x137e2408a930902) (w 0x1a4426f83d10ed5 0xefc27d841289bf 0x16fc32444e786da 0x1a563e6820e8c93))))) (q (q (q (q (w 0x1aee24086b7912e 0x3c141f38b091001 0x225444e88a7084a 0x137c44c84f300a2) (w 0x2c4c44746bd8d76 0x1af435788910632 0x75a35ec821041e 0x15d423d85d10272)) (q (w 0x1bec1ba837f06ee 0xf8c1d4889f0e86 0xbbc03c866f041e 0xf9c27386871142) (w 0x13cc35e8aa50796 0x137c44c80510d76 0x225444e88411136 0x42406641398902))) (q (q (w 0x11ec2178ddb07cf 0x227444a8aa509e2 0x83c3a18c2b112e 0x19ac10844df8902) (w 0x225c1f384d089e3 0x1d0c08f8c2b085e 0x1442848481041e 0x4e426f88a71002)) (q (w 0x270465b889689bf 0x147c450866b07f6 0x12841d9844f041e 0x14426f84a3029e) (w 0x128e09c8895113a 0x2262191c3230271 0x137e26c84a30d22 0x15d609c832d1121)))) (q (q (q (w 0x19be24084a30d1d 0x225a33fc67f0d25 0xc0c08e8619016e 0x22842c481b715d6) (w 0x18e433f88a314fa 0xc6c16982d90c6e 0x224c420889b062a 0x1c8c453888f0272)) (q (w 0x1ac41f58a5b0f76 0xf4c1fb8a8107c6 0x1dac2408a8d0692 0x2de251889907a2) (w 0x159423789a50995 0x1e1439a83dd08aa 0x210444d86b90d52 0xf443dd84811126))) (q (q (w 0x88438a43158bce 0x19bc18a8693043e 0x18c1eb82d305b2 0xf4c05b857f072a) (w 0x15d4546834907f6 0x229c1e887230ed6 0xc8c25188990902 0x4ec6ef406389be)) (q (w 0x2842a040b781c2 0x28601f887f00de 0x1bc58480b701fd 0x386128827c816f) (w 0xc5c448839f0679 0xcf207fc957111e 0x54c6dd413b8e46 0xcf44ae84b6862b)))))) (q (q (q (q (q (w 0xcb42168891073e 0x10a466388a3075a 0x54c1c58dbd19da 0x225402883150946) (w 0x1c8c07f4317913a 0x225c10786af07a2 0xe2c18b853d09ea 0x14444e88951b7a)) (q (w 0x231a07fc4f102a6 0x122c1a443179b56 0x235218bc3170637 0x11c18b87f70caa) (w 0x87c1248247047a 0xe5a123c4f309b2 0x24d4446892f0116 0x2fbc2ed85dd1c52))) (q (q (w 0x109c30942498ba6 0x11b403e857f0fd2 0x31b448683eb072e 0xc6c15288c7121e) (w 0x176c124832b008e 0x91c5f78e290bba 0x27dc27984d90ba6 0xc84530407d82fe)) (q (w 0x4c1ad835d0506 0xc6453f8608848f 0x237412386370b62 0x1364279807d11ee) (w 0x16ac268407d854a 0x327c23b42478986 0xfac4f183d70596 0x94c11280888493)))) (q (q (q (w 0x29a46ce80830e3e 0x31b4486852105ea 0x3aec46389fd121e 0x1ca415282490916) (w 0x2a7c1f1870f0df6 0x37b4145408987d6 0x29a40418d9d067a 0x24bc6c988d5117e)) (q (w 0x23d4492886f126a 0x1c3c37d8729054a 0x120466e408387c6 0x5fc04182490112) (w 0x10bc653804703c2 0x1a2c2ec8cbd048e 0x18dc19584070a52 0xa9419085b11946))) (q (q (w 0x1f62e9807d03e6 0x3e419e82cb0e09 0x2aec1f1872912fa 0x16c403e85db0e5a) (w 0x5fc20382a50642 0x1f62e9832b0662 0x164c041cc390c25 0x17d40f98bdf0113)) (q (w 0x1f40fd831109f6 0x27da03ec5d302fe 0x7cc2e9817f0112 0x20a401188ac8113) (w 0x13fc03e83210112 0x42408540898d06 0xd6445684d501f3 0xa9c310422586b6))))) (q (q (q (w 0x22e425e8d1b063e 0x296c54f88b71152 0x4244de424787d6 0x91c12f810b0c46) (w 0x296c31b872d07b6 0x2f7c2bf832b07d6 0xd1c38382250b26 0xc842e98e4103de)) (q (w 0x224651817f00fa 0x4242178c4a848f 0x58412f810b0c46 0x91c34585dd008e) (w 0x5fc152857f0b26 0xfac52d8a9f0c6e 0x7bc1a38707044a 0x2241908ca31c82))) (q (q (w 0x1484215424780fa 0xa9412f86850d26 0x22a432a87e08493 0x339c2ee80470492) (w 0x89412386130c1a 0xd1c38383e30e52 0x7cc0f786370c9e 0x2241908ca31c82)) (w 0x1f419585d302fe 0x113 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,58829979648070),(8,125356406571155),(10,134155586650226),(12,1121525515335147634),(16,14026924169),(17,63225878470685),(18,123160269013145),(19,127005874454574),(20,1058472917166243954),(21,72846304054465343981478002),(22,68915671629080378624761991),(23,7084252335878412132379),(24,9187564043226314096814),(25,1581239),(26,1116978477548396571),(27,136903291977842),(28,5679728347962234942316563449118726),(29,188024206712923),(30,62870636662092568835793031),(32,1630361895557357579),(35,1425454),(36,156548001685547136136507382776407676731426),(39,247610677356250354299502420008),(40,1843423),(41,8302034752697594544285),(43,1071953480082833547),(44,75264635300050911911919730),(45,16443138220),(46,1441275038946558008),(47,1013431976445845649),(49,9150584978986440220726),(50,1121528810715930797),(51,123709756686490),(52,7505387883296789250697935456788507),(56,544755278406032920444406988938),(57,71939757254709658328088714),(59,14352854955127302537233),(60,843864),(62,1085487918330298423),(65,616567892931509489878135488688),(68,1121528813064658999),(74,702645112874147868),(75,279804675381667572573282623498),(76,2028404388097315963414624241598479),(77,74961887160650264221007992),(78,1080969473349263407),(80,4624946521289065194346043797512329),(82,143),(83,5050884557557899726109563908374667),(85,503678055113035390572941681966875486412827),(86,596756015787733446905841197195),(88,2271899778879121177442568313651206),(90,136128400686889749762659555718424179056646),(91,37887561902400022072082793538268536968),(92,14765416620),(93,282270278373146871828672757766),(95,56628540203050),(96,842266599142613106),(97,131954281152560),(98,4169432573505733533710),(99,91280983714334314741415950),(101,544749838977813500052443857011),(102,26),(105,124258908258418),(107,9150422813657874776121),(108,71939757272713061050212525),(111,792729752825872427),(112,134154512384051),(113,1121528813870391501),(114,8120967248),(117,1121499123901980838),(118,7583834129),(119,1121515066619011186),(120,1013431976445870237),(123,1504258906900275214),(124,85219869155383),(125,4462667441652123926058495919726737),(126,55616380669045303061651592),(127,123707273224246),(128,247617327739593363716338573327),(130,125356406612139),(131,616555801939071663091001532552),(133,63225878470682),(134,4464621029226359218201),(136,122607359049743),(141,70730388533077330768281646),(143,188024609194009),(144,222849156487367541195838472207),(150,12885286938),(152,122608432676928),(153,9866182799),(154,15101288643),(155,41210814433556603670356409465697288326),(156,977381185167450166),(157,27649384504),(158,385050),(160,282270278373169389826809610246),(164,767609270781078803043553042475),(166,8120705079),(168,9150593986731289845789),(172,8228090126223186968715),(173,8523413698174742093874),(175,4464621021529241034800),(176,7261682063565781206096727329161263),(177,80273610948643),(180,16616688747295328213824348773471567878),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(186,15772401679),(188,97863179329587),(189,873793445264703622),(193,9187347839653445312657),(195,47),(196,2089335797133173826439968242941962),(198,174),(200,8486502173637977514081),(202,10846928735012546469894),(203,10847144907794660253702),(206,1040428282691068039),(207,8781690634857973473415),(208,71939609680754869359984774),(209,1504313883556110433),(210,126456052375686),(212,105564793733135),(214,1072128918295813206576848109623),(215,1612345298024603689),(217,28791431256),(220,1630361895557537869),(222,8523400165387843002538),(224,163425616307353245215308726278),(225,262473513392659557448776220682),(226,10994736881380184383498),(228,9150449853955188408377),(230,8043645193034236928064),(235,284756435243629658348332335110),(236,837765199746654346),(237,1053937981860438154),(238,117269494288334069109948482),(239,1053944579064422538),(241,52174531574135881825906638357912756270),(242,1121525514999611506),(244,5821299173575732111565472804347930),(246,62129386946608),(248,1071985919098699956),(251,129205704024239),(252,15369773275),(253,136903963025522),(254,119860459298963),(256,777520040665255826518918438959),(259,1040456873214902444),(260,8781708621217057087630),(261,6510305305),(263,428),(264,14),(265,17),(273,8265145767050023076014),(275,196823789404263),(278,886437612163876186140134916160),(283,1013431975439212697),(284,1062978720179241074),(290,9150666030035837517881),(295,8523400163738776862886),(301,100617462112370),(305,14094344306),(306,132506923581613),(307,1085489568872742976),(308,1396179110363324454),(309,99517816004722),(311,136905640812658),(313,1121511768487010418),(314,16443154546),(315,134155586912370),(316,102816619585650),(317,100617327632498),(318,134154512908402),(319,837769598330101906),(320,837769598330101875),(322,981886985562406939),(326,128655813992554),(327,1360181098931675150),(329,15385107005820423782420),(332,542279700448223087761007190156),(336,8781677098768579002510),(340,1058470172212715693),(345,9187564043226448298156),(346,1080987066072694873),(348,1121496924475826326),(350,842273745968218226),(351,8412557571358731739286),(354,129208120270962),(360,175926222954521),(362,1117024664016584792),(366,157240632934428),(367,1058442131310518411),(368,74962256289212361784475745),(369,8191340768106445422707),(372,7158178972145177116786),(373,7158160958848662446218),(375,15705333875),(376,134705409581170),(378,175926222979120),(379,1080966171660525626),(382,8892357587952800907424),(384,7505387856700126030729720984199195),(386,193520556769360),(387,1414190210337841178),(388,72846451628423431014703246),(390,193520556802136),(392,16712114290),(393,16443416690),(394,68917073752784909808935057),(397,8120967260),(399,532536),(401,977383935691350070),(403,1693419988130267192),(409,120410819158130),(411,532528),(412,596758434229920724387456475306),(413,72846193360510994301034649),(414,21475369016),(415,120410684416114),(416,1657386792527921232),(417,193520556802128),(418,1657386792259289136),(419,15436898419),(420,6510313560),(422,1017928977057505394),(424,55497419007054343473973257905394745414),(426,1612416770911297606),(431,14499591248083033849922),(433,53332219740177),(434,11142914389993918423082),(436,3758546994),(440,3506368),(445,1085496717980680366),(449,6825804267362915459119),(450,1071983720075149455),(451,136905037152370),(452,15436669062),(453,616563056637872149712663191697),(456,66524144877593),(460,1121511768218574962),(461,1121528814205984944),(462,9187523502581048852632),(463,1116998272919207993),(464,8264843959346414444571),(465,1071984270166999240),(466,8781686107067412504746),(467,129757473316978),(468,720966),(470,1080992568530608242),(473,1026944423118971025),(474,1117022464725647475),(476,1121530462734835865),(478,56831271429371022594851248245039448098),(481,416),(483,1085496717980688559),(484,128656552321162),(486,136903963377778),(487,671814),(488,413),(491,66528238829624),(497,432),(498,8302034753246612160653),(499,155),(501,420),(507,424),(511,58830046847058),(512,8043645190834743615543),(514,124259646742642),(519,70730351792736862534729843),(520,117269494288329120636485649),(521,8191345281055814402163),(523,1010265461218782099575719600157),(524,124830593399779373712105501),(525,1013431425616576576),(526,1121515066753458290),(527,72846304054487886520139952),(528,59822521210098784730594229708680224808),(529,63228831555672),(530,1117022464725688435),(536,15369773170),(538,119859250954267),(540,292760367212609550),(542,111230030909170938604486760),(544,15975961337305821478959),(545,12470512453668838203410),(546,6510280784),(548,16711876789),(549,517972787932479526),(550,604187585733606005915751301296),(551,1013431975908974745),(555,112443752355270242096021554),(557,1058448728716075162),(559,1121528813870252208),(561,121510330515570),(563,1117025213840203891),(565,1040455773703159942),(567,63779392733266),(569,1657386792259026961),(575,136904365719666),(579,15052993577442018426946),(587,193522167455817),(588,6510313552),(590,7158165463548002771082),(591,1099002566443196530),(592,71032804631086301759873139),(593,1013429225384730678),(596,136354476007576),(597,74961702850853658038632600),(598,299615948062349129859136684098),(601,1026940573888905330),(604,96723216235200369813626927),(605,136904768422002),(606,8634112156672665083962),(613,8634112154473641828406),(614,292764215704494094),(622,75264340161154582020898930),(624,69521499773588983699030169),(625,6913007633),(626,126456051728438),(627,1058467972921270387),(628,614091105937177053527358849139),(630,3959832602),(631,8855270421928506237040),(635,72846082666500015677177872),(636,175926222970905),(638,8412710713539151020189),(640,4966629390),(641,5050916747325275241643025536123037),(642,8634112177563386011744),(643,1008926171016659024),(645,3408064),(652,12987624847057982636112),(653,63228093358106),(654,136905372786883),(655,614087176559287878363982798963),(656,58827831918639),(657,136903694680178),(658,1080983769819512859),(659,1058472918307479666),(660,9150670558927454077101),(661,3959832605),(662,8633913996085943459883),(663,124257096343666),(664,1121520564311597170),(665,517972787932512298),(666,6863013050369298194547),(667,12618572865941468323928),(671,26391433527334),(675,745531),(676,70730646814484620961644594),(677,206716307021912),(678,1058472919582482546),(679,794697),(680,69520097645399546329940083),(693,8892172917275381571719),(694,1035951069798907993),(695,999919524135051352),(696,837755302261776400),(701,1099007517198532722),(707,71335294308874645159362675),(709,157234122432526),(711,1058470170803527855),(714,136355549880550),(715,75264635363083714307678358),(716,136355080093896),(717,1017933924591100018),(719,1117025213437550707),(720,1040455772025577647),(726,8634076146574324047986),(727,122610244763801),(728,107214867447922),(733,14630912059),(736,8194979881215310306588647251050566),(737,32947139713123221101887532),(738,1639371844329504812),(740,29058670640),(741,9150670557278186627245),(744,1044962120431878259),(746,842273747041992818),(747,1099010266179010769),(754,70730351788197524349730931),(756,4362534960),(757,131956428898385),(758,4464621025927824416824),(759,1121520566660661362),(760,13577348635934797389872),(761,136904365981810),(763,136904768684146),(764,1121528813467705458),(765,1000285776991254174422194733081),(767,1062978719843836079),(768,8523183987107499745395),(769,58830449360938),(770,483357),(771,58830785044560),(773,1099002568859426930),(778,745491),(787,19193348113),(788,193522167455836),(789,916146359718113023418067058738),(790,56524034345510701504708722),(791,6899902032168378056819),(792,606659536323589121811080806515),(793,63779392602162),(794,120410818887794),(797,1117015864971198553),(799,616566986052641302224039329937),(800,1675405039931916340),(801,15369388146),(802,8855446045266509766737),(803,1121521663621824626),(804,1657454962584068113),(805,544999332492271641),(806,136349106503695),(810,4362461201),(811,58827831894042),(813,71032915325061543570718834),(814,8634085085595334041626),(815,4362526745),(817,1504264402646474766),(818,1932180594215043192),(819,589329280623054388290240168051),(820,517973337956999210),(821,100065222246415),(822,70730646787462470421659686),(824,1013416031379906705),(825,136904701403248),(830,108203325485551235583762470),(832,14831853656),(836,1080987068354199610),(839,1080987068085764150),(841,21475369008),(842,7718264920),(843,11806956645352945360961),(844,9150449851754151936050),(845,14351864145614343323654),(846,71939720181062681064751242),(847,14499438098204019736582),(848,9187505471138766872729),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(857,70730351792736862870274163),(859,981884782043136054),(860,14499591230488700059682),(861,981904027993137206),(863,53199119357155448965939336),(866,3514649),(867,130845172359183),(869,188024609366113),(870,3383583),(874,6863017558368784269427),(876,14794739135668052885538),(880,3318109),(881,8191345281051921670291),(884,10884029409635961733186),(885,14942313105852063088706),(886,10589548096580188274744),(888,3350827),(893,3547439),(894,7584096344),(895,93696215596106098189680687),(897,1071953480081825807),(898,1288165845353332856),(899,132506923581610),(903,3547447),(904,581890458266250536892253683846),(905,80273610948709),(909,131953476337776),(911,1612345298024587311),(912,1035908187906162790),(916,3547457),(918,132507124760749),(919,1080944184179867760),(921,7302553858654636807934968194465862),(922,15052993570294320398402),(924,911195808523720590460904546375),(925,1085463728604979342),(928,75264192587193745604518041),(929,3514711),(931,131956831289415),(933,8892402614600272584813),(939,13208413755560453562471),(942,100617461899411),(943,3514715),(945,71939720181063231424790567),(946,1116972981198831736),(948,1053922586415644778),(951,3514721),(955,1071985919098839245),(956,123709756670112),(957,1085496717511073962),(958,188024206442515),(959,123160269086767),(965,3416427),(967,8855274888140710928435),(973,4036587345214876296287292840751223722029154338),(974,15705358563),(978,1058470169796796589),(979,581900129672843494267743715462),(980,544997684231667760),(982,2028471242300489109506482273075206),(983,1121528264047124661),(986,100067639132214),(988,1117012566838542363),(990,102816283992218),(999,21543723090),(1000,1121528264047395029),(1001,16175128798),(1005,125356406628524),(1022,684627416971264024),(1038,1859771),(1039,75264524673631866286899405),(1054,986391134678147211),(1055,131957033582792),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,596756016009297071862676357314),(1063,1558304301049856059),(1066,981864992377716826),(1068,1071952929722081295),(1074,19193880587),(1076,128654538793098),(1085,15089733922307694616582),(1086,117269494144196338226946082),(1089,1639371844329545772),(1091,102816485294234),(1182,136903694672053),(1183,9187505488733100589209),(1185,1504264404458881094),(1186,1117015865373171770),(1187,196819561537571),(1188,1026942225639678146),(1193,9150621011627119288416),(1195,19193880635),(1196,1117014218320576540),(1197,3449209),(1198,3088705),(1199,1008908577555570715),(1201,13872496542763753201752),(1202,1035947773545725979),(1206,183632468197390),(1208,3481959),(1209,1058442681200550027),(1214,3547423),(1215,1058448728514674830),(1216,11142297321521979711530),(1217,828762948495417479),(1224,130857723322563),(1226,1080959577744744497),(1236,1044962122311065775),(1238,1085498367852429514),(1243,3481935),(1248,3514703),(1249,3416379),(1253,1008886590141939808),(1254,1504264404861722698),(1259,3481903),(1260,107214867234971),(1261,122060556427459),(1264,1876188),(1265,3449175),(1268,3383639),(1271,100065961238662),(1274,1040432131183337622),(1275,1026942225773822146),(1276,1117015865104736310),(1277,2892119),(1278,9150593972441799458873),(1279,1013430325702033562),(1280,14315123807345938333762),(1284,508960090112925743),(1285,8781708627814328426662),(1286,247616118703174372530829410332),(1290,3383631),(1292,3416411),(1299,6912819247),(1300,5906153486),(1303,1085496717980950733),(1305,1040432130981970062),(1307,130857387450534),(1308,13208413754460270542886),(1311,15369650290),(1314,98967590404112),(1315,9150670558927857172656),(1316,1035930179346415643),(1319,16711983288),(1320,842274297670213779),(1321,1085498366644265136),(1323,130857655943341),(1325,3449203),(1327,1085498363892047977),(1330,2170465435547780508135207559380998),(1331,3416435),(1332,11142315338119445266446),(1333,9150639008432972570679),(1336,1116998270905163831),(1341,15033966688),(1344,3481963),(1347,130853629173902),(1348,1414193508872806426),(1349,75264672261105151724953776),(1350,1585320401054597185),(1353,193521630584920),(1354,122060489121946),(1359,3449191),(1361,864793395117564060),(1362,9187505493132019597506),(1363,7084387452663326171179),(1365,8634112159971199967296),(1369,106115020226720),(1373,8892357587952331268290),(1374,8855473083357954695207),(1378,1085497268138287153),(1379,1013431976714641568),(1382,2342929),(1385,999919527894032538),(1397,3959767066),(1398,3959767069),(1403,13355960682153648021546),(1404,8670992143371883397274),(1411,1099010266179010764),(1417,19193618461),(1418,1558308699096301594),(1419,1026921882392625324),(1423,193521630584924),(1434,1657386792527921249),(1445,1121530462130856089),(1447,1117024657036812335),(1450,1008926170479853643),(1451,247613398103512853256054390794),(1453,188023401283666),(1457,16175161566),(1458,13208413754460270772294),(1460,11677868097),(1461,15772475614),(1468,1040432681274515591),(1472,8302034752697057648785),(1484,12507189738243388162054),(1485,8855274891438239481914),(1486,71939720181063231424790694),(1487,842273746773524627),(1494,1360149214235320362),(1496,75264635322574957228515506),(1497,28790423634),(1511,616566683747399422821327765698),(1518,125357278863499),(1526,8892402627796627103889),(1527,1085498367919333552),(1528,1067475172176052429),(1529,999920078253801619),(1530,22951952391),(1533,1008927827197239452),(1536,183624683593798),(1537,1080966175620202523),(1538,500915750973232424705161973518060919259202),(1539,1630361895557636173),(1540,102266259726474),(1545,1558308700170182715),(1546,123616834470152191827386402),(1548,6368958896100904042723409526079528),(1550,8892389114799325806786),(1557,188024206614616),(1573,68916963058806370537586842),(1576,873796744135131270),(1578,1040432681274695830),(1579,71938244391981243870298246),(1582,100953497278563250831335471),(1593,8634058074443668545626),(1595,183625354706958),(1601,594278925565772367527794114587),(1602,1085496717980590253),(1604,125356406571175),(1607,128655344099466),(1608,102266662387770),(1609,8781677098768646135980),(1610,105565197271104),(1611,824256600088977543),(1613,1071983720075149446),(1615,126456722677824),(1616,8634076146023963771018),(1617,16376365229),(1618,71937949244090909535092874),(1619,1117025214175502509),(1620,129207784300717),(1621,15772401839),(1628,123157383315552),(1630,16175194339),(1633,8781677105916209922223),(1635,8412728724089973784721),(1637,67404772608979124358602918),(1639,1067475718978773158),(1640,1058470171944280203),(1645,9150670557826466250928),(1646,596756016009306079611686912194),(1653,13355929156955920621615),(1655,1504261105521311791),(1656,136354475475033),(1657,1612345848115945519),(1659,1121515066753458342),(1666,15503966383),(1667,1080963972637270070),(1668,68917073739262014017216666),(1669,2342959),(1670,123159866613912),(1674,102265051635847),(1677,13208386729564038815782),(1680,487324397251949798099251438078850222309415),(1687,614091105974070521880817033383),(1690,14462490573459618586630),(1691,1121530463808970936),(1692,864770300876300352),(1696,136351522848888),(1699,6567734527056520831059),(1700,15235186860),(1702,999919527893639322),(1707,8670811983992216232071),(1712,8781474434036232544391),(1713,1004398935782244491),(1716,196819494387750),(1718,1396179110363332663),(1720,1121521114201645228),(1721,98967590469656),(1724,136903694655641),(1726,119857236893723),(1731,589330187723269991831885373575),(1734,126455918198886),(1739,183625354657839),(1745,14942159963120948363279),(1746,16711983320),(1752,1558296054712647739),(1754,14351864159359312551942),(1758,68917073752772812697968785),(1759,1657386792259166225),(1761,16175055023),(1765,1080983763846643793),(1776,616566985757479887895810031776),(1778,1080947480969617497),(1779,1040455773703159951),(1780,15235293341),(1781,837753100084912186),(1783,891425031574052344718489354278),(1785,1085494517279613073),(1788,950361788171845811),(1789,132506923434160),(1790,8892344075504718160017),(1796,1071985917487882413),(1802,7583834159),(1804,193528878473313),(1806,1121523314298642585),(1811,157236270161967),(1815,9150404801458388541468),(1818,12987624852548561412188),(1822,130853493915663),(1824,136905372786861),(1830,1049461873043996824),(1831,9187577550176569983128),(1833,8781492448434943303822),(1834,166029477404714),(1836,1121528813870317752),(1846,8781713157805120503947),(1847,7158165463545855164550),(1849,1080969470195408960),(1853,15302353050),(1854,1117024664016519257),(1863,9150639005139001606187),(1864,166029410197518),(1866,123157853143136),(1869,9150404814659708788793),(1870,108207716328554185244467247),(1872,12483534906),(1873,183626025984017),(1875,8781690635959162798252),(1877,105564726624314),(1879,8486484144393913065499),(1881,15503966254),(1883,7158178974346951868550),(1884,9150666051479267631279),(1885,1008908579233275962),(1887,1288161447306821744),(1888,15772401710),(1890,1040432681274704047),(1891,16175054894),(1893,1062978719843737770),(1894,1288155949748682854),(1895,12987588797361719836760),(1896,102264245534735),(1907,999919526887243932),(1913,616566079062971041391935086764),(1921,8120705080),(1922,8120705049),(1930,100954161239721376408453184),(1931,1008928924628115603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2403990 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89645481c9063d 0x3a3c46786ff1251 0x89412f83030a42 0x11c1f1870f0d62) (w 0xa941a38ca706f6 0x1f404483210656 0xb2c10082f4848f 0x1c3c39480471d1e)) (q (w 0x80612f86b10606 0x1f41f181f30359 0x6b40878e2e835b 0xa941f1810b0402) (w 0x1f404483310642 0x27dc1a188dc835b 0x2092100c4d909e6 0xcc419581ad0046))) (q (q (w 0xcac152822500fa 0x1bb20d6c0890642 0x27bc0a38103073e 0x312c03a80211a2a) (w 0x5f417c8339042e 0xcc4190832b054a 0x16dc2b984e90e5a 0x11c431b860d03de)) (q (w 0x2fbc2cf837308ca 0x176c2e98991089a 0x7cc0bf81ad048e 0x1bb2010c07d0112) (w 0x18dc3468d0b0b5e 0x176c2e98991089a 0x7cc0bf81ad048e 0xcac01080470112)))) (q (q (q (w 0x16bc07c8c4a8207 0x40c1528a710392 0x11341b984650042 0x176c5f781ad1322) (w 0x167c19081f3048e 0x5fc03e832b0112 0x13641ff40218ba6 0x252424c88dc80fb)) (q (w 0x20ea044c4d907f6 0x3e624c80e502a2 0x1ecc3c4842108ad 0xb0c16386d90d52) (w 0x21140d6c31f0207 0x2a7c0f085e71166 0x85e19083eb14b6 0x196410b83210979))) (q (q (w 0xcac755834704ca 0x8961908224842f 0x89410b8321116d 0x42a10bc32b054a) (w 0x31cc08142479d5e 0x59c0d888fb0e0e 0x2a2418182cb0226 0xd1c0f085e7067a)) (q (w 0xf8c358872904be 0x91c1f58a5b153e 0x59e0108331042e 0x59c46281130215) (w 0x44e10b80210656 0xb2c08185451069 0x20bc0f7831f0e0e 0x91c089881b104a))))) (q (q (q (q (w 0x85c1f58a9f14b6 0xcc40f085e7068e 0xe6a089c0210656 0xc7c19b8e2f043e) (w 0xc7c20d805c82cf 0x27f210bc3e30e52 0x126410b82cb0836 0x231210bc2a509b2)) (q (w 0x18dc19382cb005e 0x15fc01a82171946 0x2a243068bef07f6 0x174c72081f30e5a) (w 0x1ac408985db0662 0x841f5895b07c6 0xd0c458402f8656 0x18dc34384d9083e))) (q (q (w 0x1c9c4ad876f064e 0x22b4454833d0e4a 0x18342bf88bf0392 0xe8447c40358bb6) (w 0xfec0178034842f 0xc840f985db0e5a 0x174c19581131c82 0xcf2017c2a502fe)) (q (w 0xd6165832712ba 0x32f41a4848100b1 0x183c1fd84988227 0x7ec26c83110226) (w 0x846be42478ba6 0x29ac18f42498662 0x1a2c2ec865704ce 0xcac6538529008e)))) (q (q (q (w 0xd40a8816684a7 0x841528499039a 0x18342bf832b0662 0x94c2ed860f07f6) (w 0x231a0a8c5d30492 0x15fc0a88915006a 0x174c12985db0c1a 0x11a01ac2490656)) (q (w 0x1774089890f0cae 0xc4417f872d1bf6 0x9fa089c1fb09b2 0x1e742318a5703fa) (w 0x2241f080590a1e 0x16c404181130bfa 0xd41cd81fb0622 0x5fc0be82a50492))) (q (q (w 0xbc19880210ba6 0x89201ac1f305fe 0x16601a832b054a 0xc840f982471161) (w 0xbc152803500b2 0x7cc1908246806b 0x1c9c3b7834280b3 0x72466d833d07f6)) (q (w 0x174c45488b100b2 0x3e202cc1f30642 0xcc45fd8cdb07f6 0x842e9868703e6) (w 0x1972041c0350c6e 0x8e404188f9042e 0x143c2028cbd0a52 0x7cc0f78cdb07c2)))))) (q (q (q (q (q (w 0xcc40108bfb00b2 0x18dc2e9868709b2 0xa94195802f006a 0x17416085228107) (w 0x106408987230112 0x5fc47c882d042e 0x13645fd805903e6 0x20c12385d30d0e)) (q (w 0xd431b832103e6 0xcac1988021054a 0x17e40fd4035805e 0x2a7c6798eae80b3) (w 0x11c1f5857f04a6 0x107c55d8ca70c26 0x840bf82a50b62 0x1642e983a70662))) (q (q (w 0x7cc17f802f006a 0x336c1d586128043 0x7cc2d88abb19ba 0x5fc15282ff0042) (w 0x1642e983a700a2 0x164112802f006a 0xcac152802f006a 0x159c2e888cc8043)) (q (w 0x27042bf80c70cc6 0xf8c10781ed0df6 0x103443b85e7013a 0x18dc070402f8fc6) (w 0x1661fd8444806b 0x20e25188990902 0x2242044c48109c9 0x87c12582c10bd2)))) (q (q (q (w 0x11a4044845f1a6e 0x225444e808306e6 0x102c3ef84091146 0x128c44c8481088a) (w 0x87c34988908113 0x1c8c2ed845f17da 0x2241d584e507a2 0x102420588a30fbe)) (q (w 0x226424084450106 0x207c2cf40898946 0x11141fd834909b2 0x226437e88a30bb6) (w 0x1aca063c4810946 0xdcc6f984a90b5e 0x31c0448a0d08a2 0x227444a88931136))) (q (q (w 0x136409c812f112e 0x1bf4451834907a6 0x1204222840b0fbe 0x1112070c4a31132) (w 0x226424080e10806 0x22542578c1d0946 0x166430840e1913a 0x1f7c070824314a6)) (q (w 0x16bc37e840b1146 0x111435d80630d16 0x12a404188990902 0x227a031c4a30112) (w 0x14b41d88533018e 0x225c27384131142 0x120411183230d2a 0x21cc1b683670946))))) (q (q (q (q (w 0x20e03181390a1a 0xf409181251085 0x1f7c121814b01f6 0x136437e840b1146) (w 0x120422283fb0692 0xd9c25380830272 0x128c44c806306da 0x198a01ec4810d6e)) (q (w 0xa5c140406386ea 0xdac2af83a28107 0x379c0e582ee8113 0x324c345821b042a) (w 0x199c62b40c78336 0x157404440e1946e 0x22c46f586888113 0x3ee3bf802681f3))) (q (q (w 0x31e3458089018d 0x2264400848d0d1d 0xb9c6b88ea68227 0xb2c19e40898112) (w 0x246c03e89e08247 0x1f62b0855d0bfe 0x8a430984291489 0x157c0bf8181043e)) (q (w 0x496115891f0ac2 0x255c615849f1169 0x158c2ae86cd13d2 0x293c24082c10276) (w 0x5fc47e8c951b4a 0x10ec03e41398302 0x1f62ae8563093e 0x15742b18423093d)))) (q (q (q (w 0x5460c0817f1b1a 0x10c03f828f0b0d 0x712021c56106de 0x1bc40218e5503ce) (w 0x17c43d483d50e6a 0x154c48d8b63123e 0x158c24f82ff11be 0x198417a40438aba)) (q (w 0x123c021854508de 0x11c0928151090a 0x1ab44eb872300fa 0x14421d83f707a2) (w 0x32542b1855d093e 0x363409c892711fa 0x1542021c18102fe 0x7fc09282f50582))) (q (q (w 0x60464a83d10e46 0x17842dc407d82fe 0x5461fd83408273 0x11c09c884f1235) (w 0x6c458a83b100fa 0x15841e18aeb1432 0x10c421d88b5023a 0x246a021c8fd0086)) (q (w 0x15e42ef837519de 0x22c10681850aee 0x275c4db855f0aba 0x26a4023812507ee) (w 0x32542af855d0086 0x10e47e817f0302 0x6041608a4f1d35 0x60464a831f02fe))))))) (q (q (q (q (q (q (w 0x10e0fc804302fe 0x28fa03ec48116b5 0x4960c086431bf2 0x157c19b8ac50931) (w 0x242c4f084d90ac2 0x5fc0c08c950086 0xb2c24585ec8273 0x242c70c89e082cf)) (q (w 0x1dac09c891f0086 0x8c092404387a2 0xc6445a8033113a 0x8e021832d1062) (w 0x10e4ec84f513b5 0x49601181350765 0x2e02029c15300a5 0x39446a41398a22))) (q (q (w 0x27ec23c417f918e 0x8c5ee4181860a 0x7360118372838b 0x2a920f9c02313ed) (w 0x8c00841f98046 0x1e01180068023 0x30720fec023179d 0x8c27e42158046)) (q (w 0x88e011893e842f 0x331a112c0230fb5 0x8c64942478046 0x94e0118d2e8493) (w 0x330a016c0230059 0x8c26e42658046 0x9fe011851e84cf 0x39ea140c0231b79)))) (q (q (q (w 0x8c15f42838046 0xa3e0118b168517 0x2b2053c023014d 0x8c31f40ad8046) (w 0xafe0118308854f 0xa82163c0230d41 0x8c25942a18046 0xbe60118ef28597)) (q (w 0xeca184c0230675 0x8c08243178046 0xc8e0118c88820b 0x18c2193c0231a11) (w 0x8c25043398046 0xd0e011884c8677 0xe2a1b5c0230c8d 0x8c32d436d8046))) (q (q (w 0xace01182b286df 0x37821b9c0230e81 0x8c10343758046 0xbf601182fc840f) (w 0x140a015c0230055 0x8c050438b8046 0x2de01180b68143 0x80218ac0230629)) (q (w 0x2e6422140238046 0x1e41e78453017a 0x334022808706fa 0x2d407a40bd8422) (w 0xf3205ac3d301e6 0x3aa079c48109b2 0xb60be82e7005a 0x3d61a9834f079d))))) (q (q (q (q (w 0x25f417a8859028d 0x49c0b642018e52 0x66466881f70f4e 0x5b62ef81a0824f) (w 0x6662ce8aab0c05 0x73217ac6270fdd 0x2fcc095434f8ca6 0x221c150412b89a6)) (q (w 0xd4e2f081d3150e 0x22c41cac54711f1 0x1eb423d43978692 0xe7e28a85128737) (w 0xabc15680450281 0x25f43878143028e 0x1a2c505414181ea 0xf4439184b88743))) (q (q (w 0x8d40624335866a 0xb60168006818b 0x26dc19b8c9f1e29 0x382411e83b107ee) (w 0x36634580d9043e 0x5940b58d6910bd 0xf3425f85f28747 0x941cf80d90f3a)) (q (w 0x363206cc4810a2a 0x2a7c1d180ef017a 0x120406c80f507d6 0x300c1b187f281b3) (w 0xf8c4be82dc86c7 0xe7e56687e085bb 0xf8c4be82dd1626 0x60e0ab818285bb)))) (q (q (q (w 0x87c0d881110b15 0x83c19b8aeb0d5e 0xe3c0064111821e 0xe9e07a851703ba) (w 0x2d5a1d9c0510a25 0x80c2c543d581ea 0x30c57586af0407 0x30e41b88bb041e)) (q (w 0x1a4c19e81ab1831 0x15ba0d5c7290d62 0x10421edc3e71bca 0x1c6a1eec0f500ee) (w 0x2bc054810703ea 0xf743f9814b007e 0x120c03a8c03042e 0x84406686af07f6))) (q (q (w 0x219c10784990692 0x4c45d84d9123a 0xf9c56984d11222 0x19c48883db067e) (w 0x15ba054c33f07ce 0x39f448880af87ce 0x7d660180cc820f 0xf9c268810709ea)) (q (w 0x34a054c0a9067e 0x4c00282e915f2 0xf9c19f84d70152 0xf9c0058ca10016) (w 0x180c49840a9867e 0x1a0c26a83b10b66 0x30413e85430362 0x4c00282e901a6)))))) (q (q (q (q (q (w 0x30619f83e70016 0x144448886291271 0xcfc01b410789b2 0x2fd41e580b085d3) (w 0xec41e485a90b46 0x83c3a180b30016 0x2c607a83f71502 0x39f4058810709a9)) (q (w 0x14441f3893105d2 0x1dac2a180c11176 0x2a419f80d307a2 0x244436589388163) (w 0xdc083c20f0e86 0x34c05882c51256 0x2c60548511067e 0x61464d80bd1255))) (q (q (w 0x219c1f586ab055e 0x12bc17882e981ea 0x1412880a90d16 0xbc6058827b1146) (w 0x16a446881bf02d1 0xec449881e10652 0xdfc26a82c5049e 0x1e41d482171256)) (q (w 0x6140d384810756 0xabc33c8677106e 0x2a0435582c11626 0xfdc1f583690d5e) (w 0xbc413b8543041e 0xf9c48e88670026 0x94406088bb067e 0x2c413d88a304d6)))) (q (q (q (w 0x20da0dfc0f50152 0x1abc1228b131bd2 0xba4451820f06d2 0x94413d88a3037e) (w 0x1a2c25780050162 0x2a606088bb0152 0x2a412283190105 0x2c61288369054a)) (q (w 0x1fcc11f82650105 0x65a060c2a5159a 0xdf421983d30dd2 0xc3418281a706fe) (w 0x1dac157847d08f6 0x1b4436686ab13c6 0x94448e854f0182 0x3060c680f503fe))) (q (q (w 0x394c300857302b5 0x111449585eb0e36 0x20542d7827100f2 0x244406088d10592) (w 0xda4054868b0a22 0x19dc240808304a2 0x2c41b482c10cf2 0x2c612880a9054a)) (q (w 0x3062d782ed0b2d 0x56e1d483ef0889 0x6fe4888211056a 0x66c11d81331949) (w 0x31e345800b018e 0x1364036814b0195 0x3941a488370bd6 0x1c6c49c8e7d0c0a))))) (q (q (q (q (w 0x9b445d81bf0182 0x244405888a31d6e 0x4c62880a90a22 0x13b2036c0050016) (w 0x3532058c8bb1806 0x94405880cf07ce 0x32e29588368183 0x302041c0830151)) (q (w 0xad4767406d80da 0x13d475f40c19222 0xcc26884d90182 0xf9c14140c18d5e) (w 0x29a404c853e842f 0x26607a83f713ae 0x18842a282a91261 0x24ac1a383c314ce))) (q (q (w 0x6fc2d7805b018e 0xa6c12880a90a22 0x85c041806d0c6e 0x16c6a680b080b7) (w 0x85c1f38251019e 0x1b62a2893080b7 0x83c3b5842f0181 0x351a041c3d10c66)) (q (w 0xf9c0fa863301ba 0x39c02d80a9042e 0x85c05483e70106 0x7d40a7827e8163) (w 0x2a400982b90183 0x31e073805b042e 0x1874067c6a50b81 0x124c4b88119010e)))) (q (q (q (w 0x33410883cf0922 0x24ac3a3807907ee 0x93e07a891d10ce 0x93c4fa80c900cd) (w 0x31c40a8187008e 0xf9c05986370162 0x16c05482171176 0x21c30b80ce8163)) (q (w 0x124424989710232 0x33410883cf0106 0x1d1c127807907ee 0x247443380b31256) (w 0x2a410b88bb07ce 0x11c68280f5102a 0x4c0604083830e 0x2da060c2170152))) (q (q (w 0xee406040a18142 0x1c2041c0b10106 0x13d409f80a107ca 0x2c00980dd029e) (w 0xf9c06584f50dc6 0x1fca038c2171176 0x1abc49c8acd06da 0x228c12f820f0722)) (q (w 0x1fcc03d84cc8143 0x2840aa815311a2 0x20540fa88a304be 0x20c451825f00e2) (w 0x2a410b88bb0026 0xdf4600849880e3 0x1b9c243819707fa 0x21c0ad86a50d4e)))))))) (q (q (q (q (q (q (q (w 0x61c06682110232 0x20e07a820f1382 0x1aac050c2af034e 0x219c05983eb06d2) (w 0x97c0388911123a 0x2c605482171176 0x3f410f86bf09dd 0x11042e4814b007e)) (q (w 0x2c00280470126 0xfe01988d101ce 0x24e4fa82b905c1 0x734220806f0531) (w 0x24c2238047007e 0xf8c0fa80dd01a2 0x2c4451803301ce 0x140388911037e))) (q (q (w 0x16c10b83e70026 0xbb47818938807f 0xcc24e88d10582 0x6fc02d800b0026) (w 0x35b2005c03f0a22 0x2c451825f0142 0x144448883eb0d56 0x247443380b3007e)) (q (w 0x2e05482171176 0x1d0c1f984b116b5 0x24ac3a3820f1382 0x240c4ab88ba807f) (w 0x12ea02dc3e312fa 0x2992037c47f0ae6 0x3d4000407181ea 0x24e07a86a48003)))) (q (q (q (w 0x3012050c0f50d4d 0x3d450640a981ea 0x2ce07a86ea8163 0xd7a05bc0f51401) (w 0x3d434d40c181ea 0x32607a869e818f 0x21ea065c0f50779 0x3d40e040cf81ea)) (q (w 0x37607a818881a3 0x36d207ec0f51b45 0x3d42e1413f81ea 0x2ee07a80ba8297) (w 0x12b2090c0f50241 0x3d40b4418981ea 0x70607a848682d3 0x7a2127c0f5082d))) (q (q (w 0x3d403b41e981ea 0x12607a804880ef 0x4020eec0f503b9 0x3d405e410181ea) (w 0x2d607a80b4817b 0xda207ac245063d 0x17a01ac3d7006a 0x144227405f80a2)) (q (w 0x9960288ac6848b 0x822135c13505f9 0x14411b42098bc2 0x9b609a827e846f) (w 0x2e72138c38b06e9 0x120c058427f9b0e 0x12645468c010912 0xf443b583f7136e))))) (q (q (q (q (w 0x3460f380d08533 0x2eca154c1090279 0x192c1b4820f0c36 0x56c10842b9859e) (w 0x234475187e282b7 0x151c48342c9919a 0xbc608e813c85d3 0x51217ec08f0e75)) (q (w 0xc161fc837d1492 0xec1be877d0241 0x30e60180c28243 0x18f406a82570525) (w 0x32406086b905a6 0x233a060c1950dca 0x35240f840d5954e 0x95e0e9816c832b))) (q (q (w 0xaba149c5b102dd 0x211c12f83eb0d56 0x5bc1ab857d030a 0x77a1afc1730bc6) (w 0x5cc152835f02da 0x1ca0b6c16f06ae 0x22542d081df0bbe 0xd641ab817302da)) (q (w 0x15340ec407382de 0x1cc14985a103be 0x5bc1ac835702e6 0x5b61548a9480e7) (w 0x177c1ac81731359 0x1cbc115853e83b3 0xcc42581b103b2 0x177c2be8185008e)))) (q (q (q (w 0x5cc1ab85a103b6 0x1ca0ecc1ef02de 0x71c19141db863a 0x6861ab81a10afa) (w 0x95c0d085e310d1 0x7640b7835702e6 0x34a039c1db00e6 0x5bc0b9835b0616)) (q (w 0x12602486688343 0x1cc39081b1017d 0x2eb439740bf808e 0x71e019884b0bb2) (w 0x16a41db816d11b1 0x1a2c0e387690a8a 0x1c841fb8a8113ae 0x68402380bf112a))) (q (q (w 0x2fe0d8816f00e6 0x4d426c8b1f1395 0x1dbc1db88d913b6 0x1cbc2a2820f0c06) (w 0x2fc0fb85dd0ed2 0x1c840b781b10342 0x323a05fc68b00e6 0x2fc60480bf0bc2)) (q (w 0xdf42468a28817f 0x1444e580250ffa 0x2fc34680730e42 0x2baa0b6c0470116) (w 0x74c0e3c847023a 0xfdc5408af711d6 0x1c840b6816f0362 0x71a0ecc85500e6)))))) (q (q (q (q (q (w 0x76442a81b10342 0xd6c18784d48343 0x1d2c2d341c786b2 0x2c7c1fd83ed11de) (w 0x2a040e384d90046 0x6c410783f70ede 0x4d44e5876906c2 0x5b403d87e503ee)) (q (w 0x8e0b781a1017e 0x13640e083fd0931 0x33408484d500f2 0x58c05e877d0142) (w 0x12bc1ac835b0e26 0x5bc0d08081010e 0x1c841be820f0e86 0x10c54a407380e6))) (q (q (w 0x8c03988dd0a22 0x3b9a011c16f0342 0x51a021c9db09fe 0x8e10786af0046) (w 0x39b2039c37d0a01 0x1e3c45140bf83aa 0x58e0cd846a826b 0x22a20b6c2d10c81)) (q (w 0x7720b7c8c5023a 0xfd400e838f018e 0x219408b84b507e6 0xcdc36382ae822f) (w 0x6861f1870f04be 0x9f20e3c337118d 0x8720ecc29f052a 0x20d2082c21b020a)))) (q (q (q (w 0x22e4066810f065a 0x21c06741db851a 0x6c00e844a83bb 0x12c026860283bf) (w 0x179c322880a8097 0x7be19887f8809b 0x7bc0a381010285 0x13410784990d5e)) (q (w 0x13640587fb101a 0xc845518a8b00c9 0x842e988010662 0x1a2c02682b50656) (w 0x19446b98cf10ca2 0x10ec6d8404d99e2 0x7bc1418dea83df 0x146c10781090ebe))) (q (q (w 0x35ca0f7c8091016 0x126210ec4491946 0x7bc0f985930c8a 0x87426c8675100e) (w 0x1204678880b009a 0x95e2a3880283df 0x2022141c81d0c15 0x8740f7828304ae)) (q (w 0x95e678804d0902 0x16441128a570f39 0x13040f9803703b2 0x7bc3058257097e) (w 0x13433a8679043a 0x201c67884810d16 0x32e20ecc48d009b 0x444416893d0662))))) (q (q (q (q (w 0x231c67884811162 0x24f474a41ef8066 0x7642408cf103de 0x29ec32f88c683df) (w 0x76402681ef1132 0x3f416685fa809b 0x2a1c128804706d2 0x185408480750f7a)) (q (w 0x215c34580cd028e 0x78410786af1212 0x17dc2c881f281fb 0x61c71e41d9879a) (w 0xba20f0c68b0422 0x14402641ef8926 0x214c05e88fe809b 0xabc1288178843b))) (q (q (w 0x24520bcc18f0e3e 0x3ec64f425782b6 0xcc1d482571e0a 0x56c44c4283809a) (w 0x13414182570572 0x173c0e7823884af 0xc29380290646 0x73e05e892e8053)) (q (w 0xc4c4e5819f0399 0xa42bd859b0eee 0xa646e868b058a 0x225a0cfc4ff1059) (w 0x6cc01a42398416 0x1340ad4035841e 0x245416780348367 0x95c02681b31132)))) (q (q (q (w 0x81a12bc0510506 0x202a141c329064a 0xecc288828d8366 0x1b1c156425784ae) (w 0x205475188108527 0xf4c1cd42958faa 0x1d0c1c6801d008a 0xea406682110692)) (q (w 0x23ec28388f9041e 0xe214fc69510a6 0x1b0435a82d701b6 0x2b341bb811105a2) (w 0x22c400080c9067a 0x10cc0ad8857118e 0x74022847b087e 0x1b1435787430e46))) (q (q (w 0xf441d480cd0422 0xa7a000c04d041e 0x58a01cc04d00a2 0xd4c486802d05de) (w 0x22c023807903c2 0x8440ad810900ea 0xe42888001019a 0x4ea000c257009a)) (q (w 0x231444b83d10802 0x231c27c8898805b 0x14441e8815b0e46 0x1a54000802d0073) (w 0x96c5d84001809a 0x224147826f0a62 0xeac0e6402d8d16 0xb9c68686770666))))))) (q (q (q (q (q (q (w 0x239c20e826f0732 0x144412b802d1b1a 0x2432016c04d00f2 0xeca044c07902b6) (w 0x46a016c001005a 0x22c0148e4f0562 0x56c18881fb006e 0x1d0c03a847b085e)) (q (w 0x13410782110112 0x41d9851104ae 0xf9c3de4029805a 0x4016802904f2) (w 0x33419784348053 0x11847268676805b 0xb41398449053a 0x4028825704de))) (q (q (w 0xe5c26c81fa805b 0x23e407e8898806f 0x23ec20080b48193 0xd24222823910a6) (w 0x11f400e80c90416 0x8443628743008a 0xdc014820f019a 0x95c000802d0596)) (q (w 0x32e2000c051009a 0x11ec217815b04e6 0x200ec20f0e86 0x602680290072) (w 0xa61fd821f08bd 0xb600081b314f5 0x8fc3388a8705f1 0x2b3402380750fce)))) (q (q (q (w 0xf8c4be81870422 0x95c026868b0d2a 0x6000802d0a22 0x10bc13181e10595) (w 0x41f589e308f6 0xa340168511009a 0x2944737400180a2 0x80403a82c102b2)) (q (w 0xb6000868b028e 0x2de462a80e701c1 0x80403a82c11466 0x66c000868b028e) (w 0xde000802501f6 0x1d4543831d0541 0x23540d089450d16 0x27e40a3868b0916))) (q (q (w 0x83c35783e3006e 0x17a201cc001004a 0x1a2c4fe88c70526 0x1abc0a383e30e1e) (w 0x27e401c804d841e 0x83c35783e3006e 0x1abc01b83e28073 0x13444c4037841e)) (q (w 0xe401b815b009b 0x65c04986e6806f 0x112454382a08073 0x1a2c10880750127) (w 0x94064c481016b 0x24a06dc001006e 0x257c47c40938d16 0xf2c111809281c3))))) (q (q (q (q (w 0x23741bf837703ae 0x1d402288571212 0x8440ad83a908f6 0xdc0008025019a) (w 0xde06d820f0e86 0x25fa049c1e31ad9 0x49c1458d610122 0x1a2c1758c9103a6)) (q (w 0x18ba06dccd10002 0x163c26483530266 0x7dc45640fb83a6 0xbac15f40db81b6) (w 0x8c2de40fd8002 0x3f4009c01306b2 0x434585350122 0x27e403c402399a2))) (q (q (w 0x1934245808881fb 0x4ce01b811b8422 0x9445880db01f5 0x13206dc5130002) (w 0x172c06d82ff0046 0x144c1a38001004a 0x31206dc0370266 0x1ec06d891112a6)) (q (w 0x231c48687e906fa 0x1e2062c0370266 0x36e45b88bf1d76 0x74c1d081270749) (w 0x92207dc2430d16 0x4c000868b05d6 0x3344000868b0a6a 0x9a407e889e8267)))) (q (q (q (w 0x1d4387873b030a 0x4012821107c6 0x3ec09980db006e 0x144c06282430b96) (w 0x40128037068e 0x13246ab8710818b 0x1e942c781270516 0x3ee668800103ee)) (q (w 0x36e01b821701b5 0x10241be8c010195 0x39f449780cb963e 0x2c39740fd8916) (w 0xe8c07e86fc824f 0x2a7c10787431382 0x49c257813b87d6 0x72c76541598a26))) (q (q (w 0x28e40c28011199e 0x24344e582eb06fa 0x49c0ac891511ba 0x144c668859d0a6a) (w 0x2a7c0008025068e 0x1e4495401187d6 0x27041d1813b01fa 0xfac54f820f0e86)) (q (w 0x1dac008804d01fb 0x31406d82ff07a2 0x144c257859d006e 0x321407d81328023) (w 0x164c1a740c58486 0xbcc06dc3730cf2 0x445682231922 0x49e1a383c681f7)))))) (q (q (q (q (q (w 0x1fba011c0c50045 0x19ac07b40c5959a 0x1fac04141338fbe 0x4cc13484e30316) (w 0x1c3c54f83a3018a 0xfac08a86af1382 0x316066820f07c6 0x6840a340fb81f6)) (q (w 0x1abc34588cd113e 0xb1c06d4133841e 0x1a2c11184e10492 0x4a06dc001004a) (w 0x71a004c68b0012 0x36c10f824301f6 0x321451781270046 0x9466880090022))) (q (q (w 0xdc1a385130002 0x127465482248027 0xd1c00082ed05d6 0x120c24483508047) (w 0x27341be8b1f0812 0x22ec45b88b30d12 0xaac0f1833681b7 0x234448e81351146)) (q (w 0x7fc09983a30196 0xf443b58001004a 0x270c10787431382 0x2a7c1f1870f0786) (w 0x167406d803707d6 0x27041e8876b095e 0x240098023041e 0xd1c2898cd10022)))) (q (q (q (w 0x4e0008025006e 0x2264049c093066d 0x270c46389091162 0x4c1f1870f0786) (w 0x442ce81ff0046 0x40128cd10012 0x4601b83470a26 0x132418e822508b5)) (q (w 0x144c00887a50b1e 0xdc1a38001004a 0x23dc1758d408023 0x2b43f740138002) (w 0x181420582eb1066 0x239c45b85191b1a 0x1fda011c001004a 0x1c14056864d01ee))) (q (q (w 0x1e2009c0010026 0x270435780130916 0x40128023041e 0xdc28983d10ed6) (w 0x2b410987ee8027 0x22dc39086051066 0xd5467b40238002 0x2b600082ed0cf6)) (q (w 0x2a7c05684810111 0x8c056c37d07d6 0x4c176828f0eba 0x144c00080250a6a) (w 0x329c0124013806e 0x36e01b80130002 0x36c00082ed00c9 0x84c3f440138026))))) (q (q (q (q (w 0x943458b9d0486 0x333c30640658002 0x15fc0c28065047a 0x14141be85690896) (w 0x2a7c009890f121a 0x4401b868b07d6 0x26a009c001004a 0x1963b281d10252)) (q (w 0xbb45a582a3051d 0x144c240848b00ca 0xa2c07380e90112 0x1961908001004a) (w 0x401280e90059 0x358c4e5402d91ba 0xb41458b9f0ad6 0x112a016c001004a))) (q (q (w 0x1abc016818506fa 0x243c486820f07c6 0xdc0098065118e 0x24434e40138022) (w 0x1cea016c68b034a 0xdf408d844b030a 0x9449780a5126a 0x9424580c90002)) (q (w 0x4401b80890002 0x13406480788123 0x24340098001004a 0x24ba009c0370122) (w 0x75a048cd8d0f5e 0xdf404383cf1802 0x39f44378925163e 0x83c4e083d10ed6)))) (q (q (q (w 0x33402284890916 0xa8405680458422 0x94345821100ea 0x4c24580910002) (w 0x1bf44954091806e 0xdc04880888137 0x44419888328123 0x89a052c8cd116e)) (q (w 0xbb433d86d50afe 0x424080a5008a 0xdc00983eb153e 0x24401b808902fa) (w 0x240a032c03700ca 0xa6c36a40918d2a 0x15fc17682b70cee 0x112c2b48915030a))) (q (q (w 0x2a7c000837d0eae 0xbb407540a587d6 0x1d5c2258915030a 0x244428280a506fa) (w 0x4032890f121a 0xdc00983eb153e 0x155c05b40658022 0x15140438569018e)) (q (w 0x30043be83bb18ee 0xdf44e684090196 0x24ba052c3a3163e 0x31c3c140ad816a) (w 0x51c39981930102 0x247445185450896 0xdf4052877d1262 0x122c2418489015a))))))))) (q (q (q (q (q (q (q (q (w 0x1dac00080250902 0x1d0c4e086af07a2 0xe8c28984af041e 0x4400983eb153e) (w 0xdc044803700ca 0x245406483a880cb 0x4012875706fa 0x4448783eb153e)) (q (w 0x4c4888037121a 0x18c017401180ca 0x270422085c90fc6 0x2741068185041e) (w 0x4e1f186fb008e 0x922008c0510021 0x8fc0ab8ab30656 0x4017c68b05ba))) (q (q (w 0xc8c64d40378022 0xc6401b4063800e 0x332032c0110506 0x1a2c03140ad886a) (w 0x196032818c80c7 0x924648823f0189 0xdc19283291972 0x19400880330d16)) (q (w 0x4418c8001004a 0x96c15b401180a2 0x44000819b05ca 0xbcc1378d36806f) (w 0x622032c0110002 0x44471740c98916 0x32e098831f0392 0x36e0008025006e)))) (q (q (q (w 0x3a62bf8c830199 0x5c4035805907d1 0x5430584c5067e 0x2e7413f857304ee) (w 0x3a42df8337043e 0xbcc24082230cee 0x64077826f00ca 0x5f401b85b101b6)) (q (w 0x416e80250d16 0x6628980110262 0x441628ca900c5 0x27d201bc001004a) (w 0x1660bd813704f6 0xbf41248057037a 0x28dc008802b0486 0x162015c68b0336))) (q (q (w 0x15c66581bd033a 0xac75c8d490476 0x44345819b146e 0xb7401280370196) (w 0x3b12015c0190002 0x13ec111403785da 0x4400081d903f6 0x8ec01580370b62)) (q (w 0xb740128019040e 0x6628980110002 0x20b445881110261 0x122c0ad40198032) (w 0xde19780188057 0x6401b8331040d 0xde739817e8033 0x291a02bcacd0fc5))))) (q (q (q (q (w 0x16634585c70486 0x27c1d787cf0d25 0x87c03081cd0146 0x75421784c70b9a) (w 0xf1405f808d12e6 0x18d41ae827d0712 0x14bc13a898302e6 0x1a2c172875d04b6)) (q (w 0x144c00080250022 0x65426280d280c3 0x443458d49044a 0x1b3450a830480c7) (w 0x1274160833d0e46 0x23c0b983b104f6 0xb7c1ae85b900ea 0x72c65485cf0412))) (q (q (w 0x1642ca806100c6 0x4434582dd0262 0x642898001004a 0xcbc198806280b3) (w 0x73a02cc51300b2 0x12bc008802b10de 0x33a030c0190a26 0xab43a48aeb0326)) (q (w 0x87c24284430292 0xf3c12e86af0e1e 0x83c1f185e9006a 0x22644fe837d06d2) (w 0x215c458890d122a 0x4402c8061118e 0x144c2578001004a 0x1f6405e40358032)))) (q (q (q (w 0x12bc00882130fde 0x20fa02cc0190a26 0x88c0ea86770ef6 0x1074175826f094a) (w 0xbb428980250022 0x9ec24e40658002 0x260c00882df02f6 0x9403280630002)) (q (w 0x19600082ed0a26 0x261ae800f0011 0xd400c806500b1 0x36404440098012) (w 0x6401a84af0002 0x2600885130012 0x3e42b80bd1219 0x144c25780110012))) (q (q (w 0x18400740098032 0x144c0088019095e 0x26c2408522806b 0x243ce859b0046) (w 0x260c28980110032 0x4012803505da 0x4425783a3017a 0x6428983eb153e)) (q (w 0x144c2578011001e 0x10bc2f940238032 0x4400080d908f6 0x83c3a1879d095e) (w 0x6428980090046 0x12bc008800f006a 0x1752004c0190a26 0x5cc316834d098e)))))) (q (q (q (q (q (w 0x3c5c15e400f8022 0x20f464b800f01ce 0x4012801104f2 0x1b1c349400f8a26) (w 0x27e4245814111aa 0x1a2c108815b010e 0xf8c39482ff0022 0x3c0268009001e)) (q (w 0x2d4012400f8012 0x120400e40198002 0x44007801903c2 0xbc01240098012) (w 0xc64007c0090002 0x1e2008c0090506 0xc941948d8d0c76 0x3e00780090022))) (q (q (w 0x71400380630059 0x60c16e83250652 0x144c0008025001e 0xc6400880090066) (w 0x2312000c0510012 0x152c49240079c4e 0x223c30288208013 0x4600087d2801f)) (q (w 0x370a00cc0011955 0x8e023801d8002 0x2d8a012c3170fc1 0x53444b402d8002) (w 0x236434b402f920e 0xd61f187291206 0x2daa026c01100b5 0x22b434b40518002)))) (q (q (q (w 0xf8c39480cd023a 0xd60088035009a 0x1ca445f8123111d 0x1662a3804d87c6) (w 0xd402c8035005d 0xd60b780cc805f 0x91c29e402f805e 0x41d685090b62)) (q (w 0x16e00c804680b3 0x8cc040808702d1 0x18619b82110462 0x18e0e180810b15) (w 0x19645f8b9b1161 0x10e2035c6291c69 0x24e4747808b0456 0x1ce4600408d808e))) (q (q (w 0x156459a408f87b2 0x6dc181409f8aae 0x44682808c8147 0x3412046c00100a2) (w 0xac04640b58002 0x23605a80468057 0x4401589111c2a 0x562a180148057)) (q (w 0x10a057c001015d 0x4401b40bf8002 0x332015c02b118e 0x22ea01bc21103ba) (w 0x4fc43e40cb9c2a 0x34e0a286931d22 0x8ac4ca81251029 0x2d3c7828337008e))))) (q (q (q (q (w 0x44023802b005e 0x61c01340d9816a 0x175c3bc40db81b2 0x4279826b0672) (w 0x2c4c0a7882481cf 0xbc12f869901ce 0x1abc44888a90056 0x36406d8051041e)) (q (w 0x15c0a98058805f 0xbc4548b13104a 0x36410786af0022 0xae06d802b00a2) (w 0xdea017c65d11f1 0x401583471956 0x16600e818c80af 0x424087895909a5))) (q (q (w 0x10bc03440d98002 0x43c055882c80d3 0x52a055c0010212 0x102426d815f03d6) (w 0x1945498b35092e 0x1dac45d88b1117e 0x22bc2c083d10f3e 0xac45f88bb116e)) (q (w 0x83a032c59d00b2 0x1bf404840db8cca 0x24602c80db0916 0x3f2032c065072a) (w 0x36e01583d10ed6 0xf443918123113d 0x125c24a80a881d3 0x27c20486fd163e)))) (q (q (q (w 0x12bc2ce80da8153 0xf3a06dc05900ca 0x43c4168d4d085e 0x3ae000837d0212) (w 0x22c4077c90d019a 0x19601580db00ca 0x18540638437016d 0x1044278379180e)) (q (w 0x23e4107875f005e 0x7c4848857121e 0x24344888b650cfa 0x38448788b1122a) (w 0xfac54f80910a0a 0x164032850b0f16 0x11416a402f8056 0x41c4954045925e))) (q (q (w 0x4bc31c80b08123 0x105404d800912c6 0x3942458d1507a6 0x11404885e500d6) (w 0x1dac1708003000a 0xac03283d10f76 0x401784af00b2 0x13ac01b87668007)) (q (w 0x2c7c22c8605180e 0x24d449c82d50a8a 0xf443b5886f125e 0x8cc00f80c0800b) (w 0x2d940208c070462 0x125c2048b1f03da 0x228444d84cb0cfa 0x251c3c583d10ed6))))))) (q (q (q (q (q (q (w 0x59c1f58a9f0b02 0x13400280f501d2 0x142c3c58003066a 0x12bc015805900ca) (w 0x87c06f4003805e 0xfc402383450b52 0xf443cf8e1507de 0x254c0a2818500ea)) (q (w 0x24440558b650cfa 0x243c4588915121a 0x1e2c01780030a0a 0x142c3578a9f14b6) (w 0x164032820f07d6 0x37404c40038056 0x148408c811504b2 0x24940238e8f0cae))) (q (q (w 0x25b2002c93510de 0x142402f85390c9a 0x83c57689c11076 0x6c410a83b10002) (w 0x1c1c2ec84670b6a 0x2647b83470b8e 0x42408e8067120d 0xbe237842f019a)) (q (w 0x1060db81eb0b49 0x177465387631bdd 0x10435480050f12 0xcdc10f802f0522) (w 0x179c4378925035e 0x2a7c49789350a8a 0xc7c45f800907d6 0xac001850b0f16)))) (q (q (q (w 0x470a8ec0800b 0xec406c89068013 0x117406683011b62 0x206422b816d0c36) (w 0x1fdc60a83170f6e 0xcdc01782350522 0x1c8c47b886f124a 0x296c107875f07a2)) (q (w 0x24d418f854507d6 0x24e4285878b0012 0xac49788bf000a 0xc2440840058006) (w 0x168a017c0011066 0x16fc2c28669009e 0x2e740c282531a36 0x17740ff88b91166))) (q (q (w 0x329c2ee8249050e 0x1f8432a822f008e 0x72406b821f062e 0x22dc25e831f066e) (w 0x15c0018005115a 0x142c3c583eb153e 0x239c01740458056 0x13e18b87d6809b)) (q (w 0x20bc2a281bb0f35 0x19641a88331036 0x252035c0011bf9 0x1a8a048c31f0c0a) (w 0xc5c02087d700ee 0x20a440d882f0a8a 0x83c357804d106a 0x2bb4381858a809b))))) (q (q (q (q (w 0x83c35785dd009a 0x80c576404d843e 0x134023822100ca 0x83c35785e70122) (w 0xb6416d82d3066e 0xcbc124404d863e 0x87c01585dd194e 0x11c11484f680cb)) (q (w 0x134284806b00ca 0x11418f833705b6 0xc015850b0f16 0x1160008057000a) (w 0x92026c42f00cd 0xc7c19b80d7046a 0xc45d8025915a 0x53c0784065808a))) (q (q (w 0x447388330676 0x1abc0318aec80ef 0x16fc0a84063841e 0x17c0a984250a7a) (w 0x1f5403180950a12 0x160411a822b0462 0x1e7c40a880d1022 0xb6416d82d307a2)) (q (w 0x8d4027405f8002 0x2362027c8371052 0x9b4240833b0846 0x13c284814f0a76) (w 0xcdc02f860500ee 0x114002859d063e 0x403280030056 0xc5c08e82f480bf)))) (q (q (q (w 0x146a031c8e711fe 0xfe2928903007e 0x1ae45b2801f1a69 0x151433e80410456) (w 0x205440687fb1022 0x1814027401f9026 0x10f42124077866e 0x120424d803f0b02)) (q (w 0x39c29d83fb00c6 0x14240a78237048a 0xb6c16c801f00ee 0xc7c19b812305a6) (w 0x14001806500be 0xf443cf8723008a 0xfac54f820f0d5e 0x4015850b0f16))) (q (q (w 0x424269816e8007 0x6641d880058002 0x7e45481e7060e 0xfe0b784f30009) (w 0x5bc01f806900cd 0x2cc3cc403f8212 0x6e41c98883092a 0x332022c4990692)) (q (w 0xec418d84d9000a 0x2aac285878b0b46 0x13fc412405f919e 0xc1c00f816f021e) (w 0x11441da401f9152 0x22a408e810f09d6 0x1e6437080cd09b2 0x7c0228c070b8a)))))) (q (q (q (q (q (w 0x2354464805f0b7e 0x1e2c1f186b10bce 0x233c0158aab0a16 0x22a200fc00300ae) (w 0x1e2c1f58a5b007e 0x7c46380cd0a16 0xac02b8aab119e 0x2a4463401f8006)) (q (w 0x1dac46688d511a2 0xac00f83d10f3e 0x327a01fc0030b3a 0x86a022c0030056) (w 0x1d410280470bc2 0x87c10786af028a 0x4e469c4057830a 0x15c0b7810f104a))) (q (q (w 0xd041fd80451472 0x23442c088a90be2 0xf443cf88cd11aa 0xac00f83eb153e) (w 0xed2022c003007e 0x19c279868708ca 0x6a202bc10902de 0x2bac0d885b70bc2)) (q (w 0x1142df8057028a 0x1abc4548347007e 0xfe0158003041e 0x13fc6a680690009) (w 0x4240b7810f104a 0x1e2c1f58a5b1152 0x8b2002c0010a16 0x2a7c01f8aab193e)))) (q (q (q (w 0xc46a801f07d6 0x3a8421a40038056 0x102408b8b1e803f 0x34c0bb81aa807f) (w 0x5c02381bb0116 0x1bec15281911b86 0x53414240178002 0x1c8c1f188fb002e)) (q (w 0x240410786af07a2 0x474483811d005a 0x5c0648902802f 0x47448388ff11f6) (w 0x11c32a87e6802f 0x1160008dc300d6 0x54c12382650955 0x15e0008509062e))) (q (q (w 0xeb402b8dbf0fcd 0x11448185810012 0x1e7c00b80e10a12 0x241c47f88d907a2) (w 0xac21a801f023a 0x317418640098006 0x22dc6e1848b008e 0x83c4e083d10ed6)) (q (w 0x5e01588bf0002 0x10bc199807d0685 0x5c458806709e6 0x1d0c45b8003152a) (w 0x5e000802b041e 0x22cc28a89450311 0x94458401f917e 0x22dc00b88bb003e))))) (q (q (q (q (w 0x24ba00bc0030056 0x8c10789c11b2e 0x83c4e081a2803f 0x15c75187f6804b) (w 0x7c49c8025122a 0x3534199820f1382 0x24bc06c883b0762 0x40878109152a)) (q (w 0x122c29b830c803f 0x1d0c1e8876b0212 0x20b2012c001041e 0x11600080671a9a) (w 0x67a017c02f1219 0x289c017405f89e6 0x17c26983b10046 0x94022842f023e))) (q (q (w 0x43c0848a950056 0x7c000820f0e86 0xc0048109002e 0x122c2b740258056) (w 0x240848017003e 0xbe000802b0006 0xc5c02784730fad 0x20dc52487f90b02)) (q (w 0xf443cf810f105a 0x18e075890c809f 0xc9c02b814f0529 0x2a54015804f00c6) (w 0xc08f83331382 0x4240878045085e 0xbc000820f0e86 0x240848017003e)))) (q (q (q (w 0x334012802b0006 0x5e09e8ec08013 0x51200fc0cb1d81 0x2401a402583d2) (w 0x233442480bc805f 0xc004802f095e 0xe1408240038056 0x178c655819b05de)) (q (w 0x3aca004c93d0002 0x51a015c001030e 0x1d0c01d402f810e 0x7a01ac8b7041e) (w 0xbc402d401f8002 0x2194063401f803e 0x1abc1d383810c2a 0x83c222800d0932))) (q (q (w 0x211445b82f71172 0x7c2a3800d9166 0x29200fc0590056 0x27043a18a9f0912) (w 0x83c1f5876b08b2 0x240c1e884450932 0xac00f88ff1b96 0x7c10e403b80b2)) (q (w 0x5a00fc02b0076 0x5e000801f01c2 0x4070812d1d8d 0xf3c04080968077) (w 0x24441be80730c0e 0x5c4878b550076 0x243442b890911f2 0x22ba00bc02b003e)))))))) (q (q (q (q (q (w 0x3cc24c401f806a 0x9441b40358dfa 0x219c26c84ff1806 0x640c64025923a) (w 0x13fc1e081fc8077 0x300c17185e51c3a 0x4084800b037e 0x1204004818c8017)) (q (w 0x26066800b0dfa 0x19cc005c5a116d1 0xec177800906ae 0x2600880170006) (w 0x7c41df836f03b1 0x1162ef82c50a62 0xd8c15d8055014d 0xcbc03784d30256))) (q (q (w 0x93405c83df05da 0x7f450484a706d6 0x99c0f985ad03f6 0x11c0ec8481008a) (w 0x13e0008003016a 0x12ec26c83830049 0x13c1b38591160e 0xc4405a80470116)) (q (w 0x240088003008a 0x2600b80bf002e 0x20fa012c1c100f1 0x1f4433d840f06ce) (w 0x15b426c82ed0032 0x24ac04d8b1f0902 0x13e00083d10ed6 0x9409783fd0531)))) (q (q (q (w 0x961be891d03ea 0x102404f824f0531 0xf443cf876b004a 0x21c04080a106fa) (w 0x1d0c1be877d0422 0x13c0234025841e 0xe8c012892b1c2a 0xc02c83eb153e)) (q (w 0x13e0048017095e 0x33c1ea81c10301 0x1560408087022a 0x2a7c1d180bd116d) (w 0x2f4495405787d6 0x1661f58a9f0746 0x16437e80f3163d 0x2425783d10ed6))) (q (q (w 0xc00b804f003a 0x6ec21c4009831a 0x22c1158051121e 0x44888d05008e) (w 0x3bc00480111162 0x2600488b1002e 0x762e382a71bf5 0x151418f80410205)) (q (w 0x75c1fe824e8083 0xf3c04081210142 0x50c01784890efa 0x22dc044837d028e) (w 0xf443b588b3108a 0xbe10787430d5e 0x1edc041855508ad 0xdc08a81a70586))))) (q (q (q (q (w 0x97c0a182690556 0x296c355820f0d5e 0x3484225403787d6 0x227c45084cb06fa) (w 0x314121801d006e 0xfac54f86590746 0x63400085dd0086 0x5c0048011005e)) (q (w 0x150c04740118006 0x11d406680550c3e 0x193c20983b11286 0x1ed42f18ca30c6e) (w 0x2c7c6bc804709b2 0x44c24182111c2a 0xf434788a31a0e 0x1dac44d888f1082))) (q (q (w 0x83c4e083d10f3e 0x7600083eb14b6 0x40464883311045 0x22ec07c8b1f1af2) (w 0xf443b588b3108a 0xf6001815b0902 0xde1348165006d 0x740a38143007a)) (q (w 0x83c1f586af0d56 0x2400b80030cb2 0x10419b401d8022 0x2c1c5f88686807b) (w 0x18843128637085e 0x227c42080248083 0xfac355802f006e 0x12bc0018659003a)))) (q (q (q (w 0x460088009002e 0x16c4057848103b1 0xc0088009002e 0x227c42080bc803b) (w 0x59401c4025895e 0x554193402f834e 0x45401782ae806f 0x1482017c25f1ada)) (q (w 0xcb4007403984be 0xcb4524400f8066 0x386426840438056 0x97c2a28625085e) (w 0xfac52d83d10ed6 0x47405e404f8002 0x18e196881a80ab 0x43c031804f00a9))) (q (w 0xcb4601404f8212 0x10d2021c043009e 0x1abc0a18043065a 0x29ec0ed800f041e) (w 0x46e1818d0032 0x1f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,16644571322),(2,58035302048270407935983643),(3,10552519500438042009647),(4,1008911882131005505),(5,8523413684433531576385),(6,72544183289034421939429434),(7,1008912431886753851),(8,8265006138412633956417),(9,8855301942176216145934),(10,134152364900451),(11,1008926176184844353),(14,8523404673935943147585),(15,1035947773545832506),(16,16174653495),(17,1974318),(18,1035948323033202742),(19,127005874454574),(20,1121528813869211697),(21,231),(22,1974507),(23,6287831734170838832583886464172038),(24,9187564043226314096814),(25,1581239),(26,1121458986962133072),(27,8302021228153273557146),(28,517972784979566639),(29,235),(30,33801262285462354209723918470525567432899024052258),(31,58492806847479776381116453490266488859),(32,7505085835300326832129290579755058),(34,75264303281177233081163890),(35,1425454),(36,2332742054721878693805620354924578),(37,58830448975883),(38,123709756227667),(40,1925351),(41,8302034752697594519697),(43,1035930176527745082),(44,1080990362057441370),(45,1925166),(46,1441275038946558008),(47,121510732496924),(48,4169414556359183491106),(54,8855491060922825105507),(56,264949393471234821048244518918),(60,843864),(70,1892398),(73,6369444173131509922949790383398958),(78,1080969473349263407),(81,1414189110826254381),(86,14631256220),(93,34456525915544701768908806),(94,62679075733538),(97,8855301948774091194415),(101,1080966169512853551),(102,26),(104,32945368614000418885812230),(106,8633941019883402027051),(113,1121528813870391501),(118,7583834129),(127,123707273224246),(129,33801217360022313011377338762068873468206637219874),(133,63225878470682),(134,4464621029226359218201),(154,8855274924974552252467),(158,385050),(176,7261682063565781206096727329161263),(186,15772401679),(188,13209264929290943127599),(195,47),(198,174),(214,4126125166018348756271647798104110530652635170),(215,1612345298024603689),(239,517972787932028935),(242,1121525514999611506),(247,1117012560328482841),(250,131953878859888),(252,1121520016837673154),(263,428),(264,14),(267,187),(273,1121515617918664857),(308,1396179110363324454),(312,75264524615086169098813597),(320,8302034738949739716753),(345,1121528813870022828),(356,12323506031605272674368),(375,15705333875),(378,1288155946929668122),(388,8892344075502973329561),(392,16712114290),(394,8302034751046850683025),(411,532528),(434,11142914389993918423082),(438,75263934305749616066535569),(440,3506368),(451,136905037152370),(462,9187523502581048852632),(463,157242646200378),(465,24026857507),(470,1080992568530608242),(481,416),(487,671814),(488,413),(497,432),(501,420),(507,424),(544,15975961337305821478959),(546,6510280784),(555,112443752355270242096021554),(575,136904365719666),(605,136904768422002),(606,8634112156672665083962),(642,8634112177563386011744),(654,136905372786883),(656,58827831918639),(658,1080983769819512859),(675,745531),(676,70730646814484620961644594),(696,837755302261776400),(709,157234122432526),(733,14630912059),(756,4362534960),(759,1121520566660661362),(761,136904365981810),(763,136904768684146),(769,58830449360938),(770,483357),(789,916146359718113023418067058738),(804,1657454962584068113),(820,517973337956999210),(822,70730646787462470421659686),(825,136904701403248),(832,14831853656),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(876,14794739135668052885538),(893,3547439),(894,7584096344),(903,3547447),(943,3514715),(965,3416427),(974,15705358563),(988,1117012566838542363),(1202,1035947773545725979),(1208,3481959),(1214,3547423),(1216,11142297321521979711530),(1243,3481935),(1248,3514703),(1259,3481903),(1279,1013430325702033562),(1325,3449203),(1327,1085498363892047977),(1359,3449191),(1365,8634112159971199967296),(1374,8855473083357954695207),(1382,2342929),(1417,19193618461),(1423,193521630584924),(1545,1558308700170182715),(1653,13355929156955920621615),(1677,13208386729564038815782),(1718,1396179110363332663),(1726,119857236893723),(1788,950361788171845811),(1802,7583834159),(1836,1121528813870317752),(1849,1080969470195408960),(1870,108207716328554185244467247),(1873,183626025984017),(1894,1288155949748682854),(1896,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2403990 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x63200cca5f0cd1 0x984068400f801e 0xec431286030b46 0x136426884d3085e) (w 0x223c0068b1f115e 0x296c1e8876b1162 0x22ec1e1878b07d6 0xcc10881df097a)) (q (w 0xac00788b71172 0x22e425e804b0002 0x4240ff800f0056 0x1bf401f8056801b) (w 0xf443b588451166 0x22ec10789c10d5e 0x3c01588b1001a 0x3610786af0286))) (q (q (w 0x214130825500e1 0xfac3558211055e 0x58433685830092 0x2a7c45c88451166) (w 0xcc447818f07d6 0x2ea01fc02b116e 0xab4042807f0512 0x10e0668211055e)) (q (w 0x34023818f007e 0xfac355888f116e 0x3c45d802b0066 0x22dc0c78042801b) (w 0x3c1f586ab111e 0x34011802b0066 0x6c400c8d1a807f 0x90410d8219030a)))) (q (q (q (w 0x1d404580470bba 0x22e445b803f0422 0xac00783eb153e 0x5d4108400d801a) (w 0x432006c001001a 0x25943dc880903de 0x3e06685470a4a 0x340668109006d)) (q (w 0x15c40ae89fe8033 0x334108810900f6 0x22fa00cc019001a 0x22dc45d8803021a) (w 0xdb418a8481001e 0x3fc0aa80190502 0x4015800d0066 0x3c2dd839e801f))) (q (q (w 0x2b410786af0032 0xa7417d400f8032 0xc24019824b0696 0xae000815504e2) (w 0xac10885bb1da1 0x2b40078019001a 0x13d4267400f8032 0x47408788d91052)) (q (w 0x41ac835b0212 0x3c45680cd0033 0x5e41e7400d801a 0x2a7c1f1870f06fa) (w 0x4020400f87d6 0x11fc6fc85f28057 0xde000836c8067 0xc2000c00100a5))))) (q (q (q (q (w 0x7fc009403183fe 0xfe00680028027 0x10612f818f055d 0x1c3c00688a9119a) (w 0x1554310404387c6 0x385402140478ab6 0x2af409a82ae8087 0xf8c38782a50086)) (q (w 0x3400788cc8087 0x3c70a8e9c801f 0xa9402181e50a86 0xfc02d83eb153e) (w 0xf3c084804c801f 0x25f40a1801f0087 0x12645b837d07c6 0x3445480111161))) (q (q (w 0x1360a980368097 0x3e028802d001d 0x88c72c82f30565 0x14085402d8a3a) (w 0x3c00688cf1556 0x17c282802a809f 0x3402780110c0a 0x12c12f83eb14b6)) (q (w 0x5c0274051801e 0x12e028804b001a 0x2a7c433803d1255 0x97c02383c30f16) (w 0x12a01ec3eb14b6 0x11c03040498092 0x5ac1f58a5b04be 0x13e007800d1556)))) (q (q (q (w 0xac027806d1255 0x3c1f58a5b09e6 0xae024825f0096 0xfac52d825f0c55) (w 0x218c03089308097 0x2a7c1d18060809f 0xfac52d825f008e 0x13c01f8659007a)) (q (w 0xfac52d825f008e 0x3c01580490096 0x6c017402b801a 0x9a40a381430232) (w 0xae046802a8037 0x344548039119d 0x32c017c00f0056 0x148449840398056))) (q (q (w 0xac01c825f1c2a 0xca015c02f001e 0xa94017c47f052e 0x2343ce402b8056) (w 0xae007803f0056 0xce4688e730069 0x8c015c1870055 0x33ac1288014806b)) (q (w 0x5634385bf0a42 0xe60da82211301 0xac2f384bd0359 0x2a7c45988450cb2) (w 0x1bec01c83eb14b6 0x22a445b803f07c6 0xe600788b9001a 0x3c152879d005e)))))) (q (q (q (q (q (w 0xa42f4403d807e 0x12041608029888a 0xc417785f70976 0x22c401a803d0b1a) (w 0x3c152800d1152 0x35b201ec03f0056 0x40a024c3e30e1e 0xf8c35885450146)) (q (w 0x296c12f8047153e 0x1c3c020404b87d6 0x1484494404187c6 0x3c12f80418082) (w 0x1e740178035007a 0x13e01f800f054a 0x233c46386810029 0x17200ac3c30f16))) (q (q (w 0x120416080150052 0xbbc18885f70976 0xd4027858d0062 0x3401e83d10e46) (w 0xfc015800f054a 0xa601c8034802b 0x28c36c40318092 0xa4422b81af0f66)) (q (w 0x233c2a488cd1556 0x2a7c1f186b11092 0xd61f58a5b008e 0x6c0b2804b0125) (w 0x1ac4387897d04d2 0x296c12f804707c6 0xd401585e707d6 0x1964014825f0062)))) (q (q (q (w 0x104006800f007e 0xbc007802904be 0xfc00782a50f3a 0x7e4016839c801f) (w 0x3c339858d01c6 0x179c152800d002a 0x3e01f802b0042 0x226200ac00d01a9)) (q (w 0x3c00688910022 0x5c00e80248023 0x3c00688911132 0x3400280cc802f) (w 0x3446780271556 0x2401d8011030e 0xca002c00d0022 0xc00488c7001a))) (q (q (w 0x160028017001a 0x1e441284810001 0x3445482c91626 0x2602180cc8003) (w 0xdc008c0190285 0x24002401782a6 0x5c766400986fa 0x3b43f74019916e)) (q (w 0x3400488cd0032 0xfc1f1897d000a 0x1346be80cc8013 0xf8c4be80050022) (w 0x6e004803f0023 0x3a8c3f38c130fe1 0x1d7c1fb89b700b6 0x2400f801b041e))))) (q (q (q (q (w 0x259400882f48037 0x25f4004801b116e 0x1fca004c03f07c6 0x22ec0fa8017159a) (w 0x241f1897d000a 0xe8c05e4009807e 0x2425783f712e2 0xe1c32487ee8023)) (q (w 0x1ab44be801909e6 0xc46683f707c6 0x140048011001a 0xe00484af00b2) (w 0x1e7400183ad0bdd 0x24002803f00b6 0x3470a88908007 0x2092004c00f1146))) (q (q (w 0x34454808b0b16 0x3400088cc8023 0x27419b4001800a 0x14006804d002f) (w 0x385406140198006 0x26dc35780010032 0x3401f83f7041e 0x1c45440018006)) (q (w 0x3400b4007801a 0x35f409e40178006 0x32c0028017009a 0xfc10786af000e) (w 0x23ba000c0030002 0x3400088c31c2a 0xe04680018006 0x11400a40098012)))) (q (q (w 0x4402683650026 0x4002808b000e 0x341b886af0012 0xc01f83f713ae) (w 0x1102003c0031c2a 0xf8c00680c3009a 0x14001803f000e 0x230c00588ee8007)) (q (w 0xc1ae8357112a 0x8c007800d0002 0x217030e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h79 h84 h94 h95 h107 h123 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2403990 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3923,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,(R u39 Z2015 39),Z2895⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4026,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1283,Z2223,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z614,Z4128,Z614,Z614⟩,Z1464,(R u126 Z2367 126),Z3560⟩,⟨(R u82 Z914 82),(R u39 Z1765 39),Z2652,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1184,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z392,Z4045,Z392,Z392⟩,(R u94 (R u82 Z1331 82) 94),Z2267,Z3321⟩,⟨⟨Z643,Z4147,Z643,Z643⟩,(R u126 (R u94 Z1535 94) 126),(R (R Z2459 u16 16) u47 47),Z3613⟩,⟨(R Z964 u84 84),(R u98 Z1828 98),Z2719,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3983,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1217,Z2083,(R Z2991 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1394,Z2304,Z3417⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R Z1631 u16 16) u31 31),(R Z2487 u128 128),Z3684⟩,⟨Z1044,Z1887,Z2756,Z3866⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,Z1251,(R u98 Z2145 98),Z3087⟩,⟨⟨Z498,Z4089,Z498,Z498⟩,Z1418,Z2336,Z3495⟩,⟨(R Z827 u79 79),(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98),Z3741⟩,⟨Z1076,(R u98 Z1942 98),(R u127 Z2847 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2019 39),Z2904⟩,⟨⟨(R u39 Z319 39),Z4030,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1290 18),(R u43 Z2228 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,(R (R Z1473 u31 31) u61 61),(R u126 Z2371 126),Z3575⟩,⟨Z924,(R (R Z1798 u103 103) u107 107),Z2670,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2057,Z2947⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,(R (R Z1363 u31 31) u59 59),(R Z2272 u107 107),Z3328⟩,⟨⟨Z664,Z4153,Z664,Z664⟩,(R u94 Z1540 94),Z2465,Z3619⟩,⟨(R u18 Z974 18),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3987,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2100,(R u126 Z2997 126)⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1400,Z2317,Z3452⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),Z1649,Z2513,Z3706⟩,⟨Z1052,(R Z1901 u103 103),Z2782,Z3881⟩⟩,⟨⟨⟨Z275,Z4010,Z275,Z275⟩,Z1260,(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,Z1426,(R Z2350 u62 62),Z3506⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u18 Z1088 18),Z1955,Z2872,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2026,(R Z2910 u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4035,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1303 18),(R u43 Z2232 43),(R u63 Z3270 63)⟩,⟨⟨(R u15 Z622 15),Z4137,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1499 u95 95) u125 125),(R u127 Z2411 127),Z3582⟩,⟨Z936,(R u34 Z1802 34),Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u43 Z2065 43),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,Z1369,Z2281,Z3339⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4158,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u126 (R u94 Z1546 94) 126),Z2472,Z3635⟩,⟨Z1023,Z1852,Z2733,Z3842⟩⟩,⟨⟨⟨Z218,Z3992,Z218,Z218⟩,Z1235,Z2117,(R u126 Z3004 126)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1406,(R Z2325 u125 125),Z3463⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),Z2539,Z3721⟩,⟨Z1063,(R u34 Z1911 34),(R u126 Z2793 126),Z3885⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4014,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1267,(R u98 Z2163 98),Z3112⟩,⟨⟨(R (R Z587 u11 11) u16 16),Z4097,(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,Z1433,Z2357,Z3525⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2621,Z3763⟩,⟨(R u82 Z1109 82),(R u39 Z1971 39),(R Z2881 u55 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1179 u95 95),Z2030,Z2921⟩,⟨⟨(R Z378 u16 16),Z4041,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1322 82),Z2261,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z632 15),Z4143,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u126 (R u94 Z1530 94) 126),Z2452,Z3593⟩,⟨Z960,(R u34 Z1813 34),(R Z2697 u84 84),Z3816⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3958,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1210,Z2074,Z2968⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3366⟩,⟨⟨(R u94 Z700 94),Z4163,(R u94 Z700 94),(R u94 Z700 94)⟩,(R (R (R Z1627 u16 16) u30 30) u31 31),(R Z2482 u128 128),Z3670⟩,⟨Z1037,(R u39 Z1867 39),(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,(R u34 Z2128 34),Z3071⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,Z1412,Z2329,Z3488⟩,⟨Z821,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z1070,(R u34 Z1922 34),(R u127 Z2834 127),Z3898⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4020,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1274,(R (R u43 (R Z2192 u11 11) 43) u47 47),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z600,Z4124,Z600,Z600⟩,(R Z1442 u84 84),Z2362,Z3540⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1752 39),(R Z2644 u123 123),Z3786⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2886,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3924,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,(R u39 Z2016 39),Z2897⟩,⟨⟨(R u39 Z316 39),Z4027,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1285,(R u43 Z2224 43),(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z615,Z4129,Z615,Z615⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2368,Z3561⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u43 Z1766 43),Z2654,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1185,Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z395,Z4046,Z395,Z395⟩,(R u94 (R u82 Z1332 82) 94),Z2268,Z3323⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R u126 (R u94 Z1536 94) 126),(R (R Z2460 u16 16) u47 47),Z3614⟩,⟨(R Z966 u84 84),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,Z1218,Z2089,(R u126 Z2992 126)⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1395,Z2307,Z3434⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u94 Z1643 94),Z2488,Z3686⟩,⟨Z1046,Z1888,(R Z2778 u62 62),Z3868⟩⟩,⟨⟨⟨Z249,Z4007,Z249,Z249⟩,Z1254,(R u98 Z2148 98),Z3088⟩,⟨⟨Z501,Z4090,Z501,Z501⟩,Z1421,Z2338,Z3496⟩,⟨Z830,(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98),Z3745⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),(R u127 Z2850 127),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3931,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),(R u39 Z2020 39),(R Z2906 u128 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4031,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u18 Z1296 18),(R u43 Z2229 43),(R u127 Z3260 127)⟩,⟨⟨(R u15 Z619 15),Z4134,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u94 Z1478 94),(R u126 Z2374 126),Z3577⟩,⟨Z926,Z1799,Z2673,Z3803⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R Z2059 u103 103),Z2948⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2273 u107 107),Z3333⟩,⟨⟨(R Z665 u79 79),Z4154,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u126 (R u94 Z1541 94) 126),Z2466,Z3620⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),Z2727,Z3839⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3988,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1228,Z2109,(R u126 Z2998 126)⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1401,Z2320,Z3458⟩,⟨Z814,(R (R Z1657 u95 95) u128 128),Z2525,Z3716⟩,⟨Z1053,Z1905,Z2783,Z3882⟩⟩,⟨⟨⟨Z277,Z4011,Z277,Z277⟩,Z1262,(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4094,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1427,(R Z2354 u62 62),Z3517⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u18 Z1089 18),(R u39 Z1959 39),Z2876,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2027,(R Z2911 u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4036,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1311 u30 30),(R u43 Z2233 43),(R u63 Z3271 63)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u94 Z1527 94),(R (R (R Z2430 u79 79) u103 103) u107 107),Z3587⟩,⟨Z937,(R u34 Z1810 34),Z2690,Z3809⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,Z1200,(R u43 Z2067 43),(R Z2963 u125 125)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,Z1370,Z2283,Z3341⟩,⟨⟨(R Z693 u16 16),Z4159,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u94 Z1547 94),Z2474,Z3639⟩,⟨Z1025,(R u39 Z1854 39),Z2745,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3997,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,(R u34 Z2119 34),Z3007⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,Z1407,(R Z2326 u125 125),Z3464⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2541,Z3722⟩,⟨Z1064,(R u34 Z1916 34),(R u126 Z2794 126),Z3886⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4017,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1268,Z2166,Z3113⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4098,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,Z1436,(R u126 Z2358 126),Z3536⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),Z2624,Z3765⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2882 u55 55),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3941,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1180 u95 95),Z2037,Z2922⟩,⟨⟨Z384,Z4042,Z384,Z384⟩,(R u82 Z1323 82),Z2262,Z3317⟩,⟨⟨(R u15 Z633 15),Z4144,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u94 Z1532 94),(R Z2456 u47 47),Z3594⟩,⟨Z961,(R u34 Z1814 34),(R Z2699 u84 84),Z3817⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3959,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1211,(R u43 Z2076 43),Z2969⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3392⟩,⟨⟨Z715,Z4165,Z715,Z715⟩,(R (R Z1628 u30 30) u31 31),(R Z2484 u128 128),Z3680⟩,⟨Z1038,(R u39 Z1868 39),(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4003,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1245,(R u34 Z2132 34),Z3082⟩,⟨⟨(R Z484 u2 2),Z4085,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1413,Z2330,Z3489⟩,⟨Z822,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨Z1072,(R u98 Z1932 98),(R u127 Z2837 127),Z3899⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4021,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1277,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z606,Z4125,Z606,Z606⟩,(R Z1444 u84 84),(R u126 Z2363 126),Z3543⟩,⟨(R u82 Z902 82),(R u43 Z1754 43),(R Z2645 u123 123),Z3787⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2011,Z2888,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,(R u39 Z2017 39),Z2898⟩,⟨⟨(R u15 Z317 15),Z4028,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1286,(R u43 Z2226 43),(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z616,Z4130,Z616,Z616⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u126 Z2369 126),Z3564⟩,⟨Z917,Z1782,Z2656,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z398,Z4047,Z398,Z398⟩,Z1341,Z2269,Z3325⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,(R u94 Z1538 94),Z2462,Z3616⟩,⟨(R Z967 u84 84),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3985,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2096,Z2994⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1397,Z2313,Z3437⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u94 Z1644 94),Z2499,Z3688⟩,⟨Z1048,Z1898,(R Z2779 u62 62),Z3875⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,Z1256,(R u98 Z2151 98),Z3091⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1423,Z2342,Z3500⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2594,Z3747⟩,⟨(R u18 Z1082 18),(R u98 Z1944 98),(R Z2855 u103 103),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),(R u39 Z2021 39),(R Z2907 u128 128)⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,(R u18 Z1297 18),(R u43 Z2230 43),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u15 Z620 15),Z4135,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u94 Z1479 94),(R u126 Z2375 126),Z3578⟩,⟨Z934,(R u34 Z1800 34),Z2678,Z3805⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,(R Z2060 u103 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z403,Z4052,Z403,Z403⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),(R Z2274 u107 107),Z3335⟩,⟨⟨(R Z666 u79 79),Z4155,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u126 (R u94 Z1542 94) 126),Z2468,Z3632⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2729,Z3840⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3990,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1230 u84 84),(R Z2112 u107 107),Z3001⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1402,(R Z2323 u125 125),Z3460⟩,⟨Z815,Z1659,Z2537,Z3718⟩,⟨Z1058,(R u34 Z1906 34),(R u126 Z2787 126),Z3883⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z1264,(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4095,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1430,(R Z2355 u62 62),Z3521⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R u82 Z1103 82),(R u39 Z1962 39),Z2878,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3936,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1177 u95 95),Z2028,Z2912⟩,⟨⟨Z366,Z4037,Z366,Z366⟩,(R u82 Z1316 82),Z2235,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z630 15),Z4139,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u94 Z1528 94),Z2435,Z3589⟩,⟨Z938,(R u34 Z1811 34),(R Z2695 u84 84),Z3810⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,Z1202,(R u43 Z2068 43),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1381,Z2285,Z3352⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4160,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1606,Z2476,Z3641⟩,⟨Z1027,(R u39 Z1855 39),(R Z2747 u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,(R u34 Z2122 34),(R u126 Z3010 126)⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,Z1410,(R Z2327 u125 125),Z3465⟩,⟨Z819,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z1065,(R u34 Z1917 34),(R u126 Z2799 126),Z3895⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,Z1271,(R u43 Z2172 43),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4099,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,Z1439,Z2359,Z3538⟩,⟨(R u18 Z891 18),Z1746,(R Z2641 u123 123),Z3773⟩,⟨(R u82 Z1114 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2883 u55 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3942,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1181 u95 95),Z2051,Z2932⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,(R u94 (R u82 Z1325 82) 94),Z2265,Z3318⟩,⟨⟨(R u15 Z634 15),Z4145,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u126 (R u94 Z1533 94) 126),(R (R Z2457 u16 16) u47 47),Z3595⟩,⟨Z962,(R u98 Z1826 98),Z2700,Z3823⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,Z1212,(R u43 Z2077 43),Z2981⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3395⟩,⟨(R u94 Z716 94),(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2485 u128 128),Z3682⟩,⟨Z1039,Z1877,(R Z2752 u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4004,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R u34 Z2134 34),Z3083⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,Z1414,Z2331,Z3491⟩,⟨Z823,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3738⟩,⟨Z1074,(R u98 Z1936 98),(R u127 Z2841 127),Z3900⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4024,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1280,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,(R Z1446 u84 84),Z2364,Z3546⟩,⟨(R u82 Z910 82),(R u43 (R u39 Z1763 39) 43),(R Z2646 u123 123),Z3789⟩,⟨(R u82 Z1121 82),(R u39 Z2013 39),Z2891,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1141,(R u39 Z2018 39),Z2901⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4029,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1288,(R u43 Z2227 43),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z617,Z4131,Z617,Z617⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2370,Z3574⟩,⟨Z922,(R (R Z1794 u103 103) u107 107),Z2665,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,Z2056,Z2946⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1343,(R Z2271 u107 107),Z3327⟩,⟨⟨Z663,Z4150,Z663,Z663⟩,(R u126 (R u94 Z1539 94) 126),Z2463,Z3618⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,Z2097,Z2995⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1399,Z2315,Z3445⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u94 Z1646 94),Z2512,Z3691⟩,⟨Z1051,(R Z1900 u103 103),(R u126 Z2781 126),Z3880⟩⟩,⟨⟨⟨Z262,Z4009,Z262,Z262⟩,Z1259,(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨⟨Z541,Z4092,Z541,Z541⟩,Z1424,Z2344,Z3505⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2604,Z3749⟩,⟨(R u18 Z1083 18),(R u98 Z1948 98),Z2859,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3933,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1155 u31 31) u55 55),Z2025,(R Z2909 u128 128)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,(R u18 Z1302 18),(R u43 Z2231 43),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z621 15),Z4136,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u94 Z1481 94),Z2377,Z3579⟩,⟨Z935,(R u34 Z1801 34),Z2679,Z3806⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,Z2064,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2276,Z3337⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R u126 (R u94 Z1545 94) 126),Z2470,Z3633⟩,⟨(R u18 Z985 18),Z1850,Z2732,Z3841⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1231 u84 84),(R Z2114 u107 107),(R u126 Z3003 126)⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,Z2324,Z3462⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),Z2538,Z3719⟩,⟨Z1059,(R u34 Z1910 34),(R u126 Z2788 126),Z3884⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,Z1265,(R u98 Z2161 98),Z3111⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,Z1432,Z2356,Z3524⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u39 Z1965 39),(R Z2880 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z1178,Z2029,Z2920⟩,⟨⟨Z369,Z4040,Z369,Z369⟩,(R u94 (R u82 Z1319 82) 94),Z2240,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z631 15),Z4142,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u94 Z1529 94),Z2446,Z3591⟩,⟨Z940,(R u34 Z1812 34),(R Z2696 u84 84),Z3813⟩⟩,⟨⟨⟨Z159,Z3957,Z159,Z159⟩,Z1205,Z2070,Z2965⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3359⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4162,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1624,Z2479,Z3661⟩,⟨Z1032,(R u39 Z1866 39),(R Z2748 u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3999,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1241,(R u34 Z2125 34),Z3015⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,Z1411,(R Z2328 u125 125),Z3467⟩,⟨Z820,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z1069,(R u34 Z1918 34),Z2802,Z3896⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4019,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1273,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z598,Z4100,Z598,Z598⟩,(R Z1441 u84 84),(R u126 Z2361 126),Z3539⟩,⟨(R u18 Z894 18),(R u43 (R u39 Z1751 39) 43),(R Z2642 u123 123),Z3784⟩,⟨(R u82 Z1115 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2884 u55 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z391,Z4044,Z391,Z391⟩,(R u82 Z1329 82),Z2266,Z3319⟩,⟨⟨Z637,Z4146,Z637,Z637⟩,(R u94 Z1534 94),(R (R Z2458 u16 16) u47 47),Z3596⟩,⟨Z963,(R u98 Z1827 98),Z2710,Z3826⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z1216,(R u43 Z2080 43),(R Z2990 u62 62)⟩,⟨⟨(R Z429 u11 11),Z4063,(R Z429 u11 11),(R Z429 u11 11)⟩,(R (R Z1393 u95 95) u123 123),Z2303,Z3405⟩,⟨Z719,(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2486 u128 128),Z3683⟩,⟨Z1043,Z1886,Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R u34 Z2135 34),Z3086⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1415,Z2333,Z3493⟩,⟨(R Z824 u79 79),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨Z1075,(R u98 Z1937 98),(R u127 Z2843 127),Z3901⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4025,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1282,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R u126 Z3220 126)⟩,⟨⟨Z613,Z4127,Z613,Z613⟩,Z1447,(R u126 Z2365 126),Z3553⟩,⟨(R u82 Z912 82),(R u43 (R u39 Z1764 39) 43),Z2647,Z3791⟩,⟨Z1129,(R u39 Z2014 39),Z2892,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
