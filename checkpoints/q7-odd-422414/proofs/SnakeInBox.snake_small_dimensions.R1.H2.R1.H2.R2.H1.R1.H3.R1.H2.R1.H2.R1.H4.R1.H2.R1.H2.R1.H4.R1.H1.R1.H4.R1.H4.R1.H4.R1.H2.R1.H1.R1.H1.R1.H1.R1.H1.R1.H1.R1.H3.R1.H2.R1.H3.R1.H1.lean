import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 155655) (lf 129205167038635) (lf 1089988771796639890) (lf 2039929)) (node (lf 3154239495) (lf 32439284424723) (lf 50033349713947) (lf 3309861)) (node (lf 819738705199775878) (lf 136901614280857) (lf 131407277777123) (lf 3506535)) (node (lf 19193315342) (lf 15638012103) (lf 139104127639725) (lf 117658213859356))) (node (node (lf 11208302727) (lf 11879686315) (lf 16443449557) (lf 70926889492573)) (node (lf 792721505079378056) (lf 1089971177462849682) (lf 999920078253801626) (lf 3473719)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 13282160193960348811304) (lf 3424627)) (node (lf 30239724199943) (lf 129207314768011) (lf 1080995317913796782) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 1360113478899384334) (lf 119311441748119) (lf 1949918)) (node (lf 14161207443) (lf 16443220149) (lf 14832803997) (lf 3244363)) (node (lf 102814874558603) (lf 103916399599773) (lf 1925227) (lf 3383707)) (node (lf 1035927981531660455) (lf 614415) (lf 1666395641519816754) (lf 1785946))) (node (node (lf 11476885643) (lf 132503030849709) (lf 119311441764505) (lf 3522823)) (node (lf 1677910023) (lf 101167352037526) (lf 14899937440) (lf 3391835)) (node (lf 121506840682651) (lf 6912925767) (lf 1071986469458493610) (lf 138548129792016)) (node (lf 15637881001) (lf 63227757748243) (lf 68727329415221) (lf 136354072559706)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 5973385299) (lf 13872528070710125068344)) (node (lf 96216999387271) (lf 11289920813158069854226) (lf 1558296054712582170) (lf 3309867)) (node (lf 1253401) (lf 1116994424628740248) (lf 127008828350631) (lf 3342697)) (node (lf 10805813393) (lf 1044953874296258696) (lf 132507057627309) (lf 131951865233436))) (node (node (lf 13355835527) (lf 12685025453) (lf 16443416725) (lf 14020102025498824769596)) (node (lf 1812127763) (lf 4094074931) (lf 68725718605901) (lf 3391803)) (node (lf 1269787) (lf 103366643826858) (lf 132506789404841) (lf 3342709)) (node (lf 10847144912192706764806) (lf 1679437) (lf 8657969257) (lf 136351656640566))) (node (node (lf 2885804043) (lf 131403519221931) (lf 999917878962077846) (lf 3162371)) (node (lf 15944596496403) (lf 30239992635415) (lf 139103053652125) (lf 3490127)) (node (lf 837755303000948874) (lf 139100905906333) (lf 1630362445917274154) (lf 3506559)) (node (lf 3288670247) (lf 925773) (lf 134706483716275) (lf 1982578))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 136903762043081) (lf 3522841)) (node (lf 3691175955) (lf 66524279136309) (lf 194620672491619) (lf 3539291)) (node (lf 121506572181645) (lf 118210990497927) (lf 68727060930667) (lf 1245208)) (node (lf 58827026571307) (lf 12470512453668838203410) (lf 136905641320661) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 1417261) (lf 7852466261) (lf 136905641238713)) (node (lf 95667109314694) (lf 133602945179827) (lf 121510733439179) (lf 3506479)) (node (lf 10330573028832560988168) (lf 33539064487979) (lf 1044962122311188646) (lf 3539307)) (node (lf 1417385) (lf 7181393995) (lf 1135037413930401964) (lf 1425454))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 48934106587159) (lf 139104664395965)) (node (lf 5570256915) (lf 12416622771) (lf 14832853205) (lf 3244349)) (node (lf 50031738724379) (lf 102816283967642) (lf 136905372803273) (lf 3449251)) (node (lf 100616656707719) (lf 893005) (lf 132507124990184) (lf 119859250413626))) (node (node (lf 5033517067) (lf 1071953480082866318) (lf 48934106603545) (lf 3293443)) (node (lf 99516071190675) (lf 1396146124410372118) (lf 14967070935) (lf 3342675)) (node (lf 981886983751221386) (lf 178126521466952) (lf 130307900334251) (lf 1179664)) (node (lf 11879653543) (lf 1728595) (lf 134156727894194) (lf 126458199326806))) (node (node (lf 918828892453707914) (lf 1080961229026328720) (lf 14564368537) (lf 3440927)) (node (lf 5838921751) (lf 66524279021593) (lf 15705358563) (lf 3514795)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 68726792478765) (lf 128653061865496)) (node (lf 58827026554891) (lf 133605361361107) (lf 134706483601589) (lf 133056611369066)))) (node (node (node (lf 4765048839) (lf 7315234859) (lf 14832804051) (lf 136905574121656)) (node (lf 6493974569610265067656) (lf 133603213631667) (lf 122610245066907) (lf 3309875)) (node (lf 119307817394325) (lf 1414163272303001642) (lf 66528037642343) (lf 3285391)) (node (lf 1368103) (lf 12175328519691929477130) (lf 16175194287) (lf 102266795671606))) (node (node (lf 92918464454791) (lf 26941189316623) (lf 1540279456911376406) (lf 139104597278908)) (node (lf 12013707411) (lf 12685090997) (lf 139103053766869) (lf 3227973)) (node (lf 6107127819) (lf 68723570860061) (lf 1117024664621465800) (lf 3375485)) (node (lf 127005875364007) (lf 13758980237) (lf 132506990739632) (lf 133053390143546))) (node (node (lf 13624254603) (lf 62125695688749) (lf 66526426865689) (lf 3482023)) (node (lf 954862087250813074) (lf 100617327796375) (lf 14832836769) (lf 3473751)) (node (lf 10478164998020038606868) (lf 14228750536) (lf 129207851638955) (lf 128652524994576)) (node (lf 12416589993) (lf 63228026200147) (lf 2007157) (lf 126458467762266))) (node (node (lf 139279) (lf 32439284441139) (lf 16711884953) (lf 3178789)) (node (lf 118207768879239) (lf 136901614297269) (lf 1612345848116297798) (lf 3359079)) (node (lf 157231907782670) (lf 7047028807) (lf 139104396091627) (lf 138548666662936)) (node (lf 102816082665643) (lf 120410953375891) (lf 1135043461982863540) (lf 136355548954736))))) (node (node (node (node (lf 141838208024582) (lf 102816082649227) (lf 1089990970819895442) (lf 70926621024345)) (node (lf 122887) (lf 63225878470707) (lf 1558296054712647754) (lf 3326245)) (node (lf 963853893275631750) (lf 136901614182553) (lf 128108608643271) (lf 3539303)) (node (lf 157231907782670) (lf 13490512009) (lf 130307900154029) (lf 119857237147676))) (node (node (lf 13355786375) (lf 12684992683) (lf 14564368533) (lf 68727329366077)) (node (lf 792721505079361672) (lf 1089973376486105234) (lf 999919527894007962) (lf 3506487)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 13282196226605859799080) (lf 3506547)) (node (lf 56628540203047) (lf 119860459298954) (lf 1974385) (lf 128655075131446))) (node (node (lf 110512261243017) (lf 1360112928808026126) (lf 119311441649815) (lf 8658067577)) (node (lf 12013756563) (lf 16443154581) (lf 16980353229) (lf 3342667)) (node (lf 120409073885339) (lf 139100906021037) (lf 59930564976683) (lf 3408255)) (node (lf 1035923583082487942) (lf 581647) (lf 1666395641519685682) (lf 1884262))) (node (node (lf 13624369291) (lf 97318524493969) (lf 14564384969) (lf 3244301)) (node (lf 3691192343) (lf 100617260679318) (lf 14765719712) (lf 3440987)) (node (lf 121506572230797) (lf 5839052807) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 15637749897) (lf 63228026183699) (lf 13724936101522781667380) (lf 138553095848026)))) (node (node (node (lf 9799024774) (lf 837765199746654346) (lf 6241820755) (lf 13872496542763149099064)) (node (lf 79174434898054) (lf 11289920815357093109778) (lf 1558295504352788506) (lf 3408175)) (node (lf 48932092846103) (lf 1116994424628641944) (lf 1071984270166999238) (lf 3391851)) (node (lf 10805780625) (lf 1663051) (lf 139104127393965) (lf 133051376877596))) (node (node (lf 11208417415) (lf 11879686285) (lf 9003002018649834406036) (lf 14020102025498287898684)) (node (lf 3422740499) (lf 3557187605) (lf 68725718605853) (lf 3473723)) (node (lf 3959660571) (lf 103366643826842) (lf 136904835915977) (lf 3252619)) (node (lf 100617059377319) (lf 630859) (lf 8657969201) (lf 138550679928886))) (node (node (lf 5033287691) (lf 131403384971431) (lf 999917328870719638) (lf 3187075)) (node (lf 46731190542357) (lf 1396146674501828646) (lf 9298154428528259072156) (lf 3539279)) (node (lf 981870491076804746) (lf 851282596235411612) (lf 1630361895557480490) (lf 3539327)) (node (lf 3825541159) (lf 925769) (lf 134706483585203) (lf 2031736))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 119311441666201) (lf 3375389)) (node (lf 5838659603) (lf 66524279136297) (lf 194621209362531) (lf 3178845)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 62129722712141) (lf 117657945423896)) (node (lf 58827831877675) (lf 120410953392339) (lf 136905641320629) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 3288703019) (lf 7852499029) (lf 136905641107641)) (node (lf 1187857) (lf 133603213615283) (lf 121510733439131) (lf 3522863)) (node (lf 119307280507029) (lf 33539064487963) (lf 1071984270166769830) (lf 3178861)) (node (lf 1482921) (lf 6107521035) (lf 1135039063399170220) (lf 119858445107246))) (node (node (lf 13745036271623) (lf 15906218125) (lf 47834326425623) (lf 139104127525053)) (node (lf 5570453523) (lf 12685058227) (lf 14832853197) (lf 3350935)) (node (lf 3959644179) (lf 1548349) (lf 136905372803241) (lf 3506553)) (node (lf 127005875314855) (lf 7315628109) (lf 1085498367919587504) (lf 126456320278586))) (node (node (lf 9597722763) (lf 1071953480082833550) (lf 66526426882121) (lf 3326211)) (node (lf 99516339658901) (lf 101717107957927) (lf 14967087321) (lf 3359063)) (node (lf 1286173) (lf 1679561) (lf 130307900137643) (lf 117657408552976)) (node (lf 12416524455) (lf 50033618231379) (lf 134156727763122) (lf 128657222615126))) (node (node (lf 1171471) (lf 1080961229026295952) (lf 136903762026649) (lf 3473695)) (node (lf 100615582834835) (lf 11511025036863824265240) (lf 16242229475) (lf 3162467)) (node (lf 8117414155484147122316) (lf 126458200121478) (lf 68727060930637) (lf 131951596797976)) (node (lf 58827831861259) (lf 120410819158163) (lf 139104933028053) (lf 136355146301546)))) (node (node (node (lf 79187223900077411688054791) (lf 4094042157) (lf 16443416787) (lf 136905573990584)) (node (lf 720655664502898824) (lf 133602945163411) (lf 120410684874907) (lf 3359031)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 62129454243881) (lf 3375473)) (node (lf 30239724216359) (lf 129207314784459) (lf 16040943847) (lf 1490998))) (node (node (lf 110510650499207) (lf 25841409253391) (lf 1540278906820018198) (lf 139104060407996)) (node (lf 14161191059) (lf 12416622741) (lf 139103053766861) (lf 3260741)) (node (lf 6107389979) (lf 11658900734477227950124) (lf 1080992019110232232) (lf 3391869)) (node (lf 127005338427527) (lf 15906611405) (lf 1990771) (lf 136351925076026))) (node (node (lf 10403045515) (lf 62125695688745) (lf 66526426767385) (lf 3514795)) (node (lf 954862087519248530) (lf 101167352135846) (lf 14899970264) (lf 3490135)) (node (lf 10478164998020038606860) (lf 1630279) (lf 1071986469458690250) (lf 131951059927056)) (node (lf 11879653513) (lf 63227623530515) (lf 68727597867123) (lf 128657491050586))) (node (node (lf 3154255887) (lf 63225610018867) (lf 136903761928345) (lf 3195173)) (node (lf 118209782161559) (lf 101717107875993) (lf 1612345848116297766) (lf 3408231)) (node (lf 157231907782670) (lf 729161) (lf 132507057873101) (lf 100066027552796)) (node (lf 96218878664843) (lf 133605092909203) (lf 1117027414004367540) (lf 138554572243056))))) (node (node (node (node (lf 1138823) (lf 129205167055019) (lf 1089990970954113170) (lf 13872528070710125199448)) (node (lf 385039) (lf 63225610002451) (lf 12765561280206010400794) (lf 3211559)) (node (lf 963870386017198226) (lf 833265998702641304) (lf 128108608413863) (lf 3178857)) (node (lf 88521223381137) (lf 15638143177) (lf 139104396091597) (lf 126454307012636))) (node (node (lf 10134610055) (lf 11611234445) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 1204243) (lf 1482805) (lf 1810525) (lf 3522871)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 136905372803303) (lf 3539315)) (node (lf 56628003266567) (lf 128656552321162) (lf 62129722695729) (lf 131953610063926))) (node (node (lf 900812294652502150) (lf 97318524510375) (lf 999917878962176198) (lf 8658067569)) (node (lf 14161240211) (lf 1499191) (lf 14832738461) (lf 3440975)) (node (lf 120409073868947) (lf 139100906021021) (lf 1630362445917470794) (lf 3441023)) (node (lf 1035927981128999046) (lf 5033746447) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 13624500363) (lf 132503030849705) (lf 16711885015) (lf 3522833)) (node (lf 5838675991) (lf 1515577) (lf 1859683) (lf 3473755)) (node (lf 121508719730843) (lf 6912794631) (lf 1071985919098699946) (lf 100065759117336)) (node (lf 8560118009301034123400) (lf 12470404365078758055954) (lf 13724936103172250435636) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 1053937981860438154) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 95667176464522) (lf 102816619602099) (lf 122610379350227) (lf 3440943)) (node (lf 10330573011789929414664) (lf 1116994424494424216) (lf 1071984270166999206) (lf 3441003)) (node (lf 88521156264080) (lf 6107537483) (lf 1135039063399416012) (lf 136349911810076))) (node (node (lf 13355901063) (lf 15906250925) (lf 1761367) (lf 139104664527069)) (node (lf 5570224147) (lf 4094107701) (lf 12839352759550854397980) (lf 3506491)) (node (lf 6107144219) (lf 103366643761306) (lf 136904835915945) (lf 3375481)) (node (lf 96218610196615) (lf 7315497035) (lf 13577380161132188991536) (lf 1523770))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 1777753) (lf 3227907)) (node (lf 10182981059645284720658) (lf 1396146674501828630) (lf 1827035) (lf 3162451)) (node (lf 981886983818403986) (lf 1135011022429913260) (lf 131407546245323) (lf 100065222246416)) (node (lf 7046832169) (lf 598033) (lf 133605898215603) (lf 2064508))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 136903762043033) (lf 3391773)) (node (lf 3691175943) (lf 66524279136281) (lf 194621209395299) (lf 3244381)) (node (lf 8117288054694580748428) (lf 126458200129735) (lf 62129722712109) (lf 119856968712216)) (node (lf 32438747488267) (lf 133605092925651) (lf 139104664576213) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 6241820693) (lf 136904835801273)) (node (lf 3288473615) (lf 133602810945683) (lf 121510733373595) (lf 3162419)) (node (lf 101715631349911) (lf 33539064422427) (lf 1071983720075411622) (lf 3244397)) (node (lf 1482925) (lf 7181262859) (lf 16175194347) (lf 131953073193006))) (node (node (lf 40133852274697) (lf 8707709976289488486540) (lf 1540279456911474758) (lf 139104597410012)) (node (lf 10134659219) (lf 12148170901) (lf 16980353243) (lf 3547567)) (node (lf 6107127827) (lf 68723570860085) (lf 132506789159081) (lf 3187075)) (node (lf 127004935774343) (lf 14832738507) (lf 132507124990128) (lf 128655343566906))) (node (node (lf 10403029131) (lf 1071952929991475342) (lf 48934106505241) (lf 3350935)) (node (lf 117108525703317) (lf 101717107957911) (lf 14967087265) (lf 3408215)) (node (lf 51131384569883) (lf 1745097) (lf 131407411962027) (lf 119856431841296)) (node (lf 11342766217) (lf 63227757764691) (lf 1099011914909499570) (lf 131955757547606))) (node (node (lf 25839664226311) (lf 1080961228892078224) (lf 16711885001) (lf 3490079)) (node (lf 118207768879251) (lf 11511308765289616048152) (lf 16242262243) (lf 3309923)) (node (lf 8117414157133615890572) (lf 1646665) (lf 68727060930605) (lf 133051108442136)) (node (lf 10994520702001000833034) (lf 133604958691475) (lf 139104933028021) (lf 138554169589866)))) (node (node (node (lf 9597689991) (lf 7315267629) (lf 14295916693) (lf 136904768684216)) (node (lf 792713258540826760) (lf 133603213598867) (lf 999920078253867210) (lf 3408183)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 66527500755017) (lf 3482023)) (node (lf 56628003282983) (lf 120410282221707) (lf 16040943791) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 1360113478899417126) (lf 122610110882003) (lf 3129472)) (node (lf 10403111059) (lf 16443187381) (lf 139103053766813) (lf 3293509)) (node (lf 102814874558611) (lf 103916399665309) (lf 1117020816129196200) (lf 3416479)) (node (lf 127005875298439) (lf 15906480269) (lf 64329148424243) (lf 138550948364346))) (node (node (lf 11476787339) (lf 62125695688721) (lf 14564384981) (lf 3547567)) (node (lf 1237015) (lf 101167352135830) (lf 122060556402848) (lf 3539287)) (node (lf 88521223397525) (lf 5839069255) (lf 1071986469458690218) (lf 133050571571216)) (node (lf 15637815465) (lf 63228026216531) (lf 66528306159669) (lf 131956025983066))) (node (node (lf 3154239499) (lf 63225878454323) (lf 9150562459341049888920) (lf 3227941)) (node (lf 118209782145171) (lf 136901614297257) (lf 1612345848116068390) (lf 3424615)) (node (lf 19193348118) (lf 7047159881) (lf 132507057873069) (lf 102265050841116)) (node (lf 129204361732267) (lf 133605361344659) (lf 1135041812513849524) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 129204361715851) (lf 1744981) (lf 13872528070710125199416)) (node (lf 96216999387275) (lf 11289668611578937106450) (lf 1558296054712647706) (lf 3309863)) (node (lf 963870385950048390) (lf 1116994424628740264) (lf 131407143526567) (lf 3309929)) (node (lf 10805813401) (lf 15638012041) (lf 139104396091565) (lf 128653330300956))) (node (node (lf 11208351879) (lf 15906218155) (lf 14832803989) (lf 14020102025498824900668)) (node (lf 3422724115) (lf 3825639475) (lf 68725718605909) (lf 3211577)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 132506789404873) (lf 3277173)) (node (lf 56628540137479) (lf 128657491845258) (lf 8657969261) (lf 133053121708086))) (node (node (lf 1812062219) (lf 97318524510351) (lf 999917878962176150) (lf 8658034801)) (node (lf 14161436819) (lf 31339772698647) (lf 16980353181) (lf 3457359)) (node (lf 120409073868939) (lf 139100905971869) (lf 1630362445917470762) (lf 3473791)) (node (lf 1384489) (lf 183623408467982) (lf 134706483716307) (lf 1966192))) (node (node (lf 9887797121271134789642) (lf 132503030849681) (lf 14564384921) (lf 3178773)) (node (lf 47832447000599) (lf 31339772813337) (lf 63229100089443) (lf 3490139)) (node (lf 121508719763613) (lf 127008023060679) (lf 1941613) (lf 102264782405656)) (node (lf 1400875) (lf 12470512451469814947858) (lf 139104933028083) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 1053944578930204810) (lf 6241853525) (lf 136905641238745)) (node (lf 95667176464518) (lf 100617462112403) (lf 122610379350219) (lf 3457327)) (node (lf 10330573028832560988180) (lf 1531963) (lf 8781695141208057757862) (lf 3457387)) (node (lf 160532187676712) (lf 7181279307) (lf 1080994218401956012) (lf 138548935098396))) (node (node (lf 13356032135) (lf 12684992653) (lf 48934106587207) (lf 139104664527037)) (node (lf 3422773267) (lf 7852204085) (lf 12839492372788570325020) (lf 3522875)) (node (lf 50029725442067) (lf 846779546229620890) (lf 128108608430249) (lf 3424633)) (node (lf 127005338443943) (lf 761933) (lf 132507057856689) (lf 117660227125306))) (node (node (lf 5033385995) (lf 1071953480082866342) (lf 66526426882133) (lf 3260675)) (node (lf 86321931657363) (lf 1396146674501730326) (lf 1827031) (lf 3293523)) (node (lf 981886983818403978) (lf 1135011022027194524) (lf 131407546245291) (lf 102264245534736)) (node (lf 7046897705) (lf 925713) (lf 134156727894226) (lf 119861129461846))) (node (node (lf 918828891648401546) (lf 1080961229026328744) (lf 16711885013) (lf 3408159)) (node (lf 5838659591) (lf 66524279119897) (lf 133606435250403) (lf 3318163)) (node (lf 8117414157133615939732) (lf 117661167575174) (lf 68726792478797) (lf 126454038577176)) (node (lf 58827831894059) (lf 118211795902611) (lf 139104664576181) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 3020251149) (lf 14564368595) (lf 136905574121688)) (node (lf 10035244958226898321416) (lf 102816619585683) (lf 122610245066955) (lf 3277107)) (node (lf 119307817394327) (lf 32439015923739) (lf 1908841) (lf 3342701)) (node (lf 12081004712) (lf 58829979607051) (lf 16175194343) (lf 136351119769646))) (node (node (lf 84122371432583) (lf 1433647) (lf 1540279456911474710) (lf 139104597409980)) (node (lf 10403094675) (lf 16443154611) (lf 14832853149) (lf 3178821)) (node (lf 3959644171) (lf 68723570860077) (lf 136904835670185) (lf 3219847)) (node (lf 100617059360903) (lf 15906480331) (lf 132507124957360) (lf 131953878499386))) (node (node (lf 11476770955) (lf 1450033) (lf 66526426882073) (lf 3449251)) (node (lf 810733705035423890) (lf 101717107859607) (lf 14967054497) (lf 3424599)) (node (lf 10478020865789331144716) (lf 1745101) (lf 131407411765419) (lf 126453501706256)) (node (lf 15637749927) (lf 47834460741651) (lf 133605831098546) (lf 138552827412566))) (node (node (lf 3154255887) (lf 1466419) (lf 14564270233) (lf 3522847)) (node (lf 100615582834823) (lf 101717107974297) (lf 1892455) (lf 3342691)) (node (lf 1812127759) (lf 5973286983) (lf 13429788193594314162220) (lf 136349643374616)) (node (lf 10994736881380184383498) (lf 133605361377491) (lf 139104664330421) (lf 133057014022256)))) (node (node (node (lf 10134560903) (lf 7315365933) (lf 14832836821) (lf 2072701)) (node (lf 792721505079378060) (lf 837769598330101906) (lf 999920078253867162) (lf 3424567)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 66527500754985) (lf 3391859)) (node (lf 56628540153895) (lf 129206375243915) (lf 16040911023) (lf 119858981978166))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 119311441748167) (lf 1958111)) (node (lf 12013723795) (lf 12685058197) (lf 16980353237) (lf 3342661)) (node (lf 120407060603027) (lf 139100906021045) (lf 1117024664621220008) (lf 3359103)) (node (lf 819750800968704134) (lf 1062970472097464460) (lf 1666395641519816786) (lf 1753174))) (node (node (lf 13624270987) (lf 97318524526737) (lf 136903762043093) (lf 3383707)) (node (lf 1677910035) (lf 828762948696850582) (lf 14899970208) (lf 3359067)) (node (lf 103914654638235) (lf 6912811079) (lf 8781713157805590528170) (lf 136349106503696)) (node (lf 12416524425) (lf 50033618214931) (lf 68727329415253) (lf 133055537627226))) (node (node (lf 122891) (lf 63225475784723) (lf 1794139) (lf 3260709)) (node (lf 118209782145159) (lf 136901614297241) (lf 1612345298024710182) (lf 3457383)) (node (lf 19193348110) (lf 14564270279) (lf 139104127639757) (lf 1277980)) (node (lf 102815948431499) (lf 981902380739747986) (lf 1135043461982617780) (lf 102815948431499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e423ffc3f70889 0x1be2400c75104ba 0x1cc434646f98e82 0x201609d817c9007) (w 0x142a397c7310e5d 0x11ac1ac480789de 0x202628c860488d7 0x197e32f873f0c79)) (q (w 0x1cb2405c7410e7d 0x1bbc34046f98df2 0x20361a8818f0d7a 0x13fc407c6590dfd) (w 0xb8c0e982dc9023 0x202e405872c9027 0x205e40488158c7a 0x1c6a40cc1d70a7d))) (q (q (w 0x19da39fc73f0e82 0x81412a46778cba 0x20760d1823c9037 0x207e07b81b705c1) (w 0xca2410c1290659 0x1d2431e48238532 0x209e33a865b104b 0x20a6347871d0ce5)) (q (w 0x5fa415c0f90891 0x7bc11f482d8276 0x20c614e800a905f 0xa2433c87350d29) (w 0xaf42ff4289831e 0x94402f85608d2b 0x20ce0fe82610afa 0xa7a41ac82902fd)))) (q (q (q (w 0x89c31b48378562 0x1a3412048398446 0x1f0425a87cc9077 0x20fe2bc85b0907b) (w 0x1ae2420c4cd09bd 0x12b41a886ed0e56 0x1bb60dc850c895b 0x1eb2421c5790ab5)) (q (w 0x1b1a422c7cd068a 0x211e3a386c78e3a 0x1a44364c6f10d91 0x195e32b869e8d23) (w 0x212609e81410015 0x1ab236fc7410dbd 0x1cf435446ad8cb6 0x1b9a425c66f0d53))) (q (q (w 0x1d1431e46ad8d5a 0x130c25f83588e8b 0x11ae230846a909b 0x1a3a427c4b51081) (w 0x240a648518cb2 0x1d0434d414d829e 0x1a6e13b831a829f 0x19d4167865b0d45)) (q (w 0x1b5e39886d690a7 0x215e21c88558ce2 0x1b4e39687410da5 0x1d1a3a0c6570ce1) (w 0x216631e868f0e3a 0x1974349485b8482 0x217636e82410d27 0x94242fc6d70d89))))) (q (q (q (q (w 0x6e4171486183f6 0x219625d835890c7 0x19d2433c73d0e75 0x75c0cb465b8cb6) (w 0x1a9c39b867a90d3 0xbfc16e486b831e 0x21be35b835090db 0x19560c786550d05)) (q (w 0x186a341c05b04a9 0x133c32048718bce 0x18742f5886890e7 0x18419448698c36) (w 0xfe422348758656 0x21e6102824e90ef 0x174243dc2050ac1 0x13bc2ae487d8bce))) (q (q (w 0x220639e86e090ff 0x13bc2eb48838daa 0x221e32187ca910b 0x1f2a444c5e70c2d) (w 0x1b1c339488b8c8e 0x223e40786d8911b 0x60234fc8030d3d 0x1a3e34786590ce6)) (q (w 0x1b12401c8570301 0x167c28946c58e62 0x6e412a48918372 0x1fa41ee87d89127) (w 0x1f041ee87c8912b 0x226628c84fc912f 0x18fc10186830659 0x226e15a80da8d07)))) (q (q (q (w 0x16c2347c68f0481 0xfbc223489d8b12 0x1bc43a443ef88c2 0x60233ac6750e93) (w 0xe142db489f904e 0x88c11885609143 0xce40f7831c9147 0xc2c0c98308914b)) (q (w 0xc2e39887208613 0x9b2390c1e10b6d 0x74c0e0426d83b2 0x1a7639e869c8383) (w 0x9dc19448a78e3e 0x22ae396860c9153 0x22b615882b90655 0x192234fc69f0485))) (q (q (w 0xc33c88af8e6a 0x7a40f888b1831e 0x22d639e871e9167 0x1bea45bc1ef0485) (w 0xa37dc71f0e7a 0x170a324c64b0c92 0x884107464b8bb6 0x1a2e39e868a8e3f)) (q (w 0x1e5e3dd81ef0f2d 0x18a232ec65d0d5d 0x196435046af8bb6 0x18403185648cb3) (w 0x17402f85648d43 0x22ae28c88aa9173 0x18d245dc5790ab9 0x15e431a48bd8bb2)))))) (q (q (q (q (q (w 0x12e625c8864917f 0x22f2432c4210bf5 0xcb245ec5bf0ace 0x51424f48c18926) (w 0x231638e870e9187 0xb0431a46ab8d56 0x8a412848c78c76 0x196437f48c98446)) (q (w 0x232e141831a8cb3 0xc72466c1ef0a91 0x1c2a355c5490d56 0x106c20048cf8e7a) (w 0x234e32e831891a3 0x1c2a46ac5270b61 0x68c165468b8d16 0x235e12b85b68e17))) (q (q (w 0x1b3246cc4250c75 0x15a431546cd8e6a 0x237617687ca91b7 0x136a46fc63b0f99) (w 0x1f1a470c4170832 0xfdc25148e3879e 0x1cc639886fc91cb 0x1272473c4b306b1)) (q (w 0xce43bf48e98966 0x23b620f835891d7 0x17642ed86170f95 0x23c61e7875091df) (w 0x77429e48f38f8e 0xd6247ac5b10b6a 0xd2a47bc45d08c6 0x11d41ac48f98452)))) (q (q (q (w 0x1a7634e86e091f7 0x136a47ec1910619 0x15843e248ff91ee 0x1be637c84fa9203) (w 0x17f2481c41906b1 0x241630b861d057a 0x1822483c4b111cd 0x644138490988ae)) (q (w 0x1cc441d427184e6 0x1f12139c1a309f6 0x242e3e1883b89ce 0xb3a45ec8bd0a89) (w 0xc1232cc4fd0cb2 0x78429d490d8562 0x1522487c6170c36 0x214411f4911918a))) (q (q (w 0xb740e981c29227 0x1ada48bc2e3122b 0x1ade1a88003115e 0x22be2cf859d09e1) (w 0x18c448cc2c10bfd 0x1d541e787dc9237 0x247e14c82e2923b 0x18d2490c2990661)) (q (w 0x1041ac49238842 0x249e1bf836e924b 0x20aa494c3f7088d 0x10942e7446b88d6) (w 0x24ae25a86389057 0x24b629b84690c2d 0x24be30b81e10c35 0x2a43fc59b10fd))))) (q (q (q (q (w 0x24ce07e893181fe 0x24d625183b5093d 0x24de06183230291 0x175a49cc0e502f9) (w 0xa3c16e493b8532 0x24fe39e866e927b 0x202e31e880b0c11 0x22043a149418bb6)) (q (w 0x251631e84831287 0xa0c243869d0599 0xe4c35b469d87ba 0x13bc2e74947871a) (w 0x252e23284469293 0x127c24e80630749 0xb343a08180929b 0xadc2e585fa8e83))) (q (q (w 0x25461dd8590929f 0x254e2a583170b89 0x16da4aac5690a89 0x24fc37049578a4a) (w 0x4ec2448805127f 0xf7c1e986b692b3 0x11dc238835887a7 0x23ee23788fa92b7)) (q (w 0x25761c8812d0911 0x16dc2d8822d12a1 0x1c3c38e86e492bf 0xe442a584830e1f) (w 0x2c0fd819692c3 0xadc160832883f7 0x2596095817c92c7 0x28c04f801d0089)))) (q (q (q (w 0x18f433a817e808b 0x17424b3c0850ceb 0x133c1ff49698532 0x25b6413817c92d7) (w 0x1e444f496f825a 0x25ce17282cc92e3 0x25d621b88550301 0x3c442bc85702f9)) (q (w 0x25e6104892092ef 0x6cc4bdc5290a19 0x25fe0e881c292fb 0x1cf44c0c7430c79) (w 0x260e313873b8e76 0x1b6a4c2c073113d 0x10e43a4c63d0e92 0x20124c4c361130f))) (q (q (w 0x89c105498b904e 0x263e39d8624931b 0x26460d882fb05c1 0x261a35fc6bf06a1) (w 0x6d44bd499381e2 0x1b6a0dac1970b26 0x62c27046db8de2 0x2656004820a92f7)) (q (w 0xc7c4cbc65d0e95 0x1ad435249998c7a 0x18f4166874b0d4b 0x111401684469337) (w 0x267e19c831a933b 0x1c7621c871d0db1 0x136a4d0c0390139 0xdc422249a3889a))))))) (q (q (q (q (q (q (w 0x119426d49a5933a 0x26a601581c2934f 0x18f24d5c2db05ba 0x1c7437f47478e8e) (w 0xb740c989a88dff 0x1c7634a85ff05b6 0x5f24d4c4cd0939 0xeec26d49ad81e2)) (q (w 0x183640a860c935f 0x13e239fc73f0c79 0x76417049b18a32 0x26d63a484349367) (w 0xb8a4dbc0c105b9 0x19024dcc515005a 0x74c30e49bb8b36 0x26fe296850d137b))) (q (q (w 0x17424e0c1b30a19 0xd424e1c5eb0522 0x3c416646b98d72 0x1434017836e938b) (w 0x14524e4c50b138f 0xc7240cc50b1032 0xb0419549cb8276 0x273e190829e939b)) (q (w 0x18d24e8c5250c2d 0xe2c2b049d38bce 0x11944d249d583ce 0xc7e09d831e93af) (w 0x23a24ebc4cf13ad 0x75c29d48e98736 0x17ac14885d293b3 0x277627284f893b7)))) (q (q (q (w 0xd424efc13b0911 0x13942e746bd8d7a 0x175c15b85fe93c3 0x165432049e38b9e) (w 0x279e11085b493cb 0x1b9a4f4c4cd0c81 0x51c25146e78de2 0x265e4cb863c8de3)) (q (w 0x23d24f3c9e70ac1 0x11744d249eb8b2a 0x156c03283a293db 0x265c18d49ef8aba) (w 0x1b1636286fc93e3 0x17b437ec4bf0c69 0x18f44a1848693e7 0x27d642686349287))) (q (q (w 0x27de19082230415 0x18124fcc4cd09b5 0x14942d849fb8a2e 0x1b84096848693fb) (w 0x1b8631e87430e7a 0x18f23a1c3611369 0x1e40bf4847908e 0xb7401582da936b)) (q (w 0x226e05c889a93ff 0x246a472c4d111c9 0x133c4d3491b884a 0x20263238808934f) (w 0x26421f7c0f507dd 0x1664419499181ee 0x280626084da9067 0xa328c6510005))))) (q (q (q (q (w 0x193400146538ca6 0xe32780028c9b 0x63a00dc6610035 0x19ec0c7464f8cf2) (w 0x19e633e818e8cc3 0x63a33dc67f031d 0x1aec1a8418f8d02 0x18f63a5863c86a3)) (q (w 0x1992336c73d0cd9 0x1ad433446658d6a 0x6e35a801a8cd3 0x198233ec7350de5) (w 0x1cac32646618e6e 0x19e639586788c9b 0xa33fc72b0d71 0x1c6433d40038e32))) (q (q (w 0xd4638c83508cf7 0x1942340c6ef0d9d 0x1bbc35e46518dde 0x194e35986528d6b) (w 0x13e2359c41b129d 0x113c35a46b9911e 0x5dc1e346bb88a6 0x1b5c363848b0876)) (q (w 0x26043a287471102 0x1b3e2f581968d7b 0x20da377c131133d 0x840e146f385aa) (w 0x1cae25284de8e33 0x4ec39ac3910915 0x1cf644089808e6f 0x16d23a5c3911289)))) (q (q (q (w 0x31c2e8488f8776 0x184106494587fe 0x1c0608916929f 0xcac111820c933f) (w 0x240628a038662 0x281e49f817e940b 0xb8234cc6510d31 0x1b4c21b4a098332)) (q (w 0x4ac18d46d38c12 0x28361b084349417 0x602507c0e5086d 0x217c1e34a1180f2) (w 0x284e09689ac90bf 0x20aa50ac58511e9 0x106c2eb482b8832 0x22340bf4a178ba2))) (q (q (w 0x165c3204a19878e 0x16dc11685909437 0x8c42c74a1d8b62 0x1bf637e8a1f8c72) (w 0x2742510c35b1031 0xd7435b4a238bd2 0x1cf44ae4a2586c6 0x28a6255895c944f)) (q (w 0x138a4f0c3d113c1 0x3041ff4a2b8312 0x28be0c484de945b 0x194c3684a31898a) (w 0x28d61e885d29467 0x28de38886770301 0x20c03f835d07a5 0x28e60c084370872)))))) (q (q (q (q (q (w 0x5fa51dc2ed1015 0x4b449c4a3d80e6 0x290639e8488947f 0xb6a521c52512bd) (w 0xf4424f4a4583a2 0x12cc4d34a478252 0x292e1b5844a9493 0x28e2526c46f1445)) (q (w 0xf8c4a34a3981ca 0x293e441843687c7 0x1b82369c0e70da5 0x1b9c38046e187ba) (w 0xe441b084f90906 0x1bbc2de848694a3 0x21540bd45bd8c52 0x294e1a286388ddf))) (q (q (w 0x159452ac2270b25 0x2966440848a94af 0x1b4a52dc0270015 0xd744a342ed85da) (w 0x115c07289748da7 0x297603c867492eb 0x133c26d4a5f825a 0x151446286d894c3)) (q (w 0xe441b084e7086a 0xae40cb4a6387ba 0x287e50f863494cb 0x4c42de4a678be6) (w 0xd8427c45bd8956 0x4b4255848694d3 0x267e063899e94d7 0x17ea536c2c10c75)))) (q (q (q (w 0x9dc1954a6f8582 0xc2c3714a718252 0x29d6014844a94e7 0x29be31a8a6f0c75) (w 0x16c253bc3b50ab5 0x8a431d4a798a52 0x195438b4a7b8b6a 0x248e20f89228e2f)) (q (w 0x15a43124a7d94de 0x1114060840294ff 0xadc1954a818892 0x2a161c085b09507) (w 0x278a403c59b100d 0x13bc2ad4a8789de 0x173a545c59b1513 0x1742546c5ed07da))) (q (q (w 0x6cc1704a8f8bde 0x2a4e1db83a49523 0x2a562bd839b0ab5 0x292a41fc595107d) (w 0xd6c2244a4b81fe 0x2a661b38444952f 0x29fa54dc4d10c81 0xe842504a9d8bb6)) (q (w 0xe042864a9f828e 0xf0c21c4aa18a2a 0x2a961da89ee9547 0x1122553c4ef1512) (w 0xacc1504aa986d6 0x2ab6198832d1557 0x20fa542ca850889 0x15e45428aaf870a))))) (q (q (q (q (w 0x171c31b4a858b2a 0x2ace0a0832c9563 0x2ac44f74ab58412 0x128406284009563) (w 0x12cc1cd88e9156f 0x1cda55cc4cd06ae 0x4a434d4abb87ba 0x281234dc49f0ba6)) (q (w 0xcb2502c401018e 0x133c26f4abd8402 0xd541b38a80957f 0x2b0e26784e09583) (w 0x29ba562c38b0941 0xe942504ac78b0a 0x100400480c51593 0x17644054acb929a))) (q (q (w 0x2b3e23184da959b 0x20fc4f7852709e5 0xb6a568c5790b2a 0x2d406d4ad38532) (w 0x295205ac125024e 0x29562ad85650776 0x6fa56ac3690891 0x161431a4ad7805e)) (q (w 0xf441c588bc95b3 0x142a45ec49f0942 0xa8a56bc50d15ae 0x2b6e17182e10562) (w 0x1122521c5971485 0x16c256ec36708d2 0x3ac21d4adf8af6 0x14c41ac4ae187c2)))) (q (q (q (w 0x11a422f835895c7 0x142c1bf89c888bf 0x11ec239835895cb 0x2b9e212890488f7) (w 0x2412574c52513a2 0x2692575c3550a62 0x2adc24e4aed9206 0x1604451863a956f)) (q (w 0x4fe09f849e95df 0xac0e982d7037d 0x1862578c4490a22 0x1872579c5f505f2) (w 0x18ea57ac36715e2 0x18e257bc5810686 0xa8257cc5f5067e 0x2bee194832d0186))) (q (q (w 0x16fa57ec59b09e5 0x16da57fc7450616 0xa5c1714b0183b2 0x2c1617c861a9607) (w 0x2c1e19e828d0655 0x25b2584c2c10bf9 0xd2431d4b0b8252 0xbf430e4b0d8b02)) (q (w 0x1872588c52d161f 0x165429985b303b2 0xf2c4a34b138af2 0x2c5e25284da962b) (w 0x2a0258cc3b5134d 0xf641f14b1b899e 0xf8e016892687b3 0x1d2458ec3dd1419)))))))) (q (q (q (q (q (q (q (w 0x2c861858744963f 0xca2591c5eb1609 0x16e2592c2990402 0x2ca62c48b2784d2) (w 0x5f2595c2310c71 0xedc24e4b2d81c6 0xa641954b2f8776 0x17ac14985d29663)) (q (w 0x139440784f89667 0x161c31b4b358db2 0x25164a285ce966f 0x190259cc2991355) (w 0xce42de4b3b8b42 0x2cf627384f88b7b 0x2cfe1aa85f3121d 0x2732533ca6706b1))) (q (q (w 0x15fc5374b41856e 0x67c27d4b4386b2 0x3c40c0419f8a3e 0x2d1e1da88ec968b) (w 0x20125a4c5d91289 0x3f42234b4b8cee 0x17a42e74b4d87f6 0x2abc4918358969f)) (q (w 0x3c440249238af2 0x2d4e14e833096a3 0xa1a481c3b51205 0x7cc2a542878d2e) (w 0x4fe1fe813e8d2f 0x1c8a5aac4170805 0xd5c5634b578db6 0x14b4181861c958f)))) (q (q (q (w 0x2d6e1ab858e96b3 0x10d25aec3dd086d 0x20c41954b5f87ba 0x22ae32f88aa96c3) (w 0x2d8e24188830875 0x2d0a356c6ad0639 0x18b44a24b43909a 0x2d9e2fa861a96cb)) (q (w 0x138426f84751099 0x2dae2bf863496d3 0x28a25b6c0e30e81 0x2572514c12d140e) (w 0x18d2503c12d140e 0x2dbe2c285b10c1e 0x17f25b8c22d0c6d 0x13b427c4b738842))) (q (q (w 0x2dde1dc806e96eb 0x20625bcc131090d 0x80c1964b7b89de 0x2dfe233844896fb) (w 0xcc25c0c3cf0e99 0x1840054b83840a 0x2e1e2778564970b 0x194a5c4c3390c55)) (q (w 0x19425c5c133026e 0xd625c6c1350272 0x136c5c7c4c50982 0xcb415983309723) (w 0x108420b85ce9727 0x2e5e0448252972b 0x2e525ccc2050659 0x105c1ff4b9b89de))))) (q (q (q (q (w 0x2e7e1598638973b 0x952473c41f11cd 0x200a38fc2530e3e 0x2b7c47d4ba181ca) (w 0x2e960d7850c9747 0x2c72516c4171459 0xe8a42fc36110be 0x2e9e2b2855d076e)) (q (w 0x5d25d4c29d0655 0x18ea05bc171016e 0x7125d5c229045a 0x13bc52b4bad83ae) (w 0xe141ac4a579512 0xa4c2f585d09513 0x27864f08954975f 0xca25d8c1af049d))) (q (q (w 0x16d25d9c32d0186 0x2e043d24bb58452 0x2ede096817e9703 0x127a5dcc19904a9) (w 0x66428a4bbb8972 0x2b9e5738616977b 0xa8237dc6fb0b7d 0x229c1674bbf856e)) (q (w 0x18742ec82e50b7e 0x9842da48a78c2e 0xd6420f849e9783 0x2f16159834e9787) (w 0xb641984bc78452 0x2d565aa84489793 0xa7a5e5c0bf0015 0x2f362eb85cf056e)))) (q (q (q (w 0x111c5e7c37f06e1 0xfdc2eb4bd18896 0x173c15b85d697a7 0xa7c2eb4bd587ee) (w 0x2ab25ebc3f717aa 0x24d45e14bd98406 0x2f6e0dc82e09787 0x142c28a81d7037d)) (q (w 0x2f761dd8592837f 0x26362b2898d0ab5 0xd62345c68b0a91 0x6744584bdf86ce) (w 0x9743a7419d834a 0x2f8e14185c297c3 0x8f25f2c8b50b85 0xadc31b423d8d26))) (q (q (w 0xe141c0844897cf 0x24bc15c830497d3 0x18c45844beb8c36 0x111c0148bce9613) (w 0xeec2b14bcf8896 0x164a5f6c39b0942 0x113454b4bef8462 0x9c0148514952f)) (q (w 0x111c1b38bc297e3 0x10642004bc38896 0x9e419a831897e7 0x2fde2c5863a97eb) (w 0x4be09780c902b1 0x25a25fcc4e70b81 0x14c42d84bfb8bce 0x20dc544861897fb)))))) (q (q (q (q (q (w 0xacc4e785629513 0x15fc31a8637076a 0x12441908562939f 0x23025ffc6350c6e) (w 0x18fc25048c18c66 0x125c3204c018aca 0xc8c600454d8a9a 0x18e2460c8c10c72)) (q (w 0x153c1908641091a 0x20dc5ff854d1182 0x117c1c289450c32 0x173c06389cf06b2) (w 0x12365ca85e70ba2 0x65c2c083430c6d 0x186c49788370562 0x17442e780c7091a))) (q (q (w 0xedc2b2448d8bce 0xf3c3a7454f8aba 0x190421e89449183 0x2e542e785570736) (w 0x10f426689448aaf 0x173c5ca8641139f 0x300625984a097ff 0xe141ac8465128a)) (q (w 0xdb40184c03972a 0xc623c8465020a 0x300a082c8590485 0xc9c2ab8bff0c7e) (w 0x64c14f8b9506b2 0x173c06383850a76 0x21444f436d8ba2 0x21660d1885a8aaf)))) (q (q (q (w 0x2fb45ffc4651289 0xe141ac854f0c7e 0x2e545ff4bed972a 0x30161b08ba09807) (w 0x1b5c3df80f1086d 0x1d92603c17f0ce2 0x301c3ce87a1180a 0x11e4018c03100e6)) (q (w 0xfdc2498a9f0016 0xa7c22683d11806 0x17442e780c70326 0x2fb4094854f0c7e) (w 0x14ec4ec81e306da 0xdb61c28b9506b2 0x2fb6266839b1801 0x160c0cb81df0061))) (q (q (w 0x4a4193800b0ac6 0x239c1cd8bed153e 0x19042ce81c111f6 0xf4423a84cd08f2) (w 0x186441b82b1089a 0xfdc2e880c706da 0x1c2c3c840318b9e 0x2e540188bfe8383)) (q (w 0x173c4e789ba8063 0x1862018c031172a 0x14dc450836d83b2 0x2ebc100819706b2) (w 0x2a5424b8a890aca 0x27942ca843d128a 0x173c0638b950062 0x15f42ae40318ba2))))) (q (q (q (q (w 0x18c1d1439b8b2a 0x8c42b2843d865a 0x153c1ac83f10aba 0x24bc15881970402) (w 0x1744063861b106e 0x1d0224bc5cf0062 0x15344a2458381e2 0xfdc21e454d8b9e)) (q (w 0x8c424b83550a9a 0x8042a785650aba 0x186c1588197106e 0x173c0638031125e) (w 0x58426544978ba2 0xcb42a6c4db09c2 0x269a385c8370462 0x1c2c11a83410996))) (q (q (w 0xfdc1aa8353091a 0x8041cd859b121e 0x186c1588197106e 0x17442e780c7125e) (w 0x1c2e24b863f0062 0x8b4114843d0ac5 0x1641d1443d8402 0x10f438582330ac6)) (q (w 0x166c487835307ee 0x20dc100839b092e 0x24bc30d82b1032e 0xc42e885cf018e) (w 0x1f9c1b083c6887b 0x1d0624884da8e17 0x8c4196849309b5 0x10f44a287410ac6)))) (q (q (q (w 0x18fc2cd890f06aa 0x65c100839b092e 0x186c49788370562 0x17442e780c70062) (w 0x15745f7832c8063 0x234c31e443d8a9e 0x7d43288688892f 0x9342cf81c483eb)) (q (w 0x16c52d474184a2 0xcb45d98251049e 0x18dc21285fa91a7 0x7e40cb49cf8c76) (w 0x6dc07b82e294b7 0x2a562cc8bc09513 0x2fb62e88a170d29 0x1f025f7c599049d))) (q (q (w 0x89c2da4bff8722 0xcc4111832a9803 0xac416983069807 0x2a841b74c0583a6) (w 0x30262778514980f 0x302e3e183610f7d 0xca2606c4ef0a19 0x74c1274c0f8572)) (q (w 0xd0c57d4c1183b2 0x305620c83fe9827 0x163a46cc8d90bf5 0x18dc10683bb0b32) (w 0x18d260bc8390c72 0x7f438f4b2b9656 0x161c54a4c1984aa 0x30762c0855c9837))))))) (q (q (q (q (q (q (w 0xcb260fc59d03fa 0x303a610c1f91192 0x74c1264c0f8562 0x23642fc4c2383b2) (w 0x236645785d08bf3 0x173a612c5971141 0x1382613c4470c26 0x308c3a04c2991ee)) (q (w 0x128c49a83a49847 0x30b649783049857 0x2e9a617c1b705c5 0x166c2894c318b3a) (w 0x22b4150832a9867 0x16542cb84f0986b 0x30e62f38636986f 0xf4a61dc4e70f41))) (q (q (w 0x163a61ec393071a 0x8146184c3f8776 0x206e2ce881a9863 0x132a51ac5d91469) (w 0x174a620c35306aa 0x18e2621cba9018a 0xaf461fc637187e 0x311e2498c14988b)) (q (w 0x4024b5c4cd12d5 0x94a624c447133a 0x2e5a625cbf10376 0x2241264c4d835a) (w 0x940158252989f 0x2f2c629c63f18a3 0xe6a62ac2e105b6 0xe144ec4c5783fa)))) (q (q (q (w 0x187262cc6190c36 0x17f4210835513b2 0x1841954c5b98b2 0x317615b82c112c6) (w 0x18fc113822d049d 0x94c02e820e98bf 0x74c0c88c1118c3 0x14642d64c6383b2)) (q (w 0x2dfe2678b7e98cb 0x29b62bc8a6d117d 0x16e246ac59711a9 0x165c2d94c678a62) (w 0x13344a64c698a4a 0x228e1c588a298d7 0x14f2636c0630291 0x31be2da85b90b2e))) (q (q (w 0x16da638c5330b6d 0x18da639c4db0c7e 0xe442444c758af2 0x1b1636284f898ef) (w 0xdc237dc6fb09f1 0x31e62018a81000e 0x151a63dc3470c71 0xdfc4034c7d83de)) (q (w 0x14b42864c7f870a 0x14340ee82529903 0x2f0e2688bc29907 0x32161b7800707fd) (w 0xa7a176c45705d9 0x149c1ac4c8785c2 0x129431d4c898af6 0x323629583589917))))) (q (q (q (q (w 0x204627388110e8d 0x29025b1c3dd16c5 0x115c3b34c8f8262 0x115c3b24c918f76) (w 0xf745bc4c938f52 0x325e57384da992b 0x1fd264cc83d09b5 0xadc16d4c9b8722)) (q (w 0x224e2cf8892993b 0x327e22283811349 0xa8a650c05d049d 0x328e17082db017e) (w 0x94a652c59d0c81 0xef40374ca19942 0x5bc0ba863b00aa 0x32a64ad84e0994f))) (q (q (w 0xf745ae8b570b89 0x7740eb825296af 0x11141c0861c9957 0x32be0d78196995b) (w 0xcac19682031795 0x32ce2cf86409963 0x210265ac05900e1 0x13146544cb7896e)) (q (w 0x32e64138bb69953 0x28b2473c46311cd 0x109458444418882 0x2c2602c8b76945b) (w 0x21ea3ffc4d10ffd 0x165c4fe487b8b3a 0x1abe32186ae93fb 0x2ec246dc64511b5)))) (q (q (q (w 0x3fc6174b778b3e 0x30be2348cac9763 0x205a5d1c5951745 0x190c4a048178c8e) (w 0x2b7e2ca8ade9283 0x23a656c5990c81 0x23a2046c08d000a 0xa74621408f899a)) (q (w 0x2a763238a9c91d3 0x2f6252bc59b14ad 0x166c5534bd98012 0x2b461a98ad0954f) (w 0x163a5bdc59b16f5 0x17fc2e84c43844e 0x9453a4cbb942e 0x32f60db8ada94eb))) (q (q (w 0x52600280070291 0x271a65fc2670b6d 0x13ea4e3c80709de 0x14145d64cc189ce) (w 0x89c1074505805e 0x1642661c24f1942 0xd8427e459186a6 0x331e0cc8252998b)) (q (w 0x332615180070385 0x1122665c3610fd9 0x330c2da4ccd86e2 0x941704ccf98ae) (w 0x16462c8853c99a3 0x7ea669c1b918b1 0x14fa0fdc2910536 0x224266ac50d1542)))))) (q (q (q (q (q (w 0x1d5a66bc51706b6 0x1a9c1794cd9879e 0x89404f42f38cc2 0x19410546a784a2) (w 0x362105c55d0ab6 0x153c2c94cdb8852 0x325441e4cdd8aba 0x301c28a4c95894a)) (q (w 0xe2c1c88900980f 0x337e1c8854a9203 0x28762d883bd1439 0x32b2670c5870b69) (w 0x13342504ce3899e 0x339e1de807099cb 0xcaa674c2d30651 0x253c1954ceb817a))) (q (q (w 0x33b6178880c929f 0x2fb2677c5950b69 0x161c31d4cf18532 0x32ec0d984f099e7) (w 0x286a67ac29915a6 0x14d42db4cf7899e 0x161c2fc8b3699f3 0x2cde25a863a8bf3)) (q (w 0x2b4a67dc4c511ed 0x93259ccb3903a2 0xf3c3ae4ce999d2 0x65a67fc7f719fb) (w 0x106c2fe4d01851a 0x341647d84da9a07 0x52a683ccb309e1 0x34265d9832d00c6)))) (q (q (q (w 0x1e72685c0e516b9 0x139c4d84c939926 0x343e2e58c489a1b 0x1e8a688c5190c0d) (w 0x344e2b3856910f6 0x173a68ac0c50bad 0xfdc4ce4d1787ee 0x346e36d843a9a33)) (q (w 0x942378c3a10de1 0x158a68ec59904ce 0xcc257ec56115fa 0xac16e4d1f817a) (w 0xb72690c29915a6 0x348e01581b11a02 0x23b2622c1951889 0x23b6223844b06fe))) (q (q (w 0xffa692c3c90d7d 0x2d6c2fd4d278926 0x34225adcc3f139e 0x9c6684d29892a) (w 0xa6414685fc99a3 0x34b60db82549a57 0x1592697c0bd05b9 0x167445c4d318b3a)) (q (w 0x22d42e04d339036 0x2d6c11689ce9a6b 0x34e6116855c9a6f 0xf745284d3b99ba) (w 0x16462c885b694a3 0xb7269ec38b0945 0x6e416d4d3f81fa 0xb840d98d009a83))))) (q (q (q (q (w 0x6cc6034d4385ba 0x190c39d86ae9a8b 0x121c51a86288e77 0x209432f86e70e72) (w 0x28d629485b68c53 0x351e30c8b730c39 0x65a6a4c2830599 0x65a6a5cc0f1822)) (q (w 0xcaa6a6c2f905fa 0x27344b44d4f867e 0x209436483c6939b 0x18403288e49aa3) (w 0xbec0d582e09aa7 0x355e0fc8bb29aab 0x20b46acc12b0f05 0x1a2c4174d5b82fe))) (q (q (w 0xc2c338468b83de 0x179c30c4d5d8b82 0x1aae0f786aa9abf 0x35626b0c4e70fb1) (w 0xe444ac4d598276 0x22ee2ca88ba92b3 0x1dae07880e30ed5 0x1df232cc1a30cb1)) (q (w 0x3943d74d63825a 0x3943ce4d658ece 0x20b23b5c76b0eca 0x1a3a3cec23f1052) (w 0x1dc3ce4d678346 0x8f611e863c8f3b 0x127a3cec1ef0f39 0x13441fb893511da)))) (q (q (q (w 0x35a61d786b691db 0x35ae1c083850ffd 0x20ac3ff8503193d 0x23946b58359168e) (w 0xfdc268849f126a 0x2d1e32287468a07 0xd846b6c085078d 0x35c607882ce9adf)) (q (w 0x9526b9c12b1659 0x80460e4d7583a2 0x35de1de8592983b 0xb0462e8ceb0015) (w 0xaf416d82dd0056 0x2143474d79856e 0x35ee04281808d1f 0x2140bf4d7d81ba))) (q (q (w 0x1f603e86509aff 0x1f1a5f1c3dd17c5 0x76413748019002 0x360e2b48c7c9b03) (w 0x9ba6c2c009053d 0x361e04f809b03b6 0x111a6c4c2990ba5 0x15541064d8b817e)) (q (w 0x65447e4d8d915e 0x1ab6356848891fb 0x5fa6c7c1ad04a5 0x20543034d9180ee) (w 0x364e10288d2902b 0xb826cac99f07fd 0x19526cbc1bd01ee 0x2a32ac2eb05d2))))))))) (q (q (q (q (q (q (q (q (w 0x2a841ac413d827a 0x366e0d184fa9b33 0x151a6cec20704a1 0x2fc46034d9f918a) (w 0x265e4cb831c9b43 0x18626d1c1370c91 0x11e430d4da58a4a 0x32060d78c809b4f)) (q (w 0x16d26d4c0dd113d 0x367c5a34c899912 0x9840cb4b478ad2 0x2f026d6c2651b57) (w 0x11e42714bc18afa 0x175c50b83fe9b5f 0x18ac2a184889b63 0x36ce0cc824c8c57))) (q (q (w 0x19226dac5270b6d 0x146440a4db781da 0x36e64ad84e2902b 0x2eb26ddc93f12b9) (w 0x33e41ac4bad804e 0x131c0c384de99f3 0x36fe2c288fa9b7b 0x138a2f2c40d0bc9)) (q (w 0x10540664dc18316 0x10560c384e2819b 0x16da6e1c4cd093d 0x179c31c4dc58a62) (w 0x372614189f09b8f 0x6026e5c6471a21 0xde42914dcd81da 0xd626e7c4fb09fe)))) (q (q (q (w 0x4ec18d4dd18776 0x90c0bb82d08637 0x368e0998da29ba7 0x6840cd8dd58c9e) (w 0xc645fa8dd3066e 0x197435286931332 0x3a46db4bf58c7a 0x125e0f784969b6f)) (q (w 0x13824b9c0dd12e5 0x137c2628dd391f6 0x37662bc8cee9baf 0x17962e085e50b89) (w 0x1f2394c72909d2 0x31c14f407d8102 0x13ac03e86f49bb7 0x1ca637b87289bbb))) (q (q (w 0x166c27785ed1b31 0x2c8659085c09b33 0x1a4c6efc0850485 0x60e41381829bc3) (w 0x14420bcc08502f1 0x8fa6f1cc3309ea 0x13bc60348299052 0x379e13385b49bcb)) (q (w 0x37a6110822d0ac1 0x16d42db858915c5 0x37ae0f7831895c7 0xb6c6508c511795) (w 0x2d1a6f6c1b917b6 0xadc62d4def89ce 0xae431b4c5998b2 0x328462a4c5b857a))))) (q (q (q (q (w 0x37c627385c498ab 0x186a6f9c0f30015 0x2bcc2fa853b070a 0x17d41598c3e95e7) (w 0x7844e04df5832a 0x37de0ee883e9383 0x20fa6fcc291151d 0x15fc6cc4dfb8a52)) (q (w 0x1c5e38b85769b33 0x152a6fec58713f9 0x373a6ffc981119e 0xae416d4dcf8e12) (w 0x133450d4e018566 0x3816042882c9c07 0x2332703c53506b1 0x2b4442648cd8722))) (q (q (w 0x382e0d58ca29c13 0x1caa706c86509b5 0x212c416472b8316 0x7bc09d8085063a) (w 0x3846263863a9c1f 0x137a709c3c10a91 0xbec0934e158316 0xa2e34c828a9c2f)) (q (w 0x1e6a34cc0791689 0xd040cb4e19968a 0xf742e14e1b867a 0x387e0db8c549c3b) (w 0xd3a559c2031565 0x388619583310446 0x2d12711c98504a5 0x89c1964e25810a)))) (q (q (q (w 0x1e42714c2311c4f 0x2bc1454e2b84a6 0x38b62ab87908517 0x1e42717c3dd1285) (w 0x30843c84e3192ce 0x172c2e680309c67 0x38de29b861c9c6b 0x38e6118822918d1)) (q (w 0x144a62ecc5d032d 0x2143c84e3b8a5a 0x38fe516861a9c7b 0x7e4720c25f04a1) (w 0x3916042823e9c87 0x1daa46ec8dd0ed1 0x8041cd4e47885a 0x392e0728d7a9c93))) (q (q (w 0x393613181ab04a5 0x393e0d589b304a5 0x39462fa83010c35 0x65a729c5e71289) (w 0x395e2f38e55925e 0x65a72cc85516b9 0x9ac0cb4e5b8686 0x397e17b81969cbb)) (q (w 0xca2730c2dd05f6 0xd0c55e494f929e 0x389e1a18e26957b 0x33ca731c5330b61) (w 0x154c5494cf38686 0x1ec3a84a9380ca 0xa6471389ce9ccb 0x389e1a1832b032e)))))) (q (q (q (q (q (w 0x389a733c0dd0aad 0x16c0a54e278322 0x1e2409687dc9cd3 0x39ae32487128f13) (w 0x16d2541c33d1505 0x2ecc0a54e6d8c7e 0x19dc5db4e6f865a 0x39ce6808e609ce3)) (q (w 0x27c273ac2e50c39 0x4ac33a4e7784ee 0x39e60d98ca28ceb 0x1dfa73dc1ef132d) (w 0x149430e46758cea 0x1f3c078879e9cfb 0x3a0609a86b69cff 0x2a741c57d0b61))) (q (q (w 0x1ac0b84e859a42 0x14003814a9d0f 0x38a4100855c9d13 0x34046a74e8b8c7e) (w 0x2ad44184e8d832e 0xcfc72d4e8f8656 0x3a4615b81969cb7 0x3a4e002800702a1)) (q (w 0x5b274ac13b0f31 0xd247434e9780da 0x3a66299861c9d0f 0x13261a484c917ed) (w 0x350a3cbc7970fe5 0x2c92739ce7305f6 0xa647304e9b8686 0x2a4617d8a909d3b)))) (q (q (q (w 0x36c234fc69f05a1 0x351274fc2dd01e6 0x186a6a2c63f09de 0x196c4164d2b9a56) (w 0x3a8e33b8e049d43 0x2e9a6d0c63f1b41 0x2f9c4e74ba78c7e 0xc1e0ec830697cf)) (q (w 0x121a592cb251d39 0x3a6274ec48907b2 0x17ac30d4e998606 0x68c6624ea58602) (w 0x3a9e19e8196998b 0x3aa61a48347032d 0x11ce23980d50241 0x1c62755c3dd0b89))) (q (q (w 0x8a467041d583aa 0x1574111820a8e33 0x376c2e84ead8c7e 0x26446a24eaf8b9e) (w 0x3ac62f58da49a8b 0x1dfa759c58513f9 0x20fc3e34eb5908a 0xbd275bc5170a32)) (q (w 0xd4c5bd42f590d6 0x123e247863a90d7 0x122a18fc1ef063d 0x65a1cbc139072e) (w 0x3aee0ee8eb98442 0x171275ec1a31981 0x4ac0bf44818902 0x39c673886e89d7f))))) (q (q (q (q (w 0x1742760c085176d 0x1fba761c2b30582 0x1eda762c7b703de 0x27fc6f94be197c2) (w 0x21d40a54ec785ba 0xd843f34ec98656 0x3b3672587629d97 0x3b3e374867702f9)) (q (w 0x1e3a768cd910ea5 0x38046514ec19d82 0x3b5649f8c769da7 0x109c06c4ed782fe) (w 0x82a0b5c16b02e2 0x2012213c5950af2 0x9448f4ed990aa 0x112c0178bd09db7))) (q (q (w 0x2e544f14edd85c2 0x112e284844a9dbf 0x39e2284c0850481 0x4a46bf4e798326) (w 0x2dc65b88c3e9dc3 0xa8a645c5811915 0x110c4934ee3856e 0x4b43d84443805a)) (q (w 0x3cc49e4ee58efa 0x26ac6648ca2927b 0x259440287829993 0x22f627388bc9dcf) (w 0x1432774c569131d 0x8fa775c1b303ba 0x3bb60428835906a 0x1f72777c65b1dc1)))) (q (q (q (w 0x8cc67348db91b6 0x35de1198d7699cf 0x200268cc4d11a31 0x165c4be4801846e) (w 0x2e1e2cd8b8692fb 0x1bb2778c2c51c8d 0xae462246ed8b3e 0x393e31f8e4e988b)) (q (w 0x271a70fc63f1c3d 0x2fc67549c78b36 0x273614689cc99d7 0x37b26a5c8af1a95) (w 0x191c6324ded8b3e 0x315631f8c5498cb 0x1bf2713c1951c4d 0x6542fc46fd897e))) (q (q (w 0x34a6694832c8bf3 0x1bf267ac19319e9 0x9a457146fd8bda 0x10641ab8ac89de7) (w 0x2d52564cc2b0802 0x65a5aaca750052 0x8841064ef5844e 0x25e46b80969def)) (q (w 0x1d6246bc0e512c9 0x3b160f78ec504ba 0x1eba77cc3a315f9 0x115c40547af9922) (w 0x3bee49c87749923 0x1f7c3c58077176d 0xd843ec475d8eba 0x319277ec43916ba))))))) (q (q (q (q (q (q (w 0x8c466e4eff8ad2 0x1f4c22b877099bb 0x3c0e11b85a09e03 0x3c163c281310fb1) (w 0x21e60d5859d10f1 0x3352783c2970015 0x364a784c1b90b3e 0xc1434d938b3a)) (q (w 0x1f4422b876e8007 0x16462c885b4850f 0x1e12785c59d0ab9 0x1f443d9876f11ae) (w 0x3c3e27387f49e1b 0x1e423b0c0790ec1 0x7f41284f11994a 0x382e0c98e0a9e27))) (q (q (w 0x282a78ac3f70939 0x1a4c2844a0b8672 0x3c6609d8a5c9e2f 0x6a254cca9906b1) (w 0x198414486850002 0x90c10d82a90392 0x7bc417831f063a 0x19bc33986a910a2)) (q (w 0x29144d540018276 0xa26630824e8437 0x604280011c09 0x3282330c0bd1961) (w 0x21c6ce46858356 0x21de07e88769357 0x25e427889cd1975 0x245448f49cd8532)))) (q (q (q (w 0x31c56d4a458532 0x24545814c6185c6 0xd0c7464915852e 0x7fc7464b03865a) (w 0x3c1c1954b039606 0x81414b83309b3b 0x3c6e1ee87c09d1b 0x3c763e287350f81)) (q (w 0x26aa78fc0731b51 0x105c66649ab8b3a 0x37c2666c40306aa 0x20443e24df187ba) (w 0x1fa2790c7c30f92 0x3c8e5ae843906c2 0x2f42792c98b0f59 0x28541ac4ccd999a))) (q (q (w 0x1a161328684942b 0x109c45d82230bf1 0x9940d5824e884f 0x15f454a4f278b32) (w 0x3ca64f287c4952b 0x1f125becb7d1b39 0x31c4db48bd917a 0x2e7e15b8b9e936f)) (q (w 0x22f63e188bd0f91 0xe0e1bf83830245 0x34524e6c9cd0015 0x139c66f4d158186) (w 0x3cb624989a69e57 0x296a797ccf11a41 0x3cc6129825503b2 0x2d52799c02f0891))))) (q (q (q (q (w 0x15fc4fa4b55800e 0x80c1984f3586a6 0xa6c1fd85d69e6f 0x3cee1ce849c9e73) (w 0x2ada79ec26f0139 0x63279fc357076e 0xb5c30e4f4182e6 0xe740a384a085af)) (q (w 0x3d0e1fc88c2873b 0x39e279dcf3b1299 0x38c1674e799382 0x3d1e27386fa9e8b) (w 0x20ac4f1890314a9 0x4544388c4094ab 0xfdc0474f49830e 0x3d2e22e8b4311ee))) (q (q (w 0x3d361ab83f11299 0x1ffa7a7c22b00e1 0x24342e847ff97be 0x2b925efc61b125e) (w 0xfb44eb4f518a4a 0x1752511c4651446 0xcc22eac419084a 0x172c0184aab9556)) (q (w 0x49415d80da9ea7 0x15e44f74f55823e 0x3d6646e879a9eaf 0x3d6e32386430ff5) (w 0x1f6a7aec73d18ed 0x359c3cd48db91b6 0x1fe26b3c0850f86 0x1d527afc6430c8a)))) (q (q (q (w 0x3d864c5889f00f2 0x24fc7b1c13b090d 0x221c7b04f65900a 0x2e3c5f4853101ba) (w 0x3d927b3c18912be 0x11147b4c0dd07a2 0x2e3c1c08be90fc6 0x1294270895f1ece)) (q (w 0x23060c488c092bf 0x3d9e3c882670ea1 0xce43564f6b936a 0x38c4c546ad8262) (w 0x39de73b86289edb 0x13bc1dd882b0995 0x212c6ad4f6f954e 0x212e6ac8085114a))) (q (q (w 0x1ab43c686431301 0xe4463b81ef1102 0x190c73b46ad8276 0x1ab43c387f30672) (w 0x3a8c37446ad8276 0x290c4d283d1090e 0x1294620813b0d5a 0x1ab62678cad0f22)) (q (w 0x1ab43ed884b0f05 0x1f342678cad0f22 0x277a356c4cf13ca 0x1f141c8882d127e) (w 0x16643c887c1010a 0x279426784a512be 0x2742356c6ad099e 0x68c082484b8bd6)))))) (q (q (q (q (q (w 0x22961dd89ea820b 0x24fe1da8de9111d 0x26044408c770f89 0xce40988e7692bf) (w 0x251a73bc77f13d7 0x323430b4ea386ca 0x3c927b8c4c1098a 0x3d8c1e8844701ba)) (q (w 0x260444084a5099e 0x167c5784f25861e 0xd9c2e3861d0a16 0x3dc45c78a990a56) (w 0x1bce05f86f295e3 0x133c2238c2f0bae 0x3dce32287c69ee3 0x142a356c6ad1e4a))) (q (q (w 0x1ab43e04f258b3e 0x3d6c3fe46ad8f9a 0x11944438e769eeb 0x33ec35684a50f82) (w 0xe444aa46ad8d5a 0x1ab635687cc9cef 0x22043a58b790f0d 0x166465f4f779302)) (q (w 0x111c06e8ee6997f 0x209432d8f7707a2 0x1ab426384a50f82 0x222e44587c69eef) (w 0x3da65f48f69193d 0x1e447028ed50f89 0x3de61b4846a9dab 0x222c09d8cad1da9)))) (q (q (q (w 0x3b562528f770f82 0x3dde7ac899b0f35 0x5f27bdc26704a5 0x3744c54f7d90a6) (w 0x3e0631f8de69eff 0x111a76ac4cf1da9 0x220424383d11efe 0x3dfe252813b1302)) (q (w 0x20fc42685271ed1 0x1ab42528f7f1116 0x3b563e084cf1daa 0x2b527b4c5951429) (w 0xb545ef4ad581fe 0x13c45b48f490ba2 0x21c4426852b17d2 0x3b547bfc5e70c2e))) (q (q (w 0x3d943e04f838d5a 0x12944268be901ba 0x327c1e885e70c2e 0x179c30b8f831376) (w 0x3b5626786ad1daa 0x2a84224802b037d 0xae2cd84ef06ce 0x16545588a8506b1)) (q (w 0x4ec0bc4a858af2 0x3e0e231884c9563 0x38b2356c6ad1daa 0x1f1276ac79b01c6) (w 0x221c3e64f858e96 0x3b5676a87689f0f 0x3e264b482990e39 0x1dfa7c2c4a51f09))))) (q (q (q (q (w 0x3e2e3e28a27944e 0x3b027c6cf87094a 0x36ee3c787f51b76 0x1d2c46785d913c1) (w 0x27861c889811dd2 0x133c45288f715d9 0x2bb635687ac914b 0x133c4f6c41913d9)) (q (w 0x247c7998a449d83 0x3b567c38ed49e67 0x79c2b185cd0661 0x62c0428801047e) (w 0x1a4c24381291daa 0x12944c0863d1102 0xed443d83d11f0e 0x4a44a14ed58776))) (q (q (w 0x19047c485551242 0x3e1c26784a51daa 0xeec1da887b0f22 0x13644d283d10996) (w 0x3b0457688a5099e 0x13666208f8d1ede 0x1f1c3e18f591155 0x2b0a76acf870f96)) (q (w 0x3a2448b44d989b2 0x15542e989210882 0x190414c8f890e3a 0x136422684671daa) (w 0x2bb443d88a5099e 0x3b0426583bb076a 0x1f046208f8d1ede 0x1c767388a6a89b3)))) (q (q (q (w 0x2cb243dcf5f1ee9 0x1ddc3c687a9025a 0x2b0e76784868f1b 0x1d441c8807b078d) (w 0x21438e4e718f8a 0x1f041e88dbb0efe 0x133c2528cad0f22 0x13646208a4313ae)) (q (w 0x1f140428a288e3b 0x32cc3c88dbb0efe 0x290e3e084cf094a 0x1d026ddcf731301) (w 0x644126853b05ae 0x1124194834f0452 0x52c1b8805b00c2 0x133c3d68e211d12))) (q (q (w 0x17ac2678b3b08ca 0xfec232890f0b96 0x31043568a4313ae 0x20d216bc71d09b2) (w 0x1c763bf8085025a 0x290e26789e505ad 0x2143e181050f35 0x8240a58e209d9f)) (q (w 0x171c2b186ad0f5a 0x290c48785eb0b96 0xfec48184cb0776 0xb5c7b789d71d82) (w 0xb5e62084d908ca 0x312226cc29314b5 0x165c51a49039b16 0x290e5598b60946b)))))))) (q (q (q (q (q (q (q (w 0xcaa07cc0f91551 0x2e5a26cc32d09b2 0x1ac1064aa98376 0x3fc48f406980d2) (w 0x18409e4b61837a 0x39c25cbc8231662 0x227c06e844906b6 0x3e1c3a386c70f22)) (q (w 0x33ec2708189010a 0x338c16b84cf0f22 0x2ea4687832a9b17 0x185c0b381871662) (w 0x2e3c29884e10a9a 0x2bb426784c508ca 0x13c441582d71b16 0x2a6267bc7c119ee))) (q (q (w 0x133c26084c519f6 0xf447c38f849a1f 0x27843e34d0f9a1e 0x27867c387cd0f8a) (w 0x2bc2687cd0f05ad 0x133c26084c508ca 0x167c0d78e3a8983 0xdac0dd851495e3)) (q (w 0x4f45214d8b8b3e 0x167c640413d9566 0x1a46348823e9487 0xb6a640c8011dd9) (w 0x38ee14c8d4d0366 0x35ea760c1d30a25 0x13046874ed581c6 0x2782260c7c105ae)))) (q (q (q (w 0x27863e08cf7094a 0x185c41b82d517d1 0x18942ec85d10c36 0xfec24186df0e72) (w 0x11945c78f7107a2 0x15a432284a5099e 0x1ed43de87b70722 0x22046dd462589e2)) (q (w 0x172c1958129090e 0x267423583d117be 0x11ae278813d06d2 0x129423581671bad) (w 0x133c2328b8f098a 0x30bc13b897288d7 0xf4432b85d7088e 0x1fd43d5874b0e8a))) (q (q (w 0x133c27884a508d6 0x133c59d8465171e 0x13044f086ad0c4a 0x1f32235c2d719ee) (w 0x80c00546df9ee6 0x16840b289210f7b 0x2b5479c8641172e 0x1b7c235483789e2)) (q (w 0x133c2328b8f106e 0x130435689e10c4a 0x1362235c2d719ee 0x236c49683330a9a) (w 0x260477488670bb2 0x133c2628465171e 0x19143ed882b094a 0x13c43f18cf70fba))))) (q (q (q (q (w 0x1ab423587b10982 0x21ca235c2d713c2 0x33dc260846b0b42 0x13062ce887288d7) (w 0x279423544c588d6 0x33ec015454d899e 0x133c2cd84ef14aa 0xf445c684868c4b)) (q (w 0xd9427684450dea 0x68c44c84fb06b6 0x1f0c3e5879b0a32 0x1d1444087310f8e) (w 0x15042dd84a51302 0x1e4467d887b099e 0x11ac262854d0c4a 0x21244e6444585ae))) (q (q (w 0x33ec5c78b4d15aa 0xb5c26784451376 0x3622222caed08d6 0x9b220cc419084a) (w 0x371430e81890afa 0x165429884e117fa 0x15547a98c4884db 0x61c1968ba90656)) (q (w 0x1904232816702c2 0x2bb42678dd7099e 0x109616b846b088a 0x375a136ccad04d9) (w 0x2e3c13687b71182 0x111423282d708d6 0x2a136c6ad099e 0x9b45cb816512f2)))) (q (q (q (w 0x2e3c2128b4d15aa 0x11ac16b84cf08ca 0x165449f4165888a 0xb5e0b287c084db) (w 0xaa212c0790e9d 0x214c6bd402b98fe 0x11ae7c587c0888b 0x13163bf8a070f89)) (q (w 0x1e443e0854d810a 0x11aa312c4a519c6 0x11ae31284a51116 0x130c659802b06b1) (w 0xb5c2778a8d099e 0x20fc29a81968057 0x2294542833f0686 0xb5c25f84c3099e))) (q (q (w 0x1da407184448c4b 0x68c479897b11ba 0x32943c887c31f06 0xac5768625099e) (w 0x131c3cd82d708d6 0x11947bf446b85ae 0x189626782d708d6 0x4042a88e89065d)) (q (w 0x2da47a48beb1872 0x327c5f483fb1c6a 0x2bb4232884d0c2e 0x1894246802b0bce) (w 0x398a015c2d708d6 0x133c01541018b2a 0x2e12015c2d7098e 0x3e0c598882315aa)))))) (q (q (q (q (q (w 0x3ce44b4891b109a 0x65c0ef838888d7 0x3ec47e8c3f067e 0x140422485c715a6) (w 0x3e0c1b38a990a0e 0x11ac2788c37109a 0x190420c82d70986 0x208a20ccaed0056)) (q (w 0x1062280cb3100c2 0x32c7514419899e 0x56409784851362 0x19c433688810e62) (w 0x1f0c3b48d7b0cde 0x1f043e5877f0f8e 0x3ec6c4879107a2 0xccc318812901ba))) (q (q (w 0x208c49083751e66 0x13942aa884d1f06 0x11ac43989bb194a 0x106416b89e5094a) (w 0x3202065c02b15da 0x360401080270132 0x34840f38791123e 0x4a40b0816301fe)) (q (w 0x32945988b971046 0x3a6c4f280cb068a 0xb5c015841915da 0x38ec0cb4021899e) (w 0x2c280833f0686 0x179c6c483fb16c2 0x21c422082dc8133 0x2642788e9b1a9a)))) (q (q (q (w 0x179c5fd82991b12 0xb5c015802115da 0x26944f68c788043 0x3f4005402b8042) (w 0xb7204cc2e31762 0x32e0cb8d01181e 0x32c0d58c1105c1 0x2c140cb412f8c7e)) (q (w 0x774650415998ba 0x18fc0ac81ab161e 0x5860128d2c82b3 0x65a0b1cb6f11f5) (w 0x299431c42d783b2 0x110607288568833 0x2ba4235c9070055 0x1e42242c9a715d6))) (q (q (w 0x9443c845559e62 0x31cc6df85b88b8f 0x35340ec890c8c4b 0x13c42928da50b6e) (w 0x19b661b85890af6 0x2146058ba10ed1 0x984356c7910f7e 0x11e4232844d032e)) (q (w 0x13e407386fe906f 0x302c3b4879b0f86 0x113441b82910f7e 0x14cc272847908ca) (w 0x16d44fe85b10a2e 0x173c47d8c370cda 0x10d2336c4790ba6 0x1efc60587c30d72))))) (q (q (q (q (w 0x11342788ba30a2e 0x1f0235cc4e508ca 0x23142a283911c06 0x1e6c07384370db2) (w 0x1efc37fc7690f8a 0x13bc2b385891a9a 0x23ec35c89fd1b4a 0x11e4232844d09ca)) (q (w 0x3d4235cc66d07a2 0x251241bc4650b2e 0x214e23286b913d2 0x1b7443dc6771c95) (w 0x302c3b48435114b 0x214c2cc87910f7e 0x19b41e886b9106e 0x19b623c8465089a))) (q (q (w 0x1ae61ad80731741 0x1eb43e083910d15 0x9943c880850f8a 0x17ac50d84cd032e) (w 0x16c42b385b704ae 0x1a2e2cb866d0c1e 0xcc15580a71165 0x43e088810f059a)) (q (w 0x194435a83d70dfd 0x25a019c033006a 0x29c03382d10476 0x68400d40358192) (w 0x43401a88b300ea 0x19e40c786630066 0x19a4332810f05ce 0x7a40f886dd0d4a)))) (q (q (q (w 0x10e436c88c50a8e 0x165c2d8856701ce 0x1d44272835b0f36 0x2b4c3df87690f8a) (w 0x9ac3c8850d0a26 0x165c0e3826503a2 0x23ec1d4868b032e 0x17ac23c8465089a)) (q (w 0x19b430785b70c26 0x165c47d889d0b2e 0x10e200dc66d0c1e 0xce07381a310ba) (w 0x302c3a8807b1741 0x9ac3c887bf0ed2 0x16c42c4819704ca 0x119422688fb0b6e))) (q (q (w 0x1664356403588f2 0x1194226801b006a 0x19b430785eb08f2 0x6e336860f1746) (w 0xb5a01ac6cf1289 0x8b430b861d0bd6 0x19e6e28bfd0a62 0x16c40ec8589032d)) (q (w 0x19c1ac8c730c3a 0x1e6a03ac4db0c7e 0x1e4410d808504e6 0x1724571825704c2) (w 0x17ac31f84e5032e 0x22346b740978f86 0x2f3417080dd1af6 0x24196897f12d6))))))) (q (q (q (q (q (q (w 0xe2c1d38063000a 0x8ac2a78791077e 0x2b8c110822904c2 0x1f0c04b80350b12) (w 0x145c29985250c22 0xd643df85eb00ea 0x136c31f84cd00ce 0xf1a03ac01b134e)) (q (w 0x10ea04bc3610d8a 0xc042e9876b07a2 0x29e0cb8d4d0562 0x1e441c58085012d) (w 0x1b6c05382611bd2 0x16d41b084f90e02 0x145c27284f10af6 0x24bc30d89450f86))) (q (q (w 0xd6403a89d10c2e 0x136c266863f00ce 0x6e00d89a70f7e 0x25c05388331c79) (w 0x1c0436d838b0746 0x1d61b084e509f2 0x1d4053857d13cd 0x13c427c87010db6)) (q (w 0x1d61b0863f09ca 0x3943cd82ff0ed1 0x3084667409781e2 0x4a43c8819904c2) (w 0x5f46bd84fd00e6 0x1b6433b880f0302 0x65c04b843b0dba 0x17442e782b107a2)))) (q (q (q (w 0x1efc3e1836100ea 0xae472b40c98c7e 0x136c26680c8821b 0x145c4978a4d06ae) (w 0x288c2f4861b0c2e 0x6e00d835508de 0x1f22064c0830515 0x1d430d410f8036)) (q (w 0x1d6265882b0bd2 0x2514278826d014d 0x1dfa053c3570c36 0x29a088c7c512ba) (w 0x9b408081970bd6 0x17a449740a78776 0x1e4203ac4cb00ea 0x3bcc13086c71ce2))) (q (q (w 0x13c408880350dca 0x1efc3e183610f82 0x156c59a80a6806b 0x223c2d88533006a) (w 0x1d41ab83bb076a 0x1f0c1b0863f094a 0x17a46e840358f7e 0xd203ac6170b62)) (q (w 0x2e3c03a85170a4a 0x133c26684d300ce 0xd608787c90c7e 0xce46f540758c82) (w 0x1f343e2877f0f5a 0x16642a68790814f 0x1f0425280750b2a 0x39c203ac10f171e))))) (q (q (q (q (w 0xd8472586730d8e 0x165c2cc87c30f22 0x61c3b480670b2a 0x138403a8c410312) (w 0x1f0401a810f0f92 0x2ca472e40758f7e 0x2ce413b80a68203 0x1b2c3cd865d0436)) (q (w 0x4047328e710066 0x183c30985b904ae 0x25143c883610bd6 0x1f042ca8c370b32) (w 0x27f43e1844d0f7e 0x2e3c23c87690c82 0x1f2401a846f08ea 0x43c03a88fb0776))) (q (q (w 0x1f2408787c102ca 0x1d639889dc8067 0x35ec33786a9014d 0x172c22387bf012e) (w 0x215421d40a784ee 0xd84088cd7b0203 0x2f4c1e887bf012e 0x1f0c3c880a70bae)) (q (w 0x286c4f28c370b32 0x8b40cb40a78c82 0x5966e28bfd03b2 0x6440ec89510b71) (w 0x71e22387be8343 0x9dc2e5879b0b06 0x88411dc3291046 0x8c411d42738452)))) (q (q (q (w 0x65c13985b91dea 0xb9430b85eb014e 0xd8421d40a78c3a 0x2f4c1e887bf0477) (w 0x19c416a86d70bae 0x37408a8181060a 0x17ac30e8085014e 0x1f0c3c881a10c2e)) (q (w 0x165461b85970b32 0x185c30e85eb02ca 0x241c23a853109c2 0x1f2401a8033096e) (w 0x23ec0334033821e 0x12d44a28c37109a 0xd62f384bf0986 0x119430b85311099))) (q (q (w 0xcc01ac5e7006a 0x712033c7c9021e 0xd8440140a7804e 0x59626b861a821f) (w 0x6865f78bad04a1 0x358a0e2ce3f09b5 0x136a139c17d100a 0x34c2015c4cf0056)) (q (w 0x2d52155c2051a12 0x19dc50842d7804a 0xf5e15e830485cf 0x132e15e8b010609) (w 0x186a2a6c4b5134d 0xdba2c4c2f9193a 0x2bc423a8bdb005a 0x34fa331cb1105fa)))))) (q (q (q (q (q (w 0x2f241264665851e 0x14ea334c203028e 0x764705466d97d2 0x1ab641481808d17) (w 0x1ad617c8c9d1b49 0x1b1600280090205 0x1ade20580b10d6d 0x8b4367c59712ad)) (q (w 0x4a40bd46ff93fa 0x20a661e84888e03 0x137a419c0730305 0x46406c48379952) (w 0x5cc0b88423056a 0x24196832b00ae 0x7bc4cc41198282 0x18ec5da834a8847))) (q (q (w 0x21760c58db890a7 0x16046f48229091d 0x34a457e448f8c7e 0x223e03c83c6911b) (w 0x23c244ecb5d0f81 0x8bc05148c184be 0x2436456830c91b7 0x302a48dc2971a3d)) (q (w 0x30aa496c35b1122 0x23c249fc1450182 0x32943e24951810e 0x514746893e92af) (w 0x25ce2ed87cc927f 0x14524bcc2fd05b9 0xd6c605897f8372 0x3c2c2be843c934b)))) (q (q (q (w 0x2f1c0c887408afb 0xbdc16e49cd978a 0x27bc261863a93a3 0xaaa4eec4cd0c7e) (w 0xaae2668c311566 0x160a4f0c8491d1d 0x5bc0c381651eb2 0x68c3e18aa1171e)) (q (w 0x1a7c61a82b50332 0x9dc1938bbf0542 0x79c3c880850c7e 0x133c3df879b01e2) (w 0xd6c5de8c0a82cb 0x1b5c428843b0486 0x4a40bd86710ce6 0x1e6c07881650656))) (q (q (w 0x133c3df83dd0c7e 0x21426687c10f92 0x26e20b2c1e70f22 0x5ea15ac63f037a) (w 0x16d47ad45838202 0x8843e58f21139e 0xbfc17b8201044e 0xb8c3b481991cc2)) (q (w 0x302c2c180dd01ca 0xcac4ff82b50252 0x133c3df83dd0c7e 0xad626687c10f92) (w 0x5c427384a512c1 0x65c10082250f8a 0x1efc1ee81871322 0x79c26687c1099e))))) (q (q (q (q (w 0x1da407281108d3f 0xf743e18c0b0d3e 0x13343e084cf0f7e 0xad414683270f92) (w 0x1c0b28791010a 0xc3436788f28223 0x8840b881870312 0xb840f08197044a)) (q (w 0x2a84286802d171e 0xa3408881bd0a2a 0x18fc0b282b5064e 0x4463c88085000e) (w 0x95c6ec85ab0f8d 0x1e6c0d187c282cb 0x15440888d9d180e 0x1b7c535877f1cda))) (q (q (w 0x95c0cc81650f9a 0x1e44042823f0486 0x1a3431f8b990412 0xf7419681e70dc6) (w 0x1efc3e484cd0f82 0x188446f4111899e 0x15242418567094a 0xf7408887c50722)) (q (w 0x133c26687bf0f82 0x79c371870d0f92 0x1b9c63b4111865a 0xad633b8a3e82cb) (w 0x18fc03980850aa9 0x14cc1b685b68aab 0x2a3c3e4436d8c7e 0x1b5c2a28b5d09ca)))) (q (q (q (w 0x188637286e3118a 0x18fc1ad850b1815 0xd6c2898c0a8d3f 0x1c36580861c8d9f) (w 0x2c3c30b84cb0c39 0x134c0b144cb8a66 0xdb20b1c63f0996 0x1a7a1b6c19316e6)) (q (w 0x1c32265c43b09ca 0x14cc2dd816306da 0xdb6084863f00ce 0x10ec27289bf1815) (w 0x19c445a86d70b7e 0x24bc2ec863f0cde 0x1f0426787bf07ba 0x28ac3a848df899a))) (q (q (w 0x28fc3bf84c71422 0x24bc2f387c911be 0x1efc07284cd0f82 0x237e1b686df099e) (w 0x159c27285450f89 0x179c4a28949187a 0x302c1b1835d13a6 0x2d7421c83d10f92)) (q (w 0x19c446786d7086e 0x1f0426787bf0cde 0x318c3c84961899a 0x14b41c886ab1abe) (w 0xd1427887c50276 0x159c2bf8333108a 0x274c2f38dc7128a 0x4ec78e49b98f82)))))))))) (q (q (q (q (q (q (w 0x18d431c857f108a 0x21124f3c4cd0f82 0x27740f383331396 0x139c3e2857f0a9e) (w 0x16fc2728ae50f86 0x22d44f385d90c1e 0x1b7436a865d1102 0x26e43e483dd16ba)) (q (w 0x11bc4b08a3f0efe 0x237c22684d311f6 0x3941b686df1ee6 0x1f0426787bf0c7e) (w 0x62c478436d899a 0x1b7c29b884d09c6 0xc0c74c861d0f8e 0xdb61b6876908f2))) (q (q (w 0xd5c56f85291ed1 0x381c41f48df86a6 0x27cc6fd84f29373 0x15e446f89ef1372) (w 0x222c7c384cd0c7e 0x1b6c5af49cb86da 0x16fc37d87230c06 0x272434f87c309ce)) (q (w 0x133c3df83dd0c7e 0x3d1a301c4cd0f82 0x14a4391c7c31816 0x13d41ee86030a2e) (w 0x1efc1aa85ed0f92 0x1f2c26687c1099e 0x1f141b6888b1f0e 0x3862301c5d91396)))) (q (q (q (w 0x1eb43658ad30cee 0x1ec3ce835b111e 0x9ac3c883890ea2 0x74413281db03b2) (w 0x18fc29a85b704ae 0x1f141c884cf0f7e 0x17ec26687c11396 0xdb444586030326)) (q (w 0x28542c28a7883b7 0x18fc30181db06b2 0x76e1b6888b1f0e 0x1dfc09686cf1431) (w 0x1d4403d879d108a 0x744132826b0f22 0x133c31f85b704ae 0x1f141c88639110e))) (q (q (w 0x3e1c44581db117e 0x180e26687c106da 0x1b2e09d812d1d69 0x2fbc3cecd6f0f21) (w 0x14a40ee81d70f86 0x23142a481e70c06 0x159c26787bf0d8e 0x22fc3e283910c6a)) (q (w 0xdb47c3888b03b6 0x180a422c4cd0f82 0x1f242e784f10a52 0x1b9424583d107ba) (w 0x1f141c886cb108a 0x1efc0ed88bf0c72 0x3e1c26687c1099e 0x76e1b6888b110e))))) (q (q (q (q (w 0x1e443a8807b1dad 0x4b43e2826504d6 0x1dfc29a89b90b6e 0x131c25f884d0986) (w 0x1f0431f81db094a 0xdb44458f87099a 0x1ec3678ba083b7 0x256c3c887510ed2)) (q (w 0x16140e8826504d6 0x1efc31f85b10b6e 0xdb44458f87099e 0x1f22301c1db089a) (w 0x13c453186cf972a 0x28546ec85670f8a 0x14d40ee87c311ea 0x76c22686030a52))) (q (q (w 0x18fc1b68f871116 0x13343e084cf0f7e 0xdb61ee848a83b7 0x1b2c2e986210f92) (w 0x105c07286390566 0xd640cb87690842 0x16142c3839112b6 0x37642da87c50ace)) (q (w 0x1f0426787bf0c7e 0x134c22681db099a 0x1c640cb45358c3e 0x188631d88c70c07) (w 0x76c31f85350b5e 0x3d9a29ac38509a6 0xe2c42f8d6f00f2 0x1f142bd8e6d0ab6)))) (q (q (q (w 0x1b1c40784f909ce 0x302c27984350db2 0x23ec00d83dd0f86 0x14d47c380330a4a) (w 0x1f0426787bf0c7e 0x134c2268517099a 0xd1c51f877e8037 0x162c072819712c2)) (q (w 0x11bc31a86390ed2 0x1b7c307847911f6 0x1134269801b1116 0x13343e084cf0f7e) (w 0xae431c401b83b6 0x1c8a29ac5f50c36 0x1f242ec852b07ba 0x371c31c87c514ce))) (q (q (w 0x65c11885810b16 0x1f0426787bf0a6a 0x6c28b81db099a 0x23c22c5c6df1116) (w 0x1c8e11682330146 0x69c4408829090d 0x1dac51f8f7d0cde 0x394417c87690f36)) (q (w 0x1f0c1728723032e 0x14ac1c3861b025a 0x1354316877f06ea 0x162c25284c7109a) (w 0x13343e084cf0f7e 0x222c3e3801b03b6 0x316c30d458b8dbe 0x8a446d47238bea)))))) (q (q (q (q (w 0x27bc41d86fa9053 0x17643e484f307ba 0x1d4441486371872 0xe1c3e18c0b079e) (w 0x213426184d50a56 0x1f0426787bf0c7e 0x65c3e38517099a 0x222c36f858b0e46)) (q (w 0x122a41dc1db0036 0x21163e08f1d1146 0x10ec0f789a50f21 0xb742ae80dd0f8a) (w 0x16fc3cd827709ca 0xc2c465831b063a 0x1ba4371865d0dae 0x1f243d683dd108a))) (q (q (w 0x88c36585d90c22 0x18d44e983330686 0x1c8c0cb883b0c76 0x222c36f8f730b16) (w 0x1f0426787bf0c7e 0xc6e00d81db099a 0x162e0ed863f0c41 0x1314338807513dd)) (q (w 0x4b431f8079136a 0x1d626687c10efe 0x131441a89d51431 0x1f043bf812d0c7e) (w 0x3e043c88085099a 0x302c12b80750ea2 0x130c29385b50f86 0x162c25284c7109a)))) (q (w 0xc6c28b84cf0c7e 0x203c59e87c880eb 0x302c27886e5128a 0x1dfc293895d0f86) (w 0x131c25f884d0c5a 0x13343e084cf094a 0x1d42bc87c50a2e 0x58b8636)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,17531416866987303042629638),(13,128108071690369),(16,133605495619799),(21,1035947775559917768),(24,9187577560622870315190),(25,138555177181298),(26,1139547611231822045),(34,60452784991338113027678348),(51,16712081522),(52,8633859946850014077069),(58,1139540463735005313),(62,222654258888719),(70,11678122127),(71,129207314825421),(75,136901613510679),(76,7932924208295196278922),(83,1035927981128999055),(90,534854176828936409132123234440),(91,8117414157133615882380),(100,34456525915544701768949770),(101,6899906536868590977174),(102,10183021592041931055122),(124,8523395679932774555783),(128,1292580927314640918),(130,4722830383870988599310),(134,76473745663667472048791724),(135,463919145969434638),(136,126946140288073822314381441),(140,8117544776917985763467),(151,67404514350054094482522262),(158,8965964399368870273158),(159,8966117539901095518355),(164,102265051635847),(166,119859250954395),(167,3383607),(172,616561545148398606066157715595),(176,8781474434036232544391),(177,9335174030110366179480),(178,1932103070188789786),(181,465519862336850895076083253388),(188,157233317101590),(193,70370489188366),(199,222104838832168),(206,31131758528153741401669642),(207,13208413748962376736809),(208,596759038619039029267589882026),(218,5111756551216299013700069774164103),(223,71939609680754869359984774),(224,11437765008663691845682),(226,9187568541877468111032),(227,999917878626140246),(234,126455515504777),(237,14966661249),(250,17531121683048928624328710),(253,73448995856160252103032966),(261,71939794188743396533059756),(269,8486331036855090684078),(285,1540287703248683030),(286,576487143736950822),(310,1085496717645291693),(312,131953275027600),(313,1288131758479073302),(323,8486466127797655748697),(324,71939720181063231424790694),(325,34456525915544701768908806),(341,8670987650767439487151),(346,1950108672269197337),(363,8929224050653896237191),(371,29058318353),(374,38690090862199362336251929),(377,2103172047373022330904),(378,4427475311459307946008),(387,1116994424628740273),(388,136351858475160),(389,3449203),(397,131957033525377),(399,11585037213481465954351),(424,220457719136328),(438,12765664862997775466522),(449,7416487435122425118868),(459,1558304301049856011),(461,1085496717980573866),(462,8191345281055344517259),(489,27506272503542194532073478),(491,1103483625746530456),(492,4243161010154053894150),(497,119311374540951),(503,999917329071677587),(522,120960775856281),(524,9335151500564807123112),(529,4722848400468722704410),(530,102264245534735),(531,626472622208528154501192302766),(542,623994324130717185555184304282),(544,396364600662245401),(545,14564253847),(546,252231818856939542),(549,69823841904471627846181014),(559,136903762043084),(565,8486502194534202138824),(569,75263491412736369298186390),(573,136903761952921),(576,111829881506892948152139803),(578,76171514204273961237938391),(582,9335174031210683580598),(583,9335110969819709972653),(587,4722848401019082522671),(598,3431499767861029175324),(604,139103053766856),(608,15772344495),(610,1053928080886423566),(612,139101979648157),(613,846821112796949438149515952150),(620,8965964399368870363290),(640,1094478076094898315),(641,1094502817254269082),(642,128106460790951),(644,166029477404710),(666,1139547609688113333),(678,139104932815063),(679,1071985919098724522),(682,8228090131721684828175),(683,8590319638),(702,5111756550611651460795689235464346),(705,3210102802479558344718),(708,1121515066753458342),(709,1139538813796458625),(712,5111781311226268831380319266767016),(734,7708172398800220013494626989596701),(739,1071953479747092526),(746,1094498969097773234),(754,921139219441970303187357696050),(764,9335169527061702738093),(769,9335137999661798162600),(774,576527279736946744),(786,9335174030110970577072),(788,601692661014597148005957599258),(789,63145347830456800377835441619514777626),(798,3539072),(804,213856219643910),(805,13651153631026661179442),(806,218254266155014),(807,213308745809960),(808,222652312666118),(809,224851335921670),(810,1842038771873669164),(811,3449143),(812,31435871654542306642878486),(813,3514655),(814,3547451),(815,3383424),(816,6936818041062511763590),(817,9187518997881305817257),(818,968375087236817043),(820,542274261241364605049249054859),(822,72544146395566073649102998),(826,85770497384462),(827,3547423),(828,218256548134952),(829,220455571390504),(830,3187043),(831,218258695880776),(832,3318099),(833,8228094636420488282251),(834,8892402600856377434251),(837,8929061901823307538601),(839,26391433494550),(840,1508732266602643470),(841,3547439),(842,1135043461982617785),(843,13355924648406880313355),(844,157236001693713),(845,6369280803736230665563365718851643),(846,2332704912893443004169322554933270),(847,1044959373330923591),(848,1071985919098314891),(850,3547447),(851,71937580309209434941431950),(852,3416379),(853,32644945066126123295170586),(854,216198623455789070),(855,14020088512500852293692),(857,136355885244595),(858,9187564043223428407462),(859,28110587807869520008265734),(860,896294946834407449),(861,1824024375511933004),(862,4722776358269995270214),(863,224306009833544),(866,117657945956491),(867,3481935),(868,3514703),(869,103912171069467),(870,3187027),(871,124259378307186),(873,27506272508045244336586758),(875,3449175),(877,3514711),(879,16913399937),(880,4722884447410435317789),(883,3514715),(886,1044962122311065775),(887,188567989174286),(888,8670969634171383144587),(889,102266997989527),(892,1697914241036337190),(893,35063091988392191936053318),(894,9335147007963584700620),(895,136905372786861),(896,157240564826126),(901,100954161410866409458188302),(902,9187564047075007725737),(903,2974043),(907,37480832969660159670714408),(908,1139543212849340589),(910,702611572870471722),(911,71939720181062681064751242),(912,1085498364496576681),(916,8276139231400080858977336694308914),(917,122056059527261),(919,3449209),(920,3449191),(922,1558304301049856026),(923,1558304301049856059),(925,563016481593065532),(926,2842752),(927,3022976),(928,55012618834602977764950150),(929,576517383058546770),(930,3440768),(931,3473536),(932,2809984),(933,576519582350270546),(942,86447125308448151752818735),(944,138548129792015),(949,117659959230487),(964,1080983767806246939),(966,86447346507247450219020379),(971,9150639005139001606187),(974,1504297939966287946),(983,9150548933144977547322),(990,842269349062525062),(1023,73450766923757856256327884),(1024,131951059410991),(1025,396364600662212622),(1026,157236270161942),(1027,1094503917638443206),(1028,13872496542763753201752),(1029,576527280542253112),(1030,3099395317540793450536),(1031,3481959),(1032,4722884455657577693222),(1033,100617260703894),(1034,4722911482203815600184),(1035,544999334170386520),(1036,74962256325246109491986630),(1037,1058448728514674830),(1038,11142297321521979711530),(1039,828762948495417479),(1040,103366643761179),(1041,1094478076094898346),(1042,3506304),(1043,2351232),(1044,851275448067432584),(1045,133605831188693),(1046,157236270161934),(1047,11142315338119512449038),(1048,1094477525801844870),(1049,78623671533590),(1050,216198623455821838),(1051,122056529387673),(1052,139104596893867),(1054,14832074842),(1055,139104396075240),(1056,14765744288),(1057,9335137999664885547210),(1058,104580865028733143584751642),(1059,2744448),(1060,102814874558598),(1061,9187573055923462799541),(1062,16980353224),(1063,16980336800),(1064,3481903),(1065,626470506440747350063301689500),(1066,2810143),(1067,396364600662245398),(1068,4722830383871055749134),(1069,576487143736918030),(1070,120959970517137),(1072,8781442908839042203787),(1073,1040432131183337622),(1074,1117027414004408500),(1075,3416445),(1076,9187573042176412975271),(1077,74962367014719950362878150),(1078,1121496924475826326),(1079,213310893555784),(1080,1139547611231617208),(1081,1949911),(1082,103366643826827),(1083,8191340775807120760979),(1084,8670811988390934077609),(1085,238050106269721),(1086,1139547611231699122),(1087,1094504467595583658),(1088,3416411),(1089,2842967),(1090,1094503917571162290),(1092,1139547611231748312),(1093,16644964481),(1094,599234314308446429700265689244),(1096,1044962120432017583),(1097,1040432130981970062),(1098,8929260079443331440723),(1099,133055537406035),(1100,13208413754460270542886),(1101,116560246309013),(1102,12618554794363924963350),(1103,8590114830),(1104,1085498366644265136),(1106,188572083019801),(1107,5050894460773731803735194545209366),(1108,103366643761203),(1109,4722911480553876947000),(1110,102816753819802),(1111,16040878255),(1112,1918659564040838266886),(1113,32340684347767820887670790),(1114,3416435),(1115,11142315338119445266446),(1116,1071985919098216587),(1117,1139543212648317098),(1118,61484137663799689551095826077879853210),(1119,1139544862318485724),(1120,97318524526705),(1121,8191345281055680061587),(1122,3481963),(1123,139104060407989),(1124,1071960626908471438),(1126,13355929156955450859567),(1127,3416427),(1128,1103514963975757970),(1129,8781496958631842013354),(1130,132506990731465),(1131,1288077326143430681),(1132,1099011915781652655),(1134,136349642858551),(1135,9335169526511544410281),(1136,14899912915),(1137,1966097),(1138,1094495120404332698),(1139,121510733488343),(1140,1099011912359174291),(1141,85770296074299),(1142,1094495120403939478),(1143,1044953869195321459),(1144,1179761),(1145,1966224),(1146,9150670558927857172680),(1147,14564384972),(1148,851282596235452572),(1149,16711885004),(1150,136351858401432),(1151,122060556394700),(1152,1071986465095508043),(1153,67103352950441142543343768),(1154,9298280542513307254996),(1155,14832853192),(1156,113643749955257344492765209),(1157,128658296430691),(1158,9150427335406357004440),(1159,9187577558973267247304),(1160,1914089222441615402),(1161,1914056233065988110),(1162,69520134534379144305860742),(1163,8486326530506415587462),(1164,1135043461982617789),(1165,842273747041968275),(1166,131956026245210),(1167,1094477526070509718),(1168,1094477526070542490),(1169,1139543212648243404),(1170,954875282531164297),(1171,119311374540934),(1172,8966117539351138853014),(1173,139104597270716),(1174,1044952773576482887),(1175,136905573990569),(1176,968374535333232778),(1177,118209782145162),(1178,999919527894032538),(1179,851278746333962378),(1180,157236001456153),(1181,1094498968359362743),(1182,828762948898070675),(1183,549711573031239281519109496970),(1184,563016481593032760),(1185,576511335945879578),(1186,9003105606939157643476),(1187,3357685765020355543046),(1188,1099011915513651410),(1189,1121518367436062870),(1190,8634076146574324023500),(1191,8633923006042299809964),(1192,96216865136753),(1193,7505387856700126030729720984199195),(1194,13356005721448725102666),(1195,14899601514),(1196,481935743770910742),(1197,14564294809),(1198,1558304301117038621),(1199,1053912687723634714),(1200,710654056295381875472164651030),(1201,134702725243050),(1202,157234122432534),(1203,8590319642),(1204,1099011914909311159),(1205,122609775304850),(1206,8590147606),(1207,70374851321878),(1208,8590114833),(1209,138546586230899),(1210,544983389170769934),(1211,396364600662482970),(1212,1121496924475957398),(1213,122060287451281),(1214,1085494518957400233),(1215,8781690634857772146863),(1216,3408000),(1217,576529479565672508),(1218,9597616150),(1219,576509136654090262),(1220,576517383058546710),(1221,70374851567638),(1222,71939757254709658328088714),(1223,576529479565672540),(1224,100616656593031),(1225,576509136654090295),(1226,837765199746654355),(1227,576493741612023834),(1228,576493191252230170),(1229,576491542320398358),(1230,999917878962176135),(1231,1035943925054292115),(1232,6494015102006911402119),(1233,14899970137),(1235,16711909591),(1236,120960977617098),(1237,1058442681200550027),(1238,157236001693722),(1239,130307027828941),(1240,13208413754460270772294),(1241,824256049930616982),(1242,19193348113),(1243,116010826260627),(1244,9335137998014074421417),(1245,15772475614),(1246,1121523865060974759),(1247,9187550532427432263849),(1248,8781690634856899731625),(1249,1121529913046130869),(1250,1396163716999209010),(1251,8966176093294126874824),(1252,8781695141208057888968),(1254,5111635216467800335646038409986182),(1255,9335169527061367193780),(1256,824258249557745814),(1257,1139547611231781084),(1259,1121522765482574024),(1260,1080992019110232231),(1261,1121529911972389045),(1262,9335115480016877248700),(1263,1558296054712582203),(1264,8966176069101917806726),(1265,9298276039463033012434),(1266,16175161566),(1269,73446966471072129072193565),(1270,8486502194534135013576),(1271,8781713157805590659276),(1272,576493741612089370),(1273,139104530301141),(1274,139104597409992),(1275,851278747542053002),(1276,14765744344),(1277,13873000952519625441368),(1278,136905372827879),(1279,101167352135815),(1280,122060287942813),(1281,8633918497494601515146),(1282,73148646126798443791212718),(1284,101167351906343),(1285,1414199006430904349),(1286,1540287703315832914),(1287,1540279456911474713),(1288,19193315345),(1289,1288079527045947421),(1290,76473708761184222754537672),(1291,133605831123122),(1292,40686628061198),(1293,16175128798),(1294,9298244511517399384205),(1295,9335151511563212128460),(1296,74962256325246109491986503),(1298,3210111812980367835146),(1299,702631917795377243),(1300,563008783400542222),(1302,134706416558269),(1303,122060555919505),(1304,122059549286545),(1305,186368428949510),(1306,132506654736553),(1307,24360697870),(1308,103373709524536906742333465),(1309,4722911482202137485337),(1310,19194306586),(1311,1288079527045734425),(1312,576511335945814042),(1313,1121523315976298665),(1314,73450729886136376067539078),(1315,999920078252826651),(1316,136903896260813),(1317,8523395679382683443335),(1318,1121529914053157077),(1319,1562797455048327190),(1320,284758551638698846532672381015),(1321,1139544860908806301),(1323,76171292834334579537576138),(1324,1878051077896093722),(1325,842272098110234792),(1326,8590147601),(1327,70374851321873),(1328,14765719767),(1329,34760602292582301121052759),(1331,76473745650166570851860680),(1332,1612345848116297815),(1333,1558314196654506013),(1334,1139543212648267957),(1335,9335169527061367455956),(1336,103366642786331),(1337,3039579),(1338,999917328870269063),(1339,8781713157805590683853),(1341,9335137999664952606893),(1342,9335169527061367455961),(1343,114852675792886373922201692),(1344,73148203422957272563351750),(1345,1103484725190959258),(1347,76171477315286115515269330),(1348,824256600088977543),(1349,1094504467595583690),(1351,1139544311555596466),(1352,1040432130579177622),(1353,15906463915),(1354,132506923163821),(1355,999917324843294791),(1357,15973703895),(1358,114852565094406983399596124),(1359,8670969634721742938251),(1360,1071983720075436198),(1361,1540279456910983183),(1362,71939794188743398882230475),(1363,8966180598543021744346),(1364,8781690607368437637255),(1365,73146985798218124566413458),(1366,8929066404872709161106),(1367,1139543212648243401),(1368,1288079525166833686),(1369,846779546028187787),(1370,1058449279075721355),(1371,73148203431966121018425546),(1372,1090000317138518221),(1373,12765664871794137030715),(1374,1139539910891774106),(1375,14765711520),(1376,73148535482366097423524041),(1377,414381199000289302),(1378,999920078253408331),(1379,9335169527061703000269),(1380,599233709365912283561411625098),(1381,599233709365916789913845137612),(1382,1103452285570842680),(1383,122060556394697),(1384,9335142504913780293833),(1385,1094477526137757862),(1387,71939646596776408078729384),(1388,1139544862318362829),(1389,8929061901822569136274),(1390,9187519002281500024982),(1392,1540294300318351379),(1393,9187564047073665220781),(1394,8781695141208057913558),(1395,9298280542513307295960),(1397,9298280542513911234761),(1399,9335124487215729164461),(1400,1121523314097250473),(1401,626472924366146514227314466984),(1402,5050894465311299362994449282572462),(1403,1139539913106481325),(1404,1139547609687875765),(1405,8929070911221921120426),(1406,1090000867967975594),(1407,576524531696156754),(1409,9334894775043940892811),(1411,842273747780214938),(1412,111611974123661),(1413,10402922518),(1414,1139539913106366621),(1415,1121523865061089449),(1416,1121523315305275561),(1417,9335174030111171870889),(1418,4169374034408971059206),(1419,14899937373),(1420,136903627743435),(1421,8929206035155875692742),(1422,12618090917005437370455),(1423,4722884453457749278807),(1424,576524531696156722),(1425,1121529912375042229),(1426,73450914358082912417685654),(1427,1085497268139040913),(1429,139104597278893),(1430,157233853972505),(1431,1067475172176052429),(1432,1094478076094898330),(1433,1121529911972421813),(1435,139104060399804),(1436,73450729886136926427553966),(1439,9335174029561080512725),(1440,134702725243034),(1441,9335169527061300281544),(1442,157236001693710),(1443,563012083009732650),(1444,8966135553199758278773),(1445,238050374803478),(1447,1121529913046376658),(1448,1288079527045980215),(1449,1094477525197996179),(1451,34760233285634986286137366),(1452,1121523315305160857),(1453,626472622208523650349258932396),(1454,12618090910408166268950),(1457,34760011924705551143452694),(1458,626471110866718633786099810516),(1459,1139547609419415733),(1461,1139544861915709645),(1462,252231819058159630),(1463,76473745654672369502593229),(1464,9335151511563211866289),(1465,1135041812513890484),(1466,108211921663782136115421254),(1467,1040428282691272873),(1468,12765561280206010277917),(1469,74962367014719950362837190),(1470,6936818045462168944774),(1471,118210788794518),(1472,131953610326070),(1473,1058448728716075162),(1475,1094503917571096746),(1476,114852675792881974466011165),(1477,224854087524358),(1478,222657211752454),(1479,14832697501),(1480,122060287836317),(1481,102816485294234),(1482,133605831155925),(1483,8965964399369407144070),(1484,1058449279075868826),(1485,1094503917571219669),(1486,981904030141407378),(1487,139102986346675),(1488,396364600662237198),(1489,1121528814138884313),(1490,8781695141208057569449),(1491,8670987650769452613770),(1492,1094478076094660755),(1493,139102986313901),(1495,1121529913046163637),(1496,968374537145409671),(1497,103366643761299),(1499,157236269916174),(1500,1071952929991278631),(1501,9335052420824927109274),(1504,1085498367852011693),(1505,8523382168583801094294),(1507,1135011021960126620),(1509,98416425255046),(1510,8966135548799832473746),(1511,8486502191235264069775),(1512,8486502191235264069766),(1513,1094498968963571890),(1514,1094498968963571893),(1515,73450582456316567458594962),(1516,8929066404873044705419),(1517,1040432681274695830),(1518,1135039063399309484),(1520,8855274904080005603375),(1521,111829918476942290041921591),(1522,1878064824006098994),(1523,9335169527061367193779),(1526,9298276039463032791218),(1527,1085464278964977830),(1528,1071983720074961031),(1529,1089992620221554834),(1530,38690238179429178918953002),(1531,1139531665762648237),(1532,13651113095330943262770),(1535,14630608971),(1536,1085498363892572331),(1537,102816283992218),(1538,136351858450599),(1539,8781690634858845749382),(1540,8966189605742276296870),(1541,15436791879),(1542,8966189605742343676070),(1543,102816753819818),(1544,1071958427885191337),(1545,76473487157030168680571050),(1546,995415378779332754),(1547,76473561178222231981219978),(1548,71937949244090909535092874),(1549,139104395583661),(1550,9335124487216131694765),(1551,1139539913509036205),(1552,8781492448434943377550),(1553,55919534564749182701256838),(1554,1085494518353567920),(1555,616567590146589204267715207318),(1556,122060220760224),(1557,8634076146023963771018),(1558,75264635254997872939532440),(1559,9187478466036227449016),(1560,8670987648018593210506),(1561,1058473471284658342),(1563,16175194339),(1564,1139547611231781052),(1565,8486321992267675230262),(1566,3357699280217485934598),(1567,9335151511563211866284),(1568,1135028616763613340),(1569,1080994218401956011),(1570,1139542662825058485),(1571,995413179554291858),(1573,8781690634856295686279),(1574,8781442908838773792903),(1575,6494042137350181625991),(1576,1071953480082710663),(1577,1004399485672153223),(1578,8228076619823022727334),(1579,1085496717980590253),(1580,623997044361407791257462661287),(1583,1067475718978773158),(1584,8929174493463661822102),(1585,8781704123665549222057),(1586,13577348635934797389872),(1587,1121528814205739184),(1588,1121528814205984944),(1589,1053963273782313164),(1590,914332989407846546),(1591,9150670557825929183400),(1592,1121528814339752105),(1594,1139544862318485692),(1595,1558304301117038618),(1597,1139544860908757149),(1598,13355929156955920621615),(1599,1094503917571219657),(1601,71939609680742224103784590),(1602,8043744303020015943879),(1603,56221839824645732097507474),(1604,72846562340434514563203248),(1605,1139539910958882909),(1606,1121524415823773900),(1607,4722780864068108902429),(1608,4722911482202070384665),(1609,9150548930945954291766),(1610,104580237416055584785391645),(1611,9298280542513307304152),(1612,122060287213658),(1613,1135035757280059467),(1615,8597218688323234226386),(1616,1071953480082833547),(1617,8929061902373466046630),(1618,15772401839),(1619,626464157735231702525732356240),(1621,1071984816164249742),(1622,16175055023),(1623,1040430481714544807),(1624,6936818041062713122950),(1625,15503966383),(1626,918845935957803149),(1627,14698152093),(1628,70374851321870),(1629,9298276039463032750258),(1630,73146875099735434166681735),(1631,132506721837201),(1632,13208386729564038815782),(1633,71939831077705953421156518),(1634,13208337187767973240879),(1635,1071953480082636839),(1636,599232499111769452597506064552),(1637,1135033558256771143),(1638,599232500440088165882096926854),(1640,101167351849095),(1641,75264635363083714307678375),(1642,74962256325246109491724454),(1643,1040432130981437511),(1644,126453501796454),(1645,1103480874954039442),(1646,623994324130726197704858771626),(1647,1630361895557619754),(1648,1139543212849234093),(1649,16174997679),(1650,120960977551514),(1651,130302598029450),(1652,465521978879489530049099808910),(1653,103366643605651),(1654,299606879753503323454850826265),(1655,132506990764208),(1656,76171477315281164759933111),(1657,1139543211641364653),(1658,623996742166819330510323900585),(1660,8892402616801242251433),(1662,133050571571313),(1663,133057014268018),(1664,842273747646120104),(1665,1135041812513841332),(1666,136904097628364),(1667,128658095980719),(1669,12618090910408166268953),(1670,108203325485551235583762502),(1672,113643749955257346237980728),(1673,500184299868763656465291255862),(1674,133605830647955),(1675,1099011914909573335),(1676,1094495120471548039),(1677,1932092074401251350),(1678,1085463728873414798),(1680,1094477526137757831),(1681,6899911046515666509959),(1682,224307956056136),(1683,8154424767462272884882),(1685,623997043402050974995499638963),(1687,828762948696760467),(1688,1058470170803429546),(1689,8670987630975357599883),(1690,1878064824006230066),(1691,626472622208523650349258932401),(1692,8781708649254872260778),(1693,76171182144862937689759914),(1694,999919527893614667),(1695,968375087236792467),(1696,1040432681274720431),(1697,8523238036351483216022),(1698,601709892007997355495731306649),(1699,9298280542513306992820),(1700,11437499272096421175318),(1701,8375664084311025746090),(1702,136901614297260),(1703,1139513522210095258),(1704,70373710807054),(1705,1094495120404078731),(1706,824254950418882710),(1707,846779546028318867),(1708,119857236893723),(1709,1288149350664855566),(1710,1292596872448065586),(1711,1139547611231748280),(1712,8486484121854260568154),(1714,963872585039691799),(1715,1035927973074952214),(1716,3431472739662302363654),(1717,1094502817254269129),(1718,183623408468015),(1719,1504258906229653551),(1720,1396163716999208998),(1721,1288061932712206361),(1722,8781447412438468468878),(1723,138554573168781),(1724,134702725259445),(1725,19193520150),(1726,19194372143),(1727,19193520154),(1728,1080965627274182828),(1729,109412398870107956040917039),(1730,837769598330101899),(1731,72541969418522507976229004),(1732,1099011913835569335),(1733,1040455773166362759),(1734,1076485117055426698),(1735,8781442908838773768327),(1736,157233317101585),(1737,1058449279075877039),(1738,69521278372144197561409710),(1739,1040432681274515591),(1740,76473598089726430331855014),(1741,13208337187768711438383),(1742,6936818045460759527558),(1743,1914089222441812010),(1744,8523413698179507732623),(1745,213858971246598),(1747,136905573728409),(1748,10134487054),(1749,1085466478122492072),(1750,132503232192687),(1751,136903962919065),(1752,8966135553199758000274),(1753,792729753094307879),(1754,1085498367583789232),(1755,213858702778378),(1756,120959970574489),(1758,139103120367769),(1760,120960775823505),(1761,120960977617050),(1763,1139547611231649980),(1764,4722884429816101527578),(1765,13872496542763753201720),(1766,157233853874183),(1767,1010267275345448851108805279782),(1769,136904097497248),(1770,2176950012070290743302),(1771,136904097136797),(1772,139104396075184),(1773,950361788171845811),(1774,4206317070396749398031),(1775,166029410254886),(1776,238047421874214),(1777,1089998668676251814),(1778,73451025250240728497700998),(1779,1085498367919120529),(1780,1071985917487882413),(1782,1040432681274704047),(1783,4612203994514123972650),(1784,111829881547431942942285874),(1785,824242854582894726),(1786,9335174029561348661427),(1787,1139543212647915689),(1788,1139544311555612853),(1790,1139547611097522349),(1791,576519582752784426),(1792,103916131229862),(1794,157236270161967),(1796,9335142504913780318426),(1797,8929061902373466005673),(1798,9150688575524450304180),(1799,481935191934722095),(1800,139104060145821),(1801,1630362445917011983),(1802,122060555886737),(1803,65288746528717261354729608),(1804,157242377297934),(1805,103916399558813),(1806,13651113095329869389874),(1807,8228076619823022727303),(1808,9298001285247925452954),(1809,8781442908838572326934),(1810,157236001693743),(1811,9335169496821240537242),(1812,130304678666394),(1813,1071953479478657070),(1814,11677990934),(1815,4722884447410435317786),(1816,11677990938),(1817,8781492447334156582958),(1818,9187573052623585460403),(1819,1121515067961442473),(1820,1121528813870096557),(1822,1425423),(1824,8781438404139701903502),(1825,8781492448434943303822),(1826,166029477404714),(1827,100065759387671),(1828,1085496717980688557),(1829,157236001628185),(1830,8781474434036165386382),(1831,8228072111824878878862),(1832,1139547609419391129),(1833,76473745663672971553325268),(1834,1121530462130831532),(1835,9335174031209408135340),(1836,10588949062300115591190),(1837,139100906021032),(1839,833266547921584281),(1842,9664061455),(1843,10134487087),(1844,981870491076804751),(1845,200662080110598),(1847,8043627195683057139850),(1849,8523238035800989048982),(1850,136904768684089),(1851,13356005721448725102683),(1852,73148793777319922036564137),(1853,4722848401019082498074),(1854,1121528813870317752),(1855,981902378725490711),(1856,27506161791550352840015878),(1857,1085498367852478637),(1858,8965959894120512241802),(1859,76472675437228434505547921),(1860,119857237680263),(1861,8670987650767372263578),(1864,134702188298408),(1865,119859250946183),(1866,837769592356388891),(1867,66498483964537087903039633),(1868,1121528812863299737),(1870,104576326562183575138156550),(1871,601707171445247327774319198361),(1872,235851351547918),(1874,1121529912375025817),(1875,851283145454321821),(1876,139100905865373),(1877,13651108582384393183282),(1878,71335294344913888814252206),(1879,9003105606937009897652),(1880,9187573055923462537397),(1881,1139547611097522381),(1883,1139539906462031975),(1884,98967926169768),(1885,128105185681579),(1886,108203104088588605979025455),(1887,157234122432526),(1888,8781695141206178603177),(1889,133605830926517),(1890,594281947880267333963476230187),(1891,828762948696744074),(1892,8043627195683594010770),(1893,1080990361923018823),(1894,10552240255272455888924),(1895,1035927978443661354),(1896,10552501459652729757722),(1897,8929075414271926919334),(1898,157233854144537),(1899,481935743770640398),(1900,188572351553558),(1901,8965959893569615552647),(1902,69521425950599285541626006),(1903,9298276039463033053394),(1904,19194404911),(1905,1103514962096447634),(1906,981886983817609243),(1907,1288149350664855574),(1909,8781690634856765464745),(1911,28790972463),(1912,83568722632727),(1914,130304208887976),(1915,1053939631262097546),(1916,73148720008353628869181578),(1917,10552627564842222018586),(1918,103371644061172647422779414),(1919,111225787635561995961163824),(1920,8634040080387332194393),(1921,1080995317913796655),(1922,8486484144393913065499),(1923,842273747645841542),(1924,74962256293718160435437736),(1925,1062978719843737770),(1926,86446682568592477694132326),(1927,9298212923639857995875),(1928,15772401710),(1929,8781708621766947348622),(1930,8966117539901095993546),(1931,238047489024038),(1932,70374851567633),(1933,119854485659731),(1934,1558374128561045530),(1935,10134610048),(1936,8929278100440655380518),(1937,103372086837060417840930838),(1938,1044962122311188655),(1939,1085468127255675049),(1940,16175054954),(1941,13355960682153648021546),(1942,1121516718168629403),(1943,76171477315281164759916679),(1946,139104597401805),(1947,842270998598467723),(1949,8634076146574324023435),(1950,594263813476572414138286964872),(1951,73148756843296081651089613),(1952,544750442739634438176733528204),(1953,8191345281056015605907),(1954,1396146674501730329),(1957,76473708734152178757460168),(1958,8966171584196203208917),(1959,918831641232777354),(1960,75264524673637914204905686),(1962,534854175943384603354314457224),(1963,76473450493254742402875596),(1964,136351656902713),(1966,576519582350270490),(1968,981863892194385942),(1969,1558296054712647739),(1970,414381199000559638),(1972,76473708761182573487096008),(1973,1288161996457754650),(1974,576510784042360857),(1979,9150404799263593086998),(1980,8191322754810601742471),(1981,8892402596457726746766),(1985,139103053750487),(1987,16913465473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21743b484570881 0x188650c80790ea2 0x37b433b8b510f35 0x1aac78e87910dd2) (w 0xcfc21587ad07a2 0x18e419982b9057e 0x302c29383590bee 0x159c26787bf0c42)) (q (w 0x1f141c885af0b0a 0x1f2c26687c10af2 0x161c0cb858b0a6a 0x6c0ed831b00ea) (w 0x1dfc54186388a4f 0x4ec09686cb0f5a 0x65c2c585270252 0x1f0430f80750b0e))) (q (q (w 0x1d618d81db099a 0x65c2738e8b0f89 0x76c2ec8a830df6 0x1f0c3df83dd0a2e) (w 0x16ec27984cf1816 0x1d47c385250066 0x4ec3d681290636 0x442293c4cd0f82)) (q (w 0x10ec0cb86d70682 0x149c30d8097115a 0x76c094813b0f5a 0xcc1ee85bb0036) (w 0x302c26687c10f7e 0xc6c03a8f870a4a 0x99c6634111899e 0x203c3a8879109fa)))) (q (q (q (w 0x1b640398079010a 0x145c31f843b0b06 0x1f043df803307ba 0x149460587c3099a) (w 0x133c18d80751f0e 0x11cc06985fc8a4f 0x1da430d81870242 0x149c06e80e5012e)) (q (w 0x6c26787bf0222 0x3e1c18d80330b76 0x28243cd401b80ea 0x374078809709fa) (w 0x4b43728527101e 0x302c00d877f14d6 0xcc29283dd0f86 0xc6c03a87cd1f0e))) (q (q (w 0x1f0426787bf0a2e 0x25c265401b899a 0x11e4477861d0b7e 0x1b5c1858a3f0ed2) (w 0x121c37486e30cee 0x3e1c01984ab07ba 0x133c3df87cd0dbe 0x1d600d84cd0f82)) (q (w 0xbfc39282b50ed1 0x229c2ec879b0b7e 0x184c5b541118c2e 0x13d408884d311f6) (w 0x13343e087bf0b76 0x144c0cc869f09ca 0x133c605801b06b6 0x113452741118c7e))))) (q (q (q (q (w 0x179c40386171e3a 0x1efc26681110f92 0x302c1ad80750036 0x11e41824111899e) (w 0x174c30b82b105a6 0xf441ee87c90bce 0xd6c60585130222 0x1f0426787bf0c7e)) (q (w 0x1d400d81db099a 0x1efc22688568223 0x21146454121899e 0x1b544408f1d090e) (w 0x65c3e483dd0876 0x48430b85f50bce 0x133c3df863f0222 0x6c0ed84cd0f82))) (q (q (w 0x1efc04b877f00ea 0x18fc2d84111899e 0x3c434e41218036 0x303c3cd87c90f5a) (w 0x13940f382f7128a 0x28fc2a285490ed2 0x1ba43728677118a 0x18e425284bf0912)) (q (w 0x65c1c882b9057a 0x159c2bc85870f8a 0xb94088888b0242 0x13343e084cf0f7e) (w 0x4463bf807503b6 0x1f0c3c88bdb0f35 0x139c04280dd01e2 0x1a7c3e483c716c6)))) (q (q (q (w 0x23142a284e5128a 0x18b424486e50d8e 0x133c3df84a5097e 0xe442b381110036) (w 0x1d409085790f8a 0xad626687c10efe 0xc1621d88831e39 0x13c476187c907ba)) (q (w 0x1aac3c8892d1a82 0x1efc199833f0f5a 0xe442b3801b099e 0x13343e085790f8a) (w 0x2e7c08882dd01ba 0x4842c38197056a 0xc6e3bf807503b6 0x13d41ee869f0609))) (q (q (w 0x18e42f783058f92 0x1efc16e80dd0636 0x6c26687c1099e 0xad45cf85790222) (w 0x76c0908587032e 0x1efa18dc77f00ea 0x13343e084cf060a 0x1c3c2a243058036)) (q (w 0x2a3c1e884e51e3a 0x3c418285ef0ba6 0xad45cf831b0f36 0x161c3e281970722) (w 0x1efc09085670af2 0x76c26687c1099e 0x28fa15ac77f00ea 0x11bc3b480e512c2)))))) (q (q (q (q (q (w 0x187422684d308f2 0x1d408882b51116 0x1f0426787bf0efe 0x65a03ac01b099a) (w 0x186447d85f50992 0x132420c41118c3a 0xad626388fb0c26 0x65c58680970609)) (q (w 0xad430b85350bce 0x76c26787bf0222 0x44603a84c70036 0x37407882dd0f35) (w 0x18e42f782bd060a 0x161c0cb8347173e 0x44444581210af2 0x76c26787bf098e))) (q (q (w 0x28740ba411180ea 0x2e8c5b982c10586 0x187430c84d709a6 0x3a0c0cb41218c7e) (w 0xc145d18617057a 0xcc2dd8121012e 0x1d408886df1f0e 0x76c26787bf0c7e)) (q (w 0x8842d940758036 0x65c1a08e29065a 0xcc2dd8121115a 0x76c31f86df1f0e) (w 0x4ec3d681290036 0x1f0403a812d0efe 0x2a0c77a401b899a 0x3aa431d8639065a)))) (q (q (q (w 0x1eb43bf801b098e 0x1d4094813b025a 0x6e26687c103b6 0x1d60b184791d31) (w 0x25e2d881dd0b69 0x24e2088c4e70fe5 0x39ac2bb41219cb2 0x76e508875082c7)) (q (w 0x19dc51f877f1462 0x6c0728b5d0dba 0x11943df844d0066 0x3e1c47d84790ed2) (w 0x16646f342b58dbe 0x21403c87910ea2 0x1da44fe8c0b1742 0x3e1c23287bf08f2))) (q (q (w 0x119479f86df089a 0x1f0448380330b76 0x23ec00d8475056a 0x190215ac6df1f0e) (w 0xed41d143058036 0x16ec00d8c968637 0x3e1c36f8033056a 0x241c52887c08833)) (q (w 0x106428b84db094a 0x2bac3e187c509ce 0x1efc18285970b2a 0x1b7c01985bb0036) (w 0xad424282b51f0e 0x1b7c7c380330b76 0xf7441e40338036 0xad6019861f0f7e))))) (q (q (q (q (w 0xc0c180c301032d 0x106623a888a860b 0x10da239c2550f21 0xd1c0c6448590aa) (w 0x65c4be8aaa8997 0x18d431c8587067e 0x30b2293c88b0066 0x179c4388b331b12)) (q (w 0x121c1e882b50f92 0x1efc49c866f1102 0x1f0444584a50066 0x7ac0b142b58ed2) (w 0x35f4170416383e6 0x2e5461b864083e7 0x1c1b745358036 0x16dc0e885270a1e))) (q (q (w 0x1f0c0f385970a52 0xcfc5318549032e 0x29f431c85670b0e 0x122c094813b0f5a) (w 0x1b6436a88c51102 0xe442108355089a 0x1f241ee84f50f8a 0x1f0422e87bf0a6a)) (q (w 0xd5c20b8923129a 0x11bc00d8033083e 0x2c7450d87c28843 0x113422e87bf0842) (w 0x25343e085350f92 0xcc20f84171246 0x2b9220fc3570036 0x10861ac88f7070a)))) (q (q (q (w 0x120a22ec4b51595 0x159c4408a7d094a 0x2c7453183dd0daa 0x1efc22e87c10722) (w 0xcc00d88f70f86 0x2b1a287c7c5089a 0x165c21045278986 0x149c491850f09ea)) (q (w 0x10863e4841f0066 0x139c794450f91f6 0x1b5445a85bf0f86 0xb843d045278036) (w 0x65c3b781d101ce 0x149c79180dd163a 0x1b52073c7bf07ba 0x1f6c77e84e71a6a))) (q (q (w 0xc8c06e89350f9e 0x74476982e1140a 0x8a410d8277032e 0x2143b588028437) (w 0x8a4073821b0f22 0x184c307862508f2 0x2dbc2cc8ad90bb2 0x161426188c70c76)) (q (w 0x119428780331d66 0x113420f87c90842 0x11943df83610036 0x143c75987c30842) (w 0x22fa073c4210066 0x39c41f860f109a 0x39e21084750066 0x86e1998e0f0f59))))))) (q (q (q (q (q (q (w 0x53c396860b0f19 0x18d42ec844d0382 0x19c3cd8f590066 0xefa0a7c0e70b76) (w 0x280c198805700ca 0x175c1e8848b0252 0x196c373814f04ee 0xe4427883590a2e)) (q (w 0xd140eb81e115a6 0x28542cc87910436 0xe1427b853d083e 0x18ec2dd80670f8a) (w 0x1dda0a7c03301ce 0x1a8c30582cf01c6 0x1e6c0d1814f0e66 0x113410d8ad31eb2))) (q (q (w 0x18ec31a85d90f8a 0x14f40eb81e10a2e 0x13dc50a85990f22 0x16ec0338385083e) (w 0xd2a0a7c03301ce 0x2f4c281832302be 0x107c23e814f0f82 0x18ec463801b09be)) (q (w 0x14f40c884f10066 0x39c2dd806709ee 0x3c4087414f870a 0x1efc04282e10f36) (w 0x1e440a78467022e 0x14f42cc81e103ae 0x113401984f7142a 0x39c2dd8067083e)))) (q (q (q (w 0x43e1c2801b09be 0x1f0c2cb85290c05 0xcc31d88c7021e 0x1e6c0788d66821f) (w 0x119c08b87bf05c2 0x1a3432b8f44822f 0x3d643cd81a30482 0x1da41358e650f86)) (q (w 0x65c0e881d9022e 0xcc463863b0452 0x16e412b85990f22 0x137c08785b10b2e) (w 0x39c2dd80670036 0x3740f786ac822f 0x45c59c82e10f5a 0x74412b85970f8a))) (q (q (w 0x65c1358e6503b2 0x39c463863b0452 0x16643c885b90066 0x2e82087c10f0b62) (w 0x165c28941179816 0x1a3c5d081991816 0x23dc3df844d01ca 0x107c1ac837f070a)) (q (w 0x16144ad87690f22 0x45a0a7c033021e 0x2140a78257184a 0x256c22687910ed2) (w 0x23dc3df841f06b2 0x45e019810f0b0a 0x65c2f784cb0c71 0x166465f88a104ca))))) (q (q (q (q (w 0x256c1ac8385022e 0x107c08785870b0a 0x6c26f80e70066 0x18ec1148196821f) (w 0x20fc6ec8a6d0a52 0x43c5578f690af2 0x16ec0338033083e 0x6c50d406781ce)) (q (w 0x1b643638d6e821f 0x95c38e41178722 0x24ec3d681ef0b72 0x10d421c83d11c8e) (w 0x16c42cc8791022e 0x1f0c1b089450c5a 0x1f143df810f09e2 0x11dc55783850f82))) (q (q (w 0x213425a84c71f06 0xcc20f80e700ce 0x341c7294067889a 0x222c23784650036) (w 0x11fc2a0803300ce 0x1dfc754863881cf 0x1da423287bf147e 0x11bc1ac84c308f2)) (q (w 0xcc03384191116 0x167c5218ae50c1e 0x43e033888b08ca 0x86400880af03e9) (w 0x11c5ab854b12a6 0x139c1b08a6309fe 0x203c36387e70e16 0x122c45a86d9118a)))) (q (q (q (w 0xf7421b86d51102 0x298c3e140af8722 0x19dc08780af0b4e 0x8dc22684370dba) (w 0x1f241ee854109ea 0x222c23287bf01ce 0x11943df80e500ce 0x19c44584790ed2)) (q (w 0x39e0728768815f 0x222c23287bf08f2 0x229421b410f80ce 0x1efc22683dd021e) (w 0x222c23c876908ca 0x43e057879100ce 0x13942a2887b0e21 0x1f244e98e530ace))) (q (q (w 0x1da423287bf021e 0x11bc1ac84c308f2 0xcc03384191116 0x2bc3c8839108fe) (w 0x10dc42a817c815f 0x2cbc25083d10252 0x7c46ef410f876e 0x194c2cf81990f22)) (q (w 0x1afc285851110a2 0xd8c1ae8c0b0ce6 0x394220817d06b6 0xea423c8769089a) (w 0x18d4307854109ea 0x2bc3e0801b1e7e 0x106423783590986 0x1f241ea83e10066)))))) (q (q (q (q (q (w 0x19c44584650f7e 0x4a4072817d090a 0x1da43df844d126a 0x6c20c835908f2) (w 0x119405787c108de 0x1e4208bc0671116 0x22d472588bd1e4a 0x1b6436a8677118a)) (q (w 0x113407284370dba 0x13d423c87690f7e 0x119479f86350c1e 0x11bc1ac84c30036) (w 0x19c44580330832 0x126c2008007124e 0x6c55b811707a2 0x11bc1ac84c308ca))) (q (q (w 0x1f042a084191116 0x45e0338033015e 0x45c4e980e5021d 0x113400d80af0f82) (w 0x11e43b484650f7e 0x222c23783590986 0x2be01980670832 0x1f0407286cb0241)) (q (w 0x274c31d87c91572 0x130c05787c50afe 0x11bc3df876906b2 0x222c20c846508f2) (w 0xcc30f844d00ce 0x131c0c484dc80cf 0x1da43958486815f 0x1b5433b8881147e)))) (q (q (q (w 0x6c1ee8b5d0dba 0x302c220410f825a 0x222c4bd852b0ed2 0x45e00d8067085a) (w 0x243c4d789bb143d 0x179c08b884d13ea 0x4b408787c91112 0xcc00d80af0efe)) (q (w 0x1f1c478888b00ce 0x238c4bd8750821f 0x6c08780e50ed2 0x13e43e1410f80ce) (w 0x394c2d489bb09ca 0x325421787c50f92 0x22043988f6312b2 0xad433786710f5a))) (q (q (w 0x25ec3b480e5147e 0x222c30f84a5097e 0x43c216847f0f8e 0x19c057877f025a) (w 0x6c26d801b0066 0x1e42087c8f300ce 0x16fc04284e712ae 0x1b8c33b830b02fe)) (q (w 0x4b400d84870dd2 0x16ac41a8790822f 0x158c4f781e70b3a 0x3a743e2838b0106) (w 0x19bc4408c770912 0xf4422380dd02fa 0x185c2ec862d022e 0x13cc3e18381025a))))) (q (q (q (q (w 0x2b04540877f0f92 0x130c263802106ea 0x6c252884d097e 0x11fc3e380670066) (w 0x136c445810f0f7e 0x187c64c80670036 0x43e033801b0066 0x2f8a08bc28305a1)) (q (w 0x53e64a812194e6 0x27e20afcc9f0c2d 0x231c42941c1896a 0x170c53984868437) (w 0x3822135c2770252 0x2b4426242b5896a 0x12d4426883d0042 0xcc087861f094a))) (q (q (w 0x1d4403c84db06ff 0x19c270818b030e 0x2141bf43d58036 0x2a041c08cbf0f22) (w 0x131c4268021031a 0x43c27084b5097e 0xf5400d803300ce 0xdfe00d806709b6)) (q (w 0x1da41eac1870efd 0xf860c08bb701ca 0x145c2728a690f85 0xad441f8f57154e) (w 0x1cc426185790b2a 0x12d43e083e10ce2 0x13841bf87bf09b6 0x6c0198067021e)))) (q (q (q (w 0x12d426387c1098a 0xcc03384db094a 0x15c46942b58036 0x256404e87ad19ce) (w 0xe1c31987c50f82 0x129425a884d01ca 0x1da42db85b51bb2 0x2bc0c5826709b6)) (q (w 0x1e43c887510b32 0x1efc15a8073010a 0xcc00d84e106fe 0x272200dc10f00ce) (w 0x3b343c040338a4a 0x26fc58984f480cf 0x2be29988890b2e 0x227a087cb171dad))) (q (q (w 0xf7421d42b58036 0x3b9c13987b086ff 0x9b4111863a84e7 0x3152136c5871176) (w 0x7f40cb43878356 0x2a9c25f8b6487c3 0x106627784cf099a 0x2bdc55e80630635)) (q (w 0x283a031c63f1bd2 0x12ac4f5441f88ae 0x23247618cae8843 0x2e9c155805f1a66) (w 0x133431f84ef170e 0x368464142ab840a 0x3902216c63f19aa 0x1d2421d442f83fa)))))))) (q (q (q (q (q (q (q (w 0x12161a18bf68883 0x23ea24dc01b1049 0x132e30d84d316d6 0x140e14c8d2f1d09) (w 0xf1a285c1991bbd 0x10ce364817b0866 0x8f2287c4cd0f81 0x6c4c045119002)) (q (w 0x14d600d89668a4f 0x31dc3e98e2f0fe1 0x18fc4698e308a97 0x6540c88ef5045a) (w 0xd0c31d8e290252 0x160e5f289808ac7 0x6c2b1458b87ba 0x122c1cb8e808ac7))) (q (q (w 0xd7444084a9094e 0x1af44c0874b06c6 0xacc2e943978722 0xf741cb42c18582) (w 0x169e0bc8790872f 0x122c0bd83c50875 0xb841f1861c8b53 0x16ae488874687c7)) (q (w 0x126a2d9ceb90659 0x65413745f58cb6 0xa41b745f78326 0x185c1eb861c8bfb) (w 0x15a4322898287af 0x31424c83fe8c07 0x3b0c19585d7142e 0x8b46c944998526)))) (q (q (q (w 0x29c127460b8462 0x31c15040a784a2 0x185e23b897a8c27 0x197a310ce15109a) (w 0x36d442646258036 0x19be0c388368c8b 0xa4c26c8c470ba5 0x16aa339c8e90326)) (q (w 0x345469345ab8722 0x13c2346c32b0bae 0x3c72347c329040a 0xf7439a469d912e) (w 0x1a8e3d3879f0f46 0x9041218ec517c1 0x1ab64d887c28d57 0x12400781eb1161))) (q (q (w 0x196c4b6817f063a 0x1aa64c086a9104a 0x263a1e5c3cb1a49 0x13bc5d346d58bb6) (w 0x118e2318f4a8db3 0x1b7624e8c6d093d 0x133c4d3846508d5 0x2f2c02d824c88d7)) (q (w 0x2d6a36fc0f705b2 0x21c13a46e5988a 0x25b213acca104aa 0xe5c3ee46e98036) (w 0x1c3e45a85268df7 0x1c763fa84ab0f0d 0x1eda391c19910b5 0x2662395c7dd0276))))) (q (q (q (q (w 0x9945bb47338506 0x1fc40f7823c8e6b 0x10740b947498f72 0x1ee66fb8dd88f1b) (w 0x206a401c14b0659 0x8142ce825103a2 0x18e44b18afa906b 0x29b43dc8196906f)) (q (w 0x2ddc2798c309077 0x20d41028263010e 0x214e0618e68908b 0x215623884771685) (w 0x2d1232cc5190cb1 0x40a080c0f10202 0x3c7a42dc4651b4e 0xe14695485f8036))) (q (q (w 0xa646a3853b06aa 0x36ac5f7453b851a 0x36a243dc28d1e4e 0x139c59048838036) (w 0x1c3e38785c2910f 0x6c733488b87ba 0x393413288f2911f 0xa3470f81611d72)) (q (w 0xb5431f8f0719a2 0x2286585832c912f 0x374451c01b1c59 0x391244bc897114b) (w 0x6c2ab48a79002 0x100420b861a9163 0x1b2c3e048bd9a06 0x3ae411488a0917f)))) (q (q (q (w 0x6c06e81dd032e 0xa3416a82991a8e 0x232e2b487c49143 0x16b239fc01b0e7d) (w 0x1f3a469c01b1196 0x6243c08c2b025a 0x236e09487530142 0x10ec3f883dd0fb5)) (q (w 0x79c1e083c30a92 0x236c716824d1856 0x25b444f8129012a 0x1d1436b8527119e) (w 0xd841bf40958036 0x234c46580948783 0xee465a40958e7e 0x274112820c8a93))) (q (q (w 0x1f1c04a87cc8e7f 0x7c66882d901ba 0x3c1c07f88bd112e 0xa646a38517052e) (w 0x256450828d05aa 0x1f2444ec89d0f7d 0x21342428a669143 0x378c296852b032e)) (q (w 0x12162618484917b 0x7944b682491041 0x30fc31d89af0c1e 0x25b2410c4850986) (w 0x20841918c2b117e 0xd5c2008485032e 0x200a200c61f0036 0x7140cb84c703f2)))))) (q (q (q (q (q (w 0xd6422e853709b6 0x100447d861d167e 0x25432088bd0b42 0x37414682970532) (w 0xb400f80ff05b2 0x7e78382d5112e 0x7c16c881b1145 0xb5406e8f0719a2)) (q (w 0x19042cc88a2803f 0x7e44b801f01ba 0x40a04ac20310f5 0x22920e2c45f08f6) (w 0x25600f82d9012a 0x10063ef8bf90fb5 0x4b43c58bf90f0d 0x4b43ec445f8802))) (q (q (w 0x25b445a845f0f0a 0x10da22fc01b0a4e 0x1efc410c989112a 0x6c3a286d7112f) (w 0x714516839c917b 0x65c0ee861d0c32 0x2df442f86690452 0xa5c14c814709a2)) (q (w 0xb5400f8005051a 0x2dc42ec845e838b 0x232e20d84028cd3 0x18744658cb3193d) (w 0x71423284cf0c36 0x1408182d50532 0x7163c88297003e 0x51c36f859f0cd1)))) (q (q (q (w 0xa6413b8b7d0c82 0x80c0e2800501ba 0x7c16c8683194a 0x14ea334c0950f22) (w 0x217c449824d03ba 0xb5414682991a8e 0x7c101809505b2 0x14ee5598668812b)) (q (w 0x14dc6528bbb08bd 0xd1458181590cc6 0x37413b83230686 0x17643c88095003e) (w 0xa5c07d8da711a2 0x71423c861d0532 0x1e4404a853b05aa 0x824446401f803e))) (q (q (w 0x3ee0ff8234812b 0x1ba200fc88f003d 0x716094815981ba 0x2bf20ffc85b0c35) (w 0x1a8421e439f873e 0x133c3df443d8412 0x14ee1028f0a88bf 0x2092331c29113a1)) (q (w 0x28fc3df46699d42 0x196c3e087690efe 0x282341c01b104a 0x22b40cb46df8312) (w 0xe2c4aa485b83a6 0x223617c8eb090bf 0x232e17f84790c39 0x3d92468c8fb0c39))))) (q (q (q (q (w 0x12d40a548d381ca 0x23a600f82e091b7 0x33aa477c0271db5 0x216a487c91b0446) (w 0x2a42dc9210446 0x363449d491199d6 0x2448d80c1121e 0xb8c42d8b30921f)) (q (w 0x291242dc29905ba 0x216c68a88af0a0e 0xa64003890f05c6 0x243e04e88008a0f) (w 0x1efc3e48df10f81 0x1f2248dc7c50f86 0x6c3e287c3110e 0x248e01d809c910f))) (q (q (w 0x304a493c2651469 0x12d447f492d832a 0x310c496858e91ff 0x23a647482da925b) (w 0x13c24a6c1b105fa 0x112e5e983f70896 0x21da342c5990d09 0x134478a487789a2)) (q (w 0x25662f385ce92af 0x3d0a4b0c59b1819 0xd5c37e496789a2 0x24f617b893c8dfb) (w 0x2aa225dc4bb158d 0x1404488497b8b3e 0x260e2cf8ba49223 0x24524c7c3bb1e7d)))) (q (q (q (w 0xd4c7bc4915800e 0x18e2478062934b 0x27b2247c60b0a75 0x16640d0460b86aa) (w 0x24fe004893e8343 0x19124e5c4cf1851 0x11e442a46458b2e 0x1636496858c90ab)) (q (w 0x23fa2eac5d50d19 0x6c7bb468d899e 0x15f62ce857c91ff 0x22aa04acab50129) (w 0x6c79046478c8e 0x24b62ca8f569157 0x2bca321c6430da9 0x119423146d585f2))) (q (q (w 0x27460c58dae88c7 0x3b3a353c25f0d4d 0x133422e49d58036 0x15f6102857c88bb) (w 0x30e24f3c1471e6d 0x396c1ac86390776 0x27a62f3852d0a56 0x357a11dc0f10475)) (q (w 0x3c4c3c849eb9d82 0x191a4f6c073010a 0x95c39149f588ae 0x12944408b788e47) (w 0x1e424fec98107ba 0x8045d34a058356 0x28265cf8196940f 0x315c0cb85291305))))))) (q (q (q (q (q (q (w 0x1b646c28cba941f 0x3c240fe848f183e 0x123e2778a0f032e 0x942507c59313dd) (w 0x16c2128c8b91a76 0x153c2bd85b51d76 0x2e9c350832c8af7 0x1540ba45b18c7e)) (q (w 0x4f20a6c151029a 0x26c138413d868a 0x260c0ee8b7684e3 0x28561d383be9307) (w 0x1b6250ec58714f5 0xee42ad46d983fa 0x5fa511c63f077a 0x542515cd5b1dca))) (q (q (w 0x9445d34a2d8d42 0xa742eb42518c7e 0x7444d9429d87f6 0x54602d81509367) (w 0xa2a51acc9b0fc5 0x209c139428b854e 0x28fe4138a2a854f 0x393a2bdc57b1259)) (q (w 0x1e42521c07301ba 0x2145b64a459c9e 0xe8a527c79b0ed2 0x8cc02a85610772) (w 0x29460398a3e8773 0x29566e3823113a5 0x1c42464ca511191 0x97c4d547119696)))) (q (q (q (w 0x1d4478c87ac94a3 0x2b4a531c01b0f82 0x21e60d5887903b2 0x20d204bc63f012d) (w 0x29960c0879100e6 0x266c44f81390191 0x3260718f6d12da 0x5ba533c5ef18f5)) (q (w 0x2fcc251414d829a 0x3bd42b24a698942 0xbbc6764a738ab6 0x1d42177c45908b6) (w 0x61c0c5877f14be 0x2a942ad44598036 0x116e270863f09c6 0x2a52fcacf11e9))) (q (q (w 0x24f617b893d103e 0xc253cc0f10f41 0x2a2f5c5eb1386 0xe84223849f017a) (w 0x133c4ab83f7133a 0x29ee2f58a729387 0x10dc21a836114f1 0x9d610382749507)) (q (w 0x302c3cd8e470cb1 0x3d643e587c30f8e 0x6c4c487c28cb3 0x14041068822950b) (w 0xe1e1328386951b 0x2852256c3b30959 0x28c44e54a1580da 0x28c60f385aa9397))))) (q (q (q (q (w 0x1d2a54cc2ff1b4d 0x12fc6464aa58036 0x2aae5d58aa98986 0xf745d584a51549) (w 0x2abe00d8e2e954b 0x4a4098832d0f69 0x8845528787155e 0x2eac2528229098e)) (q (w 0x2a965d584b50f82 0x1e72559c01b0e8d 0x2acc3638cfd04be 0x12d43ef87f70722) (w 0x30e43f487f11756 0x14c45528229045a 0x1e765d58aab109a 0xe043ce8b1b0f7d))) (q (q (w 0x8b461c84bf109a 0x1e765d584b50452 0x1e7c3cc801b191d 0x3c5c38147f78ef6) (w 0x120a381c1a3198a 0x1f6444a87b30242 0x1e9a090c7f70e06 0x1e4409087e90e06)) (q (w 0x2a0404a8cc90f7e 0x13cc60f89dd1df2 0x1844426852b0702 0x2bf431b838b0bb2) (w 0x65412b85170f3a 0x131c25282210322 0x8b461c84c3097e 0x4865d584b50452)))) (q (q (q (w 0x8b4381cc390f91 0x53c41e479d8452 0x18dc2ec861f0f36 0x53e5d58229045a) (w 0x1dec1ee82830b05 0x12d4263814f0f06 0x8b431b85d91756 0x1d8a0a7c01b0452)) (q (w 0x12943c183dd11a6 0x232c5d584b5098e 0x1f02090c121029e 0x1e7400d812113fa) (w 0x1f02090cbab096a 0x1eb20a7cbab096a 0x1b8c1858e1d1152 0x53c1ee812d090e))) (q (q (w 0x18dc2ec84a50442 0x53e114822d1756 0xcb419483dd04d5 0x8840a7877d0f06) (w 0x176425a84c7094a 0x8a41168bab0c6e 0x4863df879d0242 0x33320a7c01b144d)) (q (w 0x3be42ce8009114a 0x133c25a84c30aba 0x53c3e2426b89e6 0x1f0426384a504d6) (w 0x21341b38369096a 0x30e409084cf1502 0x12fc1108229045a 0x273a090cbab096a)))))) (q (q (q (q (q (w 0x8b425a81950042 0x53e0908bab0452 0x3952135c3611a19 0x370448e43699656) (w 0x65c5d58ae2890f 0xda42f9863f00ea 0x3b2203ace51090e 0x2d4093889b01a2)) (q (w 0x49415d811e86d3 0x17ce6758ec8890f 0x1b8e00d89011481 0x4b409d832d0ef9) (w 0x20a411286e30252 0x18fc029807119ce 0x135426184c7094a 0x22b472d85b2844b))) (q (q (w 0x4a4096813b0efa 0x214c19445b383b2 0x3740c1477b865a 0x6c26984d5090e) (w 0x17c18d477d80e6 0x65c11686e28f07 0x7642d9877d1d72 0x129431f82250146)) (q (w 0x89628784d5098e 0x65c7aa82f7020d 0x8ac7a780050012 0x89404d80a103b2) (w 0x130c25f84c7099e 0x13ca112c4d309aa 0x15e42b285f71a82 0x1b6c1bf45b38c7e)))) (q (q (q (w 0xe241ad88250e92 0x163c13385af0f22 0x41c16d81990b66 0x152412b800500ae) (w 0x6c04d80a100e2 0xdfe3df819501ba 0xb6c05187230f21 0x2c0838053010e)) (q (w 0x174c1bf8073004a 0x3441b4863707fe 0x2d415f82c31136 0x133c1128127024a) (w 0x130c25f84c7099a 0x143c00d84d309aa 0x2d64798053909a 0x145c3e18c0b09f1))) (q (q (w 0x20fc398841909ca 0x13143388ad1125a 0x133c3a88079176e 0x131c26184a5099a) (w 0x143c05a80d1909a 0x14e263877f00a6 0x28aa05ac4cd14c5 0x238a112c0850bea)) (q (w 0xfc3bf875101a2 0x131c2878053109a 0x14e6ac8ee4807f 0x1334263801b054d) (w 0xa9e4b7878a81a3 0x65c3a58abd0f0d 0xf745618129025a 0x25bc3c042a7854e))))) (q (q (q (q (w 0x129426780d1054e 0x1d8a153c4c70036 0x117c07287750dc2 0xfc26384a5054e) (w 0x7e43bd42a78036 0x4a40298c210686 0x155c3c982bf92da 0x1f3c0cb876d01ca)) (q (w 0x6c267863f054e 0xa9e26684c7007e 0x1d5449282630141 0x1e4c44f807300f2) (w 0x1f3c3b680e50aae 0x135426184bf099e 0xda6266803f0036 0x1e443a588350f0d))) (q (q (w 0x1d8c3c58e4b07ba 0x25b4039812d0f02 0x129426780d1113e 0x196c1b484c7007e) (w 0x2d6a1bfc01b104a 0xbf419082050b6e 0xb8c1278a2b03c2 0x393c0d5807305c2)) (q (w 0x13164d981910c7e 0x19e0428bb700cd 0x1dac262850f8f22 0x209432d837f01ba) (w 0x131c01f801b099e 0xa9e1538369099a 0x80403183b90469 0x133431f8581157a)))) (q (q (q (w 0xafc3c840638686 0x1dac00d82358aae 0x131c31f85d50532 0x133401f82a70686) (w 0x161c46a42bf899e 0x8d63b5823486d3 0x8d471385010a05 0xd0c00d863f061a)) (q (w 0x8d42958888846b 0x134c26382bf09e2 0xfc0cb8063109a 0x18e26782a7099a) (w 0x1e4411ac085147d 0x6c073896c857f 0x133c01f80e78f7e 0x1334263806300a6))) (q (q (w 0x1d8c4ae877080c7 0x209407286e70eda 0x14c26787bf12da 0xfc00d84a5099a) (w 0x179c497437f898e 0xffc060891e8773 0x20f2262cd890366 0x187c61f896d0d96)) (q (w 0xfc3b581910036 0xdfc4a284f1098a 0x18c26784cd097e 0x9dc5274503854e) (w 0x18cc1328791129e 0x3d64281809719f2 0x18fc4a284f1098a 0xfc26184bf099a))))))))) (q (q (q (q (q (q (q (q (w 0xee41bf8191099e 0x140e26982a700c6 0x4a4195827711fd 0x152600d876b12da) (w 0x2a342f981ab05c5 0x140c31885490532 0x131c26684cf06fe 0x18c1dc8191007e)) (q (w 0x24521bfc4d3054e 0x116c2f98ec909de 0x131c266862d0c62 0xa9c43c84d309aa) (w 0x3652281c37f00c6 0x21e42818d89098a 0xa9c25f84cd099e 0x26da262c37f00c6))) (q (q (w 0xffc2a8899f1822 0x25142e986370832 0x12fc26684cf0c7e 0x13141a5837f054e) (w 0x140e0318191098e 0x78462983730711 0xb6c17181df03b2 0x13bc42682bf0356)) (q (w 0x1314281862d08b6 0x131c00d84d5099a 0xdfc26982a7099e 0x290c515445b80c6) (w 0x8d43c8882702fa 0x133422d829900a6 0x18c15384c70036 0xfc3b580d0846b)))) (q (q (q (w 0x215a068c4cf046a 0x1efc3e584571816 0xdfc20c82a688b7 0x13167258a648833) (w 0x81431987830ac1 0x1e42281cb99106a 0x116c09485030cb2 0x34420c87bf0ed2)) (q (w 0xdfc3dc82350ed6 0x18fc15380630772 0xfc26984cd099e 0x1f7c064877480c7) (w 0x2c2c5cc40d18f4e 0xcfc00d85570f22 0x133c01f876b00c6 0x31d42f78e08846b))) (q (q (w 0x1442153c063099a 0x2440cc87911b0e 0xb8c0f3820500e2 0x17cc19488751d12) (w 0xa9c11a828d1a9e 0x135426184c7099a 0x18c19f81950036 0x1e7c2d587a2846b)) (q (w 0x3d645f382cd0ace 0x2d9a153c2770036 0xcb40f382a7115a 0x1a944b681291a9e) (w 0x1dac19f801b0c7a 0x394717876c854f 0x1f4a1bfc96d1df6 0xdfc3c087cf12ba))))) (q (q (q (q (w 0x18f441286770dce 0xa9c1468d4f0252 0x134c25284cd099e 0x18c263803f0036) (w 0x19cc4a742a7846a 0x8d415385ef0526 0x18c0ca84cf067e 0x133c02980e680c7)) (q (w 0xfc26380e7899a 0x394374403f80c6 0x138a031c4cf0f7e 0xa9e22c823590aa) (w 0xdfe00d873d0d39 0x1efc01f87c1054e 0x39c2668053099e 0x106632d8432854f))) (q (q (w 0x2092219c3611361 0x27b4577838b0832 0xf44160834b11f2 0x116600d87bf0c7e) (w 0x10ce3ec84330fc1 0xb744a384530f51 0x37407880ef01d6 0x116e21a843b081e)) (q (w 0x250c22d83c51455 0x1b9c36d865b0916 0x10cc3ee44c3904a 0x13bc3a287310986) (w 0xae47618da709ca 0x1efc01f8b9f0bde 0x130e2668053099e 0xd2c47c89ed147d)))) (q (q (q (w 0xfc31f84590986 0x1334029801b099e 0x232222cc2a701ce 0x8943c844c38036) (w 0x133431f834b0986 0x20943738f1c8987 0x6c26182c107a2 0x116415384cd00a6)) (q (w 0x1cc04285c68583 0x133451f44598c7e 0x98c04f44c38036 0x1e41de87510316) (w 0x130c03980850f22 0x39c01f82c10c76 0x3c46aa874c813f 0x21743df896d01ba))) (q (q (w 0x14c00d84cf013e 0x2143c88079099a 0x27e073803f0986 0x65c77a822d08b1) (w 0x17bc261809f0a07 0xfc160863b0c72 0x99467c409f854e 0x18e42c285ed057e)) (q (w 0x64c0c8834b0c76 0x133400d803f0c7e 0x1d3215fc09f054e 0x2094078865b136a) (w 0x1e446a082c192da 0x13c415c885d044a 0x28242f78a8f0c72 0x15e42c28587032e)))))) (q (q (q (q (q (w 0x6c26787bf007e 0xa9c07384cd00a6 0x27c10d82bf013e 0x1d5a029c03f0c7e) (w 0x27e3ad875f102e 0x13bc10581af0859 0x23ec1dc40e78c7e 0x18e4161816e8437)) (q (w 0x39347438197068e 0x1e443aa80730312 0x1e7c7258a110302 0x133431f81290276) (w 0x14c26787bf007e 0x1d447268790844b 0xa9e039879b010a 0xae62fa822502f9))) (q (q (w 0x209c15fc8050ed9 0xae626682b90036 0x2c7c161c4e915fd 0x1bd42578413081e) (w 0xe4c32486510dd6 0x1cdc2458f63071a 0x4ec1ee849b0dce 0x3ac3b687750036)) (q (w 0x187c15c80ef01ca 0x1efc266805302a6 0x89449c4153899e 0x89626787bf01ca) (w 0x1cdc1c885030831 0x2c341a487710c76 0x4ec3738a67032e 0x1cc52242b98eda)))) (q (q (q (w 0x37415c882d1c0a 0x8943b68765057e 0x1efc26688250cb6 0xfc0298153099e) (w 0x24243f941538036 0x24243f042258ee2 0x1e4411288cd0eda 0x1cbc167819918be)) (q (w 0x1d142b388cf0d4a 0x237431d85270c7a 0x295458683490bb2 0x3bc401f84cd1656) (w 0x6c26787bf02a6 0xebc1e942b980a6 0x31dc1be807f0106 0x1cdc303880b02f6))) (q (q (w 0x196c3b687770276 0xafe3a2872f104a 0xafc48480c90fc1 0x1cbc2938881044a) (w 0x23744cd82790e8a 0xd42064c01b1de2 0x14a43938a1f0752 0xddc20885130bc6)) (q (w 0xf4421d843706b6 0x176475785d309e2 0x9dc13c81990192 0x187c46e899b059e) (w 0x1a942dd82c50c7e 0x6c41286db0c7a 0xd6c4f540c99de2 0x113427884390a5a))))) (q (q (q (q (w 0x3242f3892f1d5e 0xb1431f88250db6 0x86a064c01b1de2 0x86e01f89d30afe) (w 0x8964c4880b0fd5 0x115c1438d110ee5 0x1d1439782250f96 0x176407388dd0036)) (q (w 0x3bc446f8f350afe 0x133c0cb821b0f7e 0x896029803f14ce 0x32443b988150edd) (w 0xafe4c587e0850f 0x133c3df84cd050e 0x27cc4dc42878036 0x6c15f43518af2))) (q (q (w 0x1f1c32387c2857f 0x1cc44d8438d88ae 0x1dbc1d7c74506c2 0x3abc272838d0ee6) (w 0x237400d82870bb2 0x86c15f822506a2 0xae40cb82c50192 0x3bc4029803f14ce)) (q (w 0x133426787bf02a6 0x6bc2228790850f 0x39c7578d990332 0x8941a8828709de) (w 0x65c064821b11ba 0xfc2668a670572 0x54c77882c500a6 0x342064c4cf0f7e)))) (q (q (q (w 0xb144cd828304f2 0x133446e80d18036 0x133c3df81531de2 0xb94068421b8192) (w 0x1f22068c7bf1de2 0x149c45a87c117c6 0x133c3df84cd0bb2 0x2282112c0c902a6)) (q (w 0x186c22688250db6 0x86c00d822501a2 0x13340a98ef10192 0x3263d684cf0f7e) (w 0x1bc08f803d032d 0x5d400480bd0466 0xd5c06a814d02de 0x2172068c5fb10ca))) (q (q (w 0xfc0ba8ca700da 0x35602980c9030e 0x35408dc11b09c5 0x14c06481870322) (w 0x46c0ba411f807e 0x18ec08f81970466 0xfc02980c9030e 0x61c2648db88237)) (q (w 0x47e01f80530192 0x6643cb89fb0a25 0x1a4c3978241114e 0x3a4c1b7863d0e8a) (w 0xef42718171089a 0x18fc2c7880106a6 0x6c0c384cd099e 0x54e04282370bb2))))))) (q (q (q (q (q (q (w 0x18ec0a985851b71 0xfc06481870c72 0x3a4c0b8415380a6 0x163c23b836f077a) (w 0x77413284e30a26 0x54c3c881af1986 0x61c26684cf0c7e 0xfc31d80530192)) (q (w 0x13bc6a28bcc82a7 0x33c4b584cf02a6 0x14c0648187194e 0x54e01f86390bda) (w 0x5be6aa811309c5 0x161417081990d55 0x214064895b0226 0x2f340b7879109c6))) (q (q (w 0x329c067896b09e2 0x54c31e86930bda 0x46c08f81970036 0x61c31d863901a2) (w 0x133401f80530192 0x1bc02b85648227 0x54e51681711612 0x1e4422c88010481)) (q (w 0xb6c0cc81ab03a2 0x3a4c037817082df 0x5bc0928107000a 0x15444ad83590086) (w 0x15e42bf81530b92 0x18fc31e86930226 0x329c06785ed0036 0x34408d811f032e)))) (q (q (q (w 0x3240c3863b0c72 0x133c266803f00a6 0x5c405b81508087 0xf442e83bd0136) (w 0x18ec08f81970086 0x3240c3803f099a 0x17f4289404380a6 0x28c27881dd03a2)) (q (w 0xd5c1de89450136 0x18fc317885d06a6 0x61c01f84cd099e 0x1be064803d00a6) (w 0x285404d805f077d 0x1334037885d00da 0xf40298187007e 0x7b41e9406f8192))) (q (q (w 0x8fc1ae84330f66 0xf1c3858d6f1506 0x1b2436d86930e62 0x2644412863d0e8a) (w 0x82c04884e5001a 0x98c22680730f22 0x26c1c5805f04ae 0x39c1df80a309c6)) (q (w 0xea446f857f00da 0x1efc01f84cd0c7e 0x6c0298187099e 0x1bc42e80c9007a) (w 0x14c1a480c9007e 0x1d5c1d7875e80df 0x13945a440b7879e 0x1f1c1e780b7013e))))) (q (q (q (q (w 0x1efc271844d08e2 0x6c334409f8036 0x1e43d687c1016f 0x3c4548874c81a3) (w 0x35d43c840e781ba 0x5ec039808508b2 0x196c4cb81e701ce 0x1d3c3aa88250276)) (q (w 0x6c3df863f01a2 0xfc26684cf013e 0x27e02980c9030e 0x138c04b858512b5) (w 0x14c0648187007e 0x65c037809f012f 0x14c02183490666 0xd2404b819680df))) (q (q (w 0x8d204bc0530086 0x14c0648187007e 0x204c351409f80de 0x5b2068c0dd01e2) (w 0x39e15180c30172 0x1b6c4108a21130d 0x3a543cf4107904a 0x37440980f101a2)) (q (w 0x138c22680e7020e 0x29bc50f8353077a 0x61c01f863f0bf6 0x25c00d80530192) (w 0x1efc26685271102 0x1bc04f84f5099e 0x1bc23884e280df 0x14c0648187007e)))) (q (q (q (w 0x14c0218349032e 0xd1c06980d48087 0x1be02980c9032a 0xfc0378daf0085) (w 0x10e02980c9030e 0x3b2a029ccab0f21 0x29e2037c36119b2 0x160c21d82c909fa)) (q (w 0x2e040378cff07ba 0x1b6c39887bf13a2 0x75c412874511d2 0x18742ec801b0a2e) (w 0xc0c5ac8e99125e 0xfc03a8043099e 0x1cc029406f899a 0x196c31f889f1af6))) (q (q (w 0x23a43b58053904a 0x10c26781e103ae 0x155444f40758036 0x74c04fc01b012f) (w 0x18742678b0f0ed6 0x395c0cb806f00ea 0x1be01f804315f2 0xbf40e9876b012d)) (q (w 0x6c01f8af9099e 0x13c203ac4790086 0x394c6af84cb13d2 0x10c26684cf0bce) (w 0x1dac36d8820812f 0x75c47488250f7e 0x46403340c98a5a 0x1dba069c7cf0016)))))) (q (q (q (q (q (w 0x3943b68775163e 0xa5c0d5879101a6 0x1dac4bc894d11d2 0x196c36d889701ba) (w 0x1864317803f104a 0x11e423780970192 0x1334021801b089a 0x13d2069c075099e)) (q (w 0x34c4e488fb0afe 0x25c06484750c7e 0x113423c807508de 0x133c26680430036) (w 0xe7c014808a81a7 0x6bc12a884515e2 0x19c3b640d5840a 0x1efc412865b1c96))) (q (q (w 0x23ec27a80d50f22 0x11e406484751392 0x157448d40c9889a 0x1dac4bc82770642) (w 0x22d436d889701ba 0x3242798527104a 0x18fc069863b068a 0x10c00d803f099e)) (q (w 0x1d404b8479089a 0x65c03784cd08de 0x1be021803f15f2 0x228a03ac84511e5) (w 0x21743df876901ca 0xe2c04bc5610afe 0x1b2401f863f078e 0x1d404680730936)))) (q (q (q (w 0x3262668043099e 0x2e9c0f08de309e5 0x34e0028cd10362 0x34c048805f012d) (w 0x18fc04680c906b6 0x13340218075007e 0x35f46a14097899e 0x126c32d804303c2)) (q (w 0x1f040428cb88193 0xd542fd8a530efe 0x6c021803f06de 0x30ca069c4cf099a) (w 0x16b2064c1b30192 0x145c0ee81e3121e 0x135c1c440d58036 0x10aa020c0410136))) (q (q (w 0x21746c380d709ae 0x35447980411686 0x101419683450c5e 0x159c00486a100b2) (w 0x15742a78ba70aca 0x18fc06980c909e6 0x197c38d80750f22 0x25c267806f0036)) (q (w 0x133401f8043032e 0x2840c480708193 0x3aac3aa40d5813a 0x9dc06a8cfd0ea6) (w 0x8c01688131366 0x35e00284cd099e 0x78c2d680d51001 0x35c619851703ba))))) (q (q (q (q (w 0xe8c2b08567079e 0x149c45a801b0c7e 0x2e9c27984e50362 0x2d0a06bc4cd000a) (w 0x32406b835306ae 0x65c03a8791012e 0x6c32f871b0086 0x2ab204bc06f099a)) (q (w 0x2ab2064c0071d12 0x25c24d865b1dc2 0x10c0cb80750f22 0x135c6c340d7899a) (w 0x1c42b0862f0856 0x133431f83570746 0x39e0218345007e 0x2d0c673852f0081))) (q (q (w 0x126a020c0e714de 0x10c03a87911dde 0xfc02040e7899a 0x10c1a2806f00ea) (w 0x1062668ba709e6 0x1043ae8f1b0b89 0xcc413b80c70172 0x2e9c04884e501ce)) (q (w 0x32406980d70012 0x25c3df8837068a 0x126c32d8527116a 0xfc0cb80750f22) (w 0x133c03784cd0086 0x77406a40418f8e 0x27246d08c070046 0x246267863f1032)))) (q (q (q (w 0x229c6ef819913aa 0x25e00d863d0d26 0x2b846b681a51629 0x1f243e0869f0f86) (w 0x66404885390f7e 0x209436d86c91bbe 0x6c31e8693114e 0x385a048c4cd099e)) (q (w 0x392c3b9803d0316 0x101c04b80910faa 0x17ec432842906aa 0x18ec31c857f0aa2) (w 0x229c412865b0412 0xfc0cb80750f22 0x1a4c02081e70086 0x133c037801b0c7a))) (q (q (w 0x1b2c0bf4041899a 0x196c02087c1010a 0x187c00d88250f22 0x1334021819700ea) (w 0x335416d89d48083 0x1e443498ddf0332 0x8142a8801b0c7a 0x18e419482bd03ce)) (q (w 0x64c4638b9f067e 0x10c01f863f0082 0x16ac3f7404180de 0x116c24540758fba) (w 0x1f9471783dd06c2 0x22042d587d30fe2 0x6c41286db0a4e 0x10cc6b087da8123)))))))) (q (q (q (q (q (w 0x24404bc7cf0fbe 0x14fc09489c900ea 0x2e7c1a981e71a9e 0x163c15e89630326) (w 0x18ec31c8b5b0ace 0x1d1439884f50c7e 0x3444b640758036 0x149c440801b0d96)) (q (w 0x65c3e0861f0f7e 0xfc0218075067e 0x133c266806f0082 0x272406e88bc8123) (w 0x28c0ec81dd023a 0x226c47984f5007a 0xd4c1ab83bd08fa 0x113426b8a7d0b1e))) (q (q (w 0xd1419f81970c7e 0x10401f804300ea 0x24426784cd00de 0x1e4413184588173) (w 0x209432d8067113e 0x4bc28740678036 0x62c03380dd0ed6 0x133c00d88250cb6)) (q (w 0xc8405c88f309c6 0xd140cb87c10122 0x13340218075067e 0xfc0378041099e) (w 0x94c07888328083 0xbec0e987bf0d46 0x18fc15e819704ca 0x1efc4d686a280cf)))) (q (q (q (w 0x21d409480671d8e 0x18e4021832b129e 0x196c2938881007e 0x104266801b104a) (w 0x162c3f84067899e 0x39fa03ac5ab0fa6 0x10044b887d912fa 0x6c27a80750eaa)) (q (w 0x1e4203ac527116a 0x24679381291afe 0x1d40f38afb065a 0x9dc5048b9f10ba) (w 0x159c563804300ce 0xfc31c85d90c76 0x133400d88250cb6 0x19e267806f0082))) (q (q (w 0x2bec1968091032d 0xfc31c804312c6 0x10400d88250cb6 0x3c04685877080eb) (w 0x2463f987d30fe2 0x18ec2b38a3100e9 0x19c01f87c10122 0x133400d88250db6)) (q (w 0xdfa033c4cf00de 0x133c3df84cd0d96 0x133430f80670f82 0x1d6725876880cf) (w 0xfc020883b00cd 0x2edc4da82a68083 0x20944b6865b01e2 0x1f04365877f00cf))))) (q (q (w 0x6c31f861f0f7e 0x21441a87908123 0x23142a240b980e6 0x1f043e283910e8e) (w 0x14bc40340c98036 0x242068c35b1816 0x10c1a284cd099e 0x246021833f032e)) (q (w 0x34e41185511275 0x1d44176885d0ed1 0x211c1e383cf187a 0x344b580d30f36) (w 0x133c3df801b000e 0xd641ba84cd0f82 0x1a7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,17531416866987303042629638),(13,129),(15,1121499123834839191),(16,133605495619799),(21,1035947775559917768),(24,9187577560622870315190),(25,75264524673637914204881096),(26,1139547611231822045),(31,16980369629),(32,139104463085740),(33,16980369594),(34,60452784991338113027678348),(41,1049461320066269206),(49,14965489689),(51,71937321843078135644659738),(52,8633859946850014077069),(55,139104932847788),(58,157240364032047),(62,222654258888719),(70,11678122127),(71,129207314825421),(72,139103187738796),(74,73148720008355277063020683),(75,7261716729515429759248802490753114),(76,7932924208295196278922),(79,8228090131721684828182),(83,71939572589096243238879400),(87,9335174030110903435433),(90,14966800528),(91,6107389966),(92,129205167005711),(100,128657491066978),(101,6899906536868590977174),(102,10183021592041931055122),(104,8966176083396508590151),(105,1489763031644616382279004164310573104608866478549837070350),(124,8523395679932774555783),(125,71333560175304735051579531),(128,391858252256043022),(130,4722830383870988599310),(134,76473745663667472048791724),(135,8191327205076532150286),(136,9150638968851158327395),(139,11437499272096353927190),(144,1139547609419358381),(158,9335146978822566682758),(159,8966117539901095518355),(164,102265051635847),(166,544759510679549847462585991314),(167,1139529467410391213),(172,1237018),(175,75264635318068610969821394),(176,8781474434036232544391),(177,2515296122368783587787465577086982),(178,1932103070188789786),(181,465519862336850895076083253388),(188,157233317101590),(193,70370489188366),(199,222104838832168),(206,31131758528153741401669642),(207,13208413748962376736809),(208,72846377850447738093035690),(218,5111756551216299013700069774164103),(223,71939609680754869359984774),(224,16980336856),(226,1269911),(227,999917878626140246),(234,126455515504777),(237,19194314774),(249,1288130660779999279),(250,17531121683048928624328710),(253,73448995856160252103032966),(255,9187577528181639495814),(285,1540287703248683063),(286,576487143736950822),(296,623994324019996187069093634218),(309,108203325485551235583762519),(310,9335137998015013953709),(312,72542080107994149286936712),(313,1288149352678916118),(314,594283158614007541535029379211),(324,71939720181063231424790694),(325,34456525938062699905761286),(334,1094498968694907027),(339,1071949623670734863),(341,8966176092743833968815),(346,180238),(351,1117012562408857622),(352,819734305609277466),(353,106994657924858337414660178),(363,8929224050653896237191),(371,29058318353),(375,4464512927989814886425),(377,2103172047373022330904),(378,4427475311459307946008),(384,1121498023584923801),(386,136901614207129),(387,1116994424628740273),(388,136351858475160),(389,3449203),(397,121510666264714),(399,11585037213481465954351),(436,1139543212379676845),(438,12765664862997775466522),(447,1089999767314554906),(449,7416487435122425118868),(451,8892335047412259610793),(459,4722929496052166516823),(461,1085496717980573866),(462,8191345281055344517259),(480,12618090917005437362198),(485,27381342292),(490,10805780508),(491,9187523502580377649304),(492,4243161010154053894150),(496,1058444880224018600),(497,75264192524140601371189414),(503,999917329071677587),(522,120960775856281),(524,15827698274045075341326),(527,1540297598853333017),(528,8965694149300729634845),(529,4722848400468722704410),(530,102264245534735),(531,626472622208528154501192302766),(535,8781708621217057087630),(542,76171182144862937689841803),(544,576508586562732054),(545,14564253847),(549,601709589444483044662576472214),(556,122607359049743),(558,76473487368719694414119116),(559,1826902),(561,1139539913039618263),(565,136904634458312),(569,1071950180943773742),(573,136903761952921),(576,111829881506892948152139803),(578,139101979762861),(579,7969808679346279465096),(582,9335174031210683580598),(583,5030639291597622262496612872216744),(587,4722848401019082522671),(588,8966135555948537143477),(589,428),(598,4021809092317688692764),(604,139103053766856),(605,9335169527061702992077),(608,15772344495),(610,86446866914426674370256918),(620,8965964399368870363290),(640,1094478076094898315),(642,128106460790951),(643,1094506113641406611),(644,166029477404710),(645,166037463359530),(659,416),(666,385050),(669,1062978719843836079),(677,856727655831609902486510067738),(678,139104932815063),(679,1071985919098724522),(689,1139533316036714669),(701,76473450493254742402875572),(702,76170997623352613364146330),(705,576524531696025650),(708,1121515066753458342),(710,73148867591322213893497014),(712,5111781311226268831380319266767016),(723,157241839927318),(724,856757880895007686586844528662),(725,576520133112717354),(728,71032730835103357020364970),(734,7708172398800220013494626989596701),(746,73450582465323217091780786),(754,921139219441970303187357696050),(757,1121529913650462901),(762,287),(764,9335169527061702738093),(769,563013732679901244),(773,1035949974918717653),(774,576527279736946744),(777,1089987120515678387),(779,122059280818321),(784,139103120334993),(786,413),(788,601692661014597148005957599258),(789,63145347830456800377835441619514777626),(798,3539072),(801,563016481593196636),(802,1139543212379840688),(803,544997684231733304),(804,213856219643910),(805,13651153631026661179442),(806,218254266155014),(807,213308745809960),(808,222652312666118),(809,224851335921670),(810,1842038771873669164),(811,3449143),(813,3514655),(814,3547451),(815,3383424),(816,6936818041062511763590),(817,1094475326912929942),(818,968375087236817043),(820,70374851567630),(822,72544146395566073649102998),(823,14899454105),(826,85770497384462),(827,3547423),(828,218256548134952),(829,220455571390504),(830,3187043),(831,218258695880776),(832,3318099),(833,119861130002584),(834,1085468127255666827),(837,8929061901823307538601),(838,139102919516364),(839,8486524694388450672815),(840,1508732266602643470),(841,3547439),(842,1135043461982617785),(843,13355924648406880313355),(844,157236001693713),(845,6369280803736230665563365718851643),(848,1071985919098314891),(850,3547447),(851,8781438404139030814862),(852,316944991036607071517747134482),(854,13208904651218371756102),(855,14020088512500852293692),(857,136355885244595),(858,9187564043223428407462),(859,28110587807869520008265734),(860,896294946834407449),(861,1824024375511933004),(862,4722776358269995270214),(863,224306009833544),(866,117657945956491),(867,3481935),(868,3514703),(869,103912171069467),(870,3187027),(871,124259378307186),(873,27506272508045244336586758),(874,76473745650164369345388712),(875,3449175),(876,601709892007997357694217724042),(877,3514711),(878,67103500542408130997485714),(879,792719855811936392),(882,626472622208523650349258973356),(883,3514715),(884,213014),(886,1044962122311065775),(887,188567989174286),(888,8670969634171383144587),(889,102266997989527),(892,1697914241036337190),(893,594277110037081025294103306327),(894,1139544312495554773),(895,136905372786861),(896,157240564826126),(897,1139547610761625714),(902,9187564047075007725737),(903,63779392602162),(904,199567467831318),(907,37480832969660159670714408),(908,1139543212849340589),(910,9298212941231439978587),(911,71939720181062681064751242),(912,1085498364496576681),(916,8276139231400080858977336694308914),(917,1080983769819512859),(919,3449209),(920,3449191),(921,4722884429266077171738),(922,1085494515534741673),(925,563016481593065532),(927,579409137541858145247805128840),(928,55012618834602977764950150),(929,576517383058546770),(930,3440768),(931,3473536),(944,138548129792015),(949,117659959230487),(964,1080983767806246939),(966,66498779342142890883367052),(983,9150548933144977547322),(990,842269349062525062),(1023,73450766923757856256327884),(1024,131951059410991),(1025,65893393987035604089716874),(1026,157236270161942),(1027,1094503917638443206),(1028,13872496542763753201752),(1029,576527280542253112),(1030,3099395317540793450536),(1031,3481959),(1032,4722884455657577693222),(1033,100617260703894),(1035,544999334170386520),(1036,74962256325246109491986630),(1037,1058448728514674830),(1038,11142297321521979711530),(1039,828762948495417479),(1041,1094478076094898346),(1042,3506304),(1044,851275448067432584),(1045,133605831188693),(1047,11142315338119512449038),(1048,1094477525801844870),(1050,1058448728514699406),(1052,139104596893867),(1054,14832074842),(1056,14765744288),(1057,9335137999664885547210),(1059,2744448),(1060,102814874558598),(1061,9187573055923462799541),(1062,16980353224),(1063,16980336800),(1064,3481903),(1068,4722830383871055749134),(1069,1094477526070411414),(1071,13356357008817132494946),(1072,8781442908839042203787),(1073,1040432131183337622),(1075,3416445),(1076,9187573042176412975271),(1077,74962367014719950362878150),(1078,1121496924475826326),(1079,213310893555784),(1080,1139547611231617208),(1081,1949911),(1083,986407080079843475),(1085,72844680538322124993282214),(1086,1139547611231699122),(1087,1094504467595583658),(1088,3416411),(1089,1237006),(1090,1094503917571162290),(1091,1089999768120098866),(1092,1139547611231748312),(1093,522480784801194034),(1094,9187573055923462529205),(1095,1237039),(1096,1044962120432017583),(1097,1040432130981970062),(1100,13208413754460270542886),(1102,12618554848791562485782),(1104,12618662937388286410774),(1105,1425430),(1107,1360219038525284394),(1109,1089999768119722022),(1110,102816753819802),(1111,16040878255),(1112,385046),(1113,32340684347767820887670790),(1114,3416435),(1115,11142315338119445266446),(1116,1071985919098216587),(1117,1139543212648317098),(1119,119859452018715),(1120,97318524526705),(1121,8191345281055680061587),(1122,3481963),(1123,139104060407989),(1127,3416427),(1128,136904768585912),(1130,132506990731465),(1131,1288077326143430681),(1132,1099011915781652655),(1133,9335047882586992033930),(1134,136349642858551),(1136,14899912915),(1137,1966097),(1138,1094495120404332698),(1139,121510733488343),(1140,1121499123901980838),(1141,85770296074299),(1142,1094495120403939478),(1143,1094477526070321287),(1144,1179761),(1145,1966224),(1146,9150670558927857172680),(1147,14564384972),(1149,16711885004),(1150,136351858401432),(1151,1116992773346967574),(1153,67103352950441142543343768),(1154,9298280542513307254996),(1155,14832853192),(1157,128658296430691),(1158,9150427335406357004440),(1160,8965964399369407094918),(1161,1914056233065988110),(1163,8486326530506415587462),(1164,1135043461982617789),(1165,111834567592453645356679218),(1167,1094477526070509718),(1168,1094477526070542490),(1169,7416383830889780576391),(1171,132506654728361),(1172,8966117539351138853014),(1173,139104597270716),(1174,9335137998015014060236),(1176,968374535333232778),(1177,118209782145162),(1178,999919527894032538),(1179,851278746333962378),(1180,157236001456153),(1181,1094498968359362743),(1182,824258249356419210),(1183,67103463504789951357313171),(1184,563016481593032760),(1185,576511335945879578),(1186,9003105606939157643476),(1187,3357685765020355543046),(1188,1099011915513651410),(1189,1121518367436062870),(1190,1121499123834757255),(1191,8633923006042299809964),(1192,96216865136753),(1193,7505387856700126030729720984199195),(1194,13356005721448725102666),(1195,1094495670428688586),(1196,1139547611231699154),(1197,14564294809),(1198,1558304301117038621),(1199,1053912687723634714),(1200,1094503917638443174),(1201,134702725243050),(1202,157234122432534),(1203,990912328974688403),(1204,1099011914909311159),(1205,122609775304850),(1206,8590147606),(1208,8590114833),(1209,138546586230899),(1210,544983389170769934),(1211,396364600662482970),(1212,1121496924475957398),(1213,1040428282691068039),(1215,8781690634857772146863),(1216,3408000),(1217,1040455770481967273),(1218,9597616150),(1220,576517383058546710),(1221,70374851567638),(1222,71939757254709658328088714),(1223,8929291606847599067341),(1224,100616656593031),(1225,576509136654090295),(1226,837765199746654355),(1227,576493741612023834),(1228,576493191252230170),(1229,576491542320398358),(1230,999917878962176135),(1232,6494015102006911402119),(1233,14899970137),(1234,999917328266371207),(1235,16711909591),(1236,120960977617098),(1237,1058442681200550027),(1238,157236001693722),(1239,130307027828941),(1240,13208413754460270772294),(1241,100617193595030),(1242,19193348113),(1243,116010826260627),(1245,15772475614),(1246,1121523865060974759),(1247,9187550532427432263849),(1248,8781690634856899731625),(1249,8966176086696251818199),(1250,1396163716999209010),(1251,8966176093294126874824),(1253,999917325514940561),(1254,5111635216467800335646038409986182),(1255,9335169527061367193780),(1259,1121522765482574024),(1260,1080992019110232231),(1261,1121529911972389045),(1263,1558296054712582203),(1264,8966176069101917806726),(1265,9298276039463033012434),(1266,16175161566),(1267,986391134678147211),(1271,8781713157805590659276),(1272,576493741612089370),(1274,4464621029226292117529),(1275,851278747542053002),(1276,14765744344),(1279,101167352135815),(1280,122060287942813),(1281,8633918497494601515146),(1282,100616656707630),(1283,71032730835103356953141386),(1285,1414199006430904349),(1286,1540287703315832914),(1287,623994324130717185557264957612),(1288,19193315345),(1289,1288079527045947421),(1291,133605831123122),(1292,40686628061198),(1293,16175128798),(1294,1139543212849594541),(1295,9335151511563212128460),(1297,1058470172212961421),(1298,3210111812980367835146),(1300,563008783400542222),(1301,1288149352678916110),(1302,71939757254718454420955282),(1303,122060555919505),(1305,186368428949510),(1306,1135035763588563019),(1307,24360697870),(1308,103373709524536906742333465),(1309,4722911482202137485337),(1310,19194306586),(1315,999920078252826651),(1316,136903896260813),(1317,8523395679382683443335),(1318,1121529914053157077),(1320,1058442131310518411),(1322,1139547611231649965),(1323,76171292834334579537576138),(1324,1878051077896093722),(1325,842272098110234792),(1326,8590147601),(1327,614091106047893552814284832983),(1328,14765719767),(1329,14631256208),(1332,73148203427459771806204050),(1333,1558314196654506013),(1334,1139543212648267957),(1335,9335169527061367455956),(1336,103366642786331),(1337,8781708649256550039720),(1338,999917328870269063),(1339,8781713157805590683853),(1340,1035927976699158551),(1341,75264598460616408066244776),(1342,9335169527061367455961),(1343,114852675792886373922201692),(1344,73148203422957272563351750),(1345,12618608874393092939858),(1346,126449743486998),(1347,76171477315286115515269330),(1348,824256600088977543),(1349,1094504467595583690),(1353,15906463915),(1354,132506923163821),(1355,999917324843294791),(1356,136905573720217),(1357,15973703895),(1358,114852565094406983399596124),(1359,8670969634721742938251),(1360,1071983720075436198),(1361,1540279456910983183),(1363,8966180598543021744346),(1364,1139547610560651485),(1366,8929066404872709161106),(1367,517964540790104090),(1368,1288079525166833686),(1369,424),(1370,1058449279075721355),(1371,73148203431966121018425546),(1373,12765664871794137030715),(1375,14765711520),(1376,73148535482366097423524041),(1378,999920078253408331),(1380,599233709365912283561411625098),(1382,1103452285570842680),(1387,71939646596776408078729384),(1389,8929061901822569136274),(1390,9187519002281500024982),(1394,8781695141208057913558),(1395,9298280542513307295960),(1397,9298280542513911234761),(1400,1121523314097250473),(1402,5050894465311299362994449282572462),(1405,8929070911221921120426),(1406,1090000867967975594),(1407,576524531696156754),(1411,842273747780214938),(1415,1121523865061089449),(1416,1121523315305275561),(1420,136903627743435),(1423,4722884453457749278807),(1425,1121529912375042229),(1426,73450914358082912417685654),(1427,1085497268139040913),(1429,139104597278893),(1430,157233853972505),(1431,1067475172176052429),(1432,1094478076094898330),(1435,139104060399804),(1439,9335174029561080512725),(1440,134702725243034),(1442,157236001693710),(1443,563012083009732650),(1447,1121529913046376658),(1448,1288079527045980215),(1449,1094477525197996179),(1452,1121523315305160857),(1453,626472622208523650349258932396),(1466,108211921663782136115421254),(1467,1040428282691272873),(1469,74962367014719950362837190),(1470,6936818045462168944774),(1471,118210788794518),(1472,131953610326070),(1473,1058448728716075162),(1475,1094503917571096746),(1476,114852675792881974466011165),(1477,224854087524358),(1478,222657211752454),(1479,14832697501),(1480,122060287836317),(1481,102816485294234),(1483,8965964399369407144070),(1485,1094503917571219669),(1486,981904030141407378),(1487,139102986346675),(1489,1121528814138884313),(1491,8670987650769452613770),(1492,1094478076094660755),(1495,1121529913046163637),(1496,968374537145409671),(1497,103366643761299),(1500,1071952929991278631),(1501,9335052420824927109274),(1504,1085498367852011693),(1505,8523382168583801094294),(1507,1135011021960126620),(1509,98416425255046),(1510,8966135548799832473746),(1511,8486502191235264069775),(1512,8486502191235264069766),(1513,1094498968963571890),(1514,1094498968963571893),(1515,73450582456316567458594962),(1516,8929066404873044705419),(1517,1040432681274695830),(1518,1135039063399309484),(1526,9298276039463032791218),(1527,1085464278964977830),(1528,1071983720074961031),(1530,38690238179429178918953002),(1535,14630608971),(1536,1085498363892572331),(1537,102816283992218),(1538,136351858450599),(1539,8781690634858845749382),(1540,8966189605742276296870),(1541,15436791879),(1543,102816753819818),(1546,995415378779332754),(1547,76473561178222231981219978),(1548,71937949244090909535092874),(1549,139104395583661),(1550,9335124487216131694765),(1551,1139539913509036205),(1552,8781492448434943377550),(1553,55919534564749182701256838),(1555,616567590146589204267715207318),(1557,8634076146023963771018),(1559,9187478466036227449016),(1560,8670987648018593210506),(1563,16175194339),(1564,1139547611231781052),(1565,8486321992267675230262),(1566,3357699280217485934598),(1567,9335151511563211866284),(1568,1135028616763613340),(1569,1080994218401956011),(1573,8781690634856295686279),(1574,8781442908838773792903),(1575,6494042137350181625991),(1576,1071953480082710663),(1579,1085496717980590253),(1580,623997044361407791257462661287),(1584,8929174493463661822102),(1585,8781704123665549222057),(1586,13577348635934797389872),(1587,1121528814205739184),(1588,1121528814205984944),(1589,1053963273782313164),(1591,9150670557825929183400),(1592,1121528814339752105),(1594,1139544862318485692),(1595,1558304301117038618),(1598,13355929156955920621615),(1599,1094503917571219657),(1602,8043744303020015943879),(1603,56221839824645732097507474),(1604,72846562340434514563203248),(1609,9150548930945954291766),(1615,8597218688323234226386),(1616,1071953480082833547),(1617,8929061902373466046630),(1618,15772401839),(1622,16175055023),(1624,6936818041062713122950),(1625,15503966383),(1627,14698152093),(1628,70374851321870),(1629,9298276039463032750258),(1630,73146875099735434166681735),(1632,13208386729564038815782),(1633,71939831077705953421156518),(1634,13208337187767973240879),(1637,1135033558256771143),(1638,599232500440088165882096926854),(1640,101167351849095),(1641,75264635363083714307678375),(1642,74962256325246109491724454),(1643,1040432130981437511),(1644,126453501796454),(1645,1103480874954039442),(1646,623994324130726197704858771626),(1647,1630361895557619754),(1648,1139543212849234093),(1649,16174997679),(1650,120960977551514),(1652,465521978879489530049099808910),(1655,132506990764208),(1656,76171477315281164759933111),(1657,1139543211641364653),(1658,623996742166819330510323900585),(1660,8892402616801242251433),(1664,842273747646120104),(1666,136904097628364),(1673,500184299868763656465291255862),(1674,133605830647955),(1675,1099011914909573335),(1676,1094495120471548039),(1677,1932092074401251350),(1678,1085463728873414798),(1680,1094477526137757831),(1681,6899911046515666509959),(1688,1058470170803429546),(1691,626472622208523650349258932401),(1692,8781708649254872260778),(1693,76171182144862937689759914),(1694,999919527893614667),(1695,968375087236792467),(1696,1040432681274720431),(1697,8523238036351483216022),(1700,11437499272096421175318),(1701,8375664084311025746090),(1702,136901614297260),(1703,1139513522210095258),(1704,70373710807054),(1705,1094495120404078731),(1706,824254950418882710),(1707,846779546028318867),(1710,1292596872448065586),(1712,8486484121854260568154),(1714,963872585039691799),(1716,3431472739662302363654),(1717,1094502817254269129),(1718,183623408468015),(1719,1504258906229653551),(1720,1396163716999208998),(1721,1288061932712206361),(1723,138554573168781),(1724,134702725259445),(1725,19193520150),(1728,1080965627274182828),(1729,109412398870107956040917039),(1732,1099011913835569335),(1733,1040455773166362759),(1735,8781442908838773768327),(1736,157233317101585),(1737,1058449279075877039),(1739,1040432681274515591),(1741,13208337187768711438383),(1742,6936818045460759527558),(1743,1914089222441812010),(1745,213858971246598),(1750,132503232192687),(1752,8966135553199758000274),(1753,792729753094307879),(1755,213858702778378),(1758,139103120367769),(1760,120960775823505),(1761,120960977617050),(1763,1139547611231649980),(1764,4722884429816101527578),(1765,13872496542763753201720),(1766,157233853874183),(1767,1010267275345448851108805279782),(1769,136904097497248),(1770,2176950012070290743302),(1771,136904097136797),(1772,139104396075184),(1773,950361788171845811),(1774,4206317070396749398031),(1776,238047421874214),(1777,1089998668676251814),(1778,73451025250240728497700998),(1782,1040432681274704047),(1783,4612203994514123972650),(1784,111829881547431942942285874),(1785,824242854582894726),(1786,9335174029561348661427),(1788,1139544311555612853),(1790,1139547611097522349),(1791,576519582752784426),(1792,103916131229862),(1794,157236270161967),(1797,8929061902373466005673),(1798,9150688575524450304180),(1800,139104060145821),(1801,1630362445917011983),(1802,122060555886737),(1804,157242377297934),(1805,103916399558813),(1808,9298001285247925452954),(1809,8781442908838572326934),(1810,157236001693743),(1812,130304678666394),(1813,1071953479478657070),(1815,4722884447410435317786),(1817,8781492447334156582958),(1818,9187573052623585460403),(1819,1121515067961442473),(1820,1121528813870096557),(1822,1425423),(1825,8781492448434943303822),(1828,1085496717980688557),(1829,157236001628185),(1830,8781474434036165386382),(1839,833266547921584281),(1842,9664061455),(1847,8043627195683057139850),(1849,8523238035800989048982),(1850,136904768684089),(1851,13356005721448725102683),(1852,73148793777319922036564137),(1853,4722848401019082498074),(1854,1121528813870317752),(1860,119857237680263),(1861,8670987650767372263578),(1864,134702188298408),(1867,66498483964537087903039633),(1871,601707171445247327774319198361),(1874,1121529912375025817),(1875,851283145454321821),(1878,71335294344913888814252206),(1881,1139547611097522381),(1883,1139539906462031975),(1884,98967926169768),(1886,108203104088588605979025455),(1887,157234122432526),(1891,828762948696744074),(1896,10552501459652729757722),(1898,157233854144537),(1900,188572351553558),(1902,69521425950599285541626006),(1903,9298276039463033053394),(1905,1103514962096447634),(1909,8781690634856765464745),(1914,130304208887976),(1915,1053939631262097546),(1916,73148720008353628869181578),(1919,111225787635561995961163824),(1921,1080995317913796655),(1922,8486484144393913065499),(1923,842273747645841542),(1926,86446682568592477694132326),(1927,9298212923639857995875),(1928,15772401710),(1931,238047489024038),(1934,1558374128561045530),(1940,16175054954),(1941,13355960682153648021546),(1942,1121516718168629403),(1943,76171477315281164759916679),(1946,139104597401805),(1949,8634076146574324023435),(1950,594263813476572414138286964872),(1952,544750442739634438176733528204),(1958,8966171584196203208917),(1960,75264524673637914204905686),(1964,136351656902713),(1966,576519582350270490),(1968,981863892194385942),(1969,1558296054712647739),(1973,1288161996457754650),(1974,576510784042360857),(1981,8892402596457726746766),(1985,139103053750487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27843bf812d00cd 0x1f1c1ac80d101a6 0x18fc2bc857f0172 0x65c2f685d90c76) (w 0x10c04886390bde 0x1efc02087c10036 0x1f2c26784cd007e 0x214239406780de)) (q (w 0xb440c1819900e6 0x1e6c13b812901e2 0x1a944118329065a 0x1f142d5863d03ce) (w 0x6c3df87c100ce 0x10c26684cf0c7e 0x24431d85670082 0x17242d84041807e))) (q (q (w 0x106452c40678652 0x2141c885270936 0x24600d82c080df 0xfc02185630081) (w 0x38342428d05007f 0x1065958195007e 0x160410080951df1 0x10425a8343090a)) (q (w 0x23ec09080fa8087 0x52c1a1848500aa 0x16846ab81f9065a 0x65401f89cf0c82) (w 0x10425a84c70686 0x9ac3ec40558086 0x2563f087db0f9e 0x2204398854b012d)))) (q (q (q (w 0x3b7466985270e8a 0x1f1c1268ce905b2 0x129400d86410b42 0xcb402d81290652) (w 0x12fc5d984031cde 0x154316822d044e 0x10426384b50086 0x2b0202ac03f0686)) (q (w 0x29c42c1409791ee 0x12941a183dd1c5e 0x1efc02085d90036 0x6c7ae87d28173) (w 0x20e419681291c5e 0x10c25283430172 0x10e3e480410036 0x1d543108e4b0ed9))) (q (q (w 0x1e4c24d865b079e 0x12d402187dd0f9e 0x15401f86410b3e 0x25c42640438082) (w 0x121401f80550086 0x2132021c041096a 0x161c47d812118ce 0x121402080430bf2)) (q (w 0x131c46d40418686 0x2cc428382270c76 0x10432088230a02 0x9c2020c03f0686) (w 0xbfc6cb40438456 0x25e472802080ab 0x151205cc5bb15d5 0x13ea068c3ab0762))))) (q (q (q (q (w 0x21c2069c1cf0396 0x218a06acdc7021a 0x111a06bc29b017a 0x39e26783ed08c2) (w 0x136a07dcc3b0f45 0x1c242914107807e 0x6c6058d50821b 0x4662cd8c088227)) (q (w 0xcd4075819d09fd 0x2e9c3e6817b09ca 0x8540f381ed1816 0x266401f86770e62) (w 0x6c31e874513e2 0x1f0409d87c30f7e 0x79c6d68bee8237 0x1d441e789990f8e))) (q (q (w 0x4ec08d87910112 0xb8c3d682770522 0x1400d8073123e 0xa408c87c1004a) (w 0x30f4220411b804e 0x302c42383c7079a 0x6c03980890ea2 0x4763df87c1001a)) (q (w 0x4ec08fc68903ed 0x60c1098139171a 0x1e44090c10510b2 0x46c3cd80f1023a) (w 0x3400d854100e6 0x4643e187bf0f82 0x1eb208dc0270052 0x5ec3cd813b123e)))) (q (q (q (w 0x6c31e86770242 0x247c33487ac823b 0x474078812f8f36 0x6c2a080730f22) (w 0x1efc3e08025001a 0x9c01481190f86 0x130408dc11b194a 0x6c0718120823b)) (q (w 0x1e4409787690f82 0x6c2a08073023a 0x2dfc3e087c3001a 0xa408c811b004a) (w 0xfdc53a411b804e 0xe2c089411d89a2 0x133408e80730946 0x4be00d87428243))) (q (q (w 0x127448f84b70291 0x28644bb838b0f36 0x4bc1e881210252 0x1f0c013802500e6) (w 0x4be266811d0f7e 0x21bc28b867d16e9 0xeac1bd89070712 0x2864398838b093a)) (q (w 0x4840c081290ce2 0x1cc1e884310812 0x1efc00e85410b76 0x4bc22684cd0f86) (w 0x46408d811d1816 0x19d200ec0270052 0x247c3d689f9096e 0x113400e81010f36)))))) (q (q (q (q (q (w 0x6c0398c0b025e 0x46c08e87bf004a 0x7601380290232 0x241a080c8311705) (w 0x295406a411b8c2e 0x1f141c8811281ab 0x29dc49641138f82 0x3af208ec5950af2)) (q (w 0x31fc1ac41218a32 0x62465b412f9736 0x1f4c49c87708293 0x54e77b873e82a3) (w 0xb8417181e11a01 0x1cac49c877282db 0x5d60038cbc82df 0x36c406280c110b5))) (q (q (w 0xf9a0bdc2991276 0xfc31041ab8816 0x73e04487908397 0x33520f1cedf1339) (w 0x192a0f6c50d03c2 0x3dc0ba41f787a2 0x86e66e855c8417 0x7bc417881d1bb9)) (q (w 0x1f408284ea844b 0x96c327818f0cfa 0x7bc6c1822504b2 0x89601f84e080fb) (w 0x8961128f83157d 0x1c32115c03f09bd 0x38c40242338a66 0x1bd42ef82c2846b)))) (q (q (q (w 0xe4c1c88651128e 0x96e2cf897e84b3 0x208a135c2911b61 0x6244e54271868a) (w 0x8ae263822a850f 0x167410d8d3b1b25 0x5a409342b9840a 0x25b4056848a824f)) (q (w 0x5a641286e7026a 0x1862160c5991ef5 0xb0e1028c0f12c6 0x16a216dc03f0c81) (w 0x218a176c3df01d6 0x8a46a543358562 0xd1e25b84dc868b 0x9846a08c0f032d))) (q (q (w 0x6e4127887b0e6a 0xd1419443518b3e 0x167c0dc824f1a82 0x7644608d00868b) (w 0x1f1c0dc859f049e 0x2a1c6c20506a2 0xa5c1c68cd112a2 0xd443e381b91036)) (q (w 0x1a840054351840a 0x2e0c1a280bd02c2 0x167c102835110c6 0x228409d86ee868b) (w 0x261444943518f82 0x218c1c6c0dd0036 0x156426684a2873f 0x6e404c859f180e))))) (q (q (q (q (w 0x81c00580bd0182 0x1f2a05ec863073e 0xebe3df84571a9a 0x2f41d7888506a1) (w 0x3746a083450f5a 0x3040dc809903fa 0x81c00580f30ed2 0xd460398863073e)) (q (w 0x115c3e08ed91141 0x252405e87bf0ed2 0x65c17c82bd0f96 0x3cc1a8825303b2) (w 0x81c04c800b0182 0x167c0dc839f03fa 0x218c06e83450f5a 0x115c30640bd9a82))) (q (q (w 0x1efc28b8d4d0f96 0x306408c8de30ed2 0xb401280f71762 0x350417280bd000a) (w 0x167c0dc801b10c6 0x6c30640bd868a 0x1d4403c888286a3 0x87c327439f84ce)) (q (w 0x19746d185ad0632 0x197c31e89990e36 0xd44178839f0f8e 0x95c6f181e70a2e) (w 0x34628802d02c2 0xa8c56d800b054a 0x1eb42cf81b90036 0xbc61a280bd04ee)))) (q (q (q (w 0x78412986b91121 0x2fc651830d1366 0xd142cf81b9051e 0xbc2186c109017a) (w 0x6e41868adb0d8a 0x180408487bf068a 0xbc612f88f28213 0x65c0fe824f1b5a)) (q (w 0xa3c65182fd061b 0xd1405e859f0372 0x17021a8c1090f96 0x1ca42d683190c46) (w 0x2e2c38d865d116a 0x266432f863d1302 0x14540f3851709ca 0x3401681611bc6))) (q (q (w 0x1f1c13a82570016 0xa9417c86b51bda 0xa8c56d8193032a 0x6c08487cb06a2) (w 0x15042cf81b909ee 0x1f2405e82770f5a 0x2c441864109868a 0x113422b87cb0b12)) (q (w 0x1efc2cf81b90212 0x36b417881968213 0x1a2c05e828f02c3 0x1c92186c791068a) (w 0x13942ed85c105ce 0x301c3a887cb0f9a 0x9d413386b518ea 0x2c0ca82b301ba))))))) (q (q (q (q (q (q (w 0xc3477182a315b6 0x9dc2cf81b90d16 0x1da410587c9017a 0x82e3c883450212) (w 0x93c15882fb07c1 0x4243b4820b1bda 0x1e4405e859f0372 0x312c0f081fa8213)) (q (w 0x167c0dc8ded049e 0x65c116887e8417 0xa4410581dd1d72 0x2f40dc896109de) (w 0x17c2d7855e845b 0x65c147800b04ea 0x6e43768d8b1a72 0x8b434580bd0b3e))) (q (q (w 0x3572151c893068a 0x1f2c3e681810bb6 0x2f2c13a86b518ea 0xac456d8cd101ba) (w 0x65c14782b70566 0x2f413b859f0372 0x1cc1a2822d0f92 0x9d413082f084eb)) (q (w 0x1a2c44982a309ca 0x2b6a13ac345045a 0x81c75c828f1262 0xd140dc868b04ea) (w 0x120213ac22d017a 0x26044cc8d51116a 0x22445e1835b0f82 0x30c4e081e109ca)))) (q (q (q (w 0x1cc6308adb032e 0x1bcc15881e703fa 0x9d46f6824f04a6 0x9dc11687c90212) (w 0x6c1a287ad017a 0x2f63c8859f0372 0x167c0dc85b503d9 0x1e446f680bd09ea)) (q (w 0xf1c43b8bfe8213 0x1f142cf81b9180e 0x1e4412d835b017a 0x42430a87470d8e) (w 0x2fc403986ed0036 0x37b405e84f50b3e 0x2fc4661800b0f22 0x13d40dc824700ba))) (q (q (w 0x1763c8859f017a 0x426004800503fd 0x7fe13389710ea1 0x2b6c06e810919aa) (w 0x3ae400482b70562 0x39e402e82530e3e 0x13d42cf81b90036 0x314202ec791017a)) (q (w 0x34040b68cb11dd6 0x1740fc8321064e 0x13d4376859f0372 0x198202ec791017a) (w 0x80c52d800b1c02 0x2c07988fc8213 0x7fc650420f841e 0x37400d81ed041e))))) (q (q (q (q (w 0xb42cf89c10212 0x96c02e88631a82 0x1e440dc80bd09ea 0xbe475c8e228213) (w 0x218c06e81b90036 0x13d402e8d411382 0x4243c8859f017a 0x4263c8838d00bb)) (q (w 0x2f6c43182b102c1 0x17412789830212 0x1e442cf81b909ea 0x1bfc0cb405d817a) (w 0x10e2084c88d05fa 0x21cc362416199ae 0x3284130819705ee 0x1afa0ffc0250116))) (q (q (w 0x2e2c229844f071e 0x1efc4cc860d1bfe 0x7ec272800d19c6 0x36b4127820b03ce) (w 0x218c3d682770562 0x145c0f081ff123e 0x2f43e2859f0036 0x1f2c3c881b900ba)) (q (w 0x25c26d41fb85ca 0x218c3628443099e 0x9840cb829105ee 0x1a14650805f00b6) (w 0x7ec44880290116 0x1e440dc805d0b3e 0x37b41488dac80b7 0x42402d41fb9a82)))) (q (q (q (w 0x238c02e879103f6 0x3d0455f405b8ea2 0x15c0328103012e 0x3804002800900c2) (w 0x218c0fd82f70576 0x23cc13281970522 0x16c12988930442 0x1e4402e859f0372)) (q (w 0x1efc1e8897480af 0x15c38f80991b12 0xaf417b87cb0ed2 0x9940cb8291111a) (w 0x94c11088f303f6 0x167c0dc805b1126 0x15e02e80bd0f22 0x1d4202dc1d91cbd))) (q (q (w 0x337a02bc05700f2 0x79c6a987c10e22 0x244404387ad1126 0x2f43e28bb11266) (w 0x139443180dd1c02 0x350417c81b903da 0x98c0cb805d0522 0x1e44133859f04be)) (q (w 0x1b6c0b0406180ae 0x1efc22b88250c1a 0xbe43b487cb00c2 0x350406e82e500b6) (w 0x98c0cb829110c6 0x1743c8801b04be 0x2434107405b80ae 0x15a451b854680c3)))))) (q (q (q (q (q (w 0x31a461c87c70f9a 0xbe46a68ef50446 0x79c6f687c500c2 0x37405e80d700e6) (w 0x301c272886301e6 0x174005829b0132 0x6e4129824f1942 0x15c02d897b0b3e)) (q (w 0x115c56640618f22 0xbf463187cb1b12 0x3cc3df876900c2 0xa6c43180990182) (w 0x32844bd82e50016 0x17402b805b1bda 0x1e440dc859f017a 0x166c6f240578036))) (q (q (w 0x1861c5895280b7 0x19fc13f83db0b89 0x1c5c38987150c92 0x8740e685a50aee) (w 0x8f41bc804b0026 0x18f43498cc10486 0x260445a8747101e 0x12e2738dff075a)) (q (w 0x1a6a04bc4cf1375 0x180a05ec7c907ee 0x16643c840c18bb6 0x354554888881af) (w 0x40e2738e7681e7 0x1f22084c1190f91 0x7bc5fa4119891a 0x9e4140807c82c3)))) (q (q (q (w 0x58434988c50506 0x1f2203ec63d0e8e 0x291c2c1416197a6 0x1d7a0f6c2830e66) (w 0x38c3b441fb80f2 0x82e25a8dc283ff 0x1f22107cbed0f91 0x35ac483421d8bae)) (q (w 0x2a9c3e442218042 0x19e4358833a845b 0x91e01f89ba847b 0x1f22127ccbb0f91) (w 0x1334615425b8ba2 0x20d4610819684eb 0x9e61028b930b3a 0x1f1a13fcb530f91))) (q (q (w 0xa063e687c50182 0xa3e37f884b032d 0xa6459283330c51 0x3c4072879b0ed2) (w 0x10844b687ad01ba 0x12ac09684cf0f7e 0x1f3426687c10036 0x4b4255895f007e)) (q (w 0x133401f87c10f9a 0x1d02151c77f0036 0x22e440c89ef0b5e 0x2c1aa8357040e) (w 0x123c15b8295128a 0x14140d784ef0c7e 0x94202dc4cf00b6 0x21ac50741af83fa))))) (q (q (q (q (w 0x65a0fec4ef0c7e 0x133c24c8e490a52 0x97c0cb42b189de 0xd0415142b384c6) (w 0x19e266820100ce 0x6c3f786fb0ff5 0xd3406c814c8403 0xf742ed8afe8577)) (q (w 0xe4c24542bd8036 0x4d417642e78272 0xbc635687c685db 0xc3654385f11291) (w 0x1f2219dc2fb070d 0x13bc2f5434590fe 0xd461fb87c8869b 0x1f22148c2910f91))) (q (q (w 0xa543e442938526 0xe1e2e787c8852b 0x1f221c6c5d30f91 0x16ec2fd438f89de) (w 0xe7e41887c88727 0x1f221d6c5bb09e9 0x17343e443af8b92 0xa862dd82a08763)) (q (w 0x1f221dcc5bb0805 0x6c30443bf8bce 0xf4e00d8604879b 0x1f221edc01b0c0d) (w 0xfc43e443df87da 0xfb61fa87c887c3 0x1f221f8c3fd0f91 0x172c3e443f587f6)))) (q (q (q (w 0xfee00d862687ef 0x1f2214cc2990f91 0xa6c3e443fd8bd2 0x100643487c88537) (w 0x2412201c5bb09e5 0x278c3e444058b76 0x104e00d899a880f 0x1f2220cc91f0f91)) (q (w 0x6c4c9442193b6 0x10ae37e87c88853 0x29ba216ca870f91 0x16ec54044318b76) (w 0x10de52687c88867 0x1af2220c8070f91 0x6c40544438036 0x116e00d863c888b))) (q (q (w 0x2662230c01b0e89 0x20ac3e444718036 0x11d650b87c888e7 0x1f2223bc01b0b79) (w 0x16ec56044819516 0x12362dd8ab6890b 0x1f22247c9450f91 0x6c58f449d9646)) (q (w 0x12be2dd8a7c8947 0x1f2225fcb7b0f91 0x2f5c3e4413f827e 0x130e5ea87c88983) (w 0x1f22264c5bb15b5 0x295c3e440318062 0x13765d787c88997 0x2b9a26fc5bb17b1)))))))) (q (q (q (q (q (q (q (w 0x309c3e444e98b76 0x13ce00d881089df 0x2bfa27acba90f91 0x21f43e444ff8036) (w 0x140e46c87c88a03 0x1f22282ccf10f91 0x34643e4450d938e 0x144668b87c88a1f)) (q (w 0x1f22291c5bb0bf1 0x25a43e445299a42 0x152641187c88a5f 0x2d6a2a5ccf50f91) (w 0x16ec69b45518b76 0x155e5e687c88aab 0x1f222acc01b13e1 0x6c6a8455f91da))) (q (q (w 0x158e2dd8afc8ac3 0x125a2bbc01b0c55 0x371c3e444978036 0x15fe6fc87c88af3) (w 0x31622c1cdb10f91 0x2e1c3e445858b76 0x162e00d8a5c8b13 0x265a2d0c01b10b1)) (q (w 0x16ec57d45a58036 0x16b674f87c88b53 0x2e222d8c01b1b91 0x16ec70545b38036) (w 0x171e2dd88aa8b7b 0x262a213c5bb084d 0x16ec4c745c98036 0x12ee2dd84ba8b97)))) (q (q (q (w 0x318216bc5bb05ad 0x16ec66645cd8b76 0x174679787c88b9f 0x1f222e9cd150f91) (w 0x6c08240218042 0x175e7a687c8820b 0x1f222f1c9570f91 0x13643e445e7972e)) (q (w 0x17a63ff87c889b3 0x3d822f6c01b1285 0x38d43e445ef8036 0x17ce2dd8de28be3) (w 0x2b222fbc9210f91 0x16ec22e45f98b76 0x17ee4ac87c888bb 0x1f222fec8890f91))) (q (q (w 0x12643e44035806a 0xaae15587c88933 0x1aa2302c01b0e65 0x6c7b646078036) (w 0x183600d89888c13 0x32e21cbc01b072d 0x6c6ff46158036 0x17562ea87c88c43)) (q (w 0x16aa311cb310f91 0x16ec2c645ab8036 0x60e00d81828b1b 0x221a313c5bb1235) (w 0x216c3e446298b76 0x18be2dd8aac8c57 0x1f22225c44b0f91 0x23bc3e445078a0e))))) (q (q (q (q (w 0x18f65a787c88c63 0x1f2232cc5bb14d1 0x1b643e4465f94aa 0xdfe2dd837e8cc3) (w 0x1f2209ec13d0f91 0x17ac3e446699386 0x14e00d80528bd7 0x29fa211c01b0845)) (q (w 0x6c51d46718036 0xa7614e87c88ce7 0x1f2233aca7b0f91 0x9ac3e4427184e2) (w 0x19e600d8e7a84d7 0x5d2097c12f0f91 0x3543e441758b76 0x40608087c881ab))) (q (q (w 0x1f2233ec9290f91 0x6c12c40e781ce 0x19fe2dd8ee284b3 0x1f22309c5bb0c25) (w 0x5ec3e441e383c6 0x7600e87c882f7 0x1720b4c01b02d1 0x6c025405d8b76)) (q (w 0x3ce07987c88097 0x7b203ec01b00f9 0x16ec372401b8036 0x88611087c883db) (w 0x1f22147c28f0f91 0x198c3e445bb9d4a 0xa8e15187c88cc7 0x1f2202dc05b0f91)))) (q (q (q (w 0xac43e441fd83fa 0x19e03387c88563 0x1f22186c30d0f91 0x46c70a434d869a) (w 0x1eb418f87c48237 0x23841dc431f8f82 0x1a2e01c81e48d13 0x1a6e3e18f2b0f81)) (q (w 0x13d627a87bd0659 0x59625581650935 0x12ac19c85770639 0x139c6cf431d8262) (w 0x35842a343399566 0x12ae55988c50b56 0x1b522bbc5ab0f45 0x3af43cc469d8326))) (q (q (w 0x18a234fc7b50f66 0x1e6a351c79b0506 0x1aa63e187c51d7a 0xfea211c2830845) (w 0x12b41fd46ab8ace 0x1182256c5db0d5e 0x49c27146ad8dae 0x30c1c6412792b6)) (q (w 0x1b40ec81268187 0xf601e809b0142 0xe1a036c4790b75 0x1dac458409b87a2) (w 0xe2c672412788f2 0x12dc010438d896e 0x1ac601f8dbc8b77 0x2aca35ac2b915ad)))))) (q (q (q (q (q (w 0x174c24f46b9901e 0x302c21a46bd8aae 0x268c23086d70f7e 0x30dc35e83d106a2) (w 0xb146798ce10c7e 0x161c25a863b0452 0x1afe2cb87188d7b 0x161c25a863b0d7a)) (q (w 0x1ee03d85a08d7b 0x1b1612b82610f22 0x2eea363c4b51439 0x16c42e1812907a2) (w 0x16643c8869f0506 0x145c29886c70c7e 0xc2c39885d9058a 0x88c20188bb08c2))) (q (q (w 0x18ec1998b2b1c72 0x1af425a8cf30b0e 0x12d431d82290b72 0x125c3e242238b0e) (w 0x109c3c887ad0506 0xd0c19984031836 0x1afc35e82230a46 0x88e35e82230a46)) (q (w 0x3842213c7190a45 0x1f0a1a4c3490b0e 0x7e405345239b36 0x24b2053c1910b32) (w 0x79c2d4426d84da 0xd0c27387c519be 0x9b43e087ad0f8a 0x23142018195058a)))) (q (q (q (w 0x1f6234fc2231566 0xd0c31d84a512ba 0x1a7c3d987e50f0a 0x161c293888104da) (w 0x9b620182230692 0x22ec31b85d90d45 0x18142d881e70666 0x161c16287c10262)) (q (w 0x1dfc13684030446 0x37f421341318692 0x3ca2098c1310b2e 0x33843c8863f0cf2) (w 0xd432f426d9836 0x1efc6628f04884f 0x145c110826d0e62 0x306c2dc879108c2))) (q (q (w 0x161c1a482230c8a 0x1b143a842218262 0x88611082690f86 0x88611083691099) (w 0x136c63783850b71 0x644110863b0452 0x4c42138587007e 0x9a667987ac8443)) (q (w 0x3adc27286f907b5 0x1752136c595183a 0x9dc28b85b9029e 0x1cbc22682cb07b6) (w 0x116c23084450d4a 0x1f0c0d1826d09e2 0x1eb41a186370bb2 0x213446a8c1b0f22))))) (q (q (q (q (w 0x4c42c3822104d2 0x4b42fa8d908443 0x88446e81cb0ea2 0xd2411187c10efe) (w 0x4c42138c1b0f22 0x88609884270f96 0x3ca42a08e650225 0x145c59385b9029e)) (q (w 0x1f2c22283db089a 0x176411184610e5e 0x235460d8791007e 0x1c0c31d8637109a) (w 0x4c42c382210666 0x2dc175823c829f 0x1d4403b87c10f96 0x53c15688dd0396))) (q (q (w 0x84430f8c1b0f22 0xccc09887030446 0x872098c5870442 0x2fc2af40bb8176) (w 0x53e26081610ba6 0xf5a110c2c30759 0x346c24d40af815e 0x8f614087ca8447)) (q (w 0xce0198f510171 0x1e4205cc8eb0f99 0x3fc0ba42698a76 0x1ee12e807a82eb) (w 0xd1a12ec44d0851 0x374380426d8312 0x1dc15a428180e6 0x2e605c87ac8587)))) (q (q (q (w 0x30521a3c22f0139 0xee401043498922 0x60e042818286d3 0xfa21ebc7210b21) (w 0x88c20480b11466 0x11c04183610c1a 0x23a2058c2b50dd2 0xfa60ca82f91a46)) (q (w 0x1412213c021134d 0x2ad46ce44459a96 0x13064a681968923 0x19c14f43e987d2) (w 0x263214fc2b71d22 0xd5c25f83a30562 0x160c14f848f06aa 0xe3c2cd8641099e))) (q (q (w 0x6ec0de844103ae 0x6ee00280070212 0xed426d829f0b05 0xff430783591632) (w 0x6ec018852b0cea 0x11040eb838f0b36 0xc608481bd000e 0x166c1c78cb3037d)) (q (w 0xa7e26781bb8062 0x155c2c185f100b5 0x32240fe405b871e 0x91414a834d08ea) (w 0x243308ba7032e 0x6ec01f82ab00b6 0xe3c2cd81bf053e 0xc4084844103ae))))))) (q (q (q (q (q (q (w 0x174c05d817280b7 0x2c5118ead0536 0x2e9c1d1831b0aa6 0x2ee267817b131a) (w 0x6ee4b583490f19 0x5c40b9818719b5 0x2e3c29585fe837f 0x6ec1c381bf08e6)) (q (w 0x164032839b0436 0x1a841358a73032e 0xfc15180bb0012 0x75c1c7859b099e) (w 0x16c0dc80310882 0x10b2018c9bb0212 0xb4c74888d10b02 0xd6455083450366))) (q (q (w 0x1661c7859b0a9e 0x16e01f862d09b5 0x10b44df828f0d69 0xffc02c855700b6) (w 0xe8c24780090b06 0xd141ac838106ce 0x166c2a7812f0b12 0xa8a02cc031071e)) (q (w 0x35dc516864102e6 0xfb42f8841d0a5e 0x18f41fe80f30436 0x153c0978345086e) (w 0x16423984750b36 0x14fc286405b871e 0xdba05dc5930322 0x16241ef83a3000a)))) (q (q (q (w 0xd54018859b0a9e 0xdba084c38f00b2 0xd141cd81b514c2 0xc42cd854f025e) (w 0xe3c02c847306aa 0x5ce02d8109061a 0x14fc16c86b50aad 0x644267844719aa)) (q (w 0xd140b985930176 0xd542cd854f025e 0x16c1c7805908ea 0x241d1405b8212) (w 0x166c2a7858900b6 0x1642398107071e 0xe3c2cd854f025e 0x16621f8c848013))) (q (q (w 0x10b44d3860f0a19 0xc41c78059070e 0x18446434059848e 0x874003802f005a) (w 0x32141b7850d00ce 0x269c26d8197091e 0xe3c2cd85eb137e 0x2a016c0590062)) (q (w 0x10b4642836b07ea 0x27bc1168353005a 0x91c018838f0b36 0x16e004848100ca) (w 0x166c02d835713dd 0x94c4c6405b871e 0x2fc401785af0562 0x133c1b7850d000a))))) (q (q (q (q (w 0xd54018859b09b6 0x154c12383570996 0x1b3c239800900b6 0x2984642402f871e) (w 0xeec02c802d085a 0x16c123803106b2 0x5ec4ca402d805e 0x9147488ad70b06)) (q (w 0x132c2db848f03a2 0xd4c550838106ce 0x91c018838f0b36 0x2402d82270aa6) (w 0x1f02004c02d005e 0x4e40bf402d8b92 0x2e4c159402f80fe 0x3a9c26c403188b2))) (q (q (w 0x114114826e80b3 0x16e2678286808b 0x36c06c815d0249 0x106406e818280cb) (w 0x65c22281b10f22 0xd0442485290982 0x4a42a48271067a 0x2ee1bf87be80cf)) (q (w 0x127a06cc25f189d 0xa82083c3eb0c16 0x11c1454109973e 0x26b45a282d11ae2) (w 0x8ca097c6770d4a 0x576299863f1746 0x18742718537171d 0x5ce18182a308f2)))) (q (q (q (w 0x5ca0c1c9bd04a5 0x1daa0b9c2a3030e 0x14c0dac0dd05c2 0x133c0c884010c3a) (w 0x7f660582228377 0x9dc10dc21d07a2 0xbf43b5879b059a 0x118432b84f105ca)) (q (w 0x2a8c15a422d899e 0xaea119c4610dae 0x1dac409829b02f6 0x6440c984cf01ba) (w 0x8cc122c2a3007e 0x113436784d709a6 0x13c43df822d0376 0x1f4a116c4cf02e6))) (q (q (w 0x1de2123c7711472 0x1e52135c7d71472 0x2ddc3ea87731c96 0x337c0f3826b12aa) (w 0x1b5c32d82470722 0x149c230849b119e 0x6cc1f18512848f 0x9ae296863f05fa)) (q (w 0x2b941d484e5048d 0x31c40dd88d1089a 0x133c296863f007e 0x27c14487908377) (w 0x1dac0dd81d31162 0x6440c9822d04d6 0x18fc26781730f82 0xd6c214879a8377)))))) (q (q (q (q (q (w 0x8b413585130f7e 0x11340e884cf0c7e 0x6ec0ec81dd0c3a 0x1b5c60584388377) (w 0x187422687bf08c2 0x7440ec81dd036a 0x6ec00484cf02e6 0xa412988a283a3)) (q (w 0x74c0ef838906e6 0x138c5c785370c3a 0x20d43d941dd8c7e 0xad42e4860d00e6) (w 0x77422688b10f22 0x11bc1d7824483bb 0x75c200861909a6 0x1dac4bc82fd036a))) (q (q (w 0x5cc0c881dd01ba 0x6ec00481d10546 0x6d20ddc4cf0f82 0x133c3b582fd0802) (w 0x27c3a741b58322 0x18740e985c91422 0x135c0c481b500a6 0x64c24d865b0376)) (q (w 0x1efc3e082a302e6 0x23c47b409f899e 0x10ca047c3510cd2 0xddc1e94173899e) (w 0x29b20dac51d09f2 0x2a4c218411d823a 0x122c0238d688377 0x113c4a385610906)))) (q (q (q (w 0x179a0e8c3dd08a6 0x18fc5e041d39c36 0x30c435084de83bb 0xe5c3f6422d8c7e) (w 0x1f643e8803f048b 0x75c47442478fca 0x65a135c2fd161e 0x2143c88e431c9a)) (q (w 0x15ea137c63f00e6 0x12a4437411d823a 0x192412c8483081e 0xb9c111835d06c6) (w 0xf745418a7905da 0x1b6c37384cf0fa2 0x1fb43ec849b0cb6 0x966201863f023a))) (q (q (w 0x39422684150edd 0x12a45128223086a 0x1b6c17684a5094e 0x29ac3c282e70cb6) (w 0x1faa138c49b0dce 0x65c2b3815d0c86 0xe2c7458b070ab6 0x3d8c24181290f66)) (q (w 0x29ac3c28271155e 0x1f441ee849b0dce 0x4743f687d9099e 0x57612c84030c7e) (w 0x26b4039812904f1 0x8dc48b4259968a 0x46e266811a84e3 0x1e4424d865b1c49))))) (q (q (q (q (w 0xa262838640850f 0x12a42718a2504b9 0x298212ec4a5094e 0x19c2fb429588ce) (w 0xa7e267894a80cf 0x19f2150c4cf0931 0x167421742ab89a2 0xade1b48c148563)) (q (w 0x16b215dc4cf09dd 0x307c2be42d9899e 0xc0e268844a85cf 0x1312083c4d1020d) (w 0x133c52f430d81ca 0xd160de84c88637 0x1eb43bf85f51d7d 0x1eb42d8879a8693))) (q (q (w 0xd761a8849e869b 0x22621b1c29d029d 0x7d21b4c647152e 0xe4466f85450432) (w 0x13c41d88a4a8433 0x26dc5ce436b899e 0xdce35c8cc086df 0x1f043e2813b00dd)) (q (w 0x2243c8806f8f5a 0xdde11b80568113 0x1efc2668089011a 0x5aa044c4f1099e) (w 0x23603581891052 0x18fc04485150225 0xa403984cd099e 0x9c264801d004e)))) (q (q (q (w 0x10a00ec007004a 0x62c050819704be 0xa601b899105ee 0x1f0c3b489f50f95) (w 0xde24d865b02de 0xb9401b802911e5 0x133400e84cf0f7e 0x37412a85a68053)) (q (w 0x66423882e103ce 0x1f2c3e088990276 0x302c3d687c30f8e 0x203c01489ff04ee) (w 0x18fc24d8ab30cb6 0xa600e84cd099e 0x196c1a280dd1561 0x1f04037849b0012))) (q (q (w 0x133400387ad00ae 0xa601484cf0f7e 0x13343e0813b0a69 0x6dc1608a62806f) (w 0x7426680370f22 0x49200ec7ad0052 0x19fc0ea82a3030e 0x11e44ff82e1103e)) (q (w 0xbfc02a8a9901ee 0x5aa00ec01d000e 0x234035803b008a 0xa60ca80070312) (w 0x1da407284cd0059 0x133c3df801d0f5a 0xa640048a02803b 0x28942548482805b))))))))) (q (q (q (q (q (q (q (q (w 0x227411184510da6 0x4a409c802d07ba 0x3400280e502f2 0x1b9c1768237003a) (w 0x196c26787bf0db6 0x1f3426687c10936 0x222a006c057007e 0xb8c20c85db04ee)) (q (w 0x1da402a80f70f96 0x1f343df87c1001a 0x7426784cd007e 0x378422d400d837a) (w 0xa8c033819903ce 0xb6447801d0832 0x7540d880271e79 0x28c0c48682806f))) (q (q (w 0x360468081df1322 0x229c01b82e105c6 0x27bc1a98a2311ea 0x223c11b801d0c7e) (w 0x79c267845b0d26 0x340168403174e 0x5aa01bc005099a 0x1a0c4538d770312)) (q (w 0xc9c4d989910b6e 0x5b41468d0113ee 0x18fc003800505c6 0x223c11b801d007e) (w 0x1334267845b0d26 0x79c01b850b03ce 0x1a4c2018005174e 0x34266802d08b6)))) (q (q (q (w 0x10e13b8626806f 0xdc10680cb1026 0x223c11b801d000a 0x3426784610616) (w 0xb8a01bc4cd005a 0x1184185888f0086 0x1334267802d0087 0x95c2844045801a)) (q (w 0x200a02ac45b0d26 0x1ae04e86df045e 0x1aa044cf1708b5 0x742668007000a) (w 0x544032812280d7 0xdcc1aa8385180a 0x145c29e83290252 0x16d42db82311c52))) (q (q (w 0x90c0f3806b1002 0x9c02a8089010a 0x91c022819903aa 0x8dc00e863f000e) (w 0x116c33b8693111e 0x34266802d099e 0x281c01b8191032a 0x742668005006e)) (q (w 0xde006802d0806 0x140ea802702a5 0xc9c0148682808b 0x11417082e305fe) (w 0x3bdc11385b5114e 0x223c11b863f03ce 0x2534267845b0d26 0x100c01b83e9140e))))) (q (q (q (q (w 0x133400e800d005a 0x133c0214029800a 0x100c01b83e9140e 0x133400e800d005a) (w 0xd847684043800a 0x38a428b812909fa 0x1ac40085b50b6e 0x75401380550112)) (q (w 0x91c01480430332 0x203c01b83e9140e 0x100c22d8ab30cee 0x18fc0028237005a) (w 0x3400e84cf099a 0x9540398112804f 0x1e440db863f03f2 0x34267801d004e))) (q (q (w 0x37c43e24029899a 0xf0406e82e304ee 0x40c3e9402d836e 0x1f1c04a802d0fae) (w 0x1b6c12380270f22 0x2acc462880f0936 0x13c40bd84610616 0xfc266800d099e)) (q (w 0xb600e802907d2 0x380417181c50655 0x94c13281971a02 0x36b201bc1b70c7e) (w 0x334417183d7051a 0xfa40168037004a 0x7401f863f0052 0x9c3c881b7001a)))) (q (q (q (w 0x206c2018630804b 0x1e440db80251862 0x133400e800d004e 0x176404d400d800a) (w 0x1a5a00ec809141a 0x36dc3274025872a 0xa60258338804f 0x2f6a016c3610ac1)) (q (w 0x307c0d74037866a 0x6cc0f085f28087 0x12e06f8650808b 0x1560418365078d) (w 0x1963e0813b0f59 0x30a035c0e31161 0x76475c408987ea 0xee2046c25304aa))) (q (q (w 0x9343c8409b818a 0xd640628e96813b 0x3d406783ef088e 0x1b041cc40a1899e) (w 0x20c5c540a38c9a 0x31609a86e88187 0x32e026804f0c41 0x33e17c8d790c35)) (q (w 0x38ca06fc1f90f21 0xad4458812900e6 0x1f2a07bc63f0dd2 0x1da426787bf08ae) (w 0x115c07282be8227 0x133c3d787bf0ed2 0x9bc0fd4123899a 0x4d622b80e5056a)))))) (q (q (q (q (q (w 0x24e20a8c25d0905 0x54e24d865b00ca 0x1334089844d019e 0x13340a940cf88be) (w 0x3dc0cb415388be 0x54c13580e502d7 0x117c089844d019e 0x2d0430d40cf8ed2)) (q (w 0x2bc43c8416d915a 0x1eac665806b02d6 0xd6c26787bf007e 0xc3457887e480d7) (w 0x5ac1e083970f22 0x126c36d865b1c96 0x1ac1ee822306b6 0x133c3df83dd0446))) (q (q (w 0xacc0c1406b82da 0x5ac3c8875500a6 0x1ac3cf8ed51422 0x196c31f82b500e6) (w 0x4a40b684cd0936 0x44c226815300c6 0x14e26780cf0ed6 0x4a43c882790ee1)) (q (w 0x35ec1cb876700e6 0x1d945a882b50dd2 0x196c029876d0ef2 0x33c3df876b0936) (w 0x14e266803f099e 0x18e0328aaf0f81 0xa8c4248b070269 0x15bc2d5406b801a)))) (q (q (q (w 0x19243f981e710de 0x7ec04182590062 0x196c09481390f22 0x1ba406288b1056a) (w 0x48c0358c930936 0x11443f087fd01ca 0x133c22f845708aa 0x1ae029803f099a)) (q (w 0x1cc03c86a70e9d 0x172445882b50f22 0x12740cb863f09aa 0x1334029809f089a) (w 0x172421282b4819f 0x113406784e30312 0x117c07280530546 0x2c43ec40cf80d6))) (q (q (w 0x133406787c08227 0xb041e587b6819f 0x1d3c09786530332 0x1e4403980790106) (w 0x22c415a87990272 0x116c2e486e9018a 0x2e2c1e540c588be 0xad414780830fba)) (q (w 0x3143d881130dd2 0x114422680e5019e 0x14c266809f08be 0x4a40b640c580d6) (w 0x39407b86e9032e 0x314266809f08be 0x1da4029844d00d6 0x1ae072823280a7))))) (q (q (q (q (w 0x1362062c2790f21 0x16602c80cf8682 0x14e029806b08bd 0x353424e836f0841) (w 0x1ae04f84cf032e 0x18fc29282210065 0x14c3b44033899e 0x3de328868680a7)) (q (w 0x14c49e833b032d 0x45e07881168247 0x4d63d086990ead 0x4e602982fb0b79) (w 0x54e27981990581 0x172053c261014d 0xd04248416b846e 0x19430a8e730efe))) (q (q (w 0x21409480dd0f82 0x3402985351af6 0x126c32d816b0f22 0x81c091416b899a) (w 0xf74221838b0aca 0x1f041b08c570c7e 0x100c22f84cd02ba 0x10444a3416d82d6)) (q (w 0xe64251888b06f6 0x13c32983ab0d86 0x9dc22f8d6f01de 0x35ec06e80a9122e) (w 0x1504006815d0a6a 0x133424d86c90cb6 0x5760b6879102d6 0x81c09c893d032d)))) (q (q (q (w 0x14c12882b90086 0x3c1a09cc03f099a 0x37448b8065087a 0x196c31f85351af6) (w 0x57409c87910936 0x133401f816b0806 0x54c3aa4139801a 0xad450887db00e6)) (q (w 0x1f120a9c3610782 0x1efc0aec7c1072e 0x133401f84cf0f9a 0x1ba209cc13902d7) (w 0x1e6a0b6c4cd00ca 0x1efc0b6816f81e2 0x1ea20bcc4cf0272 0x13943cf87ab057a))) (q (q (w 0x5e411682590066 0xfc4938a95032e 0x4e43df849b0cb6 0x3862019c4cd099e) (w 0xcc3c88183810a 0x4e43df849b0cb6 0xe5c3cf4033899e 0x5743e641918f46)) (q (w 0xce019816a82bb 0x1f8c3d580f10781 0x1334116817882d7 0x5e601984030272) (w 0x60e26781830f7d 0x54c0b580f10321 0x60c3c88179048e 0x126c36d865b007e))))))) (q (q (q (q (q (q (w 0x133426781390f7e 0x96403240338066 0x60c3c8879b135a 0x133c3df849b0cb6) (w 0x1f320a9c139099a 0x1944d6416b807e 0x126c32d81530322 0x133c09c87bf099a)) (q (w 0xf140c3815082f3 0xe5c17682230f0e 0x1b6c02983dd1426 0x2d1403f80f10dce) (w 0x384a0a8c49b0cb6 0x1d542b4803103ce 0x4a40bc81510fb6 0x3c45a289ad1422))) (q (q (w 0x1e4429388cf0322 0x80424d865b0306 0xcc266803f02a6 0x5ac26781390f7e) (w 0x26443428df28063 0x2f6a019c0531aaa 0x64c02c4139811a 0xcf434740598062)) (q (w 0x54601882a10526 0x33e01880cf032d 0x2a5413389ab0245 0x2c14d8ec68247) (w 0x14c40f803114a2 0x3934430819682a7 0x5ae31f80870566 0x133c3df80f102d9)))) (q (q (q (w 0x5e61bb816d8f36 0x133c3df84cd00dd 0x240bc806f8f22 0x65a0bcc031099a) (w 0x3740198a950cc6 0x1d3c1e78a110f6e 0x126c32d803100a6 0x7435d86f48067)) (q (w 0x26c41e484e509da 0x1eec3d987c706c2 0x60e26787bf0062 0xa9c33182b1032d) (w 0x172405b80dd00e6 0x24c09181830f82 0x1b6c3968731016a 0x18fc24d862508c2))) (q (q (w 0xc4266817900a6 0x1f02049c541058a 0x126c32d87ad1c0a 0x24e26680930f22) (w 0xa4414d816b0015 0xb62091c00d0062 0x13340188053041e 0x48c05a416b807e)) (q (w 0x13c40b5806f016b 0x1be0b681790126 0xb7401980dd0bdd 0x77402183af02a6) (w 0xc404f806d032e 0x14c17f8a99099a 0x70c0f9403380de 0xc404f81790f22))))) (q (q (q (q (w 0x14c17f800d099a 0x2d416c404380de 0x196c021803309e2 0xc426681790936) (w 0x5b4037805305fe 0x350417d81d28067 0xc4029800d0532 0xf601e81da8087)) (q (w 0x4a46108059032e 0xad4374865b00e6 0x1efc3cd80f10936 0xcc267863f0086) (w 0xc402982a3030e 0x1ac17d854a8087 0xa644248c0303a6 0x2401f8053001a))) (q (q (w 0x1e6a01fc031099a 0xfc02cc7bf050e 0xa8c01984cf0086 0xbec763403f8062) (w 0x19c278820903a6 0x133c006817b0532 0x36266803100a6 0x1cc094803d019d)) (q (w 0x126c15a86e90cb6 0x1e6c0788053030e 0x544267800d0f7e 0xc401f80330546) (w 0xfc0068058807b 0x133c01980310546 0xdc09c400d807a 0x3450d40318372)))) (q (q (q (w 0x37403980308067 0x126c32d86e902fe 0xde0068ca48063 0x192201ec0970f7d) (w 0x1e8c437839102d2 0xfe24d865b005e 0x7fa021c00d1959 0x1ea40fd80538396)) (q (w 0x10e021879080b3 0x26ea01ec0f10079 0x167c018406b801a 0x532018c5350f22) (w 0x121405083b9083a 0x1b60068185088e 0x1b2037c1890455 0x119c24280b9171e))) (q (q (w 0xccc3b487bf0396 0x1e6c1a6823501e2 0xc4531867701ba 0x1943e0845b0b92) (w 0x32ca036c00d0f5a 0x243e24093801a 0x13dc16280570002 0x6aa000c7ad0f82)) (q (w 0x194c78e8c770da2 0xf407480f10f8a 0x1724373808300fe 0x43cd849b016e) (w 0x1eb403287c100da 0x2629a8f108003 0x1e4201ec00d0c81 0x2e43574037806e)))))) (q (q (q (q (q (w 0x129425b84b5107a 0x3dc0d4406d88fe 0x20bc45b81c9002a 0x21445881370266) (w 0x13dc162805d0062 0x6a200ac45b0d26 0x3cec005405d8d0e 0x27e0068097827e)) (q (w 0x341a884bd012d 0x24e0498790812f 0x28615a80c30dd1 0x28407680e90ca5) (w 0x30e00684da816b 0x1ac3d680150f89 0xc0c47e82de802b 0x1b7449b834b01fa))) (q (q (w 0x25c463863b08ce 0x292c79d8b2f09b6 0x12d41a8835d18d6 0x239c2f44097801a) (w 0xb7a067c4b10966 0xa6c04483030d2a 0x3cec04f86dd1266 0x292c06785d706ba)) (q (w 0x22604b800d06a2 0x8fc32881c900b9 0x4dc09980ef116e 0x116c01888b10d26) (w 0x7bc04280890f7e 0x543d687c500ae 0xb14035800109ee 0xc623382aa802b)))) (q (q (q (w 0x1d4202bc1ff11fd 0x35cc4da87690316 0x15c3cd405d8256 0x17602e83d48113) (w 0x71a04bc6550795 0x25044e280dd089a 0x102c1e880971a92 0x8f454e864b066e)) (q (w 0x22402e884f0f9a 0x1f2c3d680010506 0x189439c879b0f8a 0xc2c32b849b0cb6) (w 0x1f1c00a806b08c2 0x1d4202ec00d0066 0x162c3b480978396 0x1efa04fc12b1ae6))) (q (q (w 0x162c5a2812906ba 0x1dfc037875100f2 0x1e6c3d684b5013e 0x2f43df406f801a) (w 0x180c4d684a50bb2 0x1dfc05c812b0b66 0x343e685690f5a 0x1bdc2758b4680f3)) (q (w 0x22437480a1062e 0x217a04fc79b03fe 0x4a437b8ce509d6 0x1efa050c6e90142) (w 0x28406e80f10062 0x1f3403c84b7013e 0xcc3e3805d00de 0x1ce432d865d119e))))) (q (q (q (q (w 0x189424d845b0a4e 0x13dc3d687c50f36 0x600a806b0002 0x47200ac9650efd) (w 0x20c0b140318b2a 0x2dc66f81690a8a 0x1762a289df0766 0x1be3c881e70499)) (q (w 0x1e42030c3d100c1 0xb941b4409f9b66 0x173c2e689b70332 0x286006817517a2) (w 0x2f60f585710a8d 0x28ba07bc4bb0d19 0x119c3df411d801a 0x4de00689e48247))) (q (q (w 0x854374802705e5 0x151419c8051062a 0xab4230873101a6 0x4a425080648273) (w 0x384025413f801a 0xc5410a86e9031e 0x151419c813900a2 0xab4230873101a6)) (q (w 0x14641e863a8097 0x38603284b5027d 0x1564055827d0c0d 0x18410541398dd2) (w 0x186094806501c2 0x18a42ec892b0191 0x242c3e183390622 0x1f32070c3330f8a)))) (q (q (q (w 0x150c34d405180a2 0x159c028847f00ba 0x168c3d6833301c2 0x149c467849b0dce) (w 0x4dc3e280011216 0x1843d6405d8f9a 0x149c46784610616 0x16645dc837280c3)) (q (w 0x1e440f380730a3e 0x19e42d2817f0272 0x242c3e2805d00c2 0x1eb424d865b026e) (w 0x1f3400087c30f96 0x1d440c4834880bb 0x302c1e783c3044a 0x1743e380010f9a))) (q (q (w 0x1e442ce825281c3 0x196c0bf80730472 0x4fe0cc82570936 0x4ac3bf814911e1) (w 0x38444c813f00ca 0x1f2c3e387ad18ca 0x1cc4312871b0f86 0x386000805d08c2)) (q (w 0x12d431a841b0861 0x4fe09480650416 0x277c0a4c37507b1 0x18ec252884d0bda) (w 0x126c37387cd00a2 0x167471e414d8ace 0xccc2d281e70aba 0x1ba40bf800f029a)))))))) (q (q (q (q (q (q (w 0x100c0708567027e 0x126c32d87cd0f5a 0x95c03740e18002 0x1be6328c7d0672) (w 0x102c05081ff007d 0xd7c63b87910396 0x2146058a631e3a 0x149c46780d10dce)) (q (w 0x1f0c28c84fb0032 0x196c0bf84610e62 0x18437480dd0936 0x663e0890b0f8a) (w 0x176409c80d307b5 0x12d402886350666 0x1bc2b3801908fe 0x664030817f00e6))) (q (q (w 0x242c3e282f109f6 0x196c39888cf01c2 0x149c28c871b0e5a 0x1f1c312849b08c2) (w 0x1f2c3d687cd00ba 0x127a00cc0010f86 0xfec252831303ee 0x3409485db0c86)) (q (w 0x107c18d87be807f 0x61c2b383d10ed2 0x21043bf803f1b86 0x4a4032812b00da) (w 0x189439c87cb0f5a 0x1184185849b0db6 0x298a028c5950002 0x1da449c87bf00b6)))) (q (q (q (w 0x1f0423b877f0cde 0x1b9c31287390f5a 0x126c32d845b0cba 0x2e4355405d801a) (w 0x1d44133811d19de 0x187c04289b50f22 0x14402e806d02fe 0x1ce43e580190bb6)) (q (w 0x14624d865b0c4a 0x15d417784150ed1 0x1b43bf803f0ae6 0x1ce43d680650256) (w 0x1134230830b0c4a 0x1dfc0c384e0807f 0x1ce43d687c108ee 0x116c32e86e70c4a))) (q (q (w 0x1d4202ec00d0936 0x17403689b51b82 0xfc374810b0ed2 0x1f1c40b8dcb089a) (w 0x642ed87c300a2 0x189439c872d0f96 0xfe000849b0cb6 0xc4c39d840b0959)) (q (w 0x1642028c13b0256 0x39341338d1d1802 0x26d43c887510b32 0x187c0bf8073010a) (w 0x1cb40da86a300a2 0x13fc3e184610e62 0x176c01f86291216 0x1f2c00c86250e72))))) (q (q (q (q (w 0x424d865b0f5a 0x372c2b4804a80a3 0x1f1402887c7047a 0x1cb4467803f1216) (w 0x1f0c3d686250a4e 0x642ed861f0002 0x5dc05840198f96 0xe2c3df802d805a)) (q (w 0x12e1db8a1e807f 0x2ec417082910119 0x14607f859d036e 0x191a02ec00d0011) (w 0xaac76e844d05ca 0xf2a036c00d06a2 0x13c051406f889e 0x13e07783c70756))) (q (q (w 0x22046c00d1db9 0x138a004c00d00ca 0x38543b440a18042 0x194c36883e701ca) (w 0x1fc056840b094a 0x1945318f1d18ee 0x172405b800f0f8a 0x126c37387ad0f82)) (q (w 0x6400480a3801a 0x23c01f84a08013 0x4a4095877f096e 0x174006847f0f5a) (w 0x2400087c30032 0x127c25b877e807f 0x17600681290256 0x1e44656806d0f8d)))) (q (q (q (w 0x174374853501ba 0x1f0c3d68351029e 0xe343bf405d801a 0x11fc094812b005a) (w 0x1f1c037801c805b 0x1e4403f8cad0ca6 0x3bc016853502fe 0x1743df80b101d6)) (q (w 0x1cb423f87c30f5a 0x126c36d865b0c4a 0x2401f84f1001a 0x600080190f96) (w 0xbb41e080ef03a1 0x1b6c32d84a306c2 0xbc2004c49b0dce 0x20c6e640199216))) (q (q (w 0xb617c8664803b 0xfe006846915e9 0x18d202ec2fd0b79 0x17641e88a1f165e) (w 0x2b12036c5c10b8a 0xd6c1b38d6d0972 0x10341f2406f801a 0x226203fc5c50b82)) (q (w 0x3b40d382b50026 0x22ca009c4610e62 0xb44040828504f6 0x20e2308657056a) (w 0x204168828b059d 0x47a023c0470346 0x168402682130ca2 0x3a40768177020a)))))) (q (q (q (q (q (w 0x5f40238180809b 0x1efa023c6770d4a 0xf043d840818162 0x53c040408f8f66) (w 0x7fc07881228103 0x2de00680f88163 0x1b205cc00d02bd 0x376c2fd406d801a)) (q (w 0x34f431040d18a02 0x118418585c507a2 0x3422440e1801a 0x3e600684e081df) (w 0x24d207fc00d088d 0x34500411d801a 0x48e006899c823f 0x123209cc00d153d))) (q (q (w 0x344d7413b801a 0x5360068b2e827f 0x230a0a7c00d1721 0x345e74151801a) (w 0x57e0068bd082a7 0x1bc20b1c00d193d 0x34617416b801a 0x5d600688e082db)) (q (w 0x375a0bcc00d1c29 0x342e5417d801a 0x64600682d68307 0x3cea0c9c00d0b9d) (w 0x341ce41a7801a 0x6ae00689028353 0x26920d7c00d0c2d 0x342fc41b1801a)))) (q (q (q (w 0x6f6006866c8373 0x24fa087c00d021d 0x3433741c3801a 0x71e0068658838b) (w 0x374a0e4c00d03c5 0x3400d41d1801a 0x74e00686888037 0x2b720ecc00d04d9)) (q (w 0x3414441db801a 0x36006835c83bb 0x3e20efcd310f21 0x16743c841e188f2) (w 0x7ce102879083c7 0x1e420dbc1b70f21 0x80c3c841ad835a 0x21e043879083ef))) (q (q (w 0x1e420fcc2630f21 0x9243c841fb8496 0x80e45787908403 0x1e42102c4df0f21) (w 0x30c43c842079846 0x83e5448790841b 0x1e42110c5030f21 0x344c3c842239762)) (q (w 0x8b66c78790844f 0x752117cb7d0f21 0x13643c841d5846e 0x8d667187908467) (w 0x1e42034c23700d1 0x6843c840998132 0x8e64e687908343 0x1e42123cb830f21))))) (q (q (q (q (w 0x70c3c8424985ce 0x92e11b894e8387 0x1e42126c9e70f21 0x31343c842519b5a) (w 0x406080879084a7 0x1e4212ac2b90f21 0x1ef43c8413d827a 0x29e053879084b3)) (q (w 0x1e4212ec4f50f21 0x8dc01f40d981b2 0x17602e8790807f 0x3752028c0510f21) (w 0x2d1408b89ad0022 0xb4402987508023 0x1f0c3e381a300f6 0x1eb4141845b0d4a))) (q (q (w 0x145c291407b806e 0x3cd427288fb0bfa 0x1cc403d83bf0232 0x4162803708c2) (w 0x45e02d88f080f7 0x23cc08cc18902f9 0xa0c505877f02fb 0x197403d87cd0f5a)) (q (w 0x1efa03dc00108b6 0x28607880b10142 0x3c405882ab0f7d 0x97e458823781ba) (w 0x7fc050818b14c5 0x116c33b825f1af6 0x1ac09b807b006e 0x39f45ac830080f7)))) (q (q (w 0x1844d640a188f6 0x116c33b87c51216 0x1ec485406180f6 0x118418584b500da) (w 0x1b63d6828300f6 0x942ef80b50795 0x1f1c3e2890b0d46 0x149c46782c50f9a)) (w 0x9603687ad00f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(1,17531416866987303042629638),(4,544998783743385687),(6,990912328974418034),(8,6288255113594316382072922507149352),(9,544997684231462919),(10,157240632238102),(12,108207716346633456483983430),(13,66499000275189672045895722),(14,19193585671),(15,1121499123834839191),(16,121510666362994),(18,8855473103703886422071),(19,2029376059480614297610),(20,307043890308155370335036063782),(21,1035947775559917768),(22,1121514516997644435),(23,19193880587),(24,1139543212648317146),(25,1974503),(26,1139547611097440370),(27,1925166),(30,238),(31,75264192600716640523984943),(32,139100771770541),(33,1974318),(34,8523287576497140080755),(35,130870426294835065087451158),(37,76473561182727483963441355),(38,32040334510305875408936983),(39,6774587278112027412281461303296014),(40,71032324826547965316186158),(41,139097952149527),(42,183625354657799),(43,1116992773347008562),(44,9335169494068232380431),(45,14429692049),(46,9187316318854703898670),(48,9335088431473627947063),(49,981886981066424407),(50,14631256091),(51,842273747042017394),(52,8633846428353745231919),(53,1925351),(55,827020419324106817510978043951),(58,157240364032047),(60,517281375720054157032069965951455596470327),(61,15772106807),(62,4612194984013112729647),(63,916177787546131378791088799762),(64,559615093308624298432929677334),(65,284758549830665695489943715862),(67,79724190720046),(68,136351656902706),(70,8486470663287348846742),(71,846820508149446098104359534614),(72,100065222516762),(73,1892398),(74,7261716727097430492021553269448794),(75,16979795984),(76,7932924208294592069678),(77,981901281160552563),(78,792727004046802990),(79,792727002435403815),(80,9187564043224837619865),(81,128657491705970),(83,8892366574258851520558),(87,626472924403049035414726164632),(88,14563074071),(91,1040450275608043655),(92,9187577553474769576146),(93,1053962173934362650),(94,13356005718149585920045),(96,4612231017211802509372),(97,1802456),(98,1058448727105191982),(100,128657491066978),(101,58830448975883),(102,10183021592041931055122),(103,1040453024656056434),(104,76473745587089785239273586),(105,1612345298024603689),(106,1139547609688113266),(107,16175194158),(108,6383339152709354840110),(111,102815948431406),(112,66194370739048437453832234),(115,968391028141899890),(119,118761685827734),(121,1139547610426310770),(123,9335169526510470750323),(124,1769632),(125,8634112154473641828406),(127,118761685926038),(128,71031291678273249297186862),(129,109412398879118454434881627),(130,463901001343385614),(131,1035948325248606362),(132,9335043393282626437235),(134,15053083657681976754216),(135,972836349491232782),(136,9150638968851158327395),(137,8486484121303363805206),(139,14429692017),(140,16711393425),(141,14698094737),(142,120410617782426),(143,14497259677),(144,886401642377635721902182293551),(145,118761685926023),(147,1121515618589655087),(151,1072090531616993042837090254854),(152,139104395567159),(154,10552573538141381378135),(155,1974507),(156,1058466873409495179),(157,8117553798412569755763),(158,9334894760748007702574),(159,15906570445),(164,7416109081621737070598),(166,130306826453197),(167,14497153181),(168,990912328639144083),(169,1035946125889290383),(172,1237018),(174,1135035763588489303),(175,1035946125889290374),(176,1017933926738837618),(177,1049465171511795922),(178,563008783400542234),(180,6107512851),(181,1058466323049701515),(182,1121514518809747640),(183,12214525975),(185,8043753311868605218931),(186,1745107),(188,14765203601),(189,8338910223695779127410),(190,16712073373),(193,1067473522573025395),(199,222104838832168),(200,981902925864427635),(201,69521278376613707965841523),(206,31131758528153741401669642),(207,13208413748962376736809),(208,72846377850447738092994606),(211,1053963273782313099),(212,990912328303599755),(213,7969961829223347151000),(214,92919940833326),(215,13490135185),(216,118210990121095),(218,113652235457531251960594505),(219,100616522227758),(220,70730241085215083955568755),(221,76473708666594335116320883),(222,8855486620552029077654),(223,606657117106701645274896547980),(224,16980336856),(225,8080516178030550474798),(226,1286297),(227,8080637785666051260531),(228,76171477238713925323776114),(229,16979796113),(231,79724190687278),(232,16711778464),(233,119860928594035),(234,126455045496879),(236,120411020042385),(237,1121523315238314134),(238,102816619323506),(239,1058470170803388462),(240,16711418009),(241,16040943662),(246,626472622134709627167687671923),(249,129205167022126),(250,17531121683048928624328710),(251,102815813951534),(252,97318121644078),(253,131403116503086),(254,1035945567878529046),(255,10200997911),(256,131403519189038),(257,16040878126),(258,6899902023371278147630),(259,55919534564746432043073582),(261,139102919475354),(262,8670987648018592907310),(263,824256598612434990),(268,7342497225312351914061631659786246),(269,69521573520030678706216982),(270,124258908258418),(272,1099009712664231982),(273,968374537145081902),(274,16980304032),(275,500184299868538469886584078382),(277,16979853469),(278,8781442905538426888238),(279,6936818045460759494702),(281,6936818037214422122542),(282,16174997550),(283,120404174102551),(284,5111635216467800313120342752149550),(285,1540287703248683063),(286,9298276037814301646908),(290,76170812655968332265775191),(291,1058448728715903022),(292,8670987630975223283758),(293,8633923006042299793455),(294,986391134677852206),(295,9298276030114096889970),(296,132503232192558),(297,8781442905538628214830),(298,9298240006267967332398),(300,842267148361449518),(301,134155586650226),(302,6936818029516498550830),(308,1062978719843835950),(312,8486326530504804843567),(313,1288149352678916118),(314,1053962723422060682),(319,842266599142613106),(320,157240565883023),(329,102816485367922),(330,14765711513),(332,102816619585650),(334,1017931725836279922),(335,136903627784342),(341,986407080079573106),(346,180238),(347,995415378645115026),(349,75263971167721363864731762),(353,3154296849),(365,2072814),(378,4427475311459307946008),(386,136901614207129),(387,1116994424628740273),(388,136351858475160),(389,3449203),(398,940939013525403961419945697309),(399,11585609240461653196847),(412,517973337956999210),(419,6973661988514115469448),(420,12483526670),(424,120410953375858),(433,8338914727844826472562),(437,70730536237639808068935794),(438,12765664862997775466522),(441,517972787999858726),(449,7416487435122425118868),(457,1117027411990839411),(463,842271545871089778),(470,15705333875),(479,139104933027954),(480,12618090917005437362198),(486,1693419988130136120),(493,1693419988130267192),(495,118211795902578),(496,120410819158130),(500,1121499123834781831),(504,120410684416114),(506,118211661160562),(507,134704335839346),(509,1711436585663037500),(513,15436898419),(514,9298280537014675341427),(515,9298276030116244635762),(521,30790016974870),(522,120960775856281),(524,842273746773524594),(529,4243233054552609906714),(531,136903829151858),(533,1139542662825287794),(536,9335169523761758765171),(557,432),(558,76473192153257771737383027),(560,420),(561,1139539913039618263),(565,136904634458312),(569,124259646742642),(570,124259109585010),(579,7969808679346279465096),(583,9003029041347177382002),(587,481918149437308975),(589,428),(597,8486484121854327742506),(599,9335169523761758806131),(609,1017933926738862194),(622,1121520564580032626),(628,9298280537015010918515),(633,517972787932479526),(639,63779392733266),(640,1139547610090455154),(647,986407080079450226),(648,1099002568590942322),(659,416),(666,385050),(676,846779546565165170),(678,139104932815063),(679,1071985919098724522),(680,626472622134709627167352127603),(682,626472622134709627167352168563),(687,986406526230118514),(689,1062978718233084019),(699,8633895941007986835498),(700,1139547609687883890),(703,1139534962821079154),(705,8338910223695174844530),(706,623997044287575753677247668339),(709,213009),(710,72544293987523164351414387),(712,5111781311226268831380319266767016),(720,463901001410535438),(724,6936818044912748806259),(725,59380809293866),(733,121510464561266),(739,1053968764359983142),(742,7785363769252576936051),(744,76171477238698530349047922),(745,124255217016946),(753,990912328974811250),(754,921139219441970303187357696050),(758,50583642456090),(762,287),(763,842273747041992818),(765,1139547610090717298),(772,50031738937369),(774,56630755123222),(777,950359589014364275),(778,6107144206),(785,846779546565034098),(786,413),(787,111834272426527470155358258),(788,1053968764427460658),(789,842273745968218226),(791,6899902032168378056819),(792,842273745229897842),(804,213856219643910),(805,13651153631026661179442),(808,222652312666118),(809,224851335921670),(811,3449143),(813,3514655),(814,3547451),(824,14020088509751939129436),(825,544999332492271641),(827,3547423),(829,220455571390504),(832,3318099),(837,70124486732194071538966663),(840,1508732266602643470),(841,3547439),(845,13356478657134496407594),(846,9335174029561080242357),(848,1071985919098314891),(849,8634112154473709068347),(850,3547447),(852,108207494967663784778072111),(854,343),(856,16979828889),(857,136355885244595),(859,28110587807869520008265734),(868,3514703),(869,103912171069467),(870,3187027),(877,3514711),(883,3514715),(884,213014),(903,63779392602162),(910,9298212941231439978587),(920,3449191),(925,563016481593065532),(944,138548129792015),(949,117659959230487),(964,1080983767806246939),(1024,131951059410991),(1028,13872496542763753201752),(1030,3099395317540793450536),(1031,3481959),(1035,544999334170386520),(1057,9335137999664885547210),(1062,16980353224),(1064,3481903),(1075,3416445),(1078,1121496924475826326),(1081,1949911),(1088,3416411),(1112,385046),(1113,32340684347767820887670790),(1114,3416435),(1117,1139543212648317098),(1119,119859452018715),(1122,3481963),(1127,3416427),(1128,136904768585912),(1131,1288077326143430681),(1139,121510733488343),(1140,1121499123901980838),(1144,1179761),(1145,1966224),(1149,16711885004),(1155,14832853192),(1157,128658296430691),(1161,1914056233065988110),(1164,1135043461982617789),(1169,7416383830889780576391),(1177,118209782145162),(1179,851278746333962378),(1180,157236001456153),(1184,563016481593032760),(1203,990912328974688403),(1209,138546586230899),(1232,6494015102006911402119),(1235,16711909591),(1236,120960977617098),(1238,157236001693722),(1240,13208413754460270772294),(1241,100617193595030),(1242,19193348113),(1250,1396163716999209010),(1259,1121522765482574024),(1260,1080992019110232231),(1282,100616656707630),(1288,19193315345),(1289,1288079527045947421),(1295,9335151511563212128460),(1300,563008783400542222),(1301,1288149352678916110),(1306,1135035763588563019),(1310,19194306586),(1316,136903896260813),(1333,1558314196654506013),(1345,12618608874393092939858),(1346,126449743486998),(1353,15906463915),(1357,15973703895),(1358,114852565094406983399596124),(1367,517964540790104090),(1369,424),(1373,12765664871794137030715),(1415,1121523865061089449),(1430,157233853972505),(1435,139104060399804),(1439,9335174029561080512725),(1442,157236001693710),(1452,1121523315305160857),(1471,118210788794518),(1472,131953610326070),(1478,222657211752454),(1481,102816485294234),(1487,139102986346675),(1497,103366643761299),(1507,1135011021960126620),(1518,1135039063399309484),(1535,14630608971),(1541,15436791879),(1547,76473561178222231981219978),(1567,9335151511563211866284),(1568,1135028616763613340),(1569,1080994218401956011),(1586,13577348635934797389872),(1589,1053963273782313164),(1627,14698152093),(1644,126453501796454),(1650,120960977551514),(1660,8892402616801242251433),(1664,842273747646120104),(1695,968375087236792467),(1697,8523238036351483216022),(1700,11437499272096421175318),(1703,1139513522210095258),(1714,963872585039691799),(1718,183623408468015),(1719,1504258906229653551),(1725,19193520150),(1761,120960977617050),(1765,13872496542763753201720),(1767,1010267275345448851108805279782),(1772,139104396075184),(1783,4612203994514123972650),(1786,9335174029561348661427),(1792,103916131229862),(1804,157242377297934),(1808,9298001285247925452954),(1813,1071953479478657070),(1819,1121515067961442473),(1829,157236001628185),(1850,136904768684089),(1860,119857237680263),(1881,1139547611097522381),(1887,157234122432526),(1919,111225787635561995961163824),(1921,1080995317913796655),(1923,842273747645841542),(1926,86446682568592477694132326),(1927,9298212923639857995875),(1934,1558374128561045530),(1942,1121516718168629403),(1964,136351656902713),(1973,1288161996457754650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563551 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2032036c4650171 0x26c40cf85dd06be 0xf44206806d0f96 0x17142ec856d0ad6) (w 0x242c35180c90c4e 0xb143e187c70f8a 0x118418582830e62 0x9603d80250f5a)) (q (w 0x1f1c3e081030f89 0x92036c7c30f9a 0x176400d40258126 0xccc3bf84bd0c72) (w 0x125c095831f0f9a 0xa0c03e81ef0846 0x19743d687c70f8a 0x6e03d802508b6))) (q (q (w 0xb142808df501a1 0xf2012c01b00f6 0x2d600080250406 0x1dfc03c831d0f81) (w 0x1f143e387ad0036 0x19dc31287390f9a 0x126c373845b0cba 0x2d40e2807980f6)) (q (w 0x32dc0c488f28173 0x1eb403c86090f82 0x1e605a80b90ed2 0x49a05ac0210185) (w 0x9427880f308ca 0x1e403d801b058a 0x1f43e6401b8002 0x1eb400d87c70f8a)))) (q (q (q (w 0x3fa00dc07b00f2 0x17143df83d10162 0xc2c03d890b00c2 0x352406e828308c2) (w 0x963d6845b0d4a 0x7ac19c821f0631 0x179406987270cf6 0x18a43e1890b055e)) (q (w 0x1cc422d865d0f8a 0xa0c01284610616 0x180430f807b0f5a 0x2e7c06840258002) (w 0x13c401280350a02 0x400d807b058a 0x23ec05080ae804b 0xb1401285251d66))) (q (q (w 0x96000801b0262 0xd63e589730c51 0x1efc3b4846d01fd 0x35244e280dd01c6) (w 0x4cc1f240618506 0x38c30486810dd2 0x34c17a8011031e 0x2f42e283d100c2)) (q (w 0x242c3e685df0bc2 0x19dc3e286290f86 0x233c398845b0d4a 0xc2c14186010a4e) (w 0x1eb4141803508c2 0x202008c07b004a 0x1f0c051847f046e 0x4403d84f1058a))))) (q (q (q (q (w 0x44019801a8023 0x6e295803e8023 0xaec028836b0445 0xd44046815f02a6) (w 0xfe008879a804b 0x6f41f5854d0809 0x52028c465053e 0x116c33b87ad022e)) (q (w 0xfc02e805101ba 0xdc2e340158002 0x3bc2e6835b0332 0x401f8465053e) (w 0x74c0b1840480a3 0x1762328273023e 0x1744d384c704e5 0x19dc02880dd01fa))) (q (q (w 0x54000803f08b6 0x1dfc22681d8802b 0x1da407288d70c1a 0x1efc3d688f30236) (w 0x54028c45b0cee 0x46408d8f0c80bb 0x19dc02e806199b2 0x176000801508b6)) (q (w 0x72c436858505c1 0x3746b2874f05fe 0x1b6c3df808f079e 0x5e43b440798936) (w 0x1940318939094a 0x5422d86770f7e 0x2aec3ac406380ba 0x1b9c01b83cf0eaa)))) (q (q (q (w 0xfc03c80630936 0x17400080150f7e 0x46c3b540158f8e 0x58c16a88d080bb) (w 0x941a88a4902c2 0x9601e820308ca 0xfc028c00100a2 0x19dc030403f802a)) (q (w 0x4012800108b6 0x54008803f0f42 0x1e9402887e6804b 0x28c00a8011004a) (w 0x2008c015006e 0x3afc3bf401582fa 0x196c00a87ad010a 0x24c00880158936))) (q (q (w 0x241c4d34011802a 0x960c581e0802b 0x4201fc0330021 0x2141a440518086) (w 0x13a2030c051038a 0x16ec26380638a62 0x119400889a708d6 0x11ac25a806280cb)) (q (w 0x4623280110186 0x196c04280651455 0x18e00080510936 0xa7c031801106a1) (w 0x14400088b101ba 0x126c32d80748003 0x18402880010f7e 0x461878001807e)))))) (q (q (q (q (q (w 0x431784950211 0x31c3198150807f 0xfe000803f1766 0x1fe43f58def0ff9) (w 0x814309827480a3 0x1860008b930662 0x2031c4e70fd9 0xa4c0004065851a)) (q (w 0x1e619f800080eb 0x203dc2090001 0xe7c000407d83e6 0x2360a380008103) (w 0x2047c1450001 0xc9c00040a18286 0x2be19180008147 0x2058c1410001))) (q (q (w 0xcb400040b98652 0x3261978000817b 0x2068c32b0001 0xa6400040d38662) (w 0x37e06f800081e7 0x207ec1f70001 0xc840004109852e 0x47e1a18000822f)) (q (w 0x2093c3250001 0x4e4000412b8832 0x4ce13f80008263 0x209cc4dd0001) (w 0x440fa4141840a 0x51610680008287 0x20a3cd010001 0x89c000415182d6)))) (q (q (q (w 0x57e2a4800082a7 0x20b1cd430001 0x1744000416b9a9e 0x5f6117800082f3) (w 0x20d4c1a90001 0x388400041d38466 0x7862fb800083b3 0x20f5c5a90001)) (q (w 0x92400041ef848e 0x70e0e1800083e7 0x20fac24b0001 0x188c00041f784d2) (w 0x8262c68000840b 0x2106c9670001 0x23a4000421f849a 0x7e00f8000844f))) (q (q (w 0x2117c62b0001 0x18c400042338c5e 0x1060208000846f 0x2123c29d0001) (w 0x4400141018202 0x92612a80008007 0x20bdc17b0001 0x4f4000424b9726)) (q (w 0x93612c8000827b 0x2053c0a70001 0x3c1c000425584ba 0x9761f4800084b3) (w 0x2033c0670001 0x4409740c5818a 0x60ee8000825f 0x1320eec0110431))))) (q (q (q (q (w 0x44023404d8022 0x2b407d85c48023 0x872023c0e90156 0x2ae126808107e2) (w 0x30fa056c1f904a5 0x3a61df8501022e 0xd441b181c90015 0x2bc249857881f7)) (q (w 0x27e039809e8433 0x3ec2ff8473034d 0x3ee261851106a2 0x3c45a2809f05a1) (w 0x27204fc6a50cee 0x19dc51e41a78aaa 0x69c01a425388b6 0x281411341a784a6))) (q (q (w 0x1614113425385fa 0x6dc11b809c84bf 0x1faa11bc00b0452 0x3c3c3f641118222) (w 0x1eaa130c1110bb6 0x882131c7a11bde 0x512110c1171232 0x3fa132c1e30d42)) (q (w 0x2543ee4267889a 0x5be0b782b4812b 0x51613281410289 0x26e07f8b3f0135) (w 0x16da132c16903b9 0x100c0a241a18342 0x68606b81a0828b 0x1fd451a84e704c9)))) (q (q (q (w 0xbc55988c50fda 0x932132c45b0cee 0x772134c0df04ba 0x1561c884e700aa) (w 0x37c07441dd805e 0xfe413a40e98086 0x33e2135c07d049a 0x82c2588bdd03f2)) (q (w 0xfe410681970116 0x3142a781f703e6 0x184119824b03c6 0x10c2045c14104d6) (w 0x31625a845d027e 0xccc06280430479 0x1b6c54180d1089a 0x126c1e880c707e6))) (q (q (w 0x50403e824d04ea 0x22e201808b0f7e 0x22e045803700c1 0x31625a81bb19c9) (w 0x9dc070864b00c5 0x14411e833301a2 0x8d4230830b0f8a 0x6e41e883eb018a)) (q (w 0x8cc0f3807d04ea 0x1460a0808b000e 0x18e25883e11b85 0x101c27881510201) (w 0x3410588e70246 0x2aa031c06306a2 0x35c50f408b81fa 0x82c16d81a90d66))))))) (q (q (q (q (q (q (w 0x1dac20940ab896a 0x1e6c65b81871eb2 0x2ac13b80630472 0x22c06981330016) (w 0x14412a803709e2 0x2ac039816e8157 0x2ae02880630f7e 0x196c070cb451701)) (q (w 0x5dc0fe41018936 0x4063df80910202 0x10c31a804b19c9 0x115c3b4404b896a) (w 0x40436d811b1506 0xf406b87bf0936 0x1413a83d10f96 0x14403180370156))) (q (q (w 0x14608b8550800b 0x2314055c69b0f89 0x48e0f381019566 0x1f6a0a8c005028a) (w 0x5be3ec87e31bde 0x16dc2c881d71c55 0x5bc3ee40d781ae 0x1f0c0ee87c482df)) (q (w 0x54411980a50f82 0x231424d86c90cb6 0x54600281451566 0x1dfa0a9c1530aed) (w 0x1efc3e0879b1426 0x196c126813d048e 0x1d40b5413d8936 0x1efc03980e08353)))) (q (q (q (w 0x196c439822d015a 0x1b2c78e40ad8936 0x45c10e87c107a2 0x38624d86e70c3e) (w 0x6fc184868b0319 0xef42338539044a 0x18ec621813f06a6 0x13c401080e1182e)) (q (w 0x27143cd40e1800e 0x9dc47981cb1eb2 0x2b407087bf0b06 0x1c22d86a501fa) (w 0x1f4278813d035a 0x5440d48197000a 0x7e447940ad81be 0x5440d48197015a))) (q (q (w 0x7409740ad81be 0x11d4110401d81e2 0x1cc0cc8e2a81c3 0x1eaa097cb45003a) (w 0x4bc09ec79f02a6 0x91c3e387bf01c2 0x79c12a8081049a 0x38607e807d074e)) (q (w 0x45c097c91904b5 0x4f414a805682a7 0xf7c0a980d104ee 0x79c01087c70392) (w 0x196c07080fd074e 0x13c4056845b0936 0x15e002815100fa 0x3d640f281af0a71))))) (q (q (q (q (w 0x27140cb803905ca 0x160c13b807511e6 0x13c406f801d0332 0x116c352849b0cb6) (w 0x4f43df800700fa 0x54407080570f8e 0x196c22d84f103ce 0x141d380ad0936)) (q (w 0x1f3200ec0fd00fa 0x1f1c3e587c31dfe 0x95c3e286250e36 0x7603e80ad003a) (w 0x126c32d8e190f7d 0x76021801c8073 0x1f1c04483cf012d 0x5a4109814280af))) (q (q (w 0x15a41c885ab18ca 0x1f343e2802f0026 0x189438d87c10f86 0x1e6c3e3849b0cb6) (w 0x1f2c002803700ae 0x1600e80d304ee 0x92c00282510341 0x98c3d24005803a)) (q (w 0x19cc08840138f46 0x1e6c23385bf0ed2 0x53409f83d1089a 0x18ec2ec82090306) (w 0x118418584b5187e 0x1d646f78756803b 0x46c02bc7610eb6 0x5fc37489b503fe)))) (q (q (q (w 0x74009849b0cb6 0x1cc7b580d6803b 0x22624d865b02fe 0x79c09480430039) (w 0x1f4002812701be 0x1f455988c50156 0x162c3a8409783ce 0x1e6c37481ff0396)) (q (w 0x8f2056c0050252 0x3043d240d18666 0x3063d487a30f56 0x56c0ab8b2d0199) (w 0x199c10a82170182 0x7402486490286 0x3440f58195054a 0x5fc3748047001e))) (q (q (w 0x196c312866b0252 0xdc230830b0936 0x284056877f012e 0x29c044401d800a) (w 0x4a401b80ad003a 0x12402a401d800a 0x2ac3e087c30f8a 0x2acc462849b0d92)) (q (w 0x1ba40bf8047028a 0x1184185849b0cb6 0x740028129028a 0x178c1db8c6a803b) (w 0x3ec49b84b50c76 0x234050835102c2 0x24402e86e88093 0x2263df812900bb)))))) (q (q (q (q (q (w 0x22202ec05d0f7d 0x7401b84f10092 0x121c1274049800a 0x2dfc0c380230456) (w 0x1ba406e81ff08ce 0x91c0a5824d0f36 0x8e05180fd0252 0x126c32d89ad0f35)) (q (w 0x7401180898f7e 0x14094804909e2 0xf4478e4023806e 0x24624d86e7043a) (w 0x119c3cd86730ed1 0x17641fb80ff089a 0x16404880af0c72 0x126c32d817f0042))) (q (q (w 0x16609486e901ba 0x81a048c12f0171 0x36c1b88383060e 0x24403a84151d12) (w 0x7fc2338b7f01ce 0x37403980590f36 0x126c32d86e902fe 0x8401180050252)) (q (w 0xdc27882470092 0x140948089003a 0x666058018800b 0x761a8816d13ad) (w 0x8628082190bf5 0x222011c4650a1d 0x922024c129084e 0x7bc0ef81f7007e)))) (q (q (q (w 0x6c4135403f80fa 0x1efc11d813480b3 0x12d4483801300b2 0x196c23c811b0186) (w 0x9d41e8849b0db6 0xfc03081e70282 0x2a0c3df40598806 0x248a03ac44d08ca)) (q (w 0x1f654d826b0402 0x1f43df8c0b0875 0x604508807300ae 0x241c32d805903fe) (w 0x1c40f384b50026 0x12cc03080df096e 0x9d41e880750186 0xfc0a0849b0db6))) (q (q (w 0x4e02180050806 0x119406e8f2d01fd 0x14094805d0dd2 0xdc09140138026) (w 0xa7c313403f8026 0x34c13b80bf018e 0x22d4002803f0466 0xfe00980370a4e)) (q (w 0xd54274838102e5 0x15e232846b134e 0x5bc1e082450fc9 0x11940ac809a80b3) (w 0x4c00280890252 0x222030c03f0252 0xfc094806100ae 0x4e0218013000a))))) (q (q (q (q (w 0x78c1df80210095 0x6aa010c03d0406 0x58400e81d1022a 0x119452483510abe) (w 0x65c03889a0803b 0x37c07e808b0402 0xec1a3403f8406 0x2f411c834f178e)) (q (w 0x20201dc1d9007e 0x76401d8087039e 0xc1471b81968077 0x27c3cd403f81be) (w 0x2f45e3827708b6 0x76401d818d007e 0x3e425b84b3120e 0x1efc01081390186))) (q (q (w 0x4c01e8203003a 0x1ab403a401d800a 0x7447d811d07a2 0x8c02e401d800a) (w 0x30c249821d0102 0x23401e82030252 0x860028013003a 0x4a4010846500b9)) (q (w 0xada00ec005003a 0x17ec21580d50266 0x80c0f1804301d2 0x19c43c34021807a) (w 0xb32011c7890f1e 0x74c13b85371cea 0x8c0a781670436 0x11cc24785d901f2)))) (q (q (q (w 0x44c50980c3094a 0x219c32d86a50f36 0x149c24d845b02ee 0x109c3df80390112) (w 0xf40f182030086 0x14009801d0042 0x1efc3b58a848043 0x8e226846508f2)) (q (w 0x7401180490041 0x1c72002c0050026 0x4e557836d0722 0x34a00ec2d30b09) (w 0x9843874021828e 0x88c1e882770b8a 0x3f413580c504ea 0x18c230830b020e))) (q (q (w 0x12c01a4023800a 0x92c069839304ee 0x8e03181070046 0x22c01ac20f08f9) (w 0x18ec2578353022e 0x30c54983a5082e 0x13c400284b519ca 0xe607e82750046)) (q (w 0xe400280d102f9 0xee01b84f10116 0xec00381b902f1 0x13c400280fd0072) (w 0x12a003c0370046 0xccc11e820b0d66 0x1c0f080bd01a6 0x3ca003c005006e)))))))) (q (q (q (q (q (q (q (w 0x5ea011c06500a2 0x65c50280990202 0x14278802302d6 0x37c0f38007006e) (w 0xdc080402381fa 0x54a01cc1e7000e 0xe4079820508ea 0x8c01b84f1000a)) (q (w 0xe60db800a8047 0xee06e88bf0dd1 0x64c4d981910139 0x51c3138a050076) (w 0x2f406982770212 0xc2c003861f0082 0x1401181e108c2 0x2314036403b806e))) (q (q (w 0xec0f0803f9566 0x1401b80070046 0x1f4c0ee87d0800f 0x1b6c462805902de) (w 0x3740e1865b0d92 0xb416e849b1566 0x29400082f90d3a 0x37c1348197028e)) (q (w 0x14129803703ce 0x41c0de84048003 0x7404e402388ca 0x8c0e381b900be) (w 0x7c0a380410452 0x94c05e80d30212 0x104010401d83c2 0x40f0801d007e)))) (q (q (q (w 0xdc002800704a6 0x5a402a40078086 0x1f143e08391005e 0x126c364865b0f86) (w 0x4fa00ecab3118a 0x88c1a98357006a 0x23c59b824d0b1e 0x28c06f8037000a)) (q (w 0x2a00fc007024e 0x17b2010c2231a7e 0x129442684890292 0x205a016c49b0dce) (w 0x4fc3f987e5089a 0xbe2b3858f0956 0x196c0bf800f0dd1 0x18ec016800f8936))) (q (q (w 0x203c0108095005e 0x79c09481ed1566 0x143e380a301fa 0x37c01b8c3f0bb2) (w 0x8600f8007024e 0x5ec01e81fb0131 0x13c4002801f0042 0x1c05180fd006e)) (q (w 0x6600c87ca803f 0x6dc37480dd05c5 0x28c094808f049a 0x23140558005000e) (w 0x8601b81e71566 0x840bc85d30015 0xdc2788005003e 0x7e021800701fa))))) (q (q (q (q (w 0x203c00c82230015 0x23c01b80051566 0x154200cc007011a 0x10400c8065015e) (w 0x740028037000e 0x564095401d806e 0x8450281968043 0x13c4020801d0afe)) (q (w 0xdc00280070252 0x7400c806c803b 0x6601b8ab3118a 0x1f4a010c1b7034d) (w 0x254132801302ca 0x234058877f0326 0x3c06e802104b2 0x1b9c00f81290dd2))) (q (q (w 0x194559880f0936 0x9dc00380af0212 0x1401b801d0032 0x3cc23a8090801f) (w 0x13c4002801d001e 0x65a007c01f006e 0x10405c801380f2 0x3e021800e8033)) (q (w 0x94c00c40018002 0xa04114809c8033 0xe470082e3069e 0x1b4050808f011a) (w 0x3c0008019000e 0x2acc462849b0cb6 0x405c8037000a 0x7611b815e8033)))) (q (q (q (w 0x7410f842702f5 0x140403385d3069e 0x13c400c815f0272 0x140078007006e) (w 0x36447840198002 0x43e3808d04b2 0x10412f82d3000e 0x3c0798253028e)) (q (w 0x2ea000c019000a 0x51c020800100ae 0x4a401b801901e6 0x140078253000e) (w 0x4ea000c0930086 0x161c589a902ea 0x5fa003c1cb0ed1 0x1f0c3cd800f809a))) (q (q (w 0xad200cc8b1010a 0x150400c400f801e 0x400cc49b0cb6 0x1e6c09087c4803b) (w 0x2acc40787c30f96 0x7e000801d0f8e 0x1da43df846d01dd 0x20c06e80e301e2)) (q (w 0x171c28d835b0052 0x68c00e87c50d52 0x187c00f87c30f36 0x1f1c0008ab3101e) (w 0x9ec368807e803f 0x3c445986530206 0x7c4041804701da 0x242c0d18def0a36)))))) (q (q (q (q (q (w 0x1f0c3e687c50d52 0x233c3cd8ab3101e 0x1f1c00c8527116a 0x18a200cc001003e) (w 0x3b4459827b0bba 0x13cc0148083008e 0x1f1435481a30a3e 0x203c3e187cb0f36)) (q (w 0x7e230830b1566 0x3a010c1370031 0xb2a007c49b0cb6 0x63a014c27b05d2) (w 0x7a42738651033e 0x3c02380ed03e2 0x2acc40782b5020a 0x195c0d180290616))) (q (q (w 0xb6000808508c2 0x7340f886531b9d 0x1684082804701da 0x13ec230830b056a) (w 0xbe559880f0346 0xb408887f3010a 0xf92016c0010b46 0x1c1438386cd171a)) (q (w 0x1c3c204837d0a42 0xb1c164894107b6 0x176c312872d0336 0x7341ed403581da) (w 0x90412188b305d6 0x11c07680350052 0x196c15a8b4502fe 0x2144312872d0936)))) (q (q (q (w 0x118418586571566 0x1fb404285db0fca 0x168c000802d0fd6 0xfec1d986b68053) (w 0x2cc00182a90e76 0x69400b84f28007 0xad40bf80cb0006 0x170439c849b0cb6)) (q (w 0x203c0da84610616 0xe312872d1566 0x21400784e7005d 0x4007c6010b46) (w 0x734329810c805b 0xdcc120801706f2 0x244c559401789e6 0x7c40cd8026805f))) (q (q (w 0xbc12082b503d2 0xa2013cab310a2 0x1f0c0108019001e 0xb400f400f8002) (w 0x643e1800f0c3e 0x3e3cd80010042 0x200200cc0850001 0x90415a800100a6)) (q (w 0x7e000845b0d26 0x184c0cb811f0191 0x8623680ff16b2 0x170c1e683d104cd) (w 0xa9401087cb0bba 0x1cb411f802703ce 0x4a434980dd0c4a 0x1efc22d867702fe))))) (q (q (q (q (w 0x1da4230830b01e2 0x2002010c2b501c6 0x38c3b480210396 0x7c16482c70002) (w 0x35b200fc7c5056a 0x41ad806f17fe 0x64019801e8043 0x3c035879b001e)) (q (w 0xe8403d85628033 0x9e035800e803f 0xe4400ac0150f81 0x11b4077835b1ada) (w 0x126c36487c50ed2 0x2d143df81db0002 0x374071849b0cb6 0x2140078027056a))) (q (q (w 0x1a405e40298002 0x1dfc0c2802d82e2 0x2a7419984a502aa 0x1f1c3b488f3047a) (w 0x1f3409487cb0f8a 0xad407186250e72 0x424d865b02fe 0x400c8029010a)) (q (w 0x1e6c0078033004e 0x2f41188bdc801f 0x4c4046807b003e 0xbf40d982268033) (w 0x89c29b89d8803f 0x65a013c2fd161e 0x1194013869d0082 0x14d409480228053)))) (q (q (q (w 0x15c23280271266 0x401480570032 0x8e23181c08033 0x23cc30a805b0efd) (w 0x8c00080850f82 0x7540c581248047 0xb9408582e10ed2 0x3744048dcb089a)) (q (w 0x1f2c45885db11e6 0x1cb43e187c70f9a 0x3c00c80230c4a 0x1a00cc06b0002) (w 0x196c3df88f31c96 0x1da2003c0010936 0x1efc4798e4b004a 0x64000849b0cb6))) (q (q (w 0x160028d6e8047 0x14d400480eb009d 0x1f2c3df88b11816 0x126c36487c3010a) (w 0x150400080190046 0x4c0fa400980d6 0x52009c041028e 0x21408c877f1452)) (q (w 0x6c47987c50002 0x400f80130f9a 0x39408d8768802b 0x1efc15a88f302ba) (w 0x7c00983ad002a 0x4042800f0012 0x66781803c802b 0x560048001002a))))))) (q (q (q (q (q (w 0x1c010804502c5 0x3743e280410026 0x1b2429a81291162 0x24000800f0936) (w 0x1dfc0c4802c800f 0x2a7419984a502aa 0x1ce400387cd047a 0x14d447986250252)) (q (w 0x2400087c50f96 0x240008019002a 0xe00184fe800f 0xcc003c0070f8d) (w 0x66417e82268013 0x9c400b8065032e 0x1a4c06e80a90196 0x242c22d88b10a6a))) (q (q (w 0x97430087c50f86 0x4dc2d18013810a 0x1c00780010082 0x9dc31440158012) (w 0x6640ce82e30bc2 0x37406580a9002e 0x116c45885350d26 0x242c3e680130422)) (q (w 0x21430087c50f86 0x5400085a3026e 0x4e003800f0012 0x1efc12b86911add) (w 0x2a6c1c581e71bb2 0x165442188bb0062 0x143df40158002 0x2f2002c0f7096a)))) (q (q (q (w 0x1a6c3e081e70d96 0x1b2409488cf000a 0x1f1424d85350a4e 0x420187cd002a) (w 0x242c00140058f86 0x142ed81370f8a 0xb1404287c30f96 0x240008007001e)) (q (w 0x4a411740038026 0x46bd817f01ba 0x1600080850006 0x116a003c8b10001) (w 0x17d400240098022 0x1e6c0ff8006800b 0x33c006400f800a 0x24000400d8006))) (q (q (w 0x3c400340098006 0x3c400440078f7e 0x72008c79b0f86 0x3d407f401380d6) (w 0x56001800f07ea 0x3a009c0050025 0x3a00bc4b5052a 0x3c416140198d62)) (q (w 0x6e3df879b0ea2 0x3c0e58001002e 0x119c096810e802f 0x1dfc00d87c100ee) (w 0x4c00087c50ea2 0x5c00c800f0396 0x6600d8000802f 0x2a00ec025001d))))) (q (q (q (w 0x2dc00a800d011a 0x3a005c00f08ce 0x2c006c0190236 0x3c2338003016a) (w 0xaa003c79b000e 0x30c15581c51882 0x1f0c00d800901ba 0x400380170f36)) (q (w 0x74001800f08f2 0xc07d800c8003 0x400984f1002e 0x7143bf4001800e) (w 0x119c07f83d114d6 0x1f0400487bf01ba 0x1e6c3e187cd0022 0x149c4408001001e))) (w 0x28017000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h79 h95 h96 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1058,(R Z2114 u97 97),Z3071⟩,⟨(R u15 Z317 15),Z1247,Z2294,Z3495⟩,⟨(R Z559 u79 79),Z1436,Z2621,Z3791⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1828 98),Z2788,Z3950⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u98 Z2157 98),Z3191⟩,⟨(R Z404 u104 104),(R Z1285 u81 81),(R Z2326 u125 125),Z3577⟩,⟨Z614,Z1478,(R Z2670 u50 50),Z3837⟩,⟨Z934,Z1898,(R Z2855 u103 103),Z4044⟩⟩,⟨⟨Z186,(R (R Z1154 u31 31) u55 55),Z2200,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R u112 Z2368 112),Z3665⟩,⟨Z652,Z1534,Z2700,Z3881⟩,⟨(R Z965 u81 81),(R u40 (R u39 Z1962 39) 40),(R (R Z2934 u59 59) u61 61),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1212,Z2253,Z3349⟩,⟨(R u15 Z517 15),(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3735⟩,⟨Z701,(R u39 Z1763 39),(R Z2750 u125 125),Z3917⟩,⟨(R u82 Z1011 82),Z2080,Z2972,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨Z332,(R Z1259 u17 17),(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨Z565,(R Z1443 u96 96),Z2636,Z3800⟩,⟨(R u112 Z818 112),(R Z1850 u104 104),Z2795,Z3957⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1113 82),(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2337,Z3591⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2680,Z3849⟩,⟨(R Z941 u17 17),Z1905,(R u40 Z2876 40),Z4048⟩⟩,⟨⟨(R u1 Z206 1),Z1159,(R Z2221 u123 123),Z3317⟩,⟨Z460,Z1355,Z2375,Z3686⟩,⟨(R Z665 u79 79),Z1546,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u18 Z971 18),(R u40 (R u39 Z2014 39) 40),Z2947,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z275,Z1224,Z2257,Z3439⟩,⟨(R u15 Z524 15),Z1398,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3741⟩,⟨Z715,Z1781,Z2755,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1027,(R Z2089 u33 33),Z2994,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1076,(R u34 Z2131 34),Z3112⟩,⟨(R (R Z352 u79 79) u103 103),Z1265,Z2307,Z3542⟩,⟨(R Z590 u16 16),Z1452,(R Z2644 u123 123),Z3809⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),(R Z2804 u114 114),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),Z2174,Z3222⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),(R u112 Z2356 112),Z3601⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2690,Z3861⟩,⟨Z951,(R u40 (R u34 Z1917 34) 40),(R (R Z2906 u104 104) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z213 1),(R Z1179 u95 95),Z2227,Z3325⟩,⟨Z488,(R (R Z1367 u31 31) u59 59),(R u127 Z2420 127),Z3706⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z997 82),Z2064,(R (R Z2960 u123 123) u125 125),Z4118⟩⟩,⟨⟨(R Z298 u66 66),(R Z1232 u96 96),(R u112 Z2262 112),Z3463⟩,⟨(R u15 Z531 15),Z1414,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z721,(R (R Z1795 u97 97) u103 103),Z2762,Z3935⟩,⟨Z1039,Z2096,Z3001,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1083 18),(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z400,Z1274,Z2315,Z3560⟩,⟨Z604,(R (R Z1469 u31 31) u61 61),Z2652,Z3823⟩,⟨Z917,(R Z1877 u33 33),(R u127 Z2841 127),Z4034⟩⟩,⟨⟨Z173,Z1135,(R (R Z2195 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),Z2361,Z3635⟩,⟨(R u15 Z633 15),Z1510,(R Z2694 u114 114),Z3873⟩,⟨Z961,(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z227 65),Z1186,Z2239,Z3335⟩,⟨(R Z509 u66 66),Z1381,(R u112 Z2474 112),Z3721⟩,⟨(R Z694 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,Z3913⟩,⟨(R u82 Z1007 82),Z2070,Z2965,Z4127⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1236,(R u112 Z2268 112),Z3488⟩,⟨Z547,Z1424,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1802 34),Z2781,Z3939⟩,⟨Z1051,Z2103,(R Z3013 u114 114),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1063,(R Z2115 u97 97),Z3088⟩,⟨(R u39 (R u15 Z318 15) 39),Z1248,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨(R Z560 u79 79),Z1440,Z2623,Z3792⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1829 98),Z2789,Z3951⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),(R u98 Z2158 98),Z3195⟩,⟨(R Z405 u104 104),(R Z1286 u81 81),(R Z2328 u125 125),Z3578⟩,⟨Z615,Z1479,(R Z2673 u50 50),Z3840⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),Z2859,Z4045⟩⟩,⟨⟨Z187,(R (R Z1155 u31 31) u55 55),Z2205,(R u63 Z3265 63)⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R u112 Z2369 112),Z3670⟩,⟨Z654,Z1535,Z2710,Z3882⟩,⟨(R Z966 u81 81),(R u40 (R u39 Z1965 39) 40),(R (R Z2935 u59 59) u61 61),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R u112 Z2254 112),Z3375⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3737⟩,⟨Z706,(R u39 Z1764 39),(R Z2751 u125 125),Z3918⟩,⟨(R u82 Z1012 82),Z2083,(R Z2990 u50 50),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1070 u81 81),(R u34 Z2122 34),(R Z3095 u59 59)⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1260 u17 17),(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨Z575,(R Z1445 u96 96),(R Z2641 u123 123),Z3803⟩,⟨(R u112 Z821 112),Z1852,Z2799,Z3958⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),Z2166,(R Z3201 u61 61)⟩,⟨(R u1 Z420 1),(R u18 Z1296 18),Z2339,Z3594⟩,⟨(R u15 Z621 15),(R (R Z1496 u95 95) u125 125),Z2681,Z3854⟩,⟨Z948,(R u40 (R u34 Z1906 34) 40),(R u40 Z2879 40),Z4049⟩⟩,⟨⟨(R u1 Z207 1),Z1168,(R Z2222 u123 123),Z3318⟩,⟨Z472,(R (R Z1363 u31 31) u59 59),Z2380,Z3688⟩,⟨(R Z666 u79 79),(R Z1547 u96 96),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R u18 Z972 18),(R u40 (R u39 Z2017 39) 40),Z2948,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z287,Z1227,Z2258,Z3451⟩,⟨(R u15 Z525 15),Z1403,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3742⟩,⟨Z718,Z1792,Z2756,Z3929⟩,⟨Z1032,Z2091,Z2995,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1077 18),(R u34 Z2134 34),Z3113⟩,⟨Z353,Z1268,Z2309,Z3543⟩,⟨Z595,Z1453,(R Z2645 u123 123),Z3810⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),(R Z2805 u114 114),Z4024⟩⟩,⟨⟨Z146,(R u82 Z1121 82),Z2185,Z3223⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),(R u112 Z2357 112),Z3613⟩,⟨(R u15 Z630 15),Z1500,Z2691,Z3863⟩,⟨Z952,(R u34 Z1922 34),(R Z2907 u128 128),Z4059⟩⟩,⟨⟨(R u65 Z221 65),(R Z1180 u95 95),Z2231,Z3327⟩,⟨Z497,Z1369,(R u112 Z2462 112),Z3716⟩,⟨Z671,(R u98 Z1735 98),Z2736,Z3907⟩,⟨(R u82 Z998 82),Z2065,(R (R Z2961 u123 123) u125 125),Z4119⟩⟩,⟨⟨Z300,(R Z1233 u96 96),Z2265,Z3464⟩,⟨Z541,(R Z1415 u32 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z722,(R (R Z1798 u97 97) u103 103),Z2767,Z3936⟩,⟨Z1043,Z2097,Z3003,Z4160⟩⟩⟩,⟨⟨⟨Z113,(R u18 Z1087 18),(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z401 u104 104),Z1277,Z2320,Z3572⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),Z2654,Z3826⟩,⟨Z922,Z1886,(R u127 Z2843 127),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z174,Z1141,(R (R Z2196 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u82 Z1328 82),Z2363,Z3637⟩,⟨(R u15 Z634 15),(R Z1522 u32 32),(R Z2696 u114 114),Z3874⟩,⟨Z962,(R u98 Z1948 98),Z2912,Z4063⟩⟩,⟨⟨(R u65 Z231 65),Z1189,Z2243,Z3337⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3722⟩,⟨(R Z695 u16 16),Z1746,(R Z2747 u125 125),Z3914⟩,⟨(R u82 Z1008 82),Z2074,Z2966,Z4128⟩⟩,⟨⟨(R u39 Z310 39),Z1239,Z2269,Z3489⟩,⟨Z548,Z1428,(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u40 (R u34 Z1810 34) 40),Z2782,Z3944⟩,⟨Z1052,Z2106,(R Z3015 u114 114),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1064,(R Z2116 u97 97),(R Z3092 u59 59)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1251,(R Z2298 u47 47),Z3500⟩,⟨(R Z561 u79 79),(R Z1441 u96 96),Z2630,Z3793⟩,⟨Z814,(R u98 Z1839 98),Z2793,Z3955⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1108 82),(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨Z406,Z1288,Z2329,Z3579⟩,⟨Z616,Z1481,Z2678,Z3841⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),Z2872,Z4046⟩⟩,⟨⟨(R Z191 u66 66),Z1156,(R Z2217 u123 123),(R u63 Z3266 63)⟩,⟨(R u65 Z450 65),Z1341,(R u112 Z2370 112),Z3683⟩,⟨Z663,Z1536,(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R Z967 u81 81),(R u39 Z1971 39),(R (R Z2938 u59 59) u61 61),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R u112 Z2255 112),Z3399⟩,⟨(R u15 Z519 15),Z1394,Z2488,Z3738⟩,⟨Z707,(R u39 Z1765 39),(R Z2752 u125 125),Z3923⟩,⟨Z1021,(R Z2086 u33 33),(R Z2991 u50 50),Z4153⟩⟩⟩,⟨⟨⟨Z88,(R Z1072 u81 81),(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨(R (R Z350 u79 79) u103 103),Z1262,Z2303,Z3539⟩,⟨(R Z587 u16 16),(R Z1446 u96 96),(R Z2642 u123 123),Z3805⟩,⟨(R (R Z824 u79 79) u96 96),(R u39 Z1854 39),(R Z2800 u114 114),Z3959⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2170,Z3220⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R Z2351 u48 48),Z3595⟩,⟨(R u15 Z622 15),(R (R Z1497 u95 95) u125 125),Z2682,Z3858⟩,⟨Z949,(R u34 Z1911 34),(R Z2881 u55 55),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),Z2223,Z3321⟩,⟨(R Z483 u2 2),(R (R Z1364 u31 31) u59 59),(R u127 (R u112 Z2411 112) 127),Z3697⟩,⟨(R Z667 u79 79),(R Z1548 u96 96),Z2729,Z3901⟩,⟨(R u18 Z983 18),(R u40 (R u39 Z2018 39) 40),Z2958,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z288,(R Z1229 u96 96),Z2259,Z3452⟩,⟨(R u15 Z529 15),Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨Z719,(R (R Z1793 u97 97) u103 103),Z2757,Z3930⟩,⟨Z1037,Z2093,Z2997,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u34 Z2135 34),Z3117⟩,⟨(R u40 Z363 40),Z1271,Z2311,Z3553⟩,⟨Z597,Z1455,(R Z2646 u123 123),Z3813⟩,⟨(R u82 Z910 82),(R u39 Z1868 39),(R u127 Z2834 127),Z4030⟩⟩,⟨⟨Z159,Z1126,(R (R Z2191 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),(R u112 Z2358 112),Z3620⟩,⟨(R u15 Z631 15),Z1507,Z2692,Z3866⟩,⟨Z953,(R u98 Z1936 98),(R (R Z2909 u104 104) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z225 65),(R Z1181 u95 95),Z2232,Z3328⟩,⟨Z498,Z1370,(R u112 Z2465 112),Z3718⟩,⟨Z681,(R u98 Z1736 98),Z2739,Z3908⟩,⟨(R u82 Z999 82),Z2067,(R Z2962 u123 123),Z4120⟩⟩,⟨⟨Z306,(R Z1234 u96 96),(R u112 Z2266 112),Z3465⟩,⟨Z542,(R Z1420 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773⟩,⟨Z723,Z1799,Z2768,Z3937⟩,⟨(R Z1044 u17 17),Z2100,Z3004,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1089 18),(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z402 u104 104),Z1280,(R Z2323 u125 125),Z3574⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),Z2655,Z3830⟩,⟨Z924,Z1887,(R u127 Z2847 127),Z4039⟩⟩,⟨⟨Z184,(R (R Z1151 u31 31) u55 55),Z2197,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),Z2365,Z3639⟩,⟨Z650,Z1532,(R Z2697 u114 114),Z3875⟩,⟨Z963,(R u98 Z1950 98),Z2922,Z4064⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u112 Z2250 112),Z3339⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R (R u112 Z2484 112) u128 128),Z3724⟩,⟨Z698,(R u39 Z1751 39),(R Z2748 u125 125),Z3915⟩,⟨(R u82 Z1009 82),Z2076,Z2969,Z4129⟩⟩,⟨⟨(R u15 Z314 15),Z1242,Z2273,Z3491⟩,⟨Z554,Z1429,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1813 34),Z2783,Z3945⟩,⟨Z1053,Z2109,(R Z3016 u114 114),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1065,Z2117,(R Z3093 u59 59)⟩,⟨Z329,(R Z1256 u17 17),(R (R Z2299 u47 47) u61 61),Z3505⟩,⟨(R Z564 u79 79),(R Z1442 u96 96),Z2633,Z3799⟩,⟨(R u112 Z816 112),(R u98 Z1841 98),Z2794,Z3956⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨(R u1 Z414 1),(R u18 Z1290 18),Z2335,Z3582⟩,⟨Z617,Z1490,Z2679,Z3847⟩,⟨Z937,(R (R Z1904 u97 97) u103 103),(R u40 Z2873 40),Z4047⟩⟩,⟨⟨(R u1 Z205 1),Z1158,(R Z2219 u123 123),(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),Z1349,(R u112 Z2371 112),Z3684⟩,⟨Z664,Z1545,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z970,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2946,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R Z272 u2 2),Z1218,(R u112 Z2256 112),Z3412⟩,⟨Z522,Z1397,Z2499,Z3739⟩,⟨Z713,Z1780,Z2753,Z3924⟩,⟨Z1023,(R Z2088 u33 33),Z2992,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1074 u81 81),(R u34 Z2128 34),Z3111⟩,⟨(R (R Z351 u79 79) u103 103),Z1264,Z2304,Z3540⟩,⟨(R Z588 u16 16),Z1447,Z2643,Z3806⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1855 39),(R Z2802 u114 114),Z3960⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),Z2172,Z3221⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R Z2355 u48 48),Z3596⟩,⟨Z625,(R Z1498 u125 125),Z2683,Z3860⟩,⟨Z950,(R u40 (R u34 Z1916 34) 40),Z2898,Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R Z1177 u95 95),Z2226,Z3323⟩,⟨Z486,(R (R Z1366 u31 31) u59 59),(R u127 (R u112 Z2414 112) 127),Z3704⟩,⟨(R Z668 u79 79),(R Z1552 u96 96),Z2730,Z3902⟩,⟨(R u18 Z985 18),(R u40 (R u39 Z2021 39) 40),(R (R Z2959 u123 123) u125 125),Z4114⟩⟩,⟨⟨(R Z296 u66 66),(R Z1230 u96 96),(R u112 Z2261 112),Z3462⟩,⟨(R u15 Z530 15),Z1410,Z2525,Z3756⟩,⟨Z720,(R (R Z1794 u97 97) u103 103),Z2761,Z3934⟩,⟨Z1038,Z2094,Z2998,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1082 18),(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z374 u16 16),Z1273,Z2313,Z3559⟩,⟨Z598,Z1464,Z2647,Z3817⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1872,(R u127 Z2837 127),Z4032⟩⟩,⟨⟨Z172,Z1129,(R (R Z2193 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),(R u112 Z2359 112),Z3632⟩,⟨(R u15 Z632 15),Z1509,Z2693,Z3868⟩,⟨Z960,(R u98 Z1937 98),(R (R Z2910 u104 104) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z226 65),Z1182,Z2233,Z3333⟩,⟨(R Z506 u66 66),Z1375,(R u112 Z2468 112),Z3719⟩,⟨(R Z692 u16 16),(R u98 Z1739 98),Z2742,Z3912⟩,⟨(R u82 Z1000 82),Z2068,(R (R Z2964 u123 123) u125 125),Z4123⟩⟩,⟨⟨(R u15 Z308 15),Z1235,(R u112 Z2267 112),Z3467⟩,⟨Z546,Z1423,Z2594,Z3774⟩,⟨(R u15 Z735 15),(R u34 Z1801 34),(R Z2779 u50 50),Z3938⟩,⟨(R Z1048 u17 17),Z2102,Z3010,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1094 18),(R u98 Z2154 98),Z3177⟩,⟨(R Z403 u104 104),(R Z1282 u81 81),(R Z2325 u125 125),Z3575⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2656,Z3835⟩,⟨Z926,Z1888,(R u127 Z2850 127),Z4040⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),Z2198,(R u127 Z3260 127)⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),(R u112 Z2367 112),Z3641⟩,⟨Z651,Z1533,(R Z2699 u114 114),Z3880⟩,⟨(R Z964 u81 81),(R Z1955 u104 104),(R (R Z2933 u59 59) u61 61),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1211,Z2252,Z3341⟩,⟨(R u15 Z513 15),(R Z1391 u123 123),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3733⟩,⟨Z700,(R u39 Z1752 39),Z2749,Z3916⟩,⟨(R u82 Z1010 82),Z2077,Z2971,Z4130⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1245,Z2276,Z3493⟩,⟨Z558,Z1430,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1827 98),Z2787,(R (R Z3946 u32 32) u96 96)⟩,⟨Z1057,(R Z2112 u97 97),(R Z3017 u114 114),Z1057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
