import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981408) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899384334) (lf 48934106603545) (lf 3506491)) (node (lf 96216999387275) (lf 1482805) (lf 1612345848116068390) (lf 3252619)) (node (lf 1946378251) (lf 16980123821) (lf 7584194609) (lf 13087506460)) (node (lf 100617059377319) (lf 15772262603) (lf 139104597410012) (lf 126456051843126))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 5570650139) (lf 3211591)) (node (lf 792721505079361672) (lf 1396146674501828630) (lf 66528037642281) (lf 3473791)) (node (lf 1279072873654468628) (lf 12953460897) (lf 134706483716307) (lf 12483584058)) (node (lf 3825606697) (lf 15906480269) (lf 3260675) (lf 133053390143546))) (node (node (lf 1138699) (lf 132504104607917) (lf 68725718556701) (lf 3490139)) (node (lf 86321931657363) (lf 66524279136281) (lf 1630362445917470794) (lf 15369109520)) (node (lf 105563922071704) (lf 1679561) (lf 136905641320661) (lf 15704809578)) (node (lf 96218878664843) (lf 5839151123) (lf 3473695) (lf 1597526))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 8929278099347788546210) (lf 3178857)) (node (lf 83573018345606) (lf 12550824091) (lf 139104396091627) (lf 10201333784)) (node (lf 1417385) (lf 1646665) (lf 13872528070709319761976) (lf 11677769774)) (node (lf 7315267629) (lf 14832836821) (lf 3457327) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 15705350250) (lf 1597575) (lf 1597575)) (lf 97318524477583) (lf 66526426882121) (lf 3408193)) (node (lf 11745239183) (lf 7852204085) (lf 127008828350631) (lf 3449251)) (node (lf 3959660571) (lf 864793395117523100) (lf 16175169768) (lf 15369207836)) (node (lf 127005875314855) (lf 1679437) (lf 8658067553) (lf 136351656640566))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 190221015138330) (lf 3244369)) (node (lf 3422740499) (lf 12282380454) (lf 132506789404841) (lf 85771570872336)) (node (lf 10537361549) (lf 614467) (lf 134156727894194) (lf 1335363)) (node (lf 11879653513) (lf 1630351) (lf 3350935) (lf 13087801408))) (node (node (lf 5033287691) (lf 132503030800529) (lf 121510263619740) (lf 3408225)) (node (lf 954862087519248530) (lf 66524816023593) (lf 130307900334251) (lf 136349106503696)) (node (lf 352291) (lf 1876173) (lf 134706483601589) (lf 16241680498)) (node (lf 129204227498123) (lf 116562394103954) (lf 3195173) (lf 1597541))) (node (node (lf 112709673787531) (lf 102816619602099) (lf 893029) (lf 3342701)) (node (lf 1253401) (lf 12953542837) (lf 139104127639725) (lf 128653061865496)) (node (lf 1876141) (lf 729161) (lf 16712106200) (lf 131953073193006)) (node (lf 15906218155) (lf 16443416725) (lf 3277107) (lf 15435874390)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 96768768688270) (lf 66526963769369) (lf 3522881)) (node (lf 79724190736521) (lf 2007221) (lf 127008761233574) (lf 3375485)) (node (lf 221195) (lf 1135009372759752860) (lf 132506990739632) (lf 133051376877596)) (node (lf 127005875298439) (lf 893005) (lf 8658034753) (lf 13087752250))) (node (node (node (lf 7305658333200028598407) (lf 136355683172466) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849709) (lf 8389402717) (lf 3424599)) (node (lf 12013707411) (lf 35737953558581) (lf 136905372803241) (lf 100065222246416)) (node (lf 19193348110) (lf 1663171) (lf 68727597867123) (lf 786467)) (node (lf 1400875) (lf 7584096329) (lf 3547567) (lf 15369502784))) (node (node (lf 10403029131) (lf 8855234388183685070992) (lf 1859683) (lf 3162467)) (node (lf 47832447000599) (lf 94300641436780481642561560) (lf 129758144315562) (lf 10939990040)) (node (lf 1400995) (lf 56630687899719) (lf 9298262528114529304756) (lf 16912769148)) (node (lf 129205167022219) (lf 7852433491) (lf 3326245) (lf 15705071722))) (node (node (lf 918828892453707914) (lf 102816619585683) (lf 1941733) (lf 3482023)) (node (lf 119307280507017) (lf 12550840477) (lf 132507057627309) (lf 138548666662936)) (node (lf 30239724216359) (lf 15638143177) (lf 68727329366109) (lf 102266795671606)) (node (lf 1417357) (lf 47834326425623) (lf 3424567) (lf 16643981398)))) (node (node (node (node (lf 1543626759) (lf 16913309820) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 136354006204616) (lf 3227973)) (node (lf 720655664502898824) (lf 31339772796951) (lf 66527500755017) (lf 3359103)) (node (lf 85772310036618) (lf 1441222253865271344) (lf 1666395641519816786) (lf 11678277678)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 3162371) (lf 15369453626))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 8389369885) (lf 3211609)) (node (lf 14161207443) (lf 35737953558553) (lf 9150634525732254580904) (lf 13087408144)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 58827831861259) (lf 1728595) (lf 3490077) (lf 133053792796736))) (node (node (lf 11476787339) (lf 1466419) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 5838659591) (lf 172627285393434) (lf 68727060930667) (lf 105563317338136)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 66528305946681) (lf 11677491246)) (node (lf 1417261) (lf 7852433429) (lf 3244331) (lf 16241942642))) (node (node (lf 3154255887) (lf 6863008549520194945170) (lf 57731273482279) (lf 3506547)) (node (lf 972865490711134344) (lf 16980074653) (lf 1974385) (lf 100066027552796)) (node (lf 56628003266567) (lf 1663051) (lf 1711438235534458972) (lf 12214517814)) (node (lf 26941189349391) (lf 1540278906820018198) (lf 3359035) (lf 15435874400))))) (node (node (node (node (node (lf 1138823) (lf 16912449632) (lf 1138823) (lf 1138823)) (lf 1360112928808026126) (lf 53332287348809) (lf 3522875)) (node (lf 9731956875) (lf 3825639475) (lf 1612345298024710182) (lf 3375481)) (node (lf 3959660571) (lf 16980123805) (lf 7584161841) (lf 10469687324)) (node (lf 96218610196615) (lf 13758980235) (lf 3129472) (lf 128655075131446))) (node (node (node (lf 10134560903) (lf 131957099724906) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 190221686292554) (lf 3342663)) (node (lf 1204243) (lf 1396146674501730326) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 1279072873654468620) (lf 12953452704) (lf 134706483716275) (lf 12885426211)) (node (lf 11879653543) (lf 1062970472097464460) (lf 3285391) (lf 136351925076026))) (node (node (lf 1006739467) (lf 132503030833297) (lf 68725718491165) (lf 3539291)) (node (lf 99516071190675) (lf 35737953542169) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 105563922071696) (lf 1745097) (lf 136905641320629) (lf 16107044899)) (node (lf 129204361732267) (lf 63227757748243) (lf 3490079) (lf 786499))) (node (node (lf 1155085) (lf 92484965266054652776169490) (lf 1876069) (lf 3391851)) (node (lf 100065759912082) (lf 12550758555) (lf 132507057873101) (lf 10201374744)) (node (lf 1482921) (lf 598087) (lf 136905641238745) (lf 15369355310)) (node (lf 11879686315) (lf 16443449557) (lf 3506479) (lf 786518)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 48934106505241) (lf 3440961)) (node (lf 11745222795) (lf 1482931) (lf 127558852821190) (lf 3539321)) (node (lf 3959644179) (lf 1135012671697354924) (lf 132506990739632) (lf 126454307012636)) (node (lf 100617059360903) (lf 630859) (lf 8658067521) (lf 138550679928886))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 1810525) (lf 3162451)) (node (lf 5570224147) (lf 12282380438) (lf 136904835915977) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 680003) (lf 134156727763122) (lf 1597603)) (node (lf 15637815465) (lf 13557612686) (lf 3449251) (lf 12885606464))) (node (node (lf 2885902347) (lf 132504104607889) (lf 6510321753) (lf 3490145)) (node (lf 1237015) (lf 66524816023577) (lf 129207851638955) (lf 138548129792016)) (node (lf 417827) (lf 1876181) (lf 139104933028053) (lf 16643981347)) (node (lf 102816082649227) (lf 133055068520594) (lf 3227941) (lf 1876163))) (node (node (lf 112710479093899) (lf 100617462112403) (lf 958565) (lf 3285391)) (node (lf 119307280507029) (lf 12953542829) (lf 130307900154029) (lf 131951596797976)) (node (lf 1876149) (lf 860233) (lf 16712007896) (lf 133052584837166)) (node (lf 1450157) (lf 48934106587207) (lf 3309875) (lf 15704342614)))) (node (node (node (node (lf 1597587) (lf 16643981413) (lf 1597587) (lf 1597587)) (lf 96768768655502) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 97316511015053) (lf 16443154581) (lf 1908841) (lf 3391869)) (node (lf 483355) (lf 1135012671294636188) (lf 1990771) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 630797) (lf 8657969249) (lf 12482953274))) (node (node (node (lf 84122371432583) (lf 138554706460786) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 6510321693) (lf 3473751)) (node (lf 14161191059) (lf 31339772813337) (lf 132506789159081) (lf 102264245534736)) (node (lf 19193315342) (lf 1728707) (lf 66528306159669) (lf 1335392)) (node (lf 32438747504683) (lf 6510157841) (lf 3383707) (lf 126456722931776))) (node (node (lf 11476770955) (lf 8855301943827497320592) (lf 63229100089443) (lf 3260771)) (node (lf 3691175955) (lf 1531963) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 1466531) (lf 56630687883271) (lf 9298276040562678857908) (lf 100067235512366)) (node (lf 6862972516324592599178) (lf 7852466261) (lf 3309863) (lf 16107044931))) (node (node (lf 1171471) (lf 133603213631667) (lf 2007269) (lf 3359091)) (node (lf 720660063086346376) (lf 16980074677) (lf 8855504637150434525356) (lf 10469269532)) (node (lf 56628540153895) (lf 14564270217) (lf 14020102025498824900700) (lf 105565330604086)) (node (lf 1941677) (lf 1540279456911474758) (lf 3506487) (lf 16912449622)))) (node (node (node (node (lf 2617368583) (lf 128658296356966) (lf 2617368583) (lf 2617368583)) (lf 26941189365777) (lf 119311240331416) (lf 3293509)) (node (lf 792713258540826760) (lf 31339772698647) (lf 66527500754985) (lf 3383707)) (node (lf 102265051635858) (lf 175930450911288) (lf 1666395641519816754) (lf 12214255651)) (node (lf 8486322024707295297670) (lf 13758980237) (lf 3187075) (lf 126456320278586))) (node (node (lf 110512261177481) (lf 132504104607919) (lf 68725987057749) (lf 3359067)) (node (lf 12013756563) (lf 66524816023607) (lf 9150666052578913616040) (lf 9664380944)) (node (lf 106113677893777) (lf 1646787) (lf 112434676543674628493180980) (lf 15435874339)) (node (lf 90068884478223274941366282) (lf 5839167571) (lf 3359007) (lf 136352327729216))) (node (node (lf 11476885643) (lf 32439284441139) (lf 133606435250403) (lf 3457383)) (node (lf 5838921751) (lf 172627285327898) (lf 68727060930637) (lf 10201096216)) (node (lf 1384611) (lf 13490512007) (lf 13872528070710125199448) (lf 13087653934)) (node (lf 3288703019) (lf 14564368595) (lf 3309867) (lf 16643981379))) (node (node (lf 3154239499) (lf 8929061901273753084066) (lf 56631493189671) (lf 3539315)) (node (lf 972865490711117960) (lf 12953493661) (lf 7584194665) (lf 102265050841116)) (node (lf 56628540137479) (lf 7181279307) (lf 16980549869) (lf 12214599734)) (node (lf 26941189316623) (lf 1777753) (lf 3391803) (lf 15704342624))))) (node (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 66526963769431) (lf 3350935)) (node (lf 96216999387271) (lf 7852171315) (lf 128108608643271) (lf 3408249)) (node (lf 237595) (lf 16980025501) (lf 13577380161132188991536) (lf 10469769244)) (node (lf 127005338443943) (lf 15772246155) (lf 8658067577) (lf 131953610063926))) (node (node (node (lf 11208302727) (lf 133056611369066) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 190221686292506) (lf 3162443)) (node (lf 1543675923) (lf 1396146124410372118) (lf 136905372803303) (lf 3539327)) (node (lf 88521223397525) (lf 1597507) (lf 133605898215603) (lf 12886237248)) (node (lf 11342766217) (lf 1663175) (lf 3293443) (lf 138550948364346))) (node (node (lf 1812062219) (lf 106114751733905) (lf 139103053717661) (lf 3318163)) (node (lf 99516339658901) (lf 66524816023605) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 1335331) (lf 1876169) (lf 139104664576213) (lf 16107462768)) (node (lf 102815948431499) (lf 7718199315) (lf 3522847) (lf 1597536))) (node (node (lf 86321394720907) (lf 92487031301390908245950482) (lf 827491) (lf 3441003)) (node (lf 100065759912070) (lf 102816351084699) (lf 132507057873069) (lf 15369175064)) (node (lf 1876137) (lf 5973286983) (lf 136905574121688) (lf 126455514972206)) (node (lf 1417387) (lf 14564368533) (lf 3522863) (lf 827478)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 792729753094504590) (lf 66526426882073) (lf 3473729)) (node (lf 11745222791) (lf 12148170901) (lf 127558852821158) (lf 3187075)) (node (lf 221203) (lf 1135012671697354908) (lf 16175169712) (lf 128653330300956)) (node (lf 127005875364007) (lf 7315497035) (lf 8658034801) (lf 105565599039546))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 6510321749) (lf 3359063)) (node (lf 3422773267) (lf 12282282134) (lf 136904835915945) (lf 10939924496)) (node (lf 1812127759) (lf 811075) (lf 133605831098546) (lf 704547)) (node (lf 15637749897) (lf 7584096333) (lf 3482023) (lf 12885688384))) (node (node (lf 5033385995) (lf 7084346957107568115856) (lf 70925010313305) (lf 3514795)) (node (lf 3691192343) (lf 94298575369917379513745432) (lf 129758144512202) (lf 85772107743256)) (node (lf 811043) (lf 1026937276964864194) (lf 139104933028021) (lf 16644333688)) (node (lf 129205167055019) (lf 1744981) (lf 3260709) (lf 15436636262))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 1876195) (lf 3375473)) (node (lf 88520954929289) (lf 12953542813) (lf 139104396091597) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 14564270279) (lf 136905574121688) (lf 136351119769646)) (node (lf 11879686285) (lf 48934106587159) (lf 3359031) (lf 16107044950)))) (node (node (node (node (lf 873787397950750854) (lf 16644874360) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218677297294) (lf 136903762026649) (lf 3178821)) (node (lf 88520417992841) (lf 1499191) (lf 66528037642343) (lf 3416479)) (node (lf 102814874558611) (lf 1581121) (lf 64329148555315) (lf 138548935098396)) (node (lf 8486322024707362447522) (lf 7315628109) (lf 8657969217) (lf 12483035194))) (node (node (node (lf 92919001325703) (lf 138555109113976) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 8389369941) (lf 3490135)) (node (lf 10403111059) (lf 66524279136309) (lf 136904835670185) (lf 105562780467216)) (node (lf 157231907782670) (lf 1859779) (lf 68727597867093) (lf 1876003)) (node (lf 32438747488267) (lf 7584096273) (lf 3244303) (lf 128655746220096))) (node (node (lf 13624254603) (lf 8855301943827497287824) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 5838659603) (lf 32439015923739) (lf 129207784521898) (lf 100065759117336)) (node (lf 1859747) (lf 12027664485213765386246) (lf 2039929) (lf 102266258800686)) (node (lf 8633859947400709554314) (lf 5973385237) (lf 3326247) (lf 16107724912))) (node (node (lf 1140973579) (lf 133602945163411) (lf 1892455) (lf 3391859)) (node (lf 972865490711134356) (lf 12550774941) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 30239724199943) (lf 15638012041) (lf 1711438235534524524) (lf 12214362166)) (node (lf 15906218125) (lf 1540279456911474710) (lf 3522871) (lf 827488)))) (node (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 35737416622121) (lf 6241804363) (lf 3342661)) (node (lf 792721505079378060) (lf 30239992635415) (lf 57731273269289) (lf 3408255)) (node (lf 102265051635850) (lf 175930450911280) (lf 1666395641519685682) (lf 12215148598)) (node (lf 1384489) (lf 15906611405) (lf 3195139) (lf 128655343566906))) (node (node (lf 900812294115631238) (lf 132503030849681) (lf 68725987057741) (lf 3391835)) (node (lf 14161240211) (lf 31339772715033) (lf 1925227) (lf 9664462864)) (node (lf 106113677861009) (lf 1679555) (lf 112434676557187076642734132) (lf 15436374118)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 3408159) (lf 138551351017536))) (node (node (lf 13624369291) (lf 32439284424723) (lf 8634112179769926238370) (lf 3506535)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 68727060930605) (lf 13087473688)) (node (lf 1417379) (lf 15503777927) (lf 13872528070710125199416) (lf 11677646894)) (node (lf 7315234859) (lf 14832804051) (lf 3408175) (lf 16644595832))) (node (node (lf 3154239495) (lf 8929043885775664726162) (lf 1612345848116297798) (lf 3309941)) (node (lf 1269787) (lf 16980123829) (lf 62129722695729) (lf 105563585773596)) (node (lf 88858040197222780681601030) (lf 7181262859) (lf 16980549853) (lf 12214640694)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3440955) (lf 16107044960))))) (node (node (node (node (node (lf 1335431) (lf 15704342629) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 53332287348761) (lf 3375425)) (node (lf 9731956871) (lf 3825639445) (lf 128108608643239) (lf 3424633)) (node (lf 32437539397651) (lf 16979959965) (lf 132507057856689) (lf 10469810204)) (node (lf 100616656707719) (lf 1053954476615417994) (lf 8658067569) (lf 133053121708086))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 190221686226970) (lf 3342667)) (node (lf 1812127763) (lf 100617327796375) (lf 132506789404873) (lf 83572547584016)) (node (lf 86322065875085) (lf 581699) (lf 134156727894226) (lf 1597475)) (node (lf 15637749927) (lf 1663119) (lf 3326211) (lf 12885450816))) (node (node (lf 2885804043) (lf 132504104607913) (lf 139103053652125) (lf 3375457)) (node (lf 117108525703317) (lf 35737953443865) (lf 130307900334283) (lf 133050571571216)) (node (lf 319523) (lf 1745101) (lf 139104664576181) (lf 16241279011)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 3178789) (lf 1876035))) (node (node (lf 95117487743115) (lf 92487031319405306755432466) (lf 860261) (lf 3457387)) (node (lf 100065692762246) (lf 102816283967642) (lf 139104127639757) (lf 126454038577176)) (node (lf 1482925) (lf 7047028807) (lf 16712106216) (lf 128654538260526)) (node (lf 11611234445) (lf 16443482325) (lf 3162419) (lf 1876054)))) (node (node (node (node (lf 1597579) (lf 16241279077) (lf 1597579) (lf 1597579)) (lf 96768768688294) (lf 53332287332377) (lf 3506497)) (node (lf 1187857) (lf 16443154611) (lf 127558852591782) (lf 3219847)) (node (lf 3959644171) (lf 1135012671697289372) (lf 16175136944) (lf 131951865233436)) (node (lf 127005338427527) (lf 761933) (lf 8658034785) (lf 12482797626))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 6510321741) (lf 3408215)) (node (lf 10403094675) (lf 100617260679318) (lf 136905372803273) (lf 95667175669776)) (node (lf 19193348118) (lf 1630403) (lf 2007157) (lf 1335382)) (node (lf 1044931881915957384) (lf 6510190609) (lf 3514795) (lf 12885729344))) (node (node (lf 5033517067) (lf 8855301943827497320616) (lf 1585337444088905816) (lf 3539297)) (node (lf 5838675991) (lf 94300641405253634983526424) (lf 129758144512170) (lf 10200834072)) (node (lf 1368227) (lf 1630279) (lf 136905641074869) (lf 16912449571)) (node (lf 129204361715851) (lf 5973385299) (lf 3309861) (lf 15704342595))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 1908965) (lf 3457393)) (node (lf 119307817394327) (lf 16980123835) (lf 139104396091565) (lf 136349643374616)) (node (lf 1368103) (lf 15638012103) (lf 2072701) (lf 138550143057966)) (node (lf 15906250925) (lf 48934106488855) (lf 3408183) (lf 16241279062)))) (node (node (node (node (lf 1105927) (lf 16912449637) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 136903761928345) (lf 3195205)) (node (lf 6493974569610265067656) (lf 31339772796967) (lf 62129454243881) (lf 3539325)) (node (lf 102814874558603) (lf 175926222979120) (lf 64329148424243) (lf 11677319203)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 8657838145) (lf 12483076154))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 8389369933) (lf 3539287)) (node (lf 12013723795) (lf 35737953558569) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 88521223381137) (lf 630857) (lf 68727597867061) (lf 1335397)) (node (lf 58827831894059) (lf 1513271052548505616) (lf 3391773) (lf 131954281152576))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 3691175943) (lf 172627285393450) (lf 1941613) (lf 102264782405656)) (node (lf 368681) (lf 12027736542807803314182) (lf 66528306077753) (lf 105564793733166)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3162411) (lf 16241279043))) (node (node (lf 1140973575) (lf 133603213598867) (lf 57731273482311) (lf 3424627)) (node (lf 972861642219094152) (lf 16980074669) (lf 9298240007367613317292) (lf 95667980976156)) (node (lf 56628540203047) (lf 1044953874296258696) (lf 1711438235534524508) (lf 13087719478)) (node (lf 1433647) (lf 1540279456911376406) (lf 3211577) (lf 1876064)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 6241804315) (lf 3162439)) (node (lf 792721505079378056) (lf 1396146674501828646) (lf 66528037642313) (lf 3441023)) (node (lf 102264984453258) (lf 1441222253865271344) (lf 1666395090623021106) (lf 12482723875)) (node (lf 3825541159) (lf 14832738445) (lf 3227907) (lf 131953878499386))) (node (node (lf 900812294652502150) (lf 106114751766673) (lf 68725987057693) (lf 3440987)) (node (lf 14161436819) (lf 66524279136297) (lf 59930565173291) (lf 9664503824)) (node (lf 88521156264080) (lf 1745091) (lf 139104933028083) (lf 15704342563)) (node (lf 102816082665643) (lf 7718232147) (lf 3440927) (lf 704579))) (node (node (lf 13624500363) (lf 63225878470707) (lf 8929260084949279064226) (lf 3539303)) (node (lf 100615582834823) (lf 12550824107) (lf 110016824881924623227781164) (lf 10201251864)) (node (lf 1482915) (lf 1035937878814244998) (lf 13872528070710125068344) (lf 11677728814)) (node (lf 3288702989) (lf 16443416787) (lf 3440943) (lf 16912449603))) (node (node (lf 9961448974183116652550) (lf 8929061900174174208146) (lf 1612345848116297766) (lf 3342709)) (node (lf 1946378259) (lf 12953428125) (lf 70926084186161) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 16980484317) (lf 15369420854)) (node (lf 1360113478899417102) (lf 66526426882133) (lf 3473723) (lf 16241279072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de35e82230ebd 0x20e6111822b0ead 0x20e435782210d69 0x16ee34d85ba9073) (w 0x1a242ef483b8c0e 0x200241ec6590bbf 0x181a41fc7f9092a 0x20ec18e48418d36)) (q (w 0x4ba422c12f1087 0x21263d188478226 0x183a308c5b10c21 0x212e2e1831f0b5e) (w 0x182c343c6890d0d 0xc7c427c55d109b 0x214e089879490a3 0x156a42ac45b0915))) (q (q (w 0x16ec3234857892a 0x16cc34c858290b3 0x217634d869890b7 0x17e242fc5830c8e) (w 0x19142e745f98d36 0xce4430c1590c36 0x21962d6865a90c7 0x217434148678906)) (q (w 0x215c434c58310bb 0x21b6341855c90d7 0x21be19883350999 0xd32438c1a70975) (w 0x16c42e248738746 0x21de0e6821490eb 0xaaa43cc17703f9 0x62c156487b84e6)))) (q (q (q (w 0x10cc387487d81be 0x2206351858290ff 0x1702441c5c30b5e 0x211a442c5e10ce2) (w 0x374155488781b6 0x222e06582aa9113 0x7fa446c1130261 0x9dc00a488f836e)) (q (w 0x1a342f3489182a6 0x9960ac82650b8e 0x15d22f3c2bb053d 0x22562c288938a6e) (w 0x4ca44bc8850261 0x17e43034899819a 0x227627085089137 0x133244fc53f0a55))) (q (q (w 0x20ec09948a189c2 0xbb43d2483b863a 0xbe43c648a38f7a 0x1922451c8a30606) (w 0x52452c6930d2a 0x1a42453c7c10e5e 0x193432545b38b66 0xc8a454c60f0c97)) (q (w 0x16ac2f848ab848e 0x1a4c34a86088b57 0x18ee34d863a915b 0x1a542fd48af8c8e) (w 0x1e52459c5bd1163 0x200a45ac78d0b2e 0x18ec34848b78b16 0x1d443f080149173))))) (q (q (q (q (w 0x1ea439280149177 0x1ccc3e280148e4b 0x1e4439080148e67 0x22f634f85828e43) (w 0x46a45fc5ad0bc1 0x5208dc11d0016 0x17b208ec34d0e72 0x21342af45ed8d36)) (q (w 0x23062f686068e73 0x1602461c25905b1 0x18c2462c47108e6 0x231e2df86318d12) (w 0x1a6c31648c987ee 0x23362d585be9197 0x52467c0b501cd 0x1a8238ec7770e3a))) (q (q (w 0x160c2f088d18ce2 0x179246ac20111a7 0xaec3f845e58b62 0xaba46bc7ab0ef2) (w 0x10143c448d9831a 0x1a4a46dc77b0ef2 0x16bc2e148dd8d2a 0x237e0d3816c8b5f)) (q (w 0x1dec3d682bb1001 0x17dc34785c891c3 0x8cc0b648e382b2 0x1f9c397875d05d2) (w 0x5b2472c1eb0f26 0x168c2f448e7845a 0x5b22d1c5cd04ce 0xce22e6c7e70e5e)))) (q (q (q (w 0x1d440b6472f8c2a 0x16a42e847519032 0xa1c43045a982b2 0x14fc2b445d18672) (w 0x239e11988e690c3 0x15ac239854311bd 0xc7246fc14f0ad2 0x72c39948a99152)) (q (w 0x73410748e98ebe 0x23b60e684d091d7 0x14a22f7c8b10bdd 0x116c26748ef8a7e) (w 0x23ce34a863c91e3 0x23d641084a5105d 0x20ba47bc3bf0849 0x1fa247cc76f0476))) (q (q (w 0x200247dc7ed094a 0x200247ec5890b0a 0x1eea47fc58d0b26 0x2002480c7ad0b1e) (w 0x240648085970b22 0x240e3bd858f0f11 0xaa22efc5df0be1 0xd7a2f8c14f02a6)) (q (w 0x17040994905865e 0xaa22f0c5e10b5a 0x232409949078516 0x182485c75d1213) (w 0x241c47340618236 0x85208dc5f1031a 0x210434c45f1831a 0x852420c583063a)))))) (q (q (q (q (q (w 0xcd424848e78396 0x212c099490d865e 0x204c47182ce9097 0x1c643ad8014859f) (w 0x244622987fa921f 0x1c12146c28d0191 0x163c40f4913820a 0x11cc29349158ff2)) (q (w 0x72c108491788da 0x178410049198116 0x65e0a781969237 0x84a48ec1a70a1d) (w 0x1a8a48fc1810466 0x170e2e186a38c9a 0x20b2490c8830265 0x23fe47f87fd0b1e))) (q (q (w 0x248e23784730acd 0x24961a2834b0831 0x249e06e82710555 0x19ba494c3710a1d) (w 0x10143b645ad8b5a 0x10e4401466f8eba 0x7cc268492b8e0a 0x124c287492d83ca)) (q (w 0x24c60db82da925f 0x19da499c21f063d 0x24de2fe89358d12 0x1a6c33949398a36) (w 0x24f626b850c9277 0xc6a49fc4d70a15 0x250e2bb8941915a 0x15822d9c5b30ce5)))) (q (q (q (w 0xed43f646738d06 0x251e23884f4928b 0xc6a4a4c8dd0d09 0x226c16c494b8c0e) (w 0x80a4a7c31b129b 0x1a342cc45df8bbe 0x56400085c712a3 0x255634a867492a7)) (q (w 0x3224abc2170a19 0xdcc01e495987ca 0x166c2cc800092b7 0x166e11d850e8b33) (w 0xa924aec52f0ae9 0x97c2f7c2d70bde 0x25860f181d692bf 0x17ec2eec6950bb9))) (q (q (w 0xae415d86ee8bf7 0x226e44d82da92c7 0xc420cac14f0329 0x1db24b2c16102c6) (w 0x1d5a4b3c7a3036e 0x180a4b4c7530576 0x14c42bb45b18b62 0x554236845e92d7)) (q (w 0x97c173879488bf 0xaec18f496d84b2 0x19ce24a867292df 0x1ff24b8c4e1099d) (w 0x13842c049738456 0x25164a286ba92eb 0x1aea4bbc25f0a3d 0x23041504979876a))))) (q (q (q (q (w 0x19d24bdc31b1183 0x1e435e45dd8bba 0x199e33886668ceb 0xa442c046718bfe) (w 0x7940f5821092fb 0x26060d1821092ff 0x198a4c1c25f05b1 0x1a2433246638d2a)) (q (w 0x129c28446658cee 0x26161da882a8cef 0x18ae30a868d0c55 0x1b12312c68d0c49) (w 0x20e641c8769043e 0xaaa4c3c4d90af1 0x1a2432c498984b2 0x26361f0834c9317))) (q (q (w 0x14bc29885650f75 0x26460b38256931f 0x142428681ab0971 0x26561b6834c9327) (w 0xc224cbc1b70f19 0x10342af49998516 0x9540b082529337 0x9560d5856a84a7)) (q (w 0x1b4636e86d10029 0xce400089510c29 0x96c12e89528c2b 0x56e0ad801492a3) (w 0xaba4cec4510a51 0x124c2b3499f84e6 0x268e13982e69343 0x16024d2c1eb0645)))) (q (q (q (w 0x42438149a787c6 0x1176236845c9353 0xee0b2803b0699 0x26ae2c485970f79) (w 0x149a454c8a9089d 0x1e435843e787ce 0x168c0ac49ad8ea6 0x26be42c844e8b47)) (q (w 0x33c09749b1825e 0x26d6139852c9367 0x16f24dbc26b0555 0x21742af49b98d2a) (w 0x217c227485d8b06 0x26f6479869c9377 0x162421885830846 0x270645982da937f))) (q (q (w 0x271608189c39366 0x271e15088cd0265 0xc6a4e4c58b0635 0x13d239cc5910e72) (w 0xb5428f44f5873a 0x91c28549cb898a 0x273e252850e939b 0x18524dcc9b90c79)) (q (w 0x24ba4e8c3c10776 0xb2c18f8561042e 0x274e081812e925f 0x26cc06784071191) (w 0x275e218842693ab 0x113a4c0c9810429 0x276621288af915e 0x170e2c185c30261))))))) (q (q (q (q (q (q (w 0xdfc2d386050c4d 0x9cc29446278002 0x116c1c284d493b7 0x7442a4827893bb) (w 0x116c4ee85270a5a 0x4ba4efc00b0e32 0x278e08289e19106 0x4bc466c8cd0541)) (q (w 0x1da4270876e93cb 0x27a62c6858513cf 0x242c4f5c0730755 0x27b604183aa9217) (w 0x113c1da843113cd 0xfec4f686af10be 0x27be3af85410ad2 0x27c61fa88c70265))) (q (q (w 0xebc1d589d100e6 0xd4c4f686af13e7 0x1c5c3ac890b06a2 0x1d7c3b280410ec2) (w 0x27bc337875d01b6 0x16244f349ef8ebe 0x1d7c4f789e78b26 0x277c3a9875b06be)) (q (w 0x27be1af83aa93bf 0x4ba4fac4331375 0x27de06d88c99192 0x12324fcc1d11345) (w 0x13dc4fdc1890952 0x7242a4854502da 0x1c6422d89dd0a4e 0x27ca4eec3470ec6)))) (q (q (q (w 0x1abc4f9c35106a6 0x1b4c06789ed13aa 0x15042b483fb082a 0x1043b087170eb2) (w 0xce24eac75f0eca 0x18744dd842f0766 0x35400085a70c0a 0x1d8438b875901b2)) (q (w 0x27f44f9890a93fb 0x1c5c3ac89ed0d5e 0x1d7c3b280410ec2 0x27ce12283229217) (w 0x44c4ea866f1215 0x1d543ae83cd0ebe 0x10ac4dd490b93f2 0x27f60d1819693ab))) (q (q (w 0x27743ad835f1215 0x15c1d5490b93be 0x27743ad835f1216 0x279c3af490b93be) (w 0x160a485c90b13bb 0x1a4c34a89df8d3a 0x1a6c348857493cf 0x27a44ffc5830d32)) (q (w 0x15042a2876d0ede 0x242c26385270a5e 0x1cc490490b89ae 0x1b4c06883ab1403) (w 0x1d742a08569082a 0x160c35186349407 0x280a502c3f70d47 0x1504293845b06be))))) (q (q (q (q (w 0x1324173435f8eb6 0x211a501c8910a5a 0x282606d8a079106 0x280c3aa8a0b8eba) (w 0x19242274a038eb6 0x15cc506c6930d2a 0x1d7c3378a0f8862 0x10fc4dd4a1189ae)) (q (w 0x1514508876e9427 0x280c05d852b0a5e 0x1c643ad890b002a 0x7a40e9435f86be) (w 0x280e29684d51122 0x124c15489fd0a1d 0x1a1442b855b0ed2 0x10c42b986930d2a))) (q (q (w 0x1d7c3b6866f0eca 0x14bc2a085450ede 0xd7c3a982750a56 0x135c501845b13ba) (w 0x1c643ad890b002a 0x15cc45c89d686bf 0x27a43af84310226 0x22443b6876f0eaa)) (q (w 0x14b429785410a8a 0xd7c1bc84c70a4e 0xd7e26b875b1216 0x1bda342ca070ea9) (w 0x10cc3b788b985f2 0x217c227890b8862 0x1b4c067868513fb 0x15a41fd84150ebe)))) (q (q (q (w 0xaa2501c5410eba 0x1524496816d030e 0x1d8c38c82730a56 0x28464f385728a93) (w 0x14bc2a2876f0862 0x28560c382ac8a8b 0x1dbc50bc4311375 0x32c50a816d09d2)) (q (w 0x9b43b187190d0a 0x135c2a485450a56 0x282c4fe87548a93 0x1d7c33785490ea6) (w 0x1a4c34a869c8a93 0x187630e83388d0b 0x15224fec0db1409 0x1d7a1afc35f1406))) (q (q (w 0xd7c26385270a8a 0x196a1afc9dd09ae 0x15e2263c58311a2 0x1cc0994545915a) (w 0x196e32686348a93 0x1a162c186850af1 0x74a456c1d11121 0x1a92468c2790016)) (q (w 0x160c16e89dd8b62 0x193c30889c89407 0x1abc09e8322940b 0x15841da821712d2) (w 0x25a633686830a0a 0x1a942fac6130be9 0xb04505c5830542 0x1a4c2bc4a1981a2)))))) (q (q (q (q (q (w 0x17d415246938d2a 0x28761fd856a9437 0x149c50fc52f1421 0x113a510c76f0b0e) (w 0x1a6c323856907f6 0x1b4a511c5830d32 0x19bc24a8a1912d2 0x1a6434d8a230eda)) (q (w 0x1d4c3b4875d0b06 0x161c51085230eca 0x9643b784310ed2 0xc02c89ee8da7) (w 0x364423496983a6 0x109c212804f13a2 0x180c31e83b105ba 0x1a7430986950b8a))) (q (q (w 0x1d7408985830d4a 0x161c3b087170eb2 0x1b4c13987550862 0x1da41c484d704b2) (w 0xd34273876f09c6 0x180e3b1875b06be 0x10c43018a1f0a55 0x138c3b4858709ae)) (q (w 0xd7c1a684e70ede 0x74a301c7630eb6 0x65a369c059115a 0x286615482ab0056) (w 0x160a510c1131405 0x180c3af46a18d42 0x62445688d08c07 0x12b4245848d005e)))) (q (q (q (w 0x1354147816d0aa6 0x180c22d85270a5a 0xd341cc84e709d6 0x1d6c3b1871906be) (w 0x180e06d812e86bf 0x19bc468c52f0ad1 0x1a444dd857307f6 0x10c42c186990d36)) (q (w 0x1dbc3b4859309ae 0x164c50b4a2589ce 0x191433e4a278ed2 0x28a619c853b0c36) (w 0x156c2b083ad0512 0x12542c986830762 0x1db43378a2710b6 0xf341ed83df0ad2))) (q (q (w 0x1d642c98a25069a 0x144c3ad87630ec2 0x28963b4876506be 0x1d7a513c49508f9) (w 0xf6c2b44a25944a 0x138c1a683df1457 0xd7c3b1875b144a 0x28be33789ba945b)) (q (w 0x13843b78431145a 0x1db2516c75f144a 0xf7c51689e90ad2 0x2894271834d07b6) (w 0x28961af875b0ec6 0x15aa516c0b90555 0x13ac0b64a31895a 0x15a41ef8543069a))))) (q (q (q (q (w 0x6242464a339462 0x9b42944a35895a 0x28ac1a64a378a86 0xce2515c4e70a7e) (w 0x14bc50746198c32 0xd7c515876f09ae 0x108a507c7630eb6 0x7a426a8379115e)) (q (w 0x2fc1e4834709ee 0x116c1dc8a0f0a52 0x28ac3b78431144a 0x22be3b1875b06be) (w 0x289445783fb1465 0x1c643b1875b06be 0xd7424848af8ebe 0x122c4388490941f))) (q (q (w 0x1dbc4ae852890e3 0xd341e484e7017e 0xd7c26b875b0ec6 0xb6a519ca2508b6) (w 0x6c43aa8a398226 0xe941ae84d5115a 0xf7c294845b0eb6 0x193434886011466)) (q (w 0xfcc31686350d36 0xd7c1dc875d0cde 0x116c4578871069e 0x18b63af8763144a) (w 0x28ba31ac4a50ac9 0xf7c31a875f0862 0x138c3b7834d07b6 0x1d6c3b1862d09c2)))) (q (q (q (w 0x1d7a316ca2506be 0x28ac3b788718b12 0x1d8c31689e90eda 0x16021afc35f0eb6) (w 0xde4268462d8a7e 0x164c3af48ad8362 0x27a60d384b6915f 0x14aa512c52f0aed)) (q (w 0x15ca515c54304da 0xfec27d85690a5e 0x1a6c34889fd08fa 0x1a7c34486590d32) (w 0x15241d54a2f8b06 0x184c2e28a2f069e 0x1da406d85830d4a 0x159a517c4310eca))) (q (q (w 0x13ec2b98a338a5e 0x32c09944fb8926 0x20c00a8275055e 0x5bc1d58073010e) (w 0x13ec23e847f069e 0x1abc34885c50cb2 0xed434d86130d12 0x160c34c86a50d3e)) (q (w 0x10c43b287690e32 0x1d743af8a2f0ea6 0xe0426684510eb6 0x22bc3b1875b069a) (w 0x109a27dc35f0ed2 0xb7c4b445c58226 0x14ac1cb892d09a2 0x13ec3b7853f0c5a)))))))) (q (q (q (q (q (q (q (w 0x1d6c1a6835f0e32 0x186c19c44fb8ec6 0x14bc22885268c27 0x1a0c32c885708fa) (w 0x1a6434f869b0d12 0x154a30dc4950b1a 0x1966293852d051e 0x1b4a344c2ad0ea5)) (q (w 0x1abc29581e5010e 0x215c1da852f0756 0x186c34d834f0d06 0x16343ad87190d32) (w 0x16341c0858309a2 0x1db43b487650cde 0x1d6c1a684fb0ebe 0x5b227dc35f0ec6))) (q (q (w 0xa2c49685090962 0x14fc316852b072e 0x1a661fd85688c37 0x78c0b685431445) (w 0x1344284850d0962 0x1dbc21885890702 0x1d6c1a684fb0c36 0x1d7c38c876306be)) (q (w 0x41445c87548c37 0x186c4c9469b8226 0x13ee27d876306be 0x1d5a30dc62b0671) (w 0x1934320462b863a 0x1a7e4ee85828c83 0x288a357c3fb1375 0x1d7c27d84310a82)))) (q (q (q (w 0x1d4e1f085688da7 0x1b4c42bc76f0c5a 0x1b4e27d854106be 0x1b4c2a0887110ad) (w 0x1da227dc4fb06be 0x113a369c76510d6 0x1a7c16c4857940a 0x22be2c7875e90e3)) (q (w 0x285c3b789d50b01 0x1db43af866f115e 0x1b4a45cc35f09f6 0x14bc3af866f1326) (w 0x1db445787631172 0x109227dc35f09f6 0x142a457c583137a 0x7940e948b98926))) (q (q (w 0xe041a6496985be 0x27762528508937b 0x1c64296805f12d1 0x13ec22d88f1099a) (w 0x414212435f86be 0x160c34e86950c7a 0x18f6369876c89f7 0x1a76155802b0551)) (q (w 0xa3222fc33508bd 0x55422e40b18162 0x9fe0a9827e851b 0x66a0c9c14f0325) (w 0xccc1e4419b829e 0x117623985508793 0x9f2230c15508c1 0x5440e9427d82a6))))) (q (q (q (q (w 0x75e0a881d683a7 0xf2a0eac15103a9 0x53c0cc43cb8666 0x9ee0a9827a8333) (w 0x154a13cc15304f1 0xcc41c3455188e6 0x13ce23884f2870f 0x12ea25bc46f096d)) (q (w 0x11c427b44bb88de 0x12e623784b889ef 0x25822a9c3151071 0x5240dd46d382a2) (w 0x14ee235853a8377 0x6f21bfc32906fd 0x119c25141498292 0x128e235853c837b))) (q (q (w 0x99a29cc46b0a71 0x52c13142678296 0x5f60a3817c84c7 0xf1a26fc46909bd) (w 0x51c0bf43c78656 0xd5e193835682ff 0x115a1aac32706a9 0x53422a4457829a)) (q (w 0x11660a6845888ab 0x99229ec0df1429 0x1d2c16742658296 0x189e1948626859f) (w 0x274238cc5971151 0x162c42048398656 0x16962d280009153 0x22d3c5a70001)))) (q (q (q (w 0x167c000459d8b3a 0x62d080008b3f 0x5622d0c5c702b1 0x172c0ac45c78b92) (w 0x5662e781588b93 0x160a19cc6170671 0x1a542db45838d4a 0x16e632685b88b6f)) (q (w 0x187a2e5c68d0ca1 0x1a342eb45cf8d1a 0x1676347859c8baf 0xce22e3c68f0b8d) (w 0x1a042cf43398d1e 0x172634085c88b3f 0x194a30bc6810c31 0x19ac00046198cd6))) (q (q (w 0x169632285a48003 0x1752309c6450c25 0x18142d345d58c0a 0x53e0a780148b4f) (w 0x520afc15f0029 0x51400a415582aa 0x5460a88014828b 0x520a9c1530029)) (q (w 0x1ca400a415d82ba 0x187e39b80148c0b 0x52322c73d0029 0x1d1400a464d8e92) (w 0x194e37a80148ca3 0x52335c74d0029 0x1ab400a46818e82 0x1e003816c802b)))))) (q (q (q (q (q (w 0x5b2006c00d02d9 0x1cac0b640118022 0x115e196845682db 0x116222ac32d08a9) (w 0x119422b4459865a 0x1156232845488af 0xa3222cc46508b1 0x11b4230468d866a)) (q (w 0x55619a815488c3 0x18120a2c7270289 0x1f2430f4325864a 0x5b63e5816c8c0b) (w 0x193230fc7cd0c89 0x1f5432846458fb2 0x194638086528c9b 0x1a02329c7dd0cd5))) (q (q (w 0x1ae400a466b8fa2 0x1a062c58318802b 0x184a347c589142d 0xb6234ac40907fe) (w 0x42416c46a59162 0x3400381528d5b 0x1bd608989b28d73 0x14a2380c8f313bd)) (q (w 0x218a393c3c9017e 0x15da394c4990936 0x7940ea472b93ce 0x1cde00580bd05ce) (w 0x15da39ec85b0c0d 0x16942f547418d22 0x1a5634a81588bd7 0x180a352c6a50b79)))) (q (q (q (w 0xf741f34745820a 0x14a41ef852c87bb 0x13ce0f984f287cf 0x3643a4c0d50b4d) (w 0x151418e474d8266 0x1f2605c83c88a8b 0x15824b0c73d063d 0x243a426c31f109a)) (q (w 0x243e0068011000e 0x4ca4b4c3b90a55 0x4144d949d190ea 0x267612c899c940b) (w 0x28562b384870551 0x143c26b82170a89 0x212a2a2c4a50a12 0x32c1fc4a1781b6))) (q (q (w 0x1cf418d4a2f869e 0x28f64dc84249477 0x109251fc93d0af1 0x29062bb86ad0a2e) (w 0x1332521c4e50a19 0x3441fa4a4589ae 0x2926014814e948f 0xc6a525c2591115)) (q (w 0x218a526c6370c22 0x94226dc4dd09b6 0xd5a128c32303d6 0x4ba527c5a70c46) (w 0x13cc2c04a5181fa 0x142a529c54b09e7 0x4245204a5589ca 0x10e42124a418872))))) (q (q (q (q (w 0x2fc5164a57820a 0x243e3b1890e945b 0xd321e3c61b078d 0x269a222c445088e) (w 0x272c214461b87c2 0x272e0898428934f 0x14ea52cc24b0a1d 0x14ee2ad85610512)) (q (w 0xab252dc5470a51 0x92c1914a5d8312 0x4ba530c13b14bf 0x28342bb4a638196) (w 0x12441b7848c94cb 0xb9c17b81d486df 0x29a621f844e94cf 0x29ae173828b04f9))) (q (q (w 0x15da536c3711139 0x2fc39b45598ab2 0xb2411483188e6f 0x15dc29b853509b6) (w 0x14c439543198af2 0x29c613982a894df 0x2772539c5a90cfd 0xbc0c94a7589c2)) (q (w 0x142253bc48d0916 0x3541fc4a7989c6 0x138c26643c38786 0x29f6257834c94f7) (w 0xd3253fc4ab0915 0x15aa540c417082a 0x15342b34a83895e 0x14062808578950b)))) (q (q (q (w 0x2a1e45e89350a31 0x9c41574a8988a6 0x2a36258856a9517 0x243a547c45f0999) (w 0x169a548c305060e 0x1d544d381b9078a 0x10bc216890b0c3a 0x131438b87590ec2)) (q (w 0x269e1fd868e8373 0x1bda549c4870559 0x22f254ac433060e 0x150c2b44a97926a) (w 0x10cc54886f69533 0x2a76066812e9537 0x2a7e2a1826f0a55 0x2862393c7270a4d))) (q (q (w 0x6ac25b4aa184e6 0x2a962768a809547 0x189c311833706ad 0x8402680a70b4e) (w 0xfd41f98423084a 0x188e0f481d2866f 0xdfa553c54f0ad1 0x65a1bfc72f0c4a)) (q (w 0x128a312c4b1094a 0x2aa628c851f050a 0x15da555c54b0699 0x90c2864aad91a2) (w 0x291a558c4e5155f 0x294c1a64a47880e 0xfcc010835694a7 0xefc19b4ab387ea))))))) (q (q (q (q (q (q (w 0xde423a8a8e866f 0x29ee1c08a7a951f 0x243a55ac3390c41 0x112255bc30105fa) (w 0x8a42d44ab98686 0x5cc23f4abb844e 0x36c09941738936 0xcdc54784228937)) (q (w 0x18ec46584bd077e 0x2a3e1418264866f 0x2af6309867d0a71 0x14e24c6c3971319) (w 0x12942b54a7394e6 0x29b430d834c957f 0xd1c20c4a6d89c2 0xa2c13c4ac18682))) (q (q (w 0x2b1625489cc9587 0xdfa563c27705cd 0x17a41314ac98222 0x216c3488aac84c7) (w 0x1dbc565c68f07f6 0x19bc3474acd8ebe 0x2b363b7875f159a 0x108c212838b1591)) (q (w 0x26ec20183fd0e02 0xefc3ac8761097a 0x4b400e83f89593 0x43430e874d0b4e) (w 0x108c21283ad06fa 0xff42d7865b0c82 0x1d9c4dd88810806 0xefc38b87590ec2)))) (q (q (q (w 0x1d363ae8ac90ed2 0xcde22783370c8d 0x29ec564caab0ad1 0x227425284af08be) (w 0xfec33787630eb6 0x1c5c3ac84e1066e 0x19f219bc75d0ed6 0x2aa41bd8acf8c26)) (q (w 0x277c32089550846 0x2afc3b284531102 0x1014337840307fa 0xcdc3b389bb07f6) (w 0x1d843b583bf0e9a 0xcde2b7875d0eb2 0x26ec1fd88610cdd 0xcde3af8acd066e))) (q (q (w 0x123a3a6c0cb13c1 0x1dba554c19106ba 0x2b3619b875f0862 0x2b46039869b0261) (w 0x1334267838503a5 0x138454a890b15a7 0xcdc225875e95ab 0x1cbc2e78ab295af)) (q (w 0x2b6e181862a95b3 0x147256ec65b0cf1 0x1a8c56c4adf8a5e 0x1d843b486a38762) (w 0x10b42178ae18eb2 0x1d741df875f066e 0x2b6a571c4750ed6 0x142c3088adb842e))))) (q (q (q (q (w 0x2a4428c84a90cf6 0x13844ba84510a5e 0x1bdc2158ae315aa 0xefc3af83370866) (w 0x2b8e566876b0eba 0x10a405381110b4d 0x187456883ab06f2 0xfcc1d88021069e)) (q (w 0x16bc32d864107ea 0x117c56a87691102 0x1c5c3ac876115c6 0xcdc216842f159a) (w 0x1dac3ae83bf0ebe 0x1bdc2548a9095c7 0x68c54d4ae58866 0x2b84572850f091a))) (q (q (w 0x10b42178acd08ea 0x1d741df875f066e 0x1d6c57184610ed6 0x6e41be85a695cf) (w 0x841a880a90c3a 0x25541fa83f30a3e 0x277c32d86410cc6 0x2b9c3b284531102)) (q (w 0x1d643b08ae30ece 0xcdc216842f0e2e 0x1dac3ae83bf0ebe 0x6e619b875f0896) (w 0x243a53fc35914fd 0xdbc147848b034e 0xd7c296852706b2 0x12cc44e435988b6)))) (q (q (q (w 0x25d42908a9106be 0x10cc37b842b15aa 0xd641dc86a28a43 0x10bc3ac876108ea) (w 0x14843b48a95085a 0x1d7c19b8acd0372 0x120c24b817c86b3 0x4bc1f880d908fa)) (q (w 0x10a20bec41f0c06 0xeac2d383790222 0xfd41a7835301aa 0x172c22c817d07e6) (w 0x18743978ad10baa 0x196c320898b0762 0x1d8444088bd0b5e 0x6e428987170eb2))) (q (q (w 0xcdc216842f159a 0x1d741ac87650ebe 0x6e42908769097a 0x5f63af8337159a) (w 0x11c2e584570989 0x3641d888390e5e 0x16bc33189e10262 0x22044ef841d083e)) (q (w 0x1d643b0876915c2 0x10bc0dc85130e2e 0x1d9c3af8337085a 0x32c34440478eba) (w 0x1a6c0d1812f0c06 0x1d74572850f1536 0x181c56d850e86b3 0x11c57283590b76)))))) (q (q (q (q (q (w 0x10cc37b8acd08ea 0x18f2023c75f066e 0x1d521acc52f0a7e 0x242c294869b1186) (w 0x243c123862a883b 0x142428784ef042e 0xd643b6855b0926 0x1074297853f0a8e)) (q (w 0x277c34386071162 0x11c14688bd10b6 0xcdc0dc8acd0eb6 0x11e56b817d0ebe) (w 0x181c2b08503063d 0x5f645e885b0d0e 0xfca0dcc3bf07e9 0x14c439c428d877e))) (q (q (w 0x33c1df89f0866f 0x107642d867286b3 0x15a222bc2590551 0x12c455b44978a9a) (w 0x143c1238ab68a43 0x1db42cb87570a42 0x1dbc2c987690b1e 0x15ec2b345218b12)) (q (w 0x16c416d45118a22 0x17562fa82a28b97 0x13b428485630b01 0x18f62d2867c8c57) (w 0x11e02385210ebd 0x1172290ca3d0c05 0x1a262b3867387c6 0x130a34dc2910acd)))) (q (q (q (w 0x42421246a38362 0xac05c814e8def 0x1e2c17c86f88e2f 0x1ac23aac4310866) (w 0x73c2684759876a 0xe4c1ea85d08eb7 0x48c09081a103be 0x174621f885687ab)) (q (w 0x1e223b0c43f0e31 0x73417347658596 0x1da622d84d48ecf 0x8423b6c73d0d01) (w 0x128426d48578362 0x1d643c2449f893e 0xb1418d44a18ef6 0xc6c14485768eb3))) (q (q (w 0x86410e85a09217 0x226e44d831c93e3 0x28f608681110b49 0x2a4610c821d02b1) (w 0x1c7254ac28b05cd 0x2a6e3bf8011001a 0x2a6a55bc23b041d 0xf6c2934a9b800e)) (q (w 0x2141094acd87c6 0x2b5622d8acc95a3 0xf2256bc2310421 0x66410a4adb87b6) (w 0x1243134ae19302 0x84c369821495c7 0x242606789088da7 0x1f22572c1850919))))) (q (q (q (q (w 0x2b3c29d47c987b6 0x1dfe3bf8a9a959f 0x213254dc5971101 0x662426c221092a) (w 0x20c38e4ae7834e 0x150c2944ae9810e 0x6141074aeb84de 0xbac174877e95db)) (q (w 0x2bc60f5850c95df 0x802579c1050261 0x143257ac5e502de 0xa2c1894af78462) (w 0x2dc0a94af983d6 0x149c147827895f7 0x12942cd4afd8a5a 0x2bfe0c682ac8b37))) (q (q (w 0x2c060a8814f0429 0x122c24881a70325 0x1e540db87fa8327 0x17ee2fd82d69607) (w 0x188e26a86230999 0x1472582c2230d65 0x248c40a4b0784be 0x2c2e4aa851c9613)) (q (w 0x13da586c25f053d 0x17ec1014b0f83e6 0x2c460b784568bf7 0x17942d881fd05ae) (w 0x25264a485749627 0x1ffa58ac1770ff1 0x114c28d4b178a56 0x2c6e25785089633)))) (q (q (q (w 0xa2c26982df04f1 0xe5e2738581072e 0xccc1a683710acd 0x14a429380bf072e) (w 0x15545848acd0a7e 0x13521cbc53f0ad2 0x80a269c4cf0732 0x2b3439345e18bc2)) (q (w 0x234e4698202963b 0x1dea46ac17711a9 0x36c1fa4b15962a 0x2c8603780a0963f) (w 0x1c3a591c4e5099d 0x2c742b44b25820a 0x134c58784ce963b 0x1b1c11c87b8961f))) (q (q (w 0x340038644964f 0x8b40034b299022 0x8b435c4b2b8466 0x1c3904b2d8466) (w 0x83a597c799001a 0x340038151029e 0x15c5244b3182da 0x2762524c211041e)) (q (w 0x445974b33877e 0x2cd60b68150965f 0x1572598c0111661 0x4439249499292) (w 0x2ce61da87ac966f 0x1ec4003800d166d 0x2cee06f82ae966f 0xc259ec1e505cd))))))))) (q (q (q (q (q (q (q (q (w 0x2ce435a4b3f86ba 0x2d0622d84909673 0x12425a1c45b0919 0x14b43dc4b45869e) (w 0x7cc2c04b478772 0x8540e186d29693 0x2d362778af69697 0x70c274c4e9099d)) (q (w 0x10c42198714969f 0x2d4e1da86b296a3 0x10cc37d4b558f3e 0x13842854b578f2a) (w 0x2d6e218878a96b3 0x2d7641583b50d8d 0x2d7e36585310d8d 0x3ca5b0c4530f01))) (q (q (w 0x1a9a4acc0f912b2 0xba40084b63876a 0x2d9e116823316cb 0x25a25b4c1cd09a9) (w 0x2d4449549698a5e 0x2b460c18ad09257 0x2dae013802b0425 0xab41548b6d95f6)) (q (w 0x2dc60e18b2296df 0x159c2b4837113d1 0xd0c4f4856a96e7 0x27a65b9845d07c6) (w 0x2dd60f481ef041d 0x2dde109805903ad 0x25d25bcc4950a09 0x12942854b7b8522)))) (q (q (q (w 0x2dfe49a851e96fb 0x143a5c0c4b10a1d 0x6dc2614b83846e 0xdc41b68854970b) (w 0x2e1e256848c90ab 0xd325c4c2170135 0x47a253c4e3094e 0x59c187405d80ba)) (q (w 0x7cc578430d861a 0x200c2c78834861f 0x22dc3d64af191fa 0xae44b048b79356) (w 0x219c35049ab8b2e 0x19bc3af486788a6 0x2e2e0f9850c8cdf 0x2e363fb84051611))) (q (q (w 0x2e3e202840d0dc1 0x2e3c37784071001 0x1f8c20886de971f 0x2e4e11983229723) (w 0x2e3e5c78b910fe1 0x15d25c8c28f0551 0x101c3ff45b38b66 0x1641074b958dda)) (q (w 0xaa405b827e80b3 0x10143dd4b97855a 0x16602c82129733 0xefc0dc8add0a3d) (w 0x6ac0d3821295bb 0xfec2b58b8e9737 0x1a340c28b30973b 0x106c2b24b9f88da))))) (q (q (q (q (w 0xd14239834b08de 0x2e8602a8070868b 0x2bca5d1c54f0699 0x31407d4ba59106) (w 0x187403d85a6974f 0x2e9e5408ba69753 0x2eae1a083470835 0x1c5a230c33508c1)) (q (w 0x11c427a47178666 0x27ce09e89f289eb 0x1ae24c6c3311319 0x16144b546b98022) (w 0x261e2c3898692d7 0x1d625d6c1c315ad 0x11c425347598b0a 0x2ebe2cb831a894f))) (q (q (w 0xf1a32cc9170cb1 0x11ac55e43c78656 0xdfe194837e922f 0x21aa55ec92316e5) (w 0x5ac5d3486b8b1a 0x250e2c5894296e7 0x127a234c46909b5 0x162c485449f88ce)) (q (w 0x119e233872889b7 0x2932394c58513fd 0x1644497490b8b22 0x38c00280e4925f) (w 0x3960b686b881c7 0x288235cc58b1135 0x1654426489b8b16 0x15162cb8544909b)))) (q (q (q (w 0x1fa5d3c13d01c5 0x2cba03fc59f0b6a 0x1544294459f8f32 0x2e6c59845b587ce) (w 0x2ec6229847e965f 0x11bc0f98b31121d 0x75a5d9c50f0a1a 0x2ed6107805903d2)) (q (w 0x84a5dbc341128d 0x11625dcc07302de 0xa2c1554bbb8cae 0x9fc0028196977b) (w 0x11bc238850a977f 0x2f0e01382ac9783 0x2af225ccbb70971 0x2f161568bb7831a))) (q (q (w 0x12ea5e3c05b1491 0xb321b7c48d06de 0x1c9a166c5c70bee 0x17c0e945c787ba) (w 0xd4441c45f7899a 0x159c14782aa9793 0x2f3613682a89797 0x2f3e26784d309ed)) (q (w 0x345e8c0111601 0x8b4119816d1656 0x3400886529657 0x2f5640a8bd3800e) (w 0x2f5e3ff81b90fc5 0x2f663f785310fe5 0x4625edc4ef0a19 0xdd401f4bdd816a)))))) (q (q (q (q (q (w 0x2f861d0807097bf 0x2eca5f1c0890135 0x2cc25d9c1f705d2 0x2bda5f2c2eb05d2) (w 0x6243464be783d2 0x2fa61398a710b6a 0x29c25f5c3bf0a31 0x20625f6caa10346)) (q (w 0x2fbe40a88110a62 0x194c45d85311651 0x2fbc003800d0022 0x34008815497e3) (w 0x3925f9c46d000e 0x440a74bf584d2 0x20bc298882a97ef 0x2fee06781b897f3))) (q (q (w 0x14b2244c4890755 0x3fc2d34bfd817a 0xbd45fa4bff8202 0x852601c2e71803) (w 0x2d41734c05810a 0xaaa604c2ab180f 0x302e1398a710056 0x61c606cbf50555)) (q (w 0x10340dc4c0f8056 0x1d4e2a58752881b 0x2f0a608c0df01ed 0xd6c1d54bc38052) (w 0x9cc134845c86b7 0xb9c02b897e88bb 0x30560c582149827 0x302260bc1eb00b1)))) (q (q (q (w 0x12e42874c0984e2 0x30660c682a88973 0xaac156818917e9 0x30762c28a6e9837) (w 0x25a621289690aed 0x220442d86410d22 0x3086123850e983f 0x308e22788a512d5)) (q (w 0x12c4344c6890ad5 0x309e254850e984b 0x8cc5764c29848e 0x30b620289ba9857) (w 0x30aa617c4ad0d11 0x10242ad4c2b839a 0x127e2c28469093e 0x146a618c25f0541))) (q (q (w 0x162c12f85b38b66 0x3400886d09867 0x30d637280070dca 0x4400680070cd5) (w 0x6041564c379012 0x4400381509873 0x9ae13582a89877 0x114c5c286650a35)) (q (w 0x30f62528a768ccb 0x177628d85dd03f9 0x146c61fc4931465 0x5dc432893508fe) (w 0x187c2ff85fd08a6 0x7dc0db8c3d05ae 0x243a620c25f052a 0x25c461b8c41156e))))) (q (q (q (q (w 0x2ca40a882ef0b3e 0x53c5f980e511de 0x2c24008800d000e 0xbf4180816d0aaa) (w 0x243c154877e921f 0x3940088007029e 0x5b42aa8b09001a 0x1422487c2fd0602)) (q (w 0x144255bc46f08e2 0x144648782470962 0x1b7a487c53f0acd 0x26ea620c0db019a) (w 0x1ffc376858f0822 0x194421987329887 0x31160068011000e 0x3400880070e65))) (q (q (w 0x312608286fa988f 0x312e36b80cf0f25 0x310436a80cf0ef1 0x7fc442888c9883) (w 0x311e3fb8c46910b 0x3400880070c3d 0x445944c4d900a 0x313e0bb891a9653)) (q (w 0x1acc3cd80cd00f2 0x1e44424c518dae 0x47a629c1b7110b 0x1a8262ac00f0026) (w 0x36c1514c578b0e 0x316e0818a9c98b3 0x179c23f852f1339 0x1a1c2d5898b0aba)))) (q (q (q (w 0x26761378a5a8bcf 0x7f2274c1c709d1 0x88418e41fd8362 0x1ff462fc60718bb) (w 0xae418d4c618b76 0x319660782ac98c7 0x29e053825d0549 0xb5c16c804b0375)) (q (w 0x67c14481588377 0x1534480419f88d6 0x220c3014c67916e 0x287650e8bd698d3) (w 0x2a02635c07b0b49 0x212a636c9dd09c6 0x2c1a425c21f00f2 0x14bc34c4b07877e))) (q (q (w 0x31c62bb844f18df 0x216c21f864b0d22 0x1592639c7e31102 0x1db22b2c47308de) (w 0x13645c2476d8b16 0x2640d4824e98eb 0xaec4b041a9813a 0xccc19f8658849f)) (q (w 0x9cc2954659866a 0x7d40f7809c98ef 0x31ee0c1821298f3 0x44c63ec0790261) (w 0x32061d7861298ff 0x14b25d7c2cb175d 0x2aec33f47378e6e 0x321621e84669907))))))) (q (q (q (q (q (q (w 0x140642d86910a01 0x321e11782350b99 0x10f421d8289122d 0x13644c385750636) (w 0x10f421d861c9913 0x1a441d88c88887b 0x14e2644c85b0c0e 0xab2641c2891906)) (q (w 0x2e5a645c19101be 0x235c18d4c8d8a26 0x6ec0ab817e991f 0x30c412f8b0d003e) (w 0xdba0abc5f90bda 0x16a20bfc48d1736 0x304a648c2bf056a 0x4544534c138396))) (q (q (w 0x32560bb847e9927 0xbdc64bc2f30b99 0x326e06f80f49933 0x2aec18c838f0c39) (w 0x158429b853506ca 0x23743438a270aba 0x277c45e88650c22 0xc6624a8c570b06)) (q (w 0x1c0a513c6670985 0x22c1084c578272 0x261c21f8702993b 0x59c2da4c9f85da) (w 0x1a442ac89ba9943 0x156642d894b10b6 0x328e4ef88b11471 0x28ea652c4a50acd)))) (q (q (q (w 0x6145c34ca791ae 0x2482654c45b170f 0x162c6514cab8196 0x24f42614cad8362) (w 0x172c2c14caf8cce 0x15d449e87ec8b97 0x22a434882171912 0x24f62c587bf10b6)) (q (w 0x322611b82310b99 0x32b63c98cad0f55 0x275e1bc811313ad 0x184428782170d01) (w 0x14bc25385750d2e 0x116c26b852907ce 0x11fa253c58b11e2 0x96c21b843508ce))) (q (q (w 0x83c4388c1f02de 0x219410b81db0226 0x1144350876d1946 0x1fc439687bf0a52) (w 0x162c3e084a70fd2 0x15d4249893e886b 0x1a0c34882170aba 0x10d4297885b0eda)) (q (w 0x2f3a21ac7f10b16 0xc643b644679942 0x114422d87e90b16 0x235c21a87ed08ce) (w 0x1cb43f287bf0fe2 0xc663d5856f0ef2 0x138c21ac38109a1 0x129e2c58a3a88cf))))) (q (q (q (q (w 0x1a061fd868f0fc5 0x17343b6c4e515ed 0x15a42b585430962 0xa5c0dd493f8d02) (w 0x172422885d908fe 0x15d426b84dd099e 0x1a8434885b110ca 0xadc2c5885b0b06)) (q (w 0x15ac29784930562 0x1fb425386810ad2 0x1cb43f287e9127e 0xd3226ec7eb03ee) (w 0x116c26983e714fe 0x1f043f3831909ba 0xc663f587ab0ef2 0x8440148ae70a1d))) (q (q (w 0x17d458644dd841e 0x174c2ed81568d03 0x7c069804b0b4a 0xa7c61882d705b2) (w 0x7e12f85ed0bf2 0x30cc23c86810d2d 0x235c5ec89490aea 0x1eac2c5856f0fe2)) (q (w 0x216a0abc7790fde 0x27fa23cc94b0b16 0x1b7c54085690a5e 0x135c0ab84a70572) (w 0x1fa422f84d3099e 0x162c3bc87c10fce 0x7c4a541578f56 0x1eac2c5872d0f7e)))) (q (q (q (w 0x6ea00fc7790fde 0x22a40ed85c90bb2 0x1f942c1889b0b62 0xadc158858b0e5a) (w 0x1eac0ab8475003e 0x1de43f7825f0fd6 0x1f8a00fc1f70632 0xaec294852f127a)) (q (w 0x1eac3bc868d094e 0x15120abc513097a 0x25042ba41bb8862 0x10ec33f85388633) (w 0x13642808abb0aea 0x22a434881bb0fda 0x162c39687e510b6 0xac415d87e30a26))) (q (q (w 0x1de40ab84a711ae 0x21c200fc01f0f56 0x1eac2c581578226 0x7c3bc87ef04be) (w 0x278200fc793195a 0xf220ddc8710532 0xa9221dc52d07ce 0x10c460f44a782de)) (q (w 0x25a2280c1130b12 0x1f8a29cc8dd11e6 0x1cc42b45018a02 0xc8a2e4c13105b6) (w 0x1cc10945d38272 0x220c34f85c88bb3 0x140628087928bb7 0x172643a85b10b91)))))) (q (q (q (q (q (w 0xbec119822d0b99 0xed43f1467f8ba6 0x1a5e3f686818d76 0x83234fc23b0472) (w 0x2264152807302de 0x19fc0d886df1882 0x17d42d8870305ae 0x21c42c1810310ea)) (q (w 0x1fbc12f87e30b12 0x1a7e3c9869f0ef2 0x84c0d8816f0bdd 0x140434f45ef8422) (w 0x22cc09a401f803e 0x2e3c4dd450185b6 0x215e06b85988d3f 0x162c00f825902ad))) (q (q (w 0x185244cc7930f56 0xf64052801906d2 0x113c2bb83930086 0x48c0908131025e) (w 0x16e42d7864b0d22 0x10fc16c86010bf2 0xc8a052c5890206 0x1a9409743d98276)) (q (w 0x1e4c33f8c410226 0x19fe44c801f04b2 0xc4411681e50421 0x15bc09880730516) (w 0xb6430085af1132 0x1e4c33f87030206 0x173200fc01f04b2 0x124233fc305060e)))) (q (q (q (w 0x1a5a44cc2130752 0x1fcc33f8237046a 0x2e7c2944697803e 0x14342bd84e1176a) (w 0xc1c182801f0fe6 0x75a44dc01f0fe6 0x614246805908b6 0x124c24a87e915da)) (q (w 0xc6c30586870aba 0x18b429787f111ae 0x165400f87f30b02 0x1654653493d8f56) (w 0x139c5da493f8f56 0x15a44878a81034e 0x1f9c49e857b127e 0x1fcc33f83070f82))) (q (q (w 0x1a5c44d87ed003e 0xf3c1c583c6927b 0x193c21285c5089e 0x55c2e4825d0c86) (w 0x11141b087e30226 0x1fb42ca893d0856 0x1f043f387e51136 0x7c3f987790f26)) (q (w 0xf1e3d586970a26 0x3e407d80c101cd 0x1a5e2cb88408b93 0x1eac10b889b8fc6) (w 0x24fe08185da927b 0x1eac38187e30b2e 0x25260148ae69283 0x24f43c983c71281))))) (q (q (q (q (w 0x25062cb8a3a878f 0xae44b4c7ab0fc6 0xf1c3bc87ab0dbe 0x2aee273868c878f) (w 0x1bda586c73d18c5 0x226c3d54b9f8866 0xf461e884a2976b 0x16640bd80d70549)) (q (w 0x76c57685a10fd2 0x42c08782d70362 0x21c445885f50562 0x277c2c188411476) (w 0x97c39687e50f7e 0x1f8a251c19d0fde 0x19fc2518c318b2e 0x30ce12f81568947))) (q (q (w 0x24f42514c638fde 0x1de400f87f30f56 0x2a042b544a38f26 0x13b4650c4b1127b) (w 0x32c61e384a2995b 0x1fbc12f810310e1 0x1c0c6188cb38ef2 0x1e4c1e387ab1962)) (q (w 0x32d665387aa9963 0x2a0429384ad1575 0x9e42b480bf121e 0x14fc31683050cfe) (w 0x1f043f384a3196a 0x128e00f8cb10fe6 0x40c3d588d7129d 0x18b40f98998929f)))) (q (q (q (w 0x128c3818cb3129e 0x7c65882590fe6 0x128e3d58c310f26 0x96412f83c70fdd) (w 0xc5a1e3c7790f26 0xae462082171182 0x17ba460c7790dbe 0xae446089c700e6)) (q (w 0x1eac36f87791882 0x128e3c983c70946 0x1241e7838b0c29 0x109422780d301ae) (w 0x192c423888d0b8a 0xb6430085af0c82 0xd843f181130b2e 0x1f9c3f287bf088a))) (q (q (w 0xd8621587c10e5a 0x16622f7c1031299 0x4c406980d70086 0x77c2d0810313a6) (w 0x18042dc85af0246 0xc6c15b82b105b2 0x1cb43f287bf063a 0x40c21587ab0ef2)) (q (w 0xd8438185ef1862 0xf1c25187ab0ef2 0x10e00f87f30f26 0x17320efc25f10e1) (w 0xd86116823305fa 0xf1e021801f0fe6 0x10c00f83030fe5 0x17be49f87928947)))))))) (q (q (q (q (q (q (q (w 0x40c3f1858f0bb5 0xf1c25187030fe2 0x164c2f743c78f26 0xf1c28887ed0fc6) (w 0x7c3f983030e06 0x7c3f983610086 0x22c44c1401f8086 0xd8618085cc8087)) (q (w 0x166403e80d70265 0x27c42d7810b021e 0x28ec4208a9b0376 0x42c1588a3a8217) (w 0x43e11088a88217 0x23c458e84d712b9 0xf1e21885788377 0x11fc24183670379))) (q (q (w 0x9740538870837b 0xd32053c5830bea 0xd9e2868929073a 0xb620ddc45b0375) (w 0xa6c09944a38226 0x11fc29a8c848537 0x5dc2ba8579112a 0x13543f484d708a2)) (q (w 0x6c40d9876909a2 0x1cb43df89d71472 0x1fc43ae87790b12 0x160c2d888810c82) (w 0x22f44c5885b0d22 0x14d63f987e30b12 0xafe15f8171053d 0x14d63c9801f0a69)))) (q (q (q (w 0x14d43f581b71471 0x160c2d8801f0eba 0x1e4c3f987e30b12 0x16243c9877918c6) (w 0x328a29ac7f30fc6 0x17be3c987f30b12 0x4c244ac4d90a09 0x13f40de48c185aa)) (q (w 0xa2422c857508fe 0x169433085a10caa 0xa7c06b81a10b32 0x1efc10088c1054a) (w 0x6dc2aa872d0fca 0x22042d781b3036a 0x1a442c185f50bca 0x29c45e898b10b6))) (q (q (w 0x35e3f1858902ee 0x11fc241849d06a9 0x1954310895108b2 0x44c2d2859d05b2) (w 0x5dc05380d700fa 0x1f943df81bb0fd2 0x6c428987790e5a 0x6dc3f581b3036a)) (q (w 0x216c34885830b62 0x1f8c2c488bd1316 0x1e4c3f185ef0fe6 0x30ca06bc01f0eba) (w 0x14d406b87ef0b12 0x1e4c3f987790fc6 0x6ee069885681af 0x6d40ba817112a1))))) (q (q (q (q (w 0x90452141718366 0xd562188576837b 0x5ca24ec1b71441 0x9744a885a71776) (w 0x42e2cb810a82e7 0x42a12ec4e10a19 0x1f8c39687e50f7e 0x1272085c7790f56)) (q (w 0xe5c47787eb04b2 0x159c249847f08a2 0x22f44c581770a7e 0x2d643f645358ef2) (w 0x1d7408587928bdf 0xf4428f410b803e 0x116c1cb43d18a36 0x215e18189a88cc3))) (q (q (w 0x12542f748c185b6 0x80424082170926 0x2d622f7c0190042 0x743f68201042e) (w 0x11fc2418493092a 0xa8c648865708b2 0x6d40d981730bde 0x1f943df87eb1182)) (q (w 0x23020b9c1770e5a 0x17bc4a94483836e 0xa940da81b3056a 0x1efc16b82bf053e) (w 0x6ce0bb872d0fca 0x1fac0d9825f02e5 0x17942fa898b0906 0x160c45e80a71162)))) (q (q (q (w 0xd82053c17713be 0xde4214417385fa 0x23040d882d50ed2 0x190412c852d0772) (w 0x120c3f5845b1102 0x29c3f489df1162 0x215c43840a78b1e 0x260a053c58f014e)) (q (w 0x22c405387ef10ae 0x1d743bc879313be 0x163c08580d7003e 0x318a053c7e30fe2) (w 0x1fb42c987790a6a 0x12b42b341b38a22 0x5ce29f8173036b 0xd0c1a383dd14a5))) (q (q (w 0x6cc0b987e8857f 0x1d7406b87e30216 0x7e0538793003e 0x1fbc12f859302ad) (w 0x1fb43bc8793003e 0x42c06b80a70a22 0x1f4635401f8fc6 0x35e05f8278814f)) (q (w 0x42e21881130a71 0x165c0abc4310ab1 0x1fc43f987e302e7 0x44c461810a8367) (w 0xd8625885cc84f3 0xce619c86390825 0x7be0f181ef09a1 0x143428784f114f9)))))) (q (q (q (q (q (w 0x104e0db82d687bb 0x1732241c26d1431 0x2a3a278c2490486 0x14d616d82d7015a) (w 0x15662cb8a251445 0x176a2f7c0cb108d 0x1b404e45db8226 0xaa402c8b6c8c73)) (q (w 0x156232bc18d15fe 0x215e42d86910862 0x1fcc3f188c18b2e 0x15620d9c7ab0366) (w 0x27a249fc85b0d22 0xb624a6cabd051e 0x16ec2fc88471496 0x253e089831d0c0e))) (q (q (w 0x147a4a8c05916dd 0x85c420495388a6 0x2b3413a83c892bb 0x37445349998a4e) (w 0x165c10b85da938f 0x1f8c3ae87930d2e 0xe9c4bf45db8f56 0x243c1b88aa293af)) (q (w 0x7ac2e64a2190c2 0x58c241801e9473 0x117c2fb89708907 0x13840fb81670906) (w 0x2272241c5db0366 0x6cc2e685f78356 0x120c0d9825d03d6 0x17c0f281d28907)))) (q (q (q (w 0x9b452d41d3899a 0xb6c45684269487 0xc7430385f90c76 0x1f043f384451352) (w 0x1eac10b86770856 0x1e4c5bd825d09c2 0x6cc3d587e30b2e 0x19de254889c8bf3)) (q (w 0x120c2fc825d1472 0x5bc24044838366 0x1fb4110889a8bf3 0x120e2ed87ab0906) (w 0x317a456c1e511e1 0x14d418d4a3990b6 0x17340ce86970432 0x6dc00f82950fca))) (q (q (w 0x160c2d8885b0c0e 0x14d628987930b2e 0x223c529c0790d75 0x13bc28682170486) (w 0x223e3c985830bca 0x14d600f8a430a69 0x2e1426b89571081 0x223c29a87ef08a6)) (q (w 0x1e4c4ef86630fd2 0x1fb229ac7e30b2e 0x216c303853518ba 0x1fac3f185970d1a) (w 0x13141c684de8a6b 0x41c13244df970a 0x137a083c2d705b6 0x19a408385ff0cce))))) (q (q (q (q (w 0xc142d484510e06 0x1cb43f282811486 0x6dc2b7801f052a 0x309c2e685130f26) (w 0x1e4a083cbdb09f2 0x19fc16d82659352 0x160c2d889fb0f26 0x87410c810708c2)) (q (w 0x165c00f889b042e 0x1e4c3f581b70fc6 0x88434b41078a6a 0x14d61bc83aa89bf) (w 0x120c08384df0fd9 0x176c0d987e30f56 0x6ce1fd8860820f 0x120e25584170ad5))) (q (q (w 0x114c4ef86630989 0x176e0c08b968957 0xc2a334c6110639 0x7ac0d4467f818a) (w 0x8ac15d8784911f 0x193c30887190636 0x1a3c3de489b889e 0x2f04597850e9353)) (q (w 0x8440df82f11136 0x17ae2f582669487 0x6e4022810d00ee 0x126c15a8a5b854a) (w 0x1dcc62c80db0c06 0x17d443a87230f4e 0x290c32388cb0c9e 0x113c109816f05a6)))) (q (q (q (w 0x126c26d8a5a856b 0x20d43c480db0c06 0xad43ed874b0f76 0x21d42fa88cb11ba) (w 0x193c32386490c22 0x84c0b782d3089e 0x290e20f8b1e856b 0x17cc2d7865b0c06)) (q (w 0x1ef43c582bb18b2 0x10c441a4a5b8862 0x5bc15a8a5b14fb 0x9407b42b58426) (w 0x20b4115884094b7 0xbc45e98b9b0a1e 0x2e343dd8211037e 0x50c45b82b5080a))) (q (q (w 0x237451f889a856b 0x1dca44dc44f0c92 0x193c43a889b0936 0x252a44dc073089e) (w 0xaec24d8a8f8b76 0x22dc218889a9547 0xbc417a877e9137 0x1ef4551878a9577)) (q (w 0x226e03988b71136 0x191c551c431089d 0x1e2424d8b2f8b76 0x22dc44d8b6d906a) (w 0x28fc416489b80e6 0x2dbe21883b5147f 0xac415b822502b1 0x2dba112c31b063a))))))) (q (q (q (q (q (q (w 0x20d424d85bd11ba 0x1cc44d840511b6 0x285a15ac8b7056a 0x226e10f82bb00f2) (w 0x22dc34787bd0f16 0x285c03c8b6c942f 0x36c41d4a17916e 0x2dbe10f807916db)) (q (w 0x285c20288db0f76 0xad645b82b5008e 0x113a50bc3bf0a39 0x180c5c2cb1f083e) (w 0x183c2dd88cb0c96 0x1e2c15d831f0c0e 0x2eee10b868f0f7a 0x1eec41a84310e31))) (q (q (w 0x14825ddc2171776 0x187441c85a7021a 0x1d403b8431075e 0x1d2c3dd883516da) (w 0xff446d87db1026 0x85c5dd84050806 0x210215ac8b7056a 0x2db60238521843e)) (q (w 0x2eee004818b12a1 0x45c02c81811805 0x20645dd88bb0396 0x22dc34787bd16da) (w 0x30c645b895d124e 0x26a2619c0cb0371 0x45c6014c319862 0x254432981810396)))) (q (q (q (w 0x2e345b687dd1776 0x25743dd4b6d880a 0x10143dd8b6d18bf 0x50c15a89271862) (w 0x17b44a542b5916e 0x126c5dc8c5896db 0x318e202868e9863 0xad615a86cb0d92)) (q (w 0x852635c3b5105d 0x284c37c4c85811a 0x32ce20282bb1963 0x2a3c658895d1861) (w 0x22dc659840516da 0xb9c0f28312951f 0x85c287882e96db 0x158418f84930a06))) (q (q (w 0x16fc2dd86870c0e 0xaec06d8105025e 0x2a3c281c78b0e2a 0x20d2547c8b7080a) (w 0x261c51f4c319426 0x22410881cd104e 0x10fc3a285bd11ba 0x28fe41a81370e26)) (q (w 0x20b430484690d25 0x1f6c10b823d063a 0x28fc3c444698e96 0x22dc15a8137151e) (w 0xe4e1c988628d27 0xadc15884690d25 0x100c41a843f0f12 0x2a3c3898c3107fa))))) (q (q (q (q (w 0x11a645b82b5026e 0x272430385bb0e89 0x20d4389878908d2 0x11a615a8137151e) (w 0x1eec37e84051425 0x318c28146938f7a 0x3fc0534503880a 0x2a4443a849b0c06)) (q (w 0x174422782b10c9e 0x15e22e8c43f0ec2 0xac454886130722 0x2374303831d1392) (w 0xff43a285bd0b76 0x1e2421f85d10806 0x204c3a588350e26 0x11a402385030fb6))) (q (q (w 0xad409b88b70d26 0xaac172821088d3 0x4bc09880cb00e6 0x24ac38c42e581fa) (w 0x72c0408211042e 0x249c202868f1176 0x32c528450390fa 0x181c15582e70b76)) (q (w 0x85c117831d17ea 0x20410a82110302 0x140c40a86530396 0x140e49388b710fa) (w 0x5bc06581b10bc1 0x174615482ab05ce 0x101449588b71375 0x86426d82ce8ec3)))) (q (q (q (w 0x28ec3038691043a 0x22dc074885b1152 0x10fc2818047052a 0x4dc3b088350e26) (w 0xefc3808a56859f 0x11a4167869289b7 0xad615a8137116e 0x232c29583b9163d)) (q (w 0x1ce43ff86070a5e 0x25ea167c3370636 0xcde06d82cf04b2 0x84c234c21712c1) (w 0x1cc03c816f0cde 0x16ec2f6849b18b2 0x25ea281c31b0c0e 0x140c19b466f81b6))) (q (q (w 0x84a19bc8011006 0x238419b4503811a 0xcde3d688b70ef6 0x87c349c0791235) (w 0xaa447480cb02de 0x311c29e89270556 0x1c0617382f105ea 0x1c041398a6f0ffd)) (q (w 0x85c28687fc8e73 0x15d418e84d709fa 0x216c34886070f5a 0x1c0413987ff0a62) (w 0x156c40087ad0d7a 0x9cc3ff853110d2 0x20043d686bd0e02 0xe540f0869489fb)))))) (q (q (q (q (q (w 0x1d643488575063a 0xb2439c81e18c0e 0x216c3e187310fea 0x1c0413987ff0a62) (w 0x13f442d86070636 0xe563d686bd1002 0x87c28e86690cf5 0x1ffc3af8531077e)) (q (w 0xaac605887d04b2 0x45c08a873301be 0x1eb445b8337072a 0xad435e88031002) (w 0x110c4b543378286 0xffc20482670c3a 0x2db416785e90502 0x3fc5ff82590002))) (q (q (w 0xa84022801b01fa 0x237424d860318b2 0x181c30485bb0bda 0x1dec47080db1392) (w 0x1cc43fa88b705a6 0x1eb438288010f86 0x244c4f040ff9006 0x22dc15580cb059f)) (q (w 0x1ff445c855a872b 0x110426b849f03c2 0x15dc2ba82c9042e 0x1a444e48759063a) (w 0x14c442d86070d06 0x22dc1ca82730ffe 0x1c143e187310fea 0x1ffa0f0c8030f5a)))) (q (q (q (w 0x24ac4b582c98a72 0x32c09785bd11ba 0xe5607e88030556 0xcdc09b81e101fd) (w 0x1e1207fc2b51002 0x31c20f0c77f0962 0x16ec32385bd11ba 0xc9c19583f8856b)) (q (w 0xffe2d78a9a866f 0x5bc0fd8213008d 0x17aa0fdc21700e6 0x3fa204c14b015a) (w 0x2482221c8b710ae 0xd3c1d5449f81b6 0x113c1d9843c89fb 0xebc30982248ab7))) (q (q (w 0x1a3c303840307fa 0x233430145eb90b6 0x2ad41ab45ed81b6 0xeec1b18c808d2b) (w 0x181c58f83f7044a 0x36c2df85bb0c62 0x232c3258b848e73 0x28f411286070c1e)) (q (w 0x1ce424d860300ee 0x15ac2588c6a8e73 0xbd43a8873907f6 0x1d3c40b87df05e2) (w 0x110c3c581370d96 0x278239cc8b701fe 0x191c212844f07da 0x10c42de85bb11e6))))) (q (q (q (q (w 0x25341188bf48eb3 0xab41728aff0302 0x4bc03c80cb008e 0x9cc07e89230262) (w 0xb9407e875885cb 0xfec52d82ac85cb 0xb9400a868f01be 0xaaa172c927116e)) (q (w 0x494172874d8e9a 0x4dc45b80fd022e 0xb960458980824b 0x3bc15681a71801) (w 0x1d6649185690ace 0xc7430488dd06a9 0x6ac258820f0aa6 0xbd416f8bf5034e))) (q (q (w 0x1d6429786730ad6 0x248c09b827304d2 0x69c0068b348c13 0xbd407780df0ad6) (w 0xb9c15582a905e2 0x248c45b81250c12 0x49639c80ff124e 0x15aa304c3bf115d)) (q (w 0x1e441d4857834e 0x83c2a980cb008e 0x69c0d584b1055a 0x15ac17a82df17ea) (w 0x9cc13487590ce6 0x218e09b86cb1246 0xbd407788570ea1 0x218c15582a905e2)))) (q (q (q (w 0x3fc45b8739024a 0x13ae27584d0824b 0x1be239cc2b11521 0x9245c0485798d2) (w 0xa1c0d0839290c7 0xc7418d812303b2 0x3da090c3130242 0x8844174287806e)) (q (w 0x29241ee80470727 0x21a6189831d03d6 0x22be49588b7127d 0x1d0628e893b0e81) (w 0x301245cc1fb1435 0x2a042b448cb839a 0x24ee06d89e2919b 0x25ae0f981eb16f9))) (q (q (w 0x160c49088b91081 0x1c5445b893a9173 0x110e09284430f16 0x18fc2b4893515bd) (w 0xefc4ec842507f6 0xaac0778a9892f7 0x304251fc27316da 0xcfc1f481530066)) (q (w 0x296e493856908ba 0xaac14880ef0ad1 0x12c1014a6f96da 0x3f43044a8f82de) (w 0x2ad649582731066 0x113c1e684030241 0x181c32388691256 0x16ec148800f0b6e)))))))))) (q (w 0x4bc2b488bb0b7a 0x32c07780df05c6 0x249c49188b70556 0x1c543a788170fbe) (w 0x22dc55a88af01fa 0x121915e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,12483739734),(29,7822338328240803946633),(33,1878064270491967514),(35,1425454),(44,96768768655499),(46,111612913737874),(48,61057616845031901366419595),(63,163421989087055435124835434502),(82,309515236545801054768156917789),(83,14942159963120948363279),(88,116560246309013),(107,950361788171845811),(113,12215058583),(114,1026919683100868776),(127,76171477085576141542203479),(131,12886425686),(133,126039482614156025110732859),(135,68727060570159),(141,8523422688884007772335),(142,64080595611984007657504902),(144,2810232848157576933111693234294305669744615489),(146,5111642645618529158585177627877441),(162,80273610948643),(164,10994736881380184383498),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,576529479901126721),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(184,2028404386284037923464322595741730),(185,68727597703233),(190,4722911480552870125624),(191,74962256293718159898493070),(201,8523413684433464967302),(202,1035927981531660455),(203,1035923583082487942),(204,1035927981128999046),(205,1035927981531652230),(207,14905496164052754554914),(212,594269253716565678909459382412),(217,139104933011545),(218,136905574113449),(220,1540294300385599510),(221,14351864157160289263626),(222,132506923311277),(233,8707921672960638042283),(234,1053937981860438154),(235,1053944578930204810),(239,576523978181894170),(240,75264229273503114548084790),(247,129206173704365),(253,3288653839),(254,1360181098931675174),(274,1000352270530973311022670299153),(295,576527277119430704),(296,8855306445777454497936),(297,1080969475564880016),(298,136903694622889),(302,139104396075184),(305,14757656497436332810258),(306,102265051070491),(307,11289920815357093109778),(309,100617462005907),(316,126042102344548467646144571),(317,1089973376620331187),(318,1089971177462849682),(319,1089973376486105234),(323,7969754632302258978961),(326,1540294300385599558),(333,1288060833200660494),(346,10589552564993631461468),(351,5132066197314535769347329586012354),(356,1032495794685909495765816541210),(358,2028399433919380983149711151349784),(359,85770497687574),(370,96218677321867),(390,138551351525532),(391,1974445),(396,4722929496601989226552),(402,80273610948675),(411,188022327369750),(412,2434136767347830231678982132613144),(418,16711983256),(426,1711438235534524513),(427,1468229558448218118),(428,517962341497905166),(429,111064164450439),(431,8966176081197418266670),(432,9187564044322738634838),(435,72846193342493848220745904),(439,9150666051479267508390),(447,32040223946946570214768650),(451,128656552321162),(457,9298239945234266333231),(458,623977094723822564837113667680),(459,9335174031210683580598),(481,1540294300318351379),(483,1711438235534458977),(484,14228807826),(485,16242073746),(488,921139219441970303187357696050),(490,386577386038335464568851308335995237408794),(492,106114684526737),(494,75264524628591470422917293),(499,133605831123122),(511,19261038657),(516,282270278373146871828672757766),(518,12618117945200002408470),(521,1414189110826254383),(526,4722911480553876947000),(538,129758144340138),(541,133605830836370),(542,123315045737123898500644930),(545,5111642645619303939850671938527297),(546,9335079443521531822237),(554,194620672491619),(555,12282282035),(556,194621209395299),(558,9298262511619103187123),(559,16242229475),(560,16242262243),(563,132506923409578),(564,97315369525304),(572,70377133318200),(577,136904701452441),(580,1040456322049695886),(587,139104932790453),(589,157236001693710),(590,576519580135342127),(591,70374583099406),(592,131953610326070),(593,21072666674),(595,1396207697397170198),(597,4722884455657577725994),(603,1080992019110232232),(604,5111781311226231937892171847663784),(605,1117024664621220008),(611,2941056),(617,129207784546474),(621,576529479498391581),(622,8892366571509669814442),(623,62128917061679),(628,1139539913509134509),(629,1058458625931321514),(632,1085466478122246230),(633,9335151511563212128460),(634,1135037413930541228),(635,1135039063399170220),(637,70374918864925),(638,13557153863),(640,265735469504053262),(641,96768768655495),(648,139104932995265),(656,70373106638865),(666,13288718411),(668,126039482614156025110691866),(669,7627107077052457967525339046019156),(670,100616656593031),(674,75264524642054434038972481),(676,19194306582),(680,1135043461982617780),(681,1080959577744744497),(684,14020646961052461531201),(685,8276094666767776804783863443767313),(690,16711983320),(705,3539072),(716,14351864145614343323654),(717,1121528813870129327),(718,14499438098204019736582),(719,837768498281513018),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,14942159955973048975366),(723,15089733908562725388294),(724,15089887040847405711394),(725,3449143),(726,3481969),(727,3514655),(728,3547451),(729,38690238436167346920636466),(730,9298276039463032750258),(731,3416349),(732,3514653),(733,3383583),(737,8590147598),(738,190221686227003),(739,134156727894237),(740,65288709594695068021751942),(741,70372703944730),(742,98967590600790),(743,3187015),(744,6899906540166051127310),(745,106114684526745),(746,1950089428668301334),(747,3186987),(748,96768768655375),(749,8929061901823508865193),(750,287236849347309189185243791398),(751,1400645325454360590),(752,211692274780913678),(754,3547439),(755,69955552220664109067963232467118645286),(757,21270183481376437943496358246895337489),(758,391843957598208026),(759,19194372155),(760,1040432130981970062),(762,3547447),(763,1139543212647915689),(764,1612380482799722566),(765,2176941006520437751822),(769,157236001693722),(770,80273610948709),(772,576523980396748826),(776,3547457),(777,14942313105852063088706),(778,2028448957264014187361744988487686),(779,14647165200672710262850),(780,3285347),(781,139104060383445),(782,15052993570294320398402),(783,1035908187906162790),(785,8670987639222433071242),(786,9187564044322335940742),(787,32039338462675541940060166),(789,9335174030110165246157),(790,1139547611231781084),(792,3449175),(794,1121530463808970968),(796,6494033124652764766350),(797,3383643),(798,13761568335255637671942),(800,3514715),(802,1089951383434608754),(805,3514721),(806,1080944184179867760),(808,702641815480746012),(809,1116972981198831736),(811,1040438178832842927),(812,138555110088899),(813,3514711),(816,9335174031210683621558),(817,3416427),(818,287236849716500806075570077743),(819,3481963),(820,238052857880624),(821,1053922586415644778),(823,4722758331775112896562),(824,2974011),(825,1135041812513890484),(826,79171280035855),(827,1139543212648358057),(831,76169411023210041702555797),(832,9664602198),(834,70377133670492),(835,3449209),(836,1135044011537268916),(838,15705358563),(839,8389402712),(841,216198623187353617),(842,252569994259103259350857695238),(843,6510092336),(844,16712106073),(845,16712007861),(846,12282380423),(847,1116976279062323292),(848,3473536),(849,1630397080600928354),(850,157783878418458),(854,172627285393437),(855,119305602343004),(860,4611978784841981575194),(872,684627416971264024),(873,8633913992245169733770),(890,157236001726489),(891,1558296054108479517),(896,3793263735740232762587353841147921),(907,116009685147786),(908,436899747295928368),(910,819735405792378934),(912,837749804301860922),(914,864771402066083904),(915,134156727894228),(916,68727597858924),(917,70377133736028),(919,14315123807345938333762),(921,80273610948704),(923,73450877635731550503288979),(924,1000285777286411092848720338978),(926,2629760),(928,38690238436167345846763570),(930,157236001693725),(932,123615875086320927223398406),(934,100617260367898),(936,1135006073687965820),(937,139104932831445),(938,842273192386732086),(940,616567890939022409995698544793),(941,1062978718233125003),(944,9298023790048097083479),(946,9150404751430072582169),(947,1058448728716075162),(948,1094503917571096746),(950,132506923163821),(959,819754099772031030),(996,14564352151),(1051,783705507583754289),(1052,247614305056154502556540813318),(1053,576496489652731918),(1054,2941231),(1055,1117019159009239136),(1056,8590467120),(1057,157788509052976),(1058,576496489652764694),(1059,19193618454),(1060,1288165845353037846),(1061,4722659247634904170513),(1062,36574175471422335386845231),(1063,11843386222602074521656),(1064,38690090862208707044245552),(1065,12483035163),(1066,1094503917571219657),(1067,6715317474746729463834),(1068,2892063),(1069,3383424),(1070,576527280542253112),(1071,2891904),(1072,139104933011672),(1073,136905372278929),(1074,3481959),(1075,4722884455657577693222),(1077,544999334170386520),(1078,15200693644017212915768),(1079,15839617219),(1080,70372704010266),(1081,584376615431939790232647909516),(1082,3547423),(1083,1058448728514674830),(1084,11142297321521979711530),(1085,133603213631638),(1086,100617059246215),(1087,1080949679992873053),(1088,3506304),(1089,2351232),(1090,265738769448386577),(1091,157236001726519),(1092,100617260572819),(1093,12282380311),(1094,19193618446),(1095,594269253827255150550971433100),(1096,8965991420966902775942),(1097,14020102025499160444981),(1098,111225898334040836727963696),(1099,20334198798),(1100,1040455770549117094),(1101,38690090731582876702597137),(1102,139104396075240),(1103,1139547611231568050),(1104,1139543212648317130),(1105,86319984803898),(1106,3121505),(1107,80273610948694),(1108,8389140528),(1109,132504104542368),(1110,1094504467595583661),(1111,76171513979047244114698305),(1112,3416379),(1113,2580767),(1114,105565599572026),(1115,16913006721),(1116,576496490122723350),(1117,1134987379708313724),(1118,3440768),(1119,3481903),(1120,136897587060801),(1121,172635338530842),(1122,16980418780),(1123,2810143),(1124,396364600662245398),(1125,8670811983992216232071),(1126,9187577552374452469913),(1127,100065961238662),(1128,16711876725),(1129,576486593645559822),(1130,4722830383871055749134),(1131,1116998272918667321),(1132,1040432131183337622),(1133,136351656386614),(1134,3416445),(1135,1121529912374952103),(1136,1116998272918749241),(1137,11548112178695171801122),(1138,869292040633401390),(1139,842269348726947979),(1140,6899852479376994861102),(1141,1058448728581857446),(1142,1062978718233223343),(1143,1139547611231699122),(1144,1094504467595583658),(1145,3416411),(1146,9298280537558256320614),(1147,1558308699163516954),(1148,9298028305192797995054),(1149,1121524407836917846),(1150,16644055165),(1151,16644964481),(1152,16644571265),(1153,136351656714294),(1154,126457260597382),(1155,12282405030),(1156,396364600662237198),(1157,188574364868664),(1158,15503745190),(1159,139104933011688),(1160,1053905541636317280),(1161,10469769243),(1162,136354877939814),(1163,297140974714950986839901093940),(1164,102816149790859),(1165,216198623187353614),(1166,132502963691687),(1167,869295345141883022),(1168,8590114830),(1169,2040037),(1170,16644874457),(1171,102816619372691),(1172,132505715417264),(1173,16912711773),(1174,15772237997),(1175,113650834045416353091297305),(1176,1414189110826229786),(1177,11806492703664302841873),(1178,3449203),(1179,3039547),(1180,1418697662014439474),(1181,70374583099421),(1182,9187523509178924023961),(1183,9187055078185647177793),(1184,6510092344),(1185,563013731270271032),(1186,131951059804246),(1187,1135037413930401964),(1188,1049465169229701263),(1189,226507985788984),(1190,623997044361407791260415451303),(1191,824229104915537968),(1192,873798944836411558),(1193,13651108587333000773682),(1194,3416435),(1195,16175169585),(1196,54407565543407564495143048),(1197,977373487780929670),(1198,11879317569),(1199,4243016879570600378390),(1200,70373106712624),(1201,1116976274834137143),(1202,138550948733084),(1203,9150422825756194070571),(1204,12885606456),(1205,136905372786861),(1206,6272586602632224104499),(1207,11806492734451232464944),(1208,1139543212648317098),(1209,1080916691489529873),(1210,1139544862318485724),(1211,13651108582383788974135),(1212,79172421296214),(1213,616532829433535081733780029466),(1214,139104060407989),(1215,11745468558),(1216,96218677321870),(1217,1414193508872806426),(1218,1090003058870198289),(1219,1711436585461702748),(1220,12282150963),(1221,3449191),(1222,1026942225639629000),(1223,70125667395848190443806784),(1224,8855301946026721869968),(1225,9150670557827942875336),(1226,8412692695292619317442),(1227,7084387452663326171179),(1228,9003105606939090280627),(1229,113643749955257344492765209),(1230,1139544311555645621),(1231,1094477526070509718),(1232,16712106089),(1233,1094477526070542490),(1234,12953428128),(1235,14563647585),(1236,1135012665723912256),(1237,436884901674221593),(1238,819750799357165583),(1239,1292603468309823576),(1240,4722803382616940822550),(1241,157236001456153),(1242,1094498968359362743),(1243,100617461874835),(1244,2842911),(1245,70375254491224),(1246,8670996651920387014850),(1247,68725986967626),(1248,157783878352922),(1249,391845605993037849),(1250,391845605993062425),(1251,6752197464743073595478),(1252,175930249584696),(1253,190221015138363),(1254,1085497268139204777),(1255,136905372786864),(1256,29058318350),(1257,157234122432534),(1258,121504625598552),(1259,13624533165),(1260,4722803382616941281306),(1261,1099011914909311159),(1262,136905372827879),(1263,3408000),(1264,8590147606),(1265,8590172182),(1266,252231819058167830),(1267,3121280),(1268,623997044361407791260415459495),(1269,13557612559),(1270,111063963148427),(1271,8486412110995305644166),(1272,117269494144196338226946082),(1273,106114214731921),(1274,70375254458397),(1275,396364600662482970),(1276,8966176068551893532811),(1277,1085494518957400233),(1278,576509136654090295),(1279,70377133736044),(1280,9597616150),(1281,576493191252230170),(1282,157236001480729),(1283,8590417942),(1284,70374583132215),(1285,576491542320398358),(1286,1715941833282650200),(1287,127008760971399),(1288,576529479565672540),(1289,576529478290440221),(1290,9187577554025263325362),(1291,1666395641519726642),(1292,1035928531555958952),(1293,1950088878576943126),(1294,12618694475781025562646),(1295,1103452285839442012),(1296,9335174031211019157681),(1297,1121530456224571484),(1298,1711502557166149724),(1299,1914089222441812010),(1300,2515308503280075497729613917339700),(1301,1121529911972389045),(1302,14161469587),(1303,1540340484101824594),(1304,136904701575337),(1305,16712007797),(1306,1121523315976364201),(1307,1121529913046130869),(1308,70376328011823),(1309,8590467128),(1310,1823994135250690054),(1311,41875732788913053694348331886098727065),(1312,940939013525417482116043071517),(1313,12617991829567029305371),(1314,129207784521837),(1315,12618009843415447429145),(1316,7158129430352400441490),(1317,12281339927),(1318,188574834630712),(1319,252561531298705554139634548742),(1320,19194404886),(1321,79170608947215),(1322,1085496718383251629),(1323,190223900885021),(1324,132506721984657),(1325,5111783779548679231942298262708362),(1326,127005875314838),(1327,132504104468625),(1328,132504104444049),(1329,19194372122),(1330,4722929496601251250264),(1331,76473192009122789901680778),(1332,12987084357369814777885),(1333,8929066404872709161106),(1334,76473450479740094625972418),(1335,41875732662641658382368554972106408089),(1336,133603213631654),(1337,2434178864865468816020628893401122),(1338,1139547611097555175),(1339,8560329705972183711912),(1340,132506923630797),(1341,132506923581645),(1342,1135043453593067613),(1343,136904701657289),(1344,9187505488733100589209),(1345,136905372664009),(1346,139104932921525),(1347,576524531696156754),(1348,4722888963655520280658),(1349,842273746773524627),(1350,136905372663977),(1351,11142585547498675355659),(1352,122105197422654854925770786),(1353,1049465722005545110),(1354,102816485294234),(1355,3039360),(1356,136905506881717),(1357,28723388481),(1358,157233853972505),(1359,1121529911972421813),(1360,8966153550553756844200),(1361,1585337445967994968),(1362,626472924403071551763662782617),(1363,136903694917813),(1364,127558852468871),(1365,76473745672681269380055234),(1366,14020647011082321240156),(1367,132506990256273),(1368,132506923147409),(1369,103375185313602399407587400),(1371,1974501),(1372,121509726724252),(1373,842273197151985718),(1374,1121530463741853863),(1375,136905372786904),(1376,16644776141),(1377,102266796662930),(1378,1085497268072095913),(1379,1094477525197996179),(1380,76473745596113478644990146),(1381,1121466684348833884),(1382,133605831155925),(1383,4192714342501109059612010883309064809450373186),(1384,792729753027223687),(1385,8707921672960638042284),(1386,1094503917571219669),(1387,1085463729074946190),(1388,56826565873199333472240387547522990146),(1389,14564352146),(1390,4243192538101029683222),(1392,8486322025257252274310),(1393,32039338462675541940101126),(1394,1044962122311000233),(1395,1049465169229701254),(1396,819735406262214710),(1397,1121529913046163637),(1398,1040428282691272873),(1399,869297544634892342),(1400,16913465473),(1401,19193372686),(1402,1950150451093954574),(1403,132506990272685),(1404,1135012671227568284),(1405,873796744135131270),(1406,8966135548799832473746),(1407,127005875363990),(1408,7158124910807975280774),(1409,1053944573828915243),(1410,6862837375892594237487),(1411,13651113095329600725047),(1412,1876088),(1413,1878064824006098994),(1414,70373106704409),(1415,1135039063265132714),(1416,12281339943),(1417,15975704559003095130154),(1418,1035927976296177703),(1419,1098993769745629280),(1420,13651113095330943262770),(1421,136905372827849),(1422,136905574211810),(1423,1540279456911474743),(1424,7563957791726800871560),(1425,1085496717980573866),(1426,131951865233435),(1427,8929021365024385925136),(1428,8929251051358054056050),(1429,8412584591307564245134),(1430,564559297937638673671957897362),(1431,1292603470188912728),(1432,8412526042313250930856),(1433,38689869415704834083577882),(1435,864790096045736000),(1436,105562780868672),(1437,824256599484997767),(1438,102816283992218),(1439,8523143442064859005063),(1440,1094503917571063974),(1441,1094503917638443174),(1442,127008760971335),(1443,8338793110309358428224),(1444,139104597278893),(1445,6862977020473640075402),(1446,139104395583661),(1447,1139539913509036205),(1448,138548934877277),(1449,837748703112208442),(1450,1080966174814773306),(1451,102265051127866),(1452,1139543212648366256),(1453,1135007168165814326),(1454,1090003060883603553),(1455,9298248963432396005392),(1456,8486321992267675230262),(1457,684626315781611544),(1458,8412584595155519340691),(1459,8412584595155854942355),(1460,1058470170803527855),(1461,96768768532615),(1462,76169411027718040785748122),(1463,4722758331775045722129),(1464,1085496717980590253),(1465,616555801939071663091001532552),(1466,130303873360038),(1467,70729023428980979902275750),(1468,111225898316026438285582384),(1469,1139543212648267957),(1470,1121528814205984944),(1471,1896078671618916402),(1472,136905372336297),(1473,132506721837225),(1475,1121523315976298665),(1476,653100020690649137),(1477,16174678189),(1478,15368659031),(1479,16644243545),(1480,134702456807590),(1481,106114617516192),(1482,1089954680358510679),(1483,1089973376687440038),(1484,9150449805020680085568),(1485,128104850071694),(1486,15570501721),(1487,1558298802887548957),(1488,918845935957803149),(1489,75264672202539662455619765),(1490,8590172174),(1491,869294794446397585),(1492,16617053857906804222925970537476907014),(1493,14564303000),(1494,1085496714558021774),(1495,1441218407722131481),(1496,13208386729564038815782),(1497,8892199941072236175528),(1498,12885606448),(1499,9187577558970112794791),(1500,96768767614991),(1501,100617126535303),(1502,12282405014),(1503,599232499111751435999570624679),(1504,16175112368),(1505,12282093703),(1506,9187577558970112794774),(1507,7158129430351393734795),(1508,2089335803481178208168573667459078),(1509,1121523862846480534),(1510,133602945179814),(1511,9298240006267967209642),(1512,4624869764775942602002249773301894),(1513,9150611980242568675448),(1514,1116991675178483832),(1515,1540364119910842390),(1516,1135040155125456982),(1517,139104395591853),(1518,85772310077578),(1519,1049431082355728518),(1520,1067447680156934282),(1521,792729751416569992),(1522,8412584595155787833512),(1523,132502896615595),(1524,623996742166819330510256767145),(1525,1666395641519816791),(1526,8966153550553756868782),(1527,1135043461781430389),(1528,76171477310752275358351477),(1529,124806650757288),(1530,8412557571359201657000),(1531,564559297457987292910505246854),(1532,9298249016208954138736),(1533,1540294300385599513),(1534,1094498966211616915),(1537,68915671624569631903293594),(1539,842270998262898835),(1540,102816619511955),(1541,133603213631623),(1542,8412557571358731862166),(1543,8412557571358731853959),(1545,842270998598623371),(1546,824254950485901447),(1547,96218878623883),(1548,127005875388591),(1549,8523422685585472848022),(1550,68727597850716),(1551,8965919330933647573018),(1552,132506721984681),(1553,38690238458685344319242328),(1554,9298280542513910939817),(1555,132506654736553),(1556,132506654875817),(1557,8671010152272834715817),(1558,576527279267217495),(1559,9298280542513239851177),(1561,1540314093406847063),(1562,810742502202212376),(1563,1053941280395296874),(1564,100617059377302),(1565,68915929865476964667949194),(1566,75264524642109965081100456),(1567,16711065705),(1568,12215058455),(1569,1089954680828477532),(1570,8412526040113757782109),(1571,98967590600800),(1572,102265050841115),(1573,102264782405655),(1574,1035926881885814886),(1575,3800277003555106373646),(1576,569508638730345755353794609199),(1577,481917598943272977),(1578,13087752347),(1579,869283249036902428),(1580,1396163716999208998),(1581,1288061932712206361),(1582,1441222257086570543),(1583,1116998272583467128),(1584,10589512032595038707759),(1585,68727597703255),(1586,8412557571358731714695),(1587,134703060787329),(1589,1135039055814991889),(1590,616566986015761329823841534105),(1591,16711065689),(1593,1121466684348743709),(1594,109412398870107956040917039),(1595,1099011913835569335),(1596,1067448230181216398),(1597,792729753027199111),(1598,157233317101585),(1599,157234122579985),(1601,19940793260981850140194676532354359330),(1602,96218677297287),(1603,810745251450986582),(1604,1085466478122491990),(1605,127005875183751),(1606,837770148085809267),(1607,96723216019022086517997633),(1608,123617129618052973334986786),(1609,6899789433930282745942),(1610,13208337187768711438383),(1611,1139513521606033494),(1612,139100771647574),(1613,7969817686545534189703),(1614,96768768688267),(1615,940892767427330710431396012118),(1616,75264524628587072376348825),(1617,8590417962),(1618,136905574195431),(1619,9150449851752541503553),(1620,9187573052624927580329),(1621,10134487054),(1622,626472924403071551762119073945),(1623,15680817926927519858730),(1626,1116998272919011414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c541e6c10512f5 0x22dc495874f84b2 0x48451f883314de 0x3fc0928443115e) (w 0x49603c89208243 0xfec2bb88a50ab5 0x159c2b585a70a5e 0x1dc3ab8b9b021a)) (q (w 0x180c039807900ea 0x1c8c3d782b5093e 0x2cdc21887730f4e 0x1ef435a82f105ea) (w 0x1d12221c137116e 0x1ef437e843f056a 0x3fc45b87730886 0x14bc3a044438242))) (q (q (w 0x9cc3dc83bf0eb2 0x2cda2adc7bd04b2 0x15a40d3829105ea 0xaac15480ef0ad6) (w 0x1ef4218855a8e83 0x3fc45b81430e82 0x1ee22adc1210886 0x10fc12c8273079a)) (q (w 0x1d063de81370dfa 0x32c07e82b5025d 0x10fc3a082ab14de 0x156c3de81370dfa) (w 0x3fc45b81210886 0x110e06d81248243 0x14722adc9dd0ff1 0x196c49a83f518de)))) (q (q (q (w 0xefc3a0c881117a 0x4342d282248fbf 0x2784303807500ee 0x1cc43fa885b1242) (w 0x1eb445b80db0f86 0x89609086bd0ef6 0xb3a253c259094d 0xefc3ff42cf81b6)) (q (w 0x16f4479853914ae 0x22e606d88b890d3 0x24ac48988690e89 0x9644bdc7051006) (w 0x1dec11281371172 0x89609087ad116e 0xaac08b80df0e65 0x2542380c9270e02))) (q (q (w 0x1d640c0867304aa 0x1ccc47481171806 0x9a4290804710fa 0x1eb445b870104e6) (w 0x249c09087c50fee 0x1af40a1822501fe 0x136c3ff42558242 0x15da26dc80304e6)) (q (w 0x16f429788dd1256 0x3bc07e812f0ad2 0x136c1558a6f0196 0x200c09b8705116e) (w 0x89407f812104aa 0x1c5449d878a81ff 0x48609c892b1596 0x89665285230919))))) (q (q (q (q (w 0x956417882111ea 0x23e4380c2df041d 0x20cc12a81770ede 0x109415283bf02de) (w 0x16f42df88f30b56 0x96449581050e8a 0x164c3c580db0e2a 0x48609c81210b12)) (q (w 0x295c13783bf1061 0x10145c6871317a6 0x16ec4798647089e 0x1e435442558b7a) (w 0x220c3acc7450936 0x2bca45ccaf10edf 0x1be44d6844f10b2 0x11c45c893b91b6))) (q (q (w 0x1c0245cc92b15e2 0x16ac11982a502de 0x36c12c85bf04aa 0x30b4389425585d6) (w 0x101422747018e8a 0x9543238835147f 0x24ac57887010b76 0x236c4dd42558272)) (q (w 0x24ac45c8255156b 0x484578813d0272 0x9563b780468243 0x95437c89ad1749) (w 0x2e041da870e84ab 0x1d14354832117ca 0x2c2409e81391106 0x12c45f2476f8aaa)))) (q (q (q (w 0x2bba47cc8f90a1e 0x15ac57980731736 0x1be43c589a71106 0x4f412a81390ede) (w 0x1abc2b542558272 0x1dbe1238b808d5f 0x20cc2968a9f17e6 0x41421283b9077e)) (q (w 0x23cc38a82eb1256 0x1b2c03c849b0b7a 0x23e40234acb905e 0x164c3c5882f1596) (w 0x4f409c82550b12 0x48609085551612 0x1c0212ac3750079 0x24ac5788ab51106))) (q (q (w 0x2fd2090c1390242 0x20aa380c2eb0962 0x1b1a47cc70f079a 0x23e255ac6a9079a) (w 0x248c2b58701076a 0x2b2e13982590b12 0x159c0d382eb17e9 0x2b2c0778673055a)) (q (w 0x9641398269156a 0x1624491813d0272 0x2b2e148800c956b 0x2b2c0a782e902d9) (w 0x37c2b58569034e 0xaac15482eb01de 0x147256fc923124e 0x20bc49a87011466)))))) (q (q (q (q (q (w 0xf3421285930c7e 0x20cc38a83bf020a 0x2b7c12c8273156a 0x48449181391256) (w 0x1d43a4470181fe 0x21d4098812f0032 0x4141df8a570c86 0x1d2c38988310c3a)) (q (w 0x10141fe87db1026 0x1d622783af0766 0xbac48f8b2b1661 0x1d260398079008e) (w 0x1d6139885f00e9 0x1014519c1051665 0x2ad636486a90d8e 0x9cc578892b00ea))) (q (q (w 0x1c544958a3280eb 0x1d441a84051066 0x1c4a03acaf104e6 0x2fca519c40513c6) (w 0x10ec0a789f917d2 0x2ad256fc2a90cb2 0x15dc56f8bef0e92 0x4cc09780fd05d2)) (q (w 0x193c324887511ba 0x32c1758a33089e 0x2bc44958a338556 0x4144d84ab580ea) (w 0x1c5441a84051363 0x32c06f892b156a 0x1c0457880750556 0x484493813d0272)))) (q (q (q (w 0x1294112412181fe 0x1c06167877a844b 0x311a55ac4ad188d 0x1ff43b78b3385d2) (w 0xbac380858711fa 0x3fc09c81211006 0x1fdc3a48ba491fb 0x1dbc5fa4b3584d2)) (q (w 0x2cd42c387fd05d6 0x16f259ac8030fee 0x2c2e57983bf1616 0x1d2459a88010a62) (w 0x200c13482590fee 0x2b2a59ac2730ffe 0x2e162b58569034e 0x1d2417385d111d1))) (q (q (w 0x37c17487f7072a 0x2bc440089270556 0x3bc06f8733170a 0x2cd415582a905d6) (w 0x1c1435e88fd124e 0x4e409e81210fee 0x12b424740ff81fe 0xe562c387fc8243)) (q (w 0xf843a4c3710835 0x1caa1f0c5690ace 0x23a6297872b8862 0x23f60df822f0421) (w 0x1b5259ac06f0699 0x14723b2c9630eca 0x71c5914963952e 0x8d40c082129647))))) (q (q (q (q (w 0x5b40068c3a970b 0x2c405b80f697a7 0x15a4430854b04fa 0x3925f4c497006e) (w 0x50c5f48bff85ee 0x159407f849705f2 0x27d437c4c0187f6 0x304629f8726980b)) (q (w 0x159424b8be901c9 0x2a04273843497d3 0x1c9c25683350d1a 0x248c20a853f121e) (w 0x30b6110882a886b 0x1d5438880db0fbd 0x39421a89bb0866 0xbcc16f8be91246))) (q (q (w 0x3fc17c814305ee 0x26ba3efcc0104b2 0x1bf44d7c7450866 0x1af2600c77305f2) (w 0x30c63bd81370886 0x28c0ac80a71615 0x9f40ec852f0ffe 0x125c5f4856910c2)) (q (w 0x1f0c39887f504b2 0xbdc55a40a38e0a 0xfec5eb826f121e 0xa940bb87f90146) (w 0xac415b85ab0c62 0x244c3a285ed0b7e 0x36c61881430e0a 0x9643ef87ad0ef6)))) (q (q (q (w 0x109213ec0ff008e 0x4623efc64107da 0x1e1255ac011001a 0x21044f0822101b6) (w 0x11c07e8ab510c6 0x2c2e17b8565092e 0x26f626683311379 0x2c07380c901ed)) (q (w 0x12d44de81d50006 0x15ac2a5857b08be 0x2f4c01b85691462 0xbdc4308b0b05ce) (w 0x2fa61fd8565092e 0x218447988f70f71 0x1d1421981050b7a 0xfec5f487730dfa))) (q (q (w 0x231c0dc48f78e02 0x17c029887297d3 0x12d44de81d5001e 0x152c2be857b08be) (w 0x2f4c2b48a310ad6 0x21842b28b0b05ce 0x1c62029c2f305ee 0x14c60041d58442)) (q (w 0xbe40a188f70e02 0xc72029c0ff04fa 0x18c430381b9185a 0x36c30185bf0b76) (w 0x1e143aa81d48afb 0x2ad443184350afa 0xbcc17b82e701fa 0x126c3c241d59246))))))) (q (q (q (q (q (q (w 0x1c64327822110ea 0x27bc2158073089e 0x1427383810c5a 0x12b456d8a810d1a) (w 0x23bc487852b066a 0x218c49184170a7e 0x21ce51c870e8eab 0x1c642be82210f09)) (q (w 0x1d544398433020a 0x11c0ea8bd310c6 0x300449182f305ee 0x1d144318c6083ab) (w 0x1eb43bd8705188e 0xbdc179805303aa 0xbe40a188f7008e 0x258a029c0ff04fa))) (q (q (w 0x148435e41d5877e 0x1b122bec7ad04fb 0xbe407f475580f2 0x23de1218bda90e7) (w 0x1bf43dc84330799 0x1c3c21988f8879b 0x9cc12c80471472 0x9cc12c83cd11ee)) (q (w 0x278451c8b2491f3 0x32c1398259079a 0x23e45fa8863050e 0x152c0588923008e) (w 0x1ffa143c3fb0ad2 0x15a4297828703aa 0xf36139825907f6 0x10cc4aa8a170e21)))) (q (q (q (w 0x96447cc9bb13be 0x285e2b4852f04e6 0x218c55e852f11f1 0x9644918bf51836) (w 0x3bc17b82ad04e6 0x258a47cc0ff142e 0x1ffc12c85690a5e 0xe0c4f74a1784e6)) (q (w 0x1f1460d8c0f0e66 0x105c54082f7055a 0x1cc09780cb142e 0xefc2c18ba510ea) (w 0x1f1438287ff1226 0x248c07f83cd11f2 0x9cc4398143124e 0xbdc00643cd80a6))) (q (q (w 0x299c0e3816c91f3 0x23e408c814f05ce 0x3bc24b856b034e 0xf3415582a90d3a) (w 0x14c491892710e6 0x8943d9405381fe 0xefc0b781770f72 0x23cc2d58425054a)) (q (w 0x36c3a285bd0b7e 0x2fd21e6c10504b2 0xf343b98a1791ee 0x1bf43db843310c6) (w 0x299e2cb85930f62 0x5dc5eb82250ff1 0x28c15283fb02de 0xadc15885ab0c62))))) (q (q (q (q (w 0x36c3a285ed0b7e 0x244c38282590ef6 0x16543fe8863142e 0x50c53387f70f5a) (w 0x1ee2051c0ff10e6 0x8961dc83bf113e 0x1d14097888b0ee5 0x894212864310ea)) (q (w 0x165c37e8433020a 0xbdc1798c4690e7 0x16543fe886314cf 0xbe40a188730f5a) (w 0x11c07f80530146 0x28e10f869680a7 0x2c2e09b86bb008e 0x1c0c3f1859718e5))) (q (q (w 0x1ec0dd872e974b 0x109c57983cf0716 0x23cc1b48875084a 0x27844ef85831376) (w 0x1efc600c1050866 0x1f8c616c72d0fca 0x30c62cb87790e06 0x1f45d44c3b8fc6)) (q (w 0x2bcc1e283cf0716 0xda443a8425084e 0x277c2c189bb11e6 0x1fbc5d4c1050866) (w 0x2c2c3818c3b04e6 0x1cb43f287bf008e 0x14c3f187ab0b2e 0x1fb42a287e89617)))) (q (q (q (w 0x87c03c83b511aa 0x10c42cb81370d76 0x15163d587e3174a 0xbd409780fd14dd) (w 0xa440d385cd056a 0x32c07785690ad6 0x15143bc82ab0552 0x165c02387f30862)) (q (w 0x2c2c02987e30f56 0x1de461680468a8b 0x1f8c17c88d58e06 0x15ac0d388f894df) (w 0x1a7407788a7092e 0x29bc49382ab0552 0x1eac2cb8b0b0a8a 0x14e02987e70fc6))) (q (q (w 0x1b222a2c2bb0cdd 0x282c49082bb00f2 0x1484358466f81b6 0x96448080470cde) (w 0xebc1d986948cdf 0xfdc0ba81770776 0x16ac31882a507ea 0x1e406d849b0b7e)) (q (w 0x1eec35a8773080a 0x11c33787af0f4e 0x5d6029813704b2 0x282c08282bb0e25) (w 0xebe12c80db13c2 0xece121824901c9 0x24041d788db1809 0x19be20289ae875f)))))) (q (q (q (q (q (w 0x1a563dd86fd0ee6 0x14c0ba8901075e 0xebe1c284d082eb 0x2fcc1c2853d02a5) (w 0x29be26784d1066a 0x1d2c3898ba91061 0x2ea2585c7db1026 0x1c3440387cf0e7e)) (q (w 0x88438747cf904a 0x13844dd88410866 0x201e1398b0b080a 0x147c1b1845315b1) (w 0x1c1c38883bf051a 0x10cc217842d0dfe 0x22f44dd865b126a 0x29ba3e7c7cf1102))) (q (q (w 0x1f3c17b880705be 0x3fc0238b0b080a 0x9cc134827104b2 0x1bf45d487b8904b) (w 0x20943d787230f4e 0x5d413982f9008e 0x5d6029890101fe 0x209612781fb1241)) (q (w 0x1d2c3c48c010e25 0x29be02387db1026 0x101460282bb1475 0xbe434a8a6f94de) (w 0x1a5607f80531202 0xeba56cc1a70551 0x222c0dc43af83a2 0x22043ef89e0974b)))) (q (q (q (w 0x301621987df9376 0x31863898c3b820a 0x26c2634c1050fbd 0x107c1fa49b18866) (w 0x31c64dd89e10cb6 0x32062028c739102 0xbe463082ab0196 0x14c48081750d2a)) (q (w 0x4dc167417581fe 0x238406d884b0d7a 0xb3e3d689010ef6 0x9f6023813704f9) (w 0x29c2998a911081 0x35449a8af30a3a 0x22044f088bd0b5e 0x96413987ff077e))) (q (q (w 0x1f0c39887f5008e 0x244c3a689130e0a 0x1eb440082cf04fa 0x14c480804702ea) (w 0x9f6600870282eb 0x55c3f94695826e 0x50a0abc7f10f56 0xeb430a484b85f2)) (q (w 0x1de434a884a98c3 0x55c39687e50f7e 0x14c48081750fc6 0x148435d4157808e) (w 0x14c48081750f56 0x18c5c44521808e 0x16dc3038123063a 0x229c2de85bb0106))))) (q (q (q (q (w 0x3b406f80dd025e 0x1c0c08284330196 0x1fbc13982ab026e 0x148409b87031752) (w 0x1cb43f187ab02ae 0x24040ba87bf0fca 0x142a029c04700a6 0x2ca2031c4b10492)) (q (w 0x2f4c26740ed9022 0x32b4031412397e6 0x55e1ff813080c7 0x340bac14f0551) (w 0x37c6324521800e 0x112446245b79246 0x20ba1a4c3490696 0x10c436544498862))) (q (q (w 0x212e1f480b08d2b 0x2ca60728bd305cd 0x21d4499829b0401 0x160c10f86110bca) (w 0x52602581488537 0x1fdc65684ef188d 0x2ad417349338f8a 0x23dc6234b8997a6)) (q (w 0x2bd41564c6580c6 0x92448e82ac95eb 0x1dec5b786bc923b 0x32c608987de96df) (w 0x1e5c35985eb0f49 0x17ae3b8871f0f1e 0x10c43c580790535 0x2dbc2f58cb10d2a)))) (q (q (q (w 0xa6e0298047116e 0x1e406d8a070d65 0x1dc24d6c047135a 0x220c4464b6f893e) (w 0x41c4d68b6f1967 0x156a65bc05316df 0x246c3fd817709c2 0x36c10f807918a6)) (q (w 0x16543bd86bd0ffa 0xa6c65b88b50b2e 0xa6e0298107008e 0x1e3c3cb8c010df5) (w 0x32c42adc7710e3e 0x24ac3808047196f 0x215a380c107116e 0x156c65881130866))) (q (q (w 0x2c7a42bc0470b2e 0x14fc29583b90366 0x260c16c87ff04b2 0x16f42df88b10c62) (w 0x1dec4898795110e 0x6ce083870110ae 0xa6e029829b026e 0x1dc43d1889b0d65)) (q (w 0x215e1ff88868e03 0x1ac410f884318fd 0x1c04167890110ae 0x41c14d8901008e) (w 0x19bc37d42cf80a6 0x19be06d8a070f46 0x24043378a090f29 0x1c060898c048cdf)))))))) (q (q (q (q (q (q (q (w 0x19bc3bd87710df2 0xb3c09b8901020e 0x11a14dc0530536 0x2182167c7730886) (w 0x2cdc0d887b9086a 0xc1c18285011306 0x36c03c85bd1162 0x1dcc0a18113110e)) (q (w 0x240445b86b50f1a 0x41c02386b5059e 0x3002167c0530536 0x1dcc3d387230f5e) (w 0x10cc1e644438dfa 0x164c3db86fd10e6 0x110c45b8901079b 0x1eb43b982cf026e))) (q (q (w 0x14c08380470536 0xb3e0658af48537 0x1e4221c9210b06 0x11c359821f0cdf) (w 0x1bea421c0530536 0x21ce5ab885798d2 0x183c18e489b820e 0x210c09b889a8c1f)) (q (w 0x1a54658484380a6 0x110a602c0791137 0x11c602889b043e 0x32e64958cb0980b) (w 0x280a65dc25910e1 0x28643868259036e 0x1c3c431825d139e 0x10cc4a782170442)))) (q (q (q (w 0x932386c1131962 0x6245cb4cbd8356 0x7e60fc85ca997f 0x2204660c5af111a) (w 0x11c42188410226 0x220466088a89087 0x32ec3a64cc18226 0x210c3ca81130e9b)) (q (w 0x2e5a421c29b00a6 0x2a040b78861092e 0x1fec45f84670402 0x221462985c10362) (w 0x330e3e2807918fe 0x2abe4998aaf188d 0x1534652828b1431 0x2abe3e28063155e))) (q (q (w 0x2abc35e821f1985 0x14c45a88b7008e 0x1ff448085911612 0x15aa662c5970b2a) (w 0xaa434e80ef0c4a 0x331442146258556 0x220c63f48438536 0x1c0437e4cc58d6a)) (q (w 0x41c0238cc5026e 0x14c421878d0f5a 0x1ad43528c7e998b 0x9b422f4cc78226) (w 0x27741218b3715a6 0x1a32664c4e104ba 0x1ee429f8527194a 0x19045cf83b9077e))))) (q (q (q (q (w 0x1ed40db82dd0c02 0x4dc43186fd1992 0x41c0238113198e 0x96445b80530f1a) (w 0x1eb42c987b70c4a 0xa6c66289011086 0x1dec0b882d880a7 0x5c63e187310fea)) (q (w 0xbe43658695127d 0xa6e02380a30b2e 0x1e410f85970885 0xff408686148c4b) (w 0x26fc3ef83690716 0x1a3c17c86ca9087 0x28c35d86c9080a 0x127a051c29b008e))) (q (q (w 0x331603c829b8b2e 0x183e30785af15e5 0x1e466285970df2 0x33160518047043e) (w 0x1afc3588c010d51 0x11c66286b70d56 0x165c46a80a30b2e 0x10cc49d46ab8146)) (q (w 0x189402346b78df2 0x218456d8c768d7f 0x30ec35448d58a7e 0x1aac2cb86bf0d76) (w 0xcbc24540a38146 0x90c09146ab866a 0x2fca35fc4e104ba 0x4346304cc585e2)))) (q (q (q (w 0x31861fe84030fbe 0xb9c663c2f117a5 0x27412c803700da 0x85c1528565013e) (w 0x1a5c07e85f507f6 0x165c3ef85831376 0x18e612186389993 0x28f454882f9102d)) (q (w 0x316419b814b0506 0x1a5c2fa8631054a 0x165c2c188bd13c2 0x5dc6648431066f) (w 0x1e2a664c07d00e6 0xbc43bf4ccb85e6 0x33243c288630c72 0x165c49084df00e6))) (q (q (w 0xfec3478cca9993 0x18e43bf80c501ea 0xa040f981e09997 0x85c548850d0a1e) (w 0x1df406c8697147a 0x36c3c287750e36 0x218c665807302ae 0x332406580db0f0a)) (q (w 0x137c0234cc989be 0x33360fd88409997 0x1f42cb88c1066e 0x18e46624337808e) (w 0x1e143c08863187a 0x33240398ccb066e 0xcde2cb8921008e 0x1e12662c2911949)))))) (q (q (q (q (q (w 0x210410b8221139e 0x332419b80db0f02 0x173219bc597008e 0x2e2c2e64cc985e2) (w 0x1fb4178886309e2 0xcde023833709be 0x17d434b873918b1 0x3334667c5970b06)) (q (w 0x36c2cb89e0999b 0x1bcc0538cce99a3 0x41408686ff0e0e 0x1c52379c04719a2) (w 0x2fcc652854d115e 0x218c61e89dd18f2 0x33440828b250e16 0x14c66586f302ee))) (q (q (w 0x1be2379c073008e 0x1bce2cb86f31876 0x28c02983370536 0x1be41ff8af28537) (w 0x28c19b86f30536 0x14c19b8c3100a6 0x333214dc0a3008e 0x36c2cb89e1147a)) (q (w 0x1d2c40987db00fa 0x18c45214337880a 0x36c45e89e11376 0x24842cb8047066e) (w 0x1e2a19bc59701b6 0xcdc46d868f05f2 0x20942ea43378536 0x17562cb83ff8b06)))) (q (q (q (w 0x277c479838b084d 0xbe43f9438b885e 0xa6c19b87f102e6 0xcde2cb8a6e82e7) (w 0x1f94396827d0ef1 0xa6c0b983370f7e 0x10ea0b9c597008e 0x9f61398c0b02aa)) (q (w 0x20bc14dc4310fbd 0x165c07e86970442 0xdc0d18096866f 0xbc417a8bf300ca) (w 0x9cc538843b04fa 0xefc42146f3924e 0x20bc41584310d1e 0x137c3a1880b0fa6))) (q (q (w 0x18e460646ff8b2e 0xcdc4f088630196 0xcde491859701fa 0x218c31c8cc71805) (w 0x1f449183370dfe 0xcde03986f300f6 0x16dc379c06d0131 0x23043f945b78066)) (q (w 0x16da19bc047066e 0x3f40ab45b7810e 0x300c43186fe8e0f 0x5bc10181b10096) (w 0x32c06c8131055a 0x160c49085e510ea 0x174413989230b2e 0x218c0f98aca8097))))) (q (q (q (q (w 0x1fb4286856914b6 0x1a3c10b822107f6 0x174449185970886 0xcdc383804b0fe6) (w 0x2112025c2f9008e 0x165c13982ab0196 0x2d442cb87de866f 0x85c04e444381fa)) (q (w 0x121c2b34337866e 0x27e45b6868d0522 0x9cc538843b04fa 0x1c1e63487108dff) (w 0x277c46e8559105d 0x24fc3a745598b2e 0x156425284b11432 0x26ec26f83fb0ad6))) (q (q (w 0x11c22186ff0e0e 0x12c5a889270b2e 0x110e02980a302e6 0x2d44221893f0fe5) (w 0x28c0b9804b0b2e 0xa1c445444380a6 0x286226fc9bb13c2 0x26ec43189cf050e)) (q (w 0x137c34b8b25042e 0x218c62242878b2e 0xa1c43f82f311ee 0x1c0a143c9231996) (w 0x1efc3f2872d1752 0x235414384df8fde 0x14c493804b0886 0x5cc0518597008e)))) (q (q (q (w 0x21c0c88b3e8097 0x2862143c03301be 0x45c649444397ea 0x3cc09380988ab3) (w 0x3f414d88ba8dff 0xa6c01986fe8537 0x21d4065813100e6 0x3f42cb858313c2)) (q (w 0x21c3798c0c8537 0x156401980df0a7a 0x45408b829b0fce 0x37456f429b85f2) (w 0xbd45f982ab0a7a 0x1bce17882730b6a 0xab449282f5181d 0x1bfe01980df01f2))) (q (q (w 0x1c1e3a88c6317a9 0x1c2e3298c631175 0x1d3e03280830131 0xbd438380370e16) (w 0x1bfe17889270dfe 0x1fc43f98bd90e55 0xa6c2cb86f30dfe 0x1408c429b85f2)) (q (w 0xbcc55a46f38006 0x1c1e01b80988dff 0x2d442cb87df09bd 0x20c02883368e17) (w 0x1c2c07e89270232 0x1bfa19bc0fd008e 0x144383834905ee 0xcdc49381190106))))))) (q (q (q (q (q (q (w 0x28c0b9804b0536 0x1d84453433780a6 0x2c237fc9270ca6 0xf9607c80f307ca) (w 0x1c1e01980df0d3a 0xb9c346805f0911 0x9cc538843b13f2 0x1c1c37f8083124e)) (q (w 0x1c0c3b087128913 0x11c244870b020a 0x28c0b9804b0536 0x2f4a244c33700a6) (w 0xb9c179868d0312 0x9cc538843b13f2 0x18145d446ff85ee 0x19443228325028a))) (q (q (w 0xbcc006414584fa 0x32c4c487ce864b 0x11c5858c81080a 0x201c17346058b2e) (w 0x137c30283af03a2 0x249c38381450dfe 0xa6c1a48597008e 0xa6e0728b88828b)) (q (w 0x12c19b81450911 0x12e0b980a300a6 0x28e17982f71651 0x1a74156802507c9) (w 0x1408f414581be 0x3408f41738006 0x26b40ab43378022 0x223c04e41578b2e)))) (q (q (q (w 0xe8a1f2c63900da 0x2a04227842b03e6 0x30432380f507f6 0xe9c098811f0b76) (w 0x1b41f280730106 0x233c62a80fd0b2e 0x6a21d1c92302e6 0x304093811f0106)) (q (w 0xcdc431803701e6 0x248c0b988cf0746 0xe8e347878a824f 0x41c1f2c9e101b6) (w 0x31407a83fb01fa 0x5cc4678597024e 0x14c08380fd02ae 0x2e8c2b444898096))) (q (q (w 0x18165b98a810072 0x165c0ab81130bd5 0x2760f5809c82af 0x330445d45eb80da) (w 0x20c04386398e42 0xe4a2f5c5970bd6 0x4ac2158841127e 0x1b42cb85eb0182)) (q (w 0x17ae08987708727 0xe4e1c982431715 0xc2a31cc5970c71 0x41c02981570726) (w 0x1e920abc0470096 0xf9434786ff8226 0xa442b483fb0b2e 0x1224025810702ae))))) (q (q (q (q (w 0x2dbc182812682af 0x1c07341278b2e 0xd3401c84b501f2 0x2a042b585690a96) (w 0x1cc24f8ae887cb 0x41c1f2806f0352 0x1114037812a87cb 0xdc07d84171502)) (q (w 0xf961f280c10022 0x4c38e8a090e41 0x1dfa244c009001e 0xf94431859f1412) (w 0xc1c0838489060a 0x49e2cb8b6f024e 0x23143cc842b1961 0x55c0838597024e))) (q (q (w 0xd32093c04b00a6 0xf9654081579506 0x3ea244c67f0255 0x4ac01b806f1502) (w 0x2d5233fc0c10022 0x3ea383c597180a 0xf941a180c7007a 0xf72385c9231502)) (q (w 0x584385834703d6 0x1d860b98c551246 0x248c5408a8d0e15 0xaa42918b968f9f) (w 0x9340d18163146a 0x2222126cca5139e 0x9344f748078176 0x1c1c3b087cf0682)))) (q (q (q (w 0x15c02e817318aa 0x27ba126c807023e 0x26419b8039198a 0x93404e81a910c6) (w 0x47c02e805100ae 0x14c62a8173100e 0x49c491804b020e 0x1c2c0638c9a80a3)) (q (w 0x2764918a8107ca 0x85c602866f0d65 0x11c04e834707ba 0x58438389230b2e) (w 0x3c0098638849b 0x14f404e46398012 0x32f4284409d8f9e 0xe84244470b8a1a))) (q (q (w 0x93404e870b073a 0x27602386390e0e 0x2862126c393008d 0x248c24184b501ca) (w 0x248c302830a8727 0x20c0af830a8743 0xa2c18546058352 0x1812383c0dd0556)) (q (w 0x11c31c81a91786 0x1d8614580e48c0b 0x181443189dd1432 0x1bc244839d0e0e) (w 0x18e404e824d0742 0x41c023805300a2 0x14609389230096 0xdd450c82a701f1)))))) (q (q (q (q (q (w 0x15a42a5834d0906 0x2764918a810ad6 0x1c843e8821f18a5 0x4c1988623002a) (w 0x5619a8009001e 0x15ac2b483931555 0x9364918a81092e 0x15ac43081a7172d)) (q (w 0x2e5c0c489ee86eb 0x248c19b8375086a 0x15c02d805d02e6 0x53a02ec807023e) (w 0xdd45cb800d000e 0x148208fc92310c2 0x69c487417381ca 0x3ac15582ad04fe))) (q (q (w 0x14f40ad806b0256 0x111c491811f02e6 0xab40d280f280d7 0x1ac06080dd0022) (w 0xd04182805d01d7 0x248c00a8307049a 0x17433f806a802b 0xc141268341088e)) (q (w 0x28e4326405d9246 0x4c007859710c6 0x5b2035c0470012 0xc1c02e806b060a) (w 0x14c0288047002a 0x5d200ac1270096 0x248c075405182a6 0x12c00a81b280bb)))) (q (q (q (w 0x2d442cb885680d7 0x183a075c5971972 0x1acc37d821f00f2 0x1c04354411f8b2e) (w 0x165c023811f0c4a 0x1c342cb8872823f 0x3ac2cb8047023e 0x12c083801500d6)) (q (w 0x36c15d85d4802b 0x2102035c7710f46 0x2a6c2d7813103f2 0x11c03580eb8226) (w 0xeda035c1070b2e 0x1e8a08fc6170c52 0x32c2093c7a518c6 0x3ac09341f98862))) (q (q (w 0x31c454d43378b2e 0xc145ab43938b2e 0x1434277859f1376 0x87c3cf86b3123a) (w 0x32c34b82170442 0x165c3d184050726 0x209a19bc047066e 0x3ac19b439392ce)) (q (w 0x1ac0838597008e 0x169200ac04b002a 0x36406a82ad151e 0x21d409881330196) (w 0x3544f0404b8bca 0x3ae39c831a80d7 0x1f143fb830518c9 0x28f430880ea866f))))) (q (q (q (q (w 0x2784420858300fa 0x1fd402380eb9242 0xe7606d87c30e62 0x1fe4252890f1439) (w 0x87c03c891b02ee 0x299a1d0c7e301b6 0x18c41d086bd00c6 0xbe438287450b7e)) (q (w 0xe7445b85950ffa 0x20043e287f7008e 0xe7600a87e30ef6 0xdc4208217012d) (w 0xbd403282f1188e 0x249c2db87330106 0x32c434812e8743 0x200c49584db0556))) (q (q (w 0x1ff21dbc9130e0a 0xe841db8aaf1472 0x1fdc02380530afa 0xe7400a88010fc6) (w 0xbdc499870a8743 0x16543fe8aaf05e6 0x20043fb83a1116e 0x93a1cec39d002a)) (q (w 0xffa1d0c5910442 0x92461343b78b22 0x238406d83b68493 0xede2aa80150ef6) (w 0x1f40538a3d00d5 0xb140ac804b00d7 0x210418d8219043a 0x1fd402385830c22)))) (q (q (q (w 0x1f8c2c887c30e62 0x543f1839d076e 0x8762ef82a48097 0x802162c58b1981) (w 0x87c03c888502e2 0x200c08983370d7a 0x22042ca87fd1202 0x16bc45888bf058a)) (q (w 0x11c30185bd0b82 0x1dec02587950226 0x15d20b8c0150fc6 0x37421d42898512) (w 0x16543fe43378556 0x1fdc10f88411986 0x24043a6439d8f2a 0x3ac0d98900876f))) (q (q (w 0x11c3bd80db02e2 0x1f8c3e187310fea 0x1af2075c0150096 0x68c0d2839d012e) (w 0x15c02d8435172e 0x17409488070e66 0x14f43e2824d06ea 0x11c1838305188e)) (q (w 0x14c1628803076e 0x12c3ca8113008e 0x28e202bc0eb002a 0x2abc35e405b8b2a) (w 0x16c3fe87f7073a 0xc3408983b7008e 0x12c3ca80eb00ae 0x292c09a4015802a))))))))) (q (q (q (q (q (q (q (q (w 0x12e44085af10e2 0x15e16b8b110405 0x3d202ec45d0ad1 0x2a041f2856907d2) (w 0x1c008865081d7 0x31c07a4129801a 0x443264171882a 0x147a0d9c00d000e)) (q (w 0x20a2162c25f077e 0x2c1c419430d8862 0xf942b4852f0a82 0x7ac5ed439d9502) (w 0x74e0e984ce876f 0x35e29380d70a51 0xcd400783310c45 0x2a04034809687ff))) (q (q (w 0x121c393406981e2 0x3c62b48567082a 0x111e54084ed13b9 0x133a241c4b1121d) (w 0xa2c06b448983e6 0x1bf226dc53f11de 0x14862b784331146 0x2a1a2bec1b71945)) (q (w 0x162e22985690a5e 0x23bc58f87b907f6 0x896440865b044a 0x101458f81b9168d) (w 0xa9412c82250f76 0x220432d817701b6 0x8963d585830bea 0x2a1c1fd8493131d)))) (q (q (q (w 0xefc22981b908fe 0x1a8443288810cb6 0x1ee439b843a8b6f 0x36c15282590b6e) (w 0x1e342c185f502ee 0x1eac3ab87b50afa 0x1ed43ab82250f7a 0xf92112c7b30d1a)) (q (w 0x139c4de43e594f6 0x12d42eac34d0b6f 0x15a42a584e9166e 0x10143dd84970ad6) (w 0x97c0dc878d07f6 0xfd22efc7a90f62 0x14b43dd83b9080a 0x1dcc2ef87b9072e))) (q (q (w 0x22743db45df84b2 0x124c48787bb092a 0x177c228845f08fe 0x2194440865b0f5a) (w 0x17d406d82a50d42 0x177e3b987b30b06 0xdfc2b4838d143d 0xfec20183fd009a)) (q (w 0xefc0dc89bf084a 0x10c444086410cb6 0xfd41fd80f4809b 0x10ec1dc80b30172) (w 0x1345cc438d8a5a 0x220432d87af0372 0x183e51285668c0b 0x183c3dd85570aed))))) (q (q (q (q (w 0xe34228847f0926 0x1ef421886050f72 0x316415282590bbe 0x12f40bb87ad01b6) (w 0x160c2fa88810cb6 0x1a84432885b0d22 0x8943d587b30ee6 0x1dcc3ab87ad00a6)) (q (w 0x14d42114225802a 0x6e41fc844d069e 0xe36320865b077e 0x136c477899d17fd) (w 0x30fc28c444d8f62 0x197433c847f09b7 0x1ee41df8453071a 0x1e435a8063089a))) (q (q (w 0x5dc3d487b100e6 0x1eac06d85930f6e 0x16bc24d40638ee6 0x238c168438d8ee6) (w 0xa940ed81a10506 0x17cc100820318b2 0x36c031838d0bc6 0x3a43da868d0f56)) (q (w 0x1ecc0bb87230f5e 0x163c48088b70ee6 0x78c59b40638f5a 0x2a0412e8497151a) (w 0x1ea43d8897114f6 0x18b422283cc85a3 0x2c6c3d582d108be 0x164c3db806309c2)))) (q (q (q (w 0x1ec411288b71202 0x1dcc3d487570f5a 0x9845274063802a 0x6e43a083f90806) (w 0x896440865b077e 0x2fc56d8abf057d 0x14fc47785270e4e 0xafe4318c3c84c3)) (q (w 0x1364508852f1639 0x1ef421882bf0f6e 0x1ad411287b904c2 0x1ec403c807d00f6) (w 0x11d43d487a70e46 0x1dcc3d580db0eae 0x18c3d689210f6a 0x543b987ab01b6))) (q (q (w 0x1244253852c857f 0x6e41a783b90f72 0x1eec20289fd07ea 0x36c03187ad057e) (w 0x220432d87730f56 0xafe00a85830bea 0x129431a8aa50a11 0xf3663089ba871b)) (q (w 0xe343db857d0a42 0x1c8c3d787b10a7e 0x1ed43d587a90f4e 0xe3603d807d08c2) (w 0x2cdc226c5430acd 0x12944e788630486 0x129c4c387b6894f 0x1ad41c687bd0862)))))) (q (q (q (q (q (w 0x1ed442d869100f2 0x36c3d6892108c2 0xd5a1c6c7730f56 0x1ec2ce862106c6) (w 0x3244505453580fa 0xd8c173861d04b2 0x13141c881dd0362 0x44c210878d0982)) (q (w 0xf0429a813501fa 0x10144fe83f50776 0xafc228838d0f76 0x1a842d7865b0cce) (w 0x1ed43d580db1102 0x1eb43d387230f5e 0x11d400a87730eae 0x5bc5a241dd80c6))) (q (q (w 0x1e9c3918224857f 0x8963d584750ee6 0xd3450883811489 0x29fc29785410862) (w 0x198422d8b1d0f7a 0x1ea43d882250f72 0xfd41e08534844b 0x36c44089fd0cb6)) (q (w 0x1c8c11287bb080a 0x1eac06d84750f4e 0x1d5c03d807d0ee6 0x1dcc24f87aa844b) (w 0x1eb403181dd044a 0x129448741dd802a 0x32b40d18b7c844b 0xe362528c3d091a)))) (q (q (q (w 0x8941c68a7508c1 0x22dc48085930f6e 0x1eb43d8806303ba 0x2af2031c0150f52) (w 0xaa42b38a190962 0x1eec2028ba483bb 0x147c297825903ba 0x18c422983bf150e)) (q (w 0x8963d988bd126a 0x964139849d0f19 0x14b4516843a871b 0x1eac11287b9071a) (w 0x18c3d687b50d1a 0xf0a112c0150eae 0x10bc1bf862706a2 0xefc2128429085a))) (q (q (w 0x1ebc02688a286ff 0x1bf40dc8b99097a 0xdfc0828113025a 0x1c8c3d7807b00fa) (w 0x23cc45e8631097a 0x10431143bb93be 0x10a406c837906fe 0x12f41698113026a)) (q (w 0xd1c2db437f877e 0xf0e274824d0682 0xab40b883e51299 0x295c06586fd0556) (w 0x1ec41e187bd009a 0x1e341df84bd0f52 0x22042d783bb06fe 0x22f431889df11e6))))) (q (q (q (q (w 0x1eac3dc845f0eae 0x5c63d787230f66 0x76c2b081a10599 0x80410184770a66) (w 0x9640b7851f0a3a 0x32c14a82ab055a 0x1eec202828d0372 0x18c449a83bb02e2)) (q (w 0x1a8445e8683117e 0x3a43dc83bf10b6 0x1eac3ab87230f5e 0x32ec0ee41718f66) (w 0x9e43de41a18a7e 0x277c45881130342 0x58403488de8343 0x2fb453882ab04fa))) (q (q (w 0x1a613989271542 0x1ec403481a10f19 0x1e435a80730f52 0x2f241fb40698eae) (w 0x126429d41a187ea 0x169c216867d0c3a 0x35434789bb00d6 0x101403e807b0342)) (q (w 0x22f4318885b0d06 0x1ac21789ba80d7 0x1ebc03487bb080a 0x1eac3ab87a70e46) (w 0x27e2034c5130f66 0x32c13e813501fa 0x1e3413982ab124e 0x1a444085af1966)))) (q (q (q (w 0x1eb4031822502e2 0xb72034c053002a 0x1c2a035c51f126e 0x28640b08863195a) (w 0x1ad44318a1680f7 0x19ea0b8c7b100f2 0x76e1df851f13a2 0x5bc27689570401)) (q (w 0x76c06582ad01d6 0x16c4209878d02e2 0xefc28f867b0bca 0x1eac3ab87b308a6) (w 0x1edc03d825900a6 0x22dc48087ad0b26 0x1ec43d4806300d2 0x14fc4cc40eb802a))) (q (q (w 0x1a3407587b910c2 0x164c3db807b0f6a 0x1a445b89010f5a 0x543d887a900c6) (w 0xd9c0f7830881d7 0x9b4222898d0ea6 0x2c6c316886104e6 0x3ac16884e108be)) (q (w 0x24042c987b700f6 0x1eb43d88069116e 0x1a603180150f52 0x147c29782591429) (w 0x124451782ac80f7 0xfec6198bbc81d7 0x2ea437e4171892e 0x18c40b88b37060e))))))) (q (q (q (q (q (q (w 0x1ee42308a35117a 0x1eac3d387230f5e 0x26c437e41718eae 0x32c5158b37060e) (w 0xfec54987c9095a 0x5c4430890f04c2 0x2cda0b8c7b10f52 0xbc46018725038a)) (q (w 0x3f4089878d124e 0x23cc52b84250dfa 0x11841df8a3513be 0x1eac64587b10f72) (w 0x9cc658878c838b 0x1eb421887ab066e 0x1e3407e85d083b7 0x148c65887df00f2))) (q (q (w 0x1eb42538ca50d6a 0x104c3388c7483bb 0x29c4154878d04b2 0x15cc1fd8a0c844b) (w 0x3c4243852f0ad6 0x7743db84d9044a 0x10c40e281db08a2 0x1eac3d681710f7a)) (q (w 0x1ed43ab806300d2 0x111c2b540f1802a 0x22dc2c987b7094a 0x5c63d487ad0f62) (w 0x3ac04e84e703a5 0xf0c51a88bd0c62 0x1ea43d587b9077e 0x24d403d409d8f62)))) (q (q (q (w 0x27422888bd150e 0x1ee3d587b9077e 0x218429f84150e4d 0xf3203dc07b08b6) (w 0x36447984250222 0xefc218804d13be 0x1294636856a809b 0x1ebc02687b8813b)) (q (w 0x1363d587a70e46 0x1c941c281c90ed1 0x28dc19b8b3704ea 0x1edc026845b146a) (w 0x12f403d87bd013a 0x14c645817101e2 0x543d487ad0f62 0x26ea026c06900c6))) (q (q (w 0xaac12c84130a42 0x10143dc81b90196 0x277c45888bd0c62 0x23e44cb40538f6a) (w 0x14ac29a85470406 0xfdc39283b90782 0x3740b7818907ea 0xe3415582a90196)) (q (w 0x1e9c39187b100a6 0x22f4318840508ea 0x322c3da85830bca 0x1eac3d684051352) (w 0x4441be842880a7 0x18c029875680f7 0x1343dd890100d2 0x9d40a94053802a))))) (q (q (q (q (w 0x10a4027820281e3 0x195451e85a5014e 0xaac12c851f08aa 0x5bc01080cb01aa) (w 0x1794075828d0372 0x160c318893511e6 0xefc23a88bd13be 0x12f43ab87a70e46)) (q (w 0x292c28f40218f56 0xefc31889350372 0x10140108451117a 0x24043dc87bb0f56) (w 0x134031806900a6 0x280a010c0150f5a 0x44c1c287690362 0x9cc13a878d0e4a))) (q (q (w 0x116c645833704b2 0x13448080530042 0x5600a806300d2 0x209a010c1771761) (w 0x13641488230a22 0x2fca027c24117e5 0x1232029c30105fa 0x18e19181ab0346)) (q (w 0x1a618082fd17a9 0x14a2075c0e50875 0x1a320b8c28b0522 0xc442878171094a) (w 0x9045c541c58642 0x164c2c4882e8393 0x1e7c0db882283b7 0x89644687a483bb)))) (q (q (q (w 0x5ca130c1030b95 0x297a0b9c16d0022 0x6dc02b427d827a 0x170445f85bd1162) (w 0xb360db85fa80af 0x1ffa168cb050f3d 0x2f4a184c1df183e 0x2fcc0e98bcf08e2)) (q (w 0x277c2d8827886cf 0x3740a7437f8b06 0xe3615582a90d3a 0x6dc094858f04c1) (w 0x167c61b834900d2 0xbf41818511188e 0x114c03540698602 0x6dc081825f077e))) (q (q (w 0x20a438a88211066 0x26ec2c487a50f16 0x714652856907f6 0x11c45c83110522) (w 0x5409c892b003e 0x40c03c850080d7 0x1c540e2c1b701b6 0x1e943c588290d96)) (q (w 0xc8c5c5806a84c3 0x11c034827d002a 0x44c280406b802a 0x1af406d81b700f2) (w 0xeee3fd877b0f2a 0x11c00f827d00d6 0x16242be406b802a 0xbec3a8859f186e)))))) (q (q (q (q (q (w 0xa4451188b88783 0x24ac13083110b12 0x11c034801f0782 0x54035824b03d6) (w 0x11c035824b0776 0x2782034c01f002a 0x44081864d0b26 0x4a406d800d000e)) (q (w 0x311c3bf859f0692 0x1ae18082fd0606 0x202c3e98c010e1d 0x1aca130c7850e86) (w 0xc8c09e83b51136 0x1ac0ed85d304c2 0x24ac65b43bb803e 0x76c1dd81eb0782))) (q (q (w 0x172a1ddc01f00d6 0x200c0db81130b0e 0xeec3fd87950ffa 0x54023806900d6) (w 0x14c0e94069803e 0x1a441e343bb89c2 0x74c2c484d710b6 0xbec17f8bf30ea2)) (q (w 0x6c4233839c8783 0x1e42de850112aa 0x1b2c06d81030eb2 0x1e9440c878b0e2a) (w 0x24ac65b858915e2 0xffc00f80470782 0x5403483bb04fa 0x25ec4668af0873b)))) (q (q (q (w 0x44c28081b108ce 0xbec148828b01b6 0x1fdc3bd879500f2 0x6f41ce86bd188e) (w 0xffc00f804704fa 0x6f600a80690776 0x52184ccbb0611 0x1ae0de801f00d6)) (q (w 0x5417d82ff06cd 0x1a603581bd00d2 0x7c02381db196d 0x1ac034892b037a) (w 0x244c2c3830886cf 0x1dec3ca87fd1006 0x1a449581bd06ce 0x54177806980d6))) (q (q (w 0x6f647f89e080d7 0x1cd43e38c010e11 0x1d4414d858908c6 0xba417682eb15de) (w 0x1f942c48c008613 0x1fcc3bc872d0f7e 0xc221b3c0ff0e06 0x54023806900d6)) (q (w 0x4f407f894480d7 0xba4175829a8613 0xeee6168702873b 0x1ac17482eb188d) (w 0x1ac2034c01500d2 0x22042d783b5110e 0xc0c02382610ab6 0x227a035c51113e6))))) (q (q (q (q (w 0xee41df882b1186 0x16f445888f3173e 0x1e14592870f110e 0x144403585930f3e) (w 0x7c00a80690606 0x16bc3ac86b680d7 0xf0600f80471102 0x1c4c41381c50d91)) (q (w 0xf042c789030f46 0x27cc023824704ba 0x7c00a80690606 0x23fc1e041c580d6) (w 0x27cc181806b038a 0x1ac2035c01500d2 0x22041da85af0eb2 0xbbc03541c584c2))) (q (q (w 0x91c12e406b802a 0x1fec498879484c3 0x16f4458826105de 0xc0c3bd89130c06) (w 0x10d45eb43c18fc6 0x6f41e1ca3107f6 0x7fc0bb81b10ff2 0x16fc31880db1236)) (q (w 0x1f8c30185c1117e 0x1e41e087fd106e 0x1ac3bd86bd1226 0x1a44f980470606) (w 0xd9c188406b802a 0x58c12383230272 0x1cac41741bd82c2 0x1cac365436783b6)))) (q (q (q (w 0x14bc1b383b50783 0x4e419181ab0ace 0x1aba1b3c1db13e6 0x32dc07f83230356) (w 0x6f41b3892b03b6 0xd9e0de89f3128a 0x1b241e0837f16bd 0x16bc0938c7f0d96)) (q (w 0x76c176801f1102 0xeec0ed81c4824f 0xd9c093892b1276 0x27cc02381bd03b6) (w 0x49e035801500d2 0xc8c09c80ff0621 0x1ff42c38920837b 0x36c03c81bd048e))) (q (q (w 0x1dec3f188030d7a 0x5844f9806b024e 0x54023806902c6 0xc0417e817280d3) (w 0x49e658885680d7 0x716181834900d5 0x1aa21b3c01500d2 0x16bc5ab843318fe)) (q (w 0xbbc1818881024e 0xb640d384568777 0x16f441388b116b2 0x41403c8c7f00ae) (w 0x163c38986c90f46 0x99403c804a8783 0xf041dd86bb0f26 0x91c288804705de)))))))) (q (q (q (q (q (w 0xd9c4f980690606 0x27cc1dd4265802a 0x1e7a1ddc01506ce 0xbbc0d8825905ae) (w 0x20ac4308435113e 0x23cc21283b9077e 0x1e457985bd1162 0x21fc362870f164a)) (q (w 0x27cc1dd859311fe 0x99400a830306ce 0x27cc1328945008e 0x1e52132c01506ce) (w 0x1af403c82ef0096 0xc0c489836713e6 0x9943af801500d2 0x96456c8b588097))) (q (q (w 0x1e5402b82d90ff6 0x16f4458824705de 0xfec177837486cf 0x1043fc81790342) (w 0x32c06e81530786 0x5bc0d882ad0552 0x93410081ff0712 0xd9c3fe88ff106e)) (q (w 0x16fc2e08631117e 0x27cc35e807915e6 0x7140b181610a7a 0x1f8c48987050096) (w 0x1fd439887c50ebe 0x54034830304ca 0x1c9c5f7872a8097 0x2fcc239834b1246)))) (q (q (q (w 0xbec17f875102e6 0x1e4c15a8c7e82f3 0x9f409387f30d76 0x6860bc8923073a) (w 0x31fc12c810b0b79 0x1aec3c984df014a 0x1fcc39687bf0fca 0x28ca052c1270e06)) (q (w 0x3fc03a8819028a 0x249c13e892b073a 0x137c139853881ff 0x1c0c08281310b7a) (w 0x1aec085c0790fe6 0x9f40d080a501fe 0x5403481791256 0x5e409340ff8096))) (q (q (w 0x1e4c1bf84de828b 0x5e449581450fe6 0x12c00a8069028b 0x17345c6868e82f3) (w 0x94411f875102e6 0x5e4184832305d2 0x12c00a806901fe 0x1b2c1bf86b281ff)) (q (w 0xab45cb80cb024a 0x4e417683230346 0xc42092c9f302c6 0x15ac2b3867314e2) (w 0x5840b181ab0346 0xc443b7830882f3 0x5840b181790646 0xaa403a80a482f3))))) (q (q (q (w 0x5840b181bd0346 0x1d60bc89f31256 0x1d435d810b0149 0x3fc4f981251256) (w 0x1d6025801500d2 0xc8c17f824702e5 0x2862052c2fb0272 0x22c4414809d1186)) (q (w 0x2bcc3d285bd00ae 0x5e438a839d020a 0x9f43658079014a 0x2bc40ed8b090fc2) (w 0x1a403a858f0b12 0x4d203ac04b002a 0x1e406582590d4a 0x68c35e82ad0552))) (q (q (w 0xbfc0898c4713e6 0x4e417683230f2a 0x964164409d85f6 0x23cc46e86ad1482) (w 0x1e52052c9df1162 0x24ac3fb80a5073a 0x200c04e87051226 0x12c023807500d2)) (q (w 0x85c33740a5802a 0x5844f981bd0d7a 0x1a43f180a502c6 0x54025804700ea) (w 0x14b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,12886327449),(15,12483739734),(16,108203104088588605979025455),(29,7822338328240803946633),(33,1878064270491967514),(35,1425454),(37,16979968153),(38,8633945489401927565418),(39,8892353066758370107560),(40,873798942822842502),(41,139103456207016),(43,10589255315868923322382),(44,96768768655499),(45,7583834159),(46,76171514087164425658622131),(48,61057616845031901366419595),(49,1040455771689918624),(52,12215238809),(53,1139536063003812008),(58,95667780067375),(61,190222692925451),(63,163421989087055435124835434502),(78,7121267457505626947631),(81,1139536062601035930),(82,11678195840),(83,14942159963120948363279),(88,116560246309013),(107,9003105606937009897652),(113,12215058583),(114,1026919683100868776),(117,73450656274798817295270034),(118,1089970077414260850),(120,8965991418767879520390),(131,12886425686),(135,68727060570159),(141,8523422688884007772335),(142,64080595611984007657504902),(143,33853612676368513775452176),(144,1121523314097201318),(145,8707921674059747000488),(147,6862891427337077489751),(148,8412526040113757782044),(162,623980117333641110926167646255),(164,10994736881380184383515),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,75264524628593670654361794),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(184,16309305525),(185,1026921332435419304),(186,7158160957197448724614),(190,4722911480552870125624),(191,74962256293718159898493070),(201,8523413684433464967302),(202,1035927981531660455),(203,1035923583082487942),(204,1035927981128999046),(205,1035927981531652230),(207,14905496164052754554914),(212,594269253716565678909459382412),(217,8855464075063215849584),(218,136905574113449),(220,1540294300385599510),(221,14351864157160289263626),(228,16174817453),(233,1062978719843827886),(234,576524531696066610),(235,1053944578930204810),(237,138554572284001),(238,8855491099955487432747),(239,576523978181894170),(240,75264229273503114548084790),(247,129206173704365),(252,576529478290432059),(253,3288653839),(254,1360181098931675174),(270,16624574905800796888285198),(274,1288168044376326158),(292,132506654679185),(295,576527277119430704),(297,1080969475564880016),(298,1049431081818857606),(302,139104396075184),(304,1139543212648046761),(305,14757656497436332810258),(307,11289920815357093109778),(309,100617462005907),(316,126042102344548467646144571),(317,1089973376620331187),(318,132504104411281),(319,1089973376486105234),(323,1040432129505370247),(324,14020102025498287611957),(326,1540294300385599558),(333,8412557569709464420508),(346,10589552564993631461468),(351,127008760193063),(354,13651108582384124518455),(358,3947868971642804027406),(359,15975704552955713871886),(360,8855274904080005603375),(370,96218677321867),(390,1135035756072149085),(391,1974445),(396,4722929496601989226552),(402,9335079424827954888843),(411,1094498966547349657),(412,2434136767347830231678982132613144),(418,16711983256),(420,16980418716),(426,1711438235534524513),(427,1468229558448218118),(428,517962341497905166),(429,111064164450439),(431,8966176081197418266670),(432,9187564044322738634838),(439,9150666051479267508390),(442,76473745542053789032677545),(451,128656552321162),(453,70375254368282),(454,873798944970449034),(457,9150639005139001606187),(458,131950053400672),(459,9335174031210683580598),(462,1026926830463287452),(464,544997681681326127),(465,1135007168165773366),(471,129758144192651),(473,8892357563211104788625),(475,16980517037),(484,14228807826),(485,16242073746),(488,921139219441970303187357696050),(490,386577386038335464568851308335995237408794),(492,106114684526737),(494,75264524628591470422917293),(496,136905574031512),(499,133605831123122),(516,282270278373146871828672757766),(518,12618117945200002408470),(526,4722911480553876947000),(541,133605830836370),(542,123315045737123898500644930),(545,69521647185412536411717800),(546,9335079443521531822237),(548,1135039055009685597),(550,136905507012789),(556,194621209395299),(558,9298262511619103187123),(559,16242229475),(560,16242262243),(563,132506923409578),(564,97315369525304),(572,70377133318200),(577,1139547611231821993),(580,129207784284330),(587,139104932790453),(589,157236001693710),(590,576519580135342127),(592,131953610326070),(593,21072666674),(597,4722884455657577725994),(603,1080992019110232232),(604,5111781311226231937892171847663784),(605,1117024664621220008),(611,2941056),(617,129207784546474),(621,13651712074081249280082),(622,8892366571509669814442),(628,1139539913509134509),(629,1058458625931321514),(632,1085466478122246230),(633,9335151511563212128460),(634,1135037413930541228),(635,1135039063399170220),(637,70374918864925),(638,13557153863),(640,265735469504053262),(641,96768768655495),(648,139104932995265),(668,126039482614156025110691866),(670,100616656593031),(674,4722911466257675378738),(676,19194306582),(680,1135043461982617780),(681,1080959577744744497),(684,842259452384034902),(690,16711983320),(705,3539072),(709,75263601840974490055270482),(716,14351864145614343323654),(717,1121528813870129327),(718,14499438098204019736582),(719,837768498281513018),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(723,15089733908562725388294),(724,15089887040847405711394),(725,3449143),(726,3481969),(727,3514655),(728,3547451),(729,38690238436167346920636466),(730,9298276039463032750258),(732,3514653),(733,3383583),(737,8590147598),(738,190221686227003),(739,134156727894237),(740,65288709594695068021751942),(741,70372703944730),(742,98967590600790),(743,3187015),(746,76473229087284912872554690),(747,3186987),(748,96768768655375),(749,8929061901823508865193),(750,287236849347309189185243791398),(752,211692274780913678),(754,3547439),(755,69955552220664109067963232467118645286),(757,102266795638811),(758,391843957598208026),(759,19194372155),(760,1040432130981970062),(762,3547447),(763,1139543212647915689),(764,1612380482799722566),(769,157236001693722),(772,576523980396748826),(776,3547457),(777,14942313105852063088706),(778,2028448957264014187361744988487686),(780,3285347),(781,139104060383445),(782,15052993570294320398402),(783,1035908187906162790),(789,9335174030110165246157),(790,1139547611231781084),(792,3449175),(794,1121530463808970968),(797,3383643),(798,13761568335255637671942),(800,3514715),(802,1089951383434608754),(805,3514721),(806,1080944184179867760),(808,702641815480746012),(809,1116972981198831736),(811,1040438178832842927),(812,138555110088899),(813,3514711),(816,9335174031210683621558),(817,3416427),(818,287236849716500806075570077743),(819,3481963),(820,238052857880624),(821,1053922586415644778),(825,1135041812513890484),(826,79171280035855),(827,1139543212648358057),(832,9664602198),(834,70377133670492),(835,3449209),(836,1135044011537268916),(838,15705358563),(839,8389402712),(841,216198623187353617),(842,1134986277444886544),(844,16712106073),(845,16712007861),(846,12282380423),(847,1116976279062323292),(848,3473536),(849,1630397080600928354),(853,15571148995),(854,172627285393437),(860,4611978784841981575194),(863,76473450479740092142649489),(872,684627416971264024),(873,8633913992245169733770),(889,10470252679),(890,157236001726489),(891,1558296054108479517),(895,138550948364315),(907,116009685147786),(908,436899747295928368),(910,819735405792378934),(912,837749804301860922),(914,864771402066083904),(915,134156727894228),(916,68727597858924),(917,70377133736033),(919,14315123807345938333762),(921,80273610948704),(926,2629760),(930,157236001693725),(932,128107668996248),(934,100613904359450),(935,720662261773983880),(936,1135006073687965820),(937,139104932831445),(938,1080943082922696719),(941,1062978718233125003),(944,125356339462312),(946,1116992773347090489),(947,1058448728716075162),(950,132506923163821),(951,136905372475561),(959,819754099772031030),(1051,783705507583754289),(1052,247614305056154502556540813318),(1053,576496489652731918),(1054,2941231),(1055,1117019159009239136),(1056,8590467120),(1059,19193618454),(1060,1288165845353037846),(1061,134702188167317),(1062,36574175471422335386845231),(1063,11843386222602074521656),(1064,38690090862208707044245552),(1065,12483035163),(1066,1094503917571219657),(1068,2892063),(1069,3383424),(1070,576527280542253112),(1071,2891904),(1072,139104933011672),(1073,136905372278929),(1074,3481959),(1075,4722884455657577693222),(1077,544999334170386520),(1078,15200693644017212915768),(1079,15839617219),(1082,3547423),(1083,1058448728514674830),(1084,11142297321521979711530),(1085,133603213631638),(1086,100617059246215),(1087,1080949679992873053),(1088,3506304),(1089,2351232),(1091,157236001726519),(1094,19193618446),(1096,8965991420966902775942),(1097,14020102025499160444981),(1098,111225898334040836727963696),(1099,20334198798),(1100,1040455770549117094),(1102,139104396075240),(1103,1139547611231568050),(1104,1139543212648317130),(1106,3121505),(1107,80273610948694),(1108,8389140528),(1109,132504104542368),(1110,1094504467595583661),(1112,3416379),(1113,2580767),(1114,105565599572026),(1115,16913006721),(1117,1134987379708313724),(1118,3440768),(1119,3481903),(1122,16980418780),(1123,2810143),(1124,396364600662245398),(1125,8670811983992216232071),(1128,16711876725),(1129,576486593645559822),(1131,1116998272918667321),(1132,1040432131183337622),(1133,136351656386614),(1134,3416445),(1135,1121529912374952103),(1136,1116998272918749241),(1138,869292040633401390),(1139,842269348726947979),(1140,134698765361249),(1141,1058448728581857446),(1142,1062978718233223343),(1143,1139547611231699122),(1144,1094504467595583658),(1145,3416411),(1146,9298280537558256320614),(1149,1121524407836917846),(1150,842269349196734606),(1151,16644964481),(1152,16644571265),(1153,136351656714294),(1154,126457260597382),(1155,12282405030),(1156,396364600662237198),(1157,188574364868664),(1158,15503745190),(1159,139104933011688),(1160,1053905541636317280),(1161,10469769243),(1162,136354877939814),(1163,297140974714950986839901093940),(1164,102816149790859),(1167,869295345141883022),(1168,8590114830),(1169,2040037),(1171,102816619372691),(1172,132505715417264),(1173,16912711773),(1174,15772237997),(1175,113650834045416353091297305),(1176,1414189110826229786),(1178,3449203),(1180,1418697662014439474),(1182,9187523509178924023961),(1184,6510092344),(1185,563013731270271032),(1187,1135037413930401964),(1188,1049465169229701263),(1189,226507985788984),(1190,623997044361407791260415451303),(1191,824229104915537968),(1192,873798944836411558),(1193,13651108587333000773682),(1194,3416435),(1196,54407565543407564495143048),(1197,977373487780929670),(1198,11879317569),(1199,4243016879570600378390),(1200,70373106712624),(1201,576524531696025650),(1202,138550948733084),(1204,12885606456),(1205,136905372786861),(1206,6272586602632224104499),(1207,11806492734451232464944),(1208,1139543212648317098),(1209,1080916691489529873),(1210,1139544862318485724),(1211,13651108582383788974135),(1212,79172421296214),(1214,139104060407989),(1215,11745468558),(1216,96218677321870),(1217,1414193508872806426),(1218,1090003058870198289),(1219,1711436585461702748),(1220,12282150963),(1221,3449191),(1222,1026942225639629000),(1224,8855301946026721869968),(1225,9150670557827942875336),(1226,8412692695292619317442),(1229,113643749955257344492765209),(1230,1139544311555645621),(1231,1094477526070509718),(1232,16712106089),(1233,1094477526070542490),(1234,12953428128),(1235,14563647585),(1236,1135012665723912256),(1237,436884901674221593),(1239,4722803380417850695709),(1240,576514084523188246),(1241,157236001456153),(1242,1094498968359362743),(1243,100617461874835),(1244,2842911),(1245,70375254491224),(1248,157783878352922),(1249,391845605993037849),(1250,391845605993062425),(1251,6752197464743073595478),(1252,175930249584696),(1253,190221015138363),(1254,1085497268139204777),(1255,136905372786864),(1256,29058318350),(1257,157234122432534),(1258,121504625598552),(1259,13624533165),(1260,4722803382616941281306),(1261,1099011914909311159),(1262,136905372827879),(1263,3408000),(1264,8590147606),(1265,8590172182),(1266,252231819058167830),(1267,3121280),(1268,623997044361407791260415459495),(1269,13557612559),(1270,111063963148427),(1271,8486412110995305644166),(1272,117269494144196338226946082),(1273,106114214731921),(1274,70375254458397),(1275,396364600662482970),(1277,1085494518957400233),(1279,70377133736044),(1280,9597616150),(1281,576493191252230170),(1282,157236001480729),(1283,8590417942),(1285,576491542320398358),(1287,127008760971399),(1288,576529479565672540),(1289,576529478290440221),(1292,1035928531555958952),(1293,1950088878576943126),(1296,9335174031211019157681),(1299,1914089222441812010),(1300,2515308503280075497729613917339700),(1301,1121529911972389045),(1302,14161469587),(1304,136904701575337),(1307,1121529913046130869),(1309,8590467128),(1310,1823994135250690054),(1311,12987084355170791555159),(1315,12618009843415447429145),(1316,7158129430352400441490),(1317,12281339927),(1318,188574834630712),(1319,252561531298705554139634548742),(1320,19194404886),(1321,79170608947215),(1322,1085496718383251629),(1323,190223900885021),(1324,132506721984657),(1326,127005875314838),(1328,132504104444049),(1329,19194372122),(1330,4722929496601251250264),(1331,139100771647584),(1332,12987084357369814777885),(1333,8929066404872709161106),(1334,76473450479740094625972418),(1336,133603213631654),(1337,2434178864865468816020628893401122),(1339,8560329705972183711912),(1340,132506923630797),(1341,132506923581645),(1342,1135043453593067613),(1343,136904701657289),(1344,9187505488733100589209),(1345,136905372664009),(1346,139104932921525),(1347,576524531696156754),(1348,4722888963655520280658),(1349,842273746773524627),(1350,136905372663977),(1352,122105197422654854925770786),(1354,102816485294234),(1355,3039360),(1356,136905506881717),(1357,28723388481),(1358,157233853972505),(1359,1121529911972421813),(1361,1585337445967994968),(1363,136903694917813),(1364,127558852468871),(1366,14020647011082321240156),(1368,132506923147409),(1369,103375185313602399407587400),(1371,1974501),(1372,121509726724252),(1373,842273197151985718),(1374,1121530463741853863),(1375,136905372786904),(1376,16644776141),(1377,102266796662930),(1378,1085497268072095913),(1379,1094477525197996179),(1380,76473745596113478644990146),(1382,133605831155925),(1383,4192714342501109059612010883309064809450373186),(1384,792729753027223687),(1385,8707921672960638042284),(1386,1094503917571219669),(1387,1085463729074946190),(1389,14564352146),(1390,4243192538101029683222),(1392,8486322025257252274310),(1393,32039338462675541940101126),(1394,1044962122311000233),(1395,1049465169229701254),(1397,1121529913046163637),(1398,1040428282691272873),(1400,16913465473),(1401,19193372686),(1402,15975704609030874193934),(1403,132506990272685),(1404,1135012671227568284),(1405,873796744135131270),(1406,8966135548799832473746),(1407,127005875363990),(1408,7158124910807975280774),(1409,1053944573828915243),(1412,1876088),(1414,70373106704409),(1415,1135039063265132714),(1417,15975704559003095130154),(1418,1035927976296177703),(1419,1098993769745629280),(1420,13651113095330943262770),(1421,136905372827849),(1422,136905574211810),(1423,1540279456911474743),(1424,7563957791726800871560),(1425,1085496717980688557),(1427,8929021365024385925136),(1429,8412584591307564245134),(1430,564559297937638673671957897362),(1431,1292603470188912728),(1432,8412526042313250930856),(1433,869297543963803744),(1434,68916594038347704447410317),(1435,864790096045736000),(1436,105562780868672),(1437,824256599484997767),(1438,102816283992218),(1440,1094503917571063974),(1441,1094503917638443174),(1444,139104597278893),(1445,6862977020473640075402),(1446,139104395583661),(1447,1139539913509036205),(1448,138548934877277),(1449,837748703112208442),(1451,102265051127866),(1452,1139543212648366256),(1453,1135007168165814326),(1454,1090003060883603553),(1456,8486321992267675230262),(1457,684626315781611544),(1458,8412584595155519340691),(1459,8412584595155854942355),(1460,1058470170803527855),(1461,96768768532615),(1464,1085496717980590253),(1466,130303873360038),(1467,70729023428980979902275750),(1468,111225898316026438285582384),(1469,1139543212648267957),(1471,1896078671618916402),(1472,136905372336297),(1473,132506721837225),(1474,824254950418817166),(1475,1121523315976298665),(1478,15368659031),(1479,16644243545),(1480,134702456807590),(1481,106114617516192),(1482,1089954680358510679),(1483,1089973376687440038),(1485,128104850071694),(1486,15570501721),(1487,1558298802887548957),(1488,918845935957803149),(1491,869294794446397585),(1493,14564303000),(1494,1085496714558021774),(1495,1441218407722131481),(1496,13208386729564038815782),(1497,8892199941072236175528),(1498,12885606448),(1499,9187577558970112794791),(1500,96768767614991),(1501,100617126535303),(1502,12282405014),(1503,599232499111751435999570624679),(1504,16175112368),(1505,12282093703),(1506,9187577558970112794774),(1507,7158129430351393734795),(1509,1121523862846480534),(1510,133602945179814),(1511,9298240006267967209642),(1512,4624869764775942602002249773301894),(1513,1026919682631098536),(1514,1116991675178483832),(1515,1540364119910842390),(1516,1135040155125456982),(1517,139104395591853),(1518,85772310077578),(1519,1049431082355728518),(1520,1067447680156934282),(1521,792729751416569992),(1522,8412584595155787833512),(1523,132502896615595),(1524,1292596320880222230),(1525,1666395641519816791),(1528,76171477310752275358351477),(1529,124806650757288),(1530,8412557571359201657000),(1531,564559297457987292910505246854),(1532,9298249016208954138736),(1533,1540294300385599513),(1534,1094498966211616915),(1537,68915671624569631903293594),(1539,842270998262898835),(1540,102816619511955),(1541,133603213631623),(1542,8412557571358731862166),(1543,8412557571358731853959),(1544,1139547611231699156),(1545,842270998598623371),(1546,824254950485901447),(1547,96218878623883),(1548,127005875388591),(1549,8523422685585472848022),(1550,68727597850716),(1551,8965919330933647573018),(1552,132506721984681),(1553,38690238458685344319242328),(1554,9298280542513910939817),(1555,132506654736553),(1556,132506654875817),(1557,8671010152272834715817),(1559,9298280542513239851177),(1562,810742502202212376),(1563,1053941280395296874),(1564,100617059377302),(1565,70375254450205),(1566,75264524642109965081100456),(1568,12215058455),(1569,1089954680828477532),(1571,98967590600800),(1572,102265050841115),(1573,102264782405655),(1574,1035926881885814886),(1575,3800277003555106373646),(1576,569508638730345755353794609199),(1577,481917598943272977),(1579,869283249036902428),(1580,1396163716999208998),(1581,1288061932712206361),(1582,1441222257086570543),(1583,1116998272583467128),(1585,68727597703255),(1587,134703060787329),(1589,1135039055814991889),(1591,16711065689),(1593,576514084523663382),(1595,1099011913835569335),(1597,792729753027199111),(1598,157233317101585),(1599,157234122579985),(1601,19940793260981850140194676532354359330),(1602,96218677297287),(1603,810745251450986582),(1604,1085466478122491990),(1605,127005875183751),(1606,837770148085809267),(1607,96723216019022086517997633),(1610,13208337187768711438383),(1611,1139513521606033494),(1612,139100771647574),(1614,96768768688267),(1615,940892767427330710431396012118),(1616,75264524628587072376348825),(1618,136905574195431),(1619,9150449851752541503553),(1620,9187573052624927580329),(1621,10134487054),(1623,15680817926927519858730),(1624,576514084792098875),(1625,8590417934),(1626,1116998272919011414),(1631,8929264565456209346729),(1634,136905372786869),(1636,842267699593846870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5402b892d0ff5 0xde43fb839d188e 0x1ffc515892b084e 0x23cc52b83b9077e) (w 0x1e448981310b7a 0x274382827d0d7a 0x161c3fe876f1006 0x1f8c40180a515e2)) (q (w 0x1a4025804700ea 0x281c36b4015802a 0x101c0678c728097 0x5436c87ab00af) (w 0x2fcc075406983ee 0x243c5cb40758022 0x12a04ec189095a 0x10cc093404b80ae))) (q (q (w 0x12c052c0cf0d9a 0x3fe4fa870281d7 0x3ae1778b8f01d6 0x2940fb80150095) (w 0xfec07f81f7002a 0xbbc17e806b06ea 0x5418180eb0692 0x20340d9404b83ee)) (q (w 0x12e025806880d7 0x1fca034cc7f0d75 0x1aca052c44f0862 0x292075c13300f2) (w 0x26cc35340a590be 0x4ca07fc11318fe 0x312c075410b80f2 0x29444180eb81fe)))) (q (q (q (w 0x545c781f7002a 0x1a43c940a583ee 0x116c50c406981d6 0x1122075ca3704da) (w 0x3fe2278695076a 0xd04092c38706b5 0x1bc420387f2824f 0x5e65c687e6826b)) (q (w 0x281a0c4cc7d0d75 0x308c40841a1819e 0x2c244ed843f0822 0x30d45f984730e12) (w 0xbb417581730ea2 0x7dc00a814505d2 0x6ce12283d8828b 0xad207fc76f01fd))) (q (q (w 0x191c07f81350862 0x7dc00a80690b76 0x51417681b3014a 0x6ac538868880d3) (w 0x15a2052c1630346 0x26ec1fd813511d2 0x1a40fb80151256 0x3fc495869e81ff)) (q (w 0x1a60fb801500d2 0x2e5a07fc4070dcd 0x15c36c4145920e 0x7dc00a804b00d2) (w 0x12e02580690f56 0x2692034cb0901c9 0x394477413b8276 0x2b3425a841a837b))))) (q (q (q (q (w 0x2b3a0e2c90f10c2 0xec41c7868707ae 0x26ec45e849510d6 0x93603c8358847f) (w 0x211a128c4e115a5 0x117a132c1b9118e 0x24aa15ac163197e 0xc5402542c985da)) (q (w 0x1e408986b28613 0x9fa1a5c133025e 0x2e3c347427f8516 0x1e940db882886b7) (w 0x248c175844286cf 0xdfe0b18c2486f3 0x340b6800717ed 0xe7629f8abc8713))) (q (q (w 0xeee08989c1108d 0x1b020bac01102e9 0x3744db43c1876a 0x28645df8b968787) (w 0xf3650c828b078f 0x20ac4118bf91631 0xf9626c8a1087b3 0x7fa1fbc1ab0919)) (q (w 0x1c2409443ff912e 0x1bac20387ec8253 0x104e63586ca8823 0x108636b84070f25) (w 0x10d636684070e05 0x2f82221c1ad17bd 0x51c0cf41f583ea 0x67e0b18c2e828f)))) (q (q (q (w 0xdfa223c58d16f1 0x5a41ee437f8a22 0x11262c4872a87bb 0x253222ac92313d1) (w 0x16241aa44579246 0xdd60b1837486ab 0x93a04ec1630139 0x90c1ee424f8b22)) (q (w 0x9e62c4827888c7 0xf6641683d91039 0x266a1e0c3c100d5 0x1bac41687ed17f2) (w 0xed421986a888ef 0x7a45e9449990fe 0x129e26c87fa893f 0x149a260c0cf13a5))) (q (q (w 0x24ac60e44c58666 0x137e40087ff1006 0x139e17582e917a9 0x2f52290c2fb188d) (w 0x340ba453385f6 0x2940b68069000e 0x7ac491855505d2 0x5d61388152814b)) (q (w 0xdba209c68f0825 0x10143ca4535831a 0x4131453b8f26 0x63448686568003) (w 0x12e625c850c84c7 0x11c2adc23b0645 0x200c20287f28afb 0x8cc11685328b4b)))))) (q (q (q (q (q (w 0x114c2d945338646 0x280410645b38a62 0x8440d882da8b6f 0x17460b185da8b83) (w 0x311a2e9cb77041d 0x176e2e68bd5080a 0x16229dc53b0f45 0xbdc19245df8302)) (q (w 0x17ee17c8650864b 0x3ca302c2730875 0xb9a307c0c1026e 0x3ca30bc1cd04e2) (w 0x1702311c0f512b6 0xe404c45c18b62 0xa26144831a8073 0x5360a5814d0a3d))) (q (q (w 0x177a312c3bf12a5 0x7944b845df846e 0x604107425184a2 0x2ff2314c2370c4f) (w 0x262416c46398176 0x9c36946518c02 0x19760c88a0e8cab 0x62c337c08d0da5)) (q (w 0x19e611085048ce3 0x1c233ec217041d 0x261c3f941ed83da 0x2e0233fc7eb0fda) (w 0x30f4252848d0346 0x1a5e0e58ae08d2b 0xcd4199801315f9 0x1a9608984248d3f)))) (q (q (q (w 0x234a354c8471372 0x2ce43db46af82ee 0x9e645882788d6f 0x129c3fe47018b7a) (w 0xbfc5c98bf2894f 0x2e7a383c13905f6 0xb6c1dc86010c82 0x5942378a768e17)) (q (w 0x8f4109470d88da 0x1cd61a08ab88e57 0x1cde2c985970f6d 0x1ce6623858f17a9) (w 0x6dc1c9858f0ff5 0x1a323a0c2d3008e 0x41454e4759836a 0x1b0c0bb86b08ebf))) (q (q (w 0x1b0e08a81548d63 0x1b0a090c1850241 0x129c4014117822e 0x1b0e17a800c894f) (w 0x7f22f3c2bb0bcd 0x5dc3c241fd842e 0xe544014769903a 0x12542f341db83b6)) (q (w 0x2fcc0de43958c16 0x1ebe61c8c0c837b 0x20ca3e1c0271829 0x164c2c4882b0a22) (w 0x1f2643a812e8f8f 0x1dc2262c3350989 0x5dc10e47cf98a2 0xf7612083dc843b))))) (q (q (q (q (w 0xf323e9c8c707f1 0xa40cc437986f2 0x286414783c6879b 0x8421e3cabf0ad2) (w 0x31223efc20f1292 0x382403c12f108e 0xaac1548c0f16ca 0xbac1bf892317ea)) (q (w 0x1de462787e8904b 0x210e5c885689053 0x211604d806d0281 0x38242bc1030261) (w 0x16a242fc0030016 0x3b2144c43d0512 0x211404f443d89de 0x21a62a58634908b))) (q (q (w 0x2f1a121c24301d9 0xdcc01f48718016 0x16462c88a3a807f 0xea410948738596) (w 0x22262c98056910b 0x543f780570dd9 0x1f1c418488b8ffe 0x62c43b488f8b1e)) (q (w 0x226e04088fc912f 0x1eca451c271180d 0x9c40a748af88a6 0x22e615682ab0316) (w 0x1eb2460c18d0921 0x329448048c38096 0xafc1fc48cd8e6e 0xafe2d58631054a)))) (q (q (q (w 0x5ec1e2837d0c79 0x11fc5cf842707a2 0x17f44328641126a 0x260c22985ff0c02) (w 0x1a340b887b904be 0x15bc48085550f6a 0x1ecc3d687a70e46 0xc1437e81090502)) (q (w 0x1c2c29543c5916e 0x1334268845f0362 0x10ac4c68109078a 0xa2c4be85690dfa) (w 0x12c459b8291060a 0x142458d83b70926 0x1ec445b890113ba 0x27ba1e2c7ad0e6e))) (q (q (w 0x241c34e8a190412 0x15a41e2898d0ee6 0xa44145897d0f1a 0xedc2588b3705e6) (w 0x14344ee85091636 0x1ec43d487ad0e6e 0x1821e2c8b71202 0x241c1c68209040a)) (q (w 0xefc58b40618516 0xa641fa42098772 0x16c4318831705b2 0x1bdc321863f0c22) (w 0x54030877b0412 0x85c3e287e307c2 0x1c14084828b0856 0xe7c2b483fb0b2e))))))) (q (q (q (q (q (q (w 0x15a43a9898d069a 0xedc22288b5188e 0x1f143fb858114ce 0x12c458d88b70a1a) (w 0x165c2ca87fd0a12 0x2812030c901078a 0xefc28c867b10ea 0x1fec37084530fc6)) (q (w 0xc1c26980150e0a 0x117c3ff81e30462 0x152c29f8c47069a 0x12c4030852f0a9a) (w 0x27742848b1b0ff2 0x1fdc45b89010a1a 0x165c2ca87fd0f8a 0x12c42b34061878a))) (q (q (w 0x2a3424b8c468213 0x9320f1c7c51502 0x8dc3ff8047173a 0x218c287853f0d7a) (w 0x1f8c37084b10212 0x201c4638bd6849b 0x1a341798171060a 0x33c2b48ca507f6)) (q (w 0x311c63386e10fc6 0x13b427081e3049a 0x1eb42ca87fd09de 0x18423888b71202) (w 0x190c43a84c083c7 0x1ee437e83bf173e 0xbcc56683050f1a 0x1a343d586d9069a)))) (q (q (q (w 0x159c4668a81095e 0x11c44808c670ad2 0x1cdc27087a909da 0x78c2cb88b700c2) (w 0x9342418b36849b 0x165c03088b709de 0xa660f189010e6e 0x68c28c848d115d)) (q (w 0x2554084850f0a5e 0x12c43da828d0c5e 0x2404277824d166e 0x1cdc2708461080e) (w 0x1ee41df88b700c2 0x4260f185970532 0x1d5c33386a31301 0x6e403980790c66))) (q (q (w 0x114c35a80cf06b2 0xd3c24587b310c6 0xa643dc84610212 0x13843da84d7080e) (w 0x13bc1268b370962 0x240439b8061116e 0x1b640f185970f56 0x1ea41268b371942)) (q (w 0x1cdc2cb84ef09da 0x22dc030847103c6 0x196c14640619202 0x78e1df84288213) (w 0x93628481ab0a19 0xa660678be91365 0xc5e006800717a1 0x314c3fd439f975a))))) (q (q (q (q (w 0xefc3f643c58d7a 0x109e468851887a3 0x1772246c25f0f3d 0x1aaa260c17704be) (w 0x3443b944d3894a 0x29fc08e45198db2 0x44006800709da 0x15344b589dd17e6)) (q (w 0x12943558a3108e6 0x2b2208ec63510d2 0x15ac2578ab709da 0x146c14b831e8bbb) (w 0x181c4c5893508fe 0x1440f0885b117a 0x124c03085690a5e 0x23bc0768453166e))) (q (q (w 0x25c4003866b01ca 0x340088bd317e6 0x313427c8ab70962 0x143410b856b0962) (w 0x47424b83b70bba 0x1f342c587d0852f 0x138443743b7877e 0x1f0460887d9076e)) (q (w 0x18414b8335067e 0xefc543411d823a 0xcfe0c08950852f 0xb621dbc35108f9) (w 0x44c28f867b0b62 0x162e595821288fb 0x22022eec65b07f1 0x8844b045fd80c2)))) (q (q (q (w 0xa44145852a8c5f 0x12260e184888c67 0x2bb42438a550b99 0x18d60e68c89041e) (w 0x31ea31ec2f51991 0x156400a8089190e 0x172231fc163003e 0x2cd22e4c137006e)) (q (w 0x9c07c46ab86ee 0x172601b81370b92 0xdc407980c70831 0x32c4e8868a81e7) (w 0x143c24980f30ac2 0x2c8454087f111ae 0xdc09b87e70f82 0x1cc00f82ed00c2))) (q (q (w 0x5f2079c5c907f6 0x1bc54087f111ae 0x1843f387c10d17 0xfec00f82ed0f56) (w 0x28407987ed0b92 0x4aa050c037026e 0x1d3c215815b0182 0x24c334864f089e)) (q (w 0xfec04380a1042e 0x1f8c09b87c10b92 0xbb43d58061006e 0x262049c63f003e) (w 0x4dc3f387c10d16 0xbb43d58061006e 0x262050c093003e 0x304073802d0d56)))))) (q (q (q (q (q (w 0x28407d80f9018e 0x4dc3f387c10356 0x4dc04f8093006e 0x27a050c093006e) (w 0x4dc05087ed09e2 0x286049803702c6 0xfec01b813701f5 0xb41bb40f38142)) (q (w 0x1bc07c815b069a 0x27c04c81ab00ca 0xfec07980c70182 0x1f9c3e080930142) (w 0xd32032c037026e 0x19431e406f8072 0xbdc3f94065803e 0x325c3f9409389b2))) (q (q (w 0x162a049c4d90126 0x17340c281210752 0x173204fc7e705d6 0x106a050c2e905d6) (w 0x122c1b680c7802a 0x83a079c4ad1462 0x11c33382170d46 0x121c02d86a11082)) (q (w 0xba434d80610f56 0x114422d87eb0126 0xdb600f816315d6 0x15d4158844114e5) (w 0x1a4411489c90cfe 0x160c42d88410c22 0x76417b87030fe6 0x1f942e6863d0126)))) (q (q (q (w 0x155427c85130e5a 0x6c457640938fd6 0x210433382170986 0x1fca114c4d90d42) (w 0x2e1c2288229121e 0x1843f58093095a 0x2f3a04fc09f0f56 0xdde0e682298912)) (q (w 0x1de404f845b0cc2 0x27e1b684f9003e 0x3cc2e681f31159 0x3ce22d8b1d0a82) (w 0xbac03080930f55 0x16c3d5409382c2 0x13642c389fe8883 0x159c3f9852f09e3))) (q (q (w 0x1734256844105de 0x1d7407987eb0126 0xdb400f8779013e 0x327c64787aa8127) (w 0x216c30886910fc6 0x1fc42c6801f0b06 0x27e3f987eb0126 0x27c079c2ef003d)) (q (w 0x27c46b8968813f 0x541ad409f8126 0xd6e17787f30fc6 0x1de41ad83a10f55) (w 0x1d7400f80930fe2 0x6141fb8aec8127 0x23c40f985cd06b7 0x116c0b88093039a))))) (q (q (q (q (w 0x111a049c01f013e 0x179c2d6816f0cfa 0x125418d860b0c1a 0x1fc403087ab11ae) (w 0x2f3c26b839705de 0x7c3bc81cd099e 0x27e04987e909f2 0x31ea1b6cc870d01)) (q (w 0x21043d543a1811a 0xa242bc43f78b0e 0x1a442c186110762 0x89c3f1858710b6) (w 0x1efc39687e507ee 0x1fcc3d584d9033a 0x261c21c8702844f 0x7c42d869105da))) (q (q (w 0x1fac11387f30b0e 0x83a04fc161013e 0x23bc16f8227873a 0x3cc03087ab194e) (w 0x24c27c836d013e 0x83a04fc01f02e2 0xdb4144c211079a 0x5c404f85cd037e)) (q (w 0x2ed204fc093003e 0x85c1b6801f05d2 0x3f421c8c1e86db 0x131c23f43cd8ece) (w 0x1c0a220c58707ef 0x148c3b383cd0ab2 0x110424a87f1157a 0x11443f484f90b0e)))) (q (q (q (w 0x1a340e6820f02de 0x1fc41ca831a879b 0xe7403087ab11ae 0x1de41e687f305de) (w 0x60c0b787e909f2 0x7341b68289041e 0x24c00f809f0d1a 0x27e014819a8127)) (q (w 0x278a1b6c2450141 0xe5609e87031882 0xe521b6c36d003d 0x7c1b6832305da) (w 0xe56540886086db 0x21d41768af30e05 0x294c00f85870b06 0xbbc3f943cd8eba))) (q (q (w 0xf3600f83cd0883 0xf343f1859306d9 0x544d586de86db 0x1eac11087790fc6) (w 0x18ba1b6c75d06da 0x18442d43cd8b2a 0xce41e784fa888f 0x10cc22783b1075a)) (q (w 0x1843df87e50fc6 0x1eac3bc82bb0572 0xce638184470c8e 0x1b7c19c80650d01) (w 0x252c3d587790572 0x18442d80610f56 0x63e0c78c8480cb 0x1fac1778c9f0fe5)))))))) (q (q (q (q (q (q (q (w 0x7c42d86910fc6 0x164c3f1433980ca 0x24c1b643398672 0x2f3c615845e8127) (w 0xbac0e682ef0142 0x13e403283390126 0x25c2032c01f06da 0x163c3f14093839a)) (q (w 0xce40798cb48673 0xd8428543398aaa 0x6fc26184d705e6 0x2a042b643618362) (w 0xae4276857b0dbe 0xd843ef831b0a16 0x7c3f387790f82 0x199c42d86070f56))) (q (q (w 0x1fb428880610d42 0xbcc644436180ca 0x7c3f4845306c2 0xd8603287ed0fd6) (w 0x12944b58a850b99 0xce43f88361170e 0x1fb400f87ef0126 0x32943f8409380ca)) (q (w 0x2afc14886728673 0x1fb43f880930672 0x93c3d5433980ca 0x1fb43bc82170476) (w 0x213c4e4436180ca 0x16142aa87ab11ae 0x235c42d886c86db 0x124c05083ad8aaa)))) (q (q (q (w 0x2f641b08c270a1e 0x1fb400f83390b0a 0xce604987f300ca 0x1c0c3f1843f1839) (w 0xd863f9801f05da 0x143c223c4930759 0x1fcc2c280650fda 0x13ec10b824e89f7)) (q (w 0x1fbc3bc83610f56 0x2e0414443618126 0x4ca27dc0650fda 0x11fc28d81fb053a) (w 0x124c43a8865126a 0x114c2c186a1117a 0x7343f5850f1082 0x1843d5895d09f6))) (q (q (w 0x1fb400f87ef0ef2 0x1fc419c87e900ca 0x2e04050450b86c2 0x1fc428585858476) (w 0x1943f6801f06c2 0x1fb42c2801e86c3 0x32bc350450b80ca 0x6c40e687eb08a6)) (q (w 0x1943f6801f09f6 0x1fc428580610fd2 0x1eac4ae87f30a62 0x14c43f8850b00c2) (w 0x24c3f9833906c2 0x10e44a140938fde 0x18f43d588d70e06 0x58c3f98bd90142))))) (q (q (q (q (w 0x18d41488ca50fe2 0x118403287ed08be 0x18d4179801f0126 0x7c049846108be) (w 0x1732049c0650fda 0x117c17982f70cee 0x1943f68461003e 0x85c24988508673)) (q (w 0x1ca21b0c50d0a12 0x67c26b87f117b2 0x1fb400f80a1158a 0xce43f9845f00ca) (w 0xaec5ec8318833f 0x14bc65243198fe6 0xc643f889e70aea 0x1843f9845f09ae))) (q (q (w 0x19cc55f43198f56 0x13ee3f88439994a 0x13ec15d8bd906c1 0x1eac030845f0632) (w 0x1943f68339033e 0x18422343198ef2 0x143c10b88a8888f 0x1fb43f88bd9088e)) (q (w 0x1eac19c87f300ca 0x1fb422f8cc5033e 0x15d20cfc31900ca 0x28425887f117b2) (w 0x2f641d643198fe6 0xc6626b83188673 0x143c10b88a90f55 0xeb63f980650fda)))) (q (q (q (w 0x294c41480151881 0x67c049875d14ee 0x13ee12380a0888f 0x1fb4287801f075a) (w 0x91c22343ad80ca 0x1fb4287821714b2 0x2a0436f444780ca 0x25843f882b9023a)) (q (w 0x13b422387ab049e 0x1f9c3bc87c1075a 0x1fb428782170a12 0x32645ec424f80ca) (w 0x13bc64b436186c2 0x1eac46b83610672 0x1fc42548493003e 0x1943f6824f094a))) (q (q (w 0x93c25480a086c3 0xeb600f80650fda 0x4cc5798c571881 0xd861d68360888f) (w 0x1fbc3f584c70041 0x9740fe8970875b 0x1abc0a48130898f 0x28f4069812e8293)) (q (w 0x175c0a4807d014e 0x17341408a9113e2 0x85c10c850d09ca 0xce43f884b11082) (w 0x1efc39687e50f56 0x21d425e801f05a6 0xeb42c185e5098e 0x1de40bb824f0926)))))) (q (q (q (q (q (w 0x1d740cf83610fd2 0x1f603287ed0126 0xc6428681fd099d 0x1a442f284c700fa) (w 0x5dc1d6885b0b06 0x93c24983610fd2 0x1943f68779003e 0x1f60cf80930eba)) (q (w 0x1104049c5890fc5 0x1f603e8061003e 0x25a2069c0611475 0x120c46b414981e6) (w 0x1943f685cd0292 0x7c17980f300fa 0x329a079c01f05ee 0x3cc3f980930962))) (q (q (w 0x5263d580650fda 0x99c22c86190bd1 0xa7c151847f0152 0x24c23c419f82ee) (w 0x1b7a0fec7ab0fe6 0x1eac0fe82b9002a 0x7f60fb80f30ef2 0x1fcc0498883088d)) (q (w 0x1b7c13e8a5301e6 0xc8c25887f10582 0x1de403287ed048e 0x157429b819e8433) (w 0x67e34385ab1316 0x4f43f18b8f14d1 0x8640cf88bc849f 0x1f428982d30ef2)))) (q (q (q (w 0x124c07987f30126 0x1fa400f84b10fe2 0x67e03287ed0952 0x86c25f88930b41) (w 0x80410181330376 0x62435d8a530202 0x21d4432824f08fe 0x1a8432386910bca)) (q (w 0x5dc0cf885b0b06 0x1c0c3f887e90646 0x67412384b10952 0x1f940fe80a105da) (w 0x24c3bc87bf0e5a 0x1943f680f30fe6 0x14a2080c493003e 0x7340c4c2df0d1a))) (q (q (w 0x239405084a90fbe 0x1943f6807d05a6 0x67600f8101008e 0x85c65281890511) (w 0x1cf418d831d11ae 0x24c03e84bd0292 0x1943f680f30fe6 0x1eac00f8101008e)) (q (w 0x25741444149833a 0x1eac07987f30126 0x5243f581cd033a 0x62600f8101008e) (w 0x116c24481710625 0x3cc03e863d0312 0x67400f8101008e 0x83a0c4c1490fd6))))) (q (q (q (q (w 0x7340c48237034e 0x40402381490fd6 0x52603287ed003e 0x12a43f880a106d9) (w 0x1fb400f87e911f6 0x124c07987f300ca 0x16d2050c1490a5e 0xb7c2e6868d0962)) (q (w 0x32243ef81bf039a 0x3cc03e8101008e 0xa4400f80650fda 0x1f605084750292) (w 0x2572050c0730b85 0x24e07987f30126 0x1fb404984fb0f55 0x1fb200fc01f00ca))) (q (q (w 0x7c03e80650a1e 0xbd41788b30803f 0xf3c024861480cb 0xe2c37b85c50156) (w 0x16bc09880190c82 0xda408189e11102 0x100c30e40199376 0x1a0c497407d87fa)) (q (w 0x20e41f940938c0e 0xbcc17b806a8157 0x203460640f38302 0xb8415541018302) (w 0x96422b83d88293 0x133c45e89350556 0x1840a489a308be 0x40417581f303ca)))) (q (q (q (w 0x3ce15680f3031a 0x1aa080c06113c1 0x60408082e905d6 0x32c17380fd0552) (w 0x20ec3db414981e6 0x1cc10b8b2d00c2 0x9a41538215041e 0x32c40687d50292)) (q (w 0x11da0a4c0f31146 0xb2c42d80a30d06 0xe3415486eb0302 0xb8c16f882d101a) (w 0x5240e587b700c2 0x1a344da40a38faa 0x734538818d0e2e 0x247c18b41898396))) (q (q (w 0x20343ea80a305d2 0x5240798189037e 0x82c10389508147 0x28e0a487d50146) (w 0x302c0c488a30c99 0x25745b5414981e6 0x114c14b418981e6 0x6345db881d0a5e)) (q (w 0x1f540c48afb0552 0x52441580a301e6 0x19320a4c7ed1046 0x3cc0e688a30f86) (w 0x1840a487b68313 0xa4403541498312 0xaa40c08189976e 0xbac07987d515f6))))))) (q (q (q (q (q (q (w 0xb7c106419d8146 0x9c1548269165a 0x1f540ce80050056 0x5260a480f3101a) (w 0x6760a481cb05c9 0xbac0f580610b6d 0x32c406819d17ea 0xaa40a481cb01e6)) (q (w 0x52648c814881e7 0x28c0a481eb0311 0x1e32079c0f30302 0x1e7a0a4c7a30576) (w 0x15fc27a41898226 0x294191419d83e6 0x67e2c38880814b 0x26a0ddca6d0239))) (q (q (w 0x36c3f7403b8076 0xe140e784d483fb 0x86608187108403 0x97210dc0cd140d) (w 0x1e41ff424f8bee 0x8440d1887684cf 0x37c4e3429f839a 0x3dc04a80f485c3)) (q (w 0x32c0ed8920812b 0x9cc1bf82ef00e6 0x3d417580e481eb 0x32aa07ac92304d2) (w 0x3d607a806100e6 0x12dc1a1837100b9 0x17613482730d12 0x83c171c23101c9)))) (q (q (q (w 0x38218cc2690c52 0xcbc1d5431b802a 0x54c07a83398662 0xb7c3e1436184e2) (w 0x15ec58d436d86c2 0x19d4490425384a6 0x222436243ad8612 0x1e452986a70d7a)) (q (w 0x164c1e8851c879f 0x25543188bd70f8e 0xf3c09985bd0b7e 0x94c02383ad0a22) (w 0x12a129c52f07f6 0x18c43038bd7063a 0x18445e885b008e 0x6bc10b8253048a))) (q (q (w 0x94e1b8856707f6 0x94c18ec2f7000d 0x9cc12c83710d12 0x248c01182a70196) (w 0x9a41b080df06da 0x117425a831c84a7 0x248c12985690ad6 0x94e13483610686)) (q (w 0x14bc080841f0a39 0xe1c1a3841b0ad2 0x2f5c4dd83090756 0xb45e180cb04b2) (w 0x24d431880df04a6 0x4061398361117a 0x12c08e805b0821 0x1fe218ec3fb0612))))) (q (q (q (q (w 0xc7409a43ad9222 0x15a4297851b075a 0x22f449a810107f6 0xc761b080df04b2) (w 0x20941e7c2ef03b5 0x9cc1b080df00c2 0xf4418e888a87a3 0x1a3a18ec36d04e6)) (q (w 0xf663ff87ef172a 0x11741a383870755 0xf4408083fb0ad2 0xf642b7802d1786) (w 0x9cc1b080df063a 0x2f5c24c844e8203 0x7d4318864b0352 0xbe445e88810282))) (q (q (w 0xbbc2c083fb00c2 0x1d4c2a5856912ea 0x117c49185d509d2 0x20bc41280608353) (w 0x1fcc378888900ae 0x2406581a91006 0x37c129836d1786 0x6a61b082730202)) (q (w 0x94e2588b23000d 0x1740b082df179d 0x6a42b7868904a6 0x117c49182690202) (w 0xdb4023827306c2 0x1ffc56e87e28203 0x1fcc597812e8353 0x1bb4444882a84a7)))) (q (q (q (w 0x154a129c25315ba 0x5040f88719012e 0x3f46018b5115f2 0x6a4184804b04a6) (w 0x12e13981db04b2 0x1f8a04bc4490269 0x14bc04b87ff052e 0x9cc02583fb0ad2)) (q (w 0x248c0118bc30196 0xbdc0ed80df008e 0x11845f984a5038e 0x124424784ad08a2) (w 0x9a4139836d0202 0x8e1b0802d054e 0x1ffc3f189130c11 0x76c17683091256))) (q (q (w 0x12e023827305de 0x1eaa04bc39b1741 0x72c18c41018372 0x7c654080e0838f) (w 0xc6a129c347018d 0x248c0e3800304e2 0x6a20e3c2a70046 0x19e20d4c7ff075a)) (q (w 0x1843d687fd094e 0xc6620887fc852f 0x17c410681ab00b9 0x9a4139868901ea) (w 0x8c0e581c7054e 0xe0c48283aa81eb 0x3c00181f10682 0xc94172831a838f)))))) (q (q (q (q (q (w 0x8c491800305be 0x3d418d41f184e2 0x9c4011800303e2 0x19c0a080988047) (w 0x110c25680e50d86 0x2252033c003002a 0x1ba437880998442 0x2643f540f58dd6)) (q (w 0x3d402b87f30fda 0x2c3a04cc1db052e 0x216c336809903a2 0x230c033845f0133) (w 0x76c1398269008e 0xd140258493002a 0x69c361404b802a 0x19e05282ad027e))) (q (q (w 0xab422a84870131 0x76c02388c30926 0x19e00a834500ce 0x9cc03380830095) (w 0x9cc344802304d2 0x17c402e404b84d2 0x12c0e5808b05ca 0x2b5c49183168097)) (q (w 0x9a40e5808b0bbe 0x10e40cb405d801e 0x8c1348273055a 0x12c02e8c250006) (w 0x115a025c26904e6 0x121c344405d9836 0x309402e82ac80cf 0x8c134827301ca)))) (q (q (q (w 0x26618484de80bb 0xbb41778af104e6 0x18a45d940f5808e 0x3d616f80f50476) (w 0x201461b84d90b65 0x2fcc0348535179e 0x964072875101da 0x1a4119862680d3)) (q (w 0x1a613482730146 0x3d40348099008d 0xbac13982df05da 0x133a034c2ef15e2) (w 0x2c2402e4099839a 0xbac17780690aaa 0xba40c0817280bb 0x2c24174817280d3))) (q (q (w 0x1cc2f040a38aaa 0x302403881b10076 0x217c09f833b0682 0x1504176841b01c2) (w 0x68c344856b0ace 0x11c0518163034e 0x32c0b7869d014a 0xbac03480150556)) (q (w 0x17415485551612 0x244c60f40a385de 0xc24401892b09be 0xbbc1768af1008e) (w 0xaa417580a300d2 0xf94406406980ba 0x185c10284b9186e 0x20645f880b51812))))) (q (q (q (q (w 0x5ac239846d13b6 0x8e41e040a582ca 0x72c17388710476 0x1c2421f80a5029e) (w 0x1a7415582a905da 0x594175816b0f96 0x1d8c60c82ef1032 0x1fdc40a858f0612)) (q (w 0x176051805d00d2 0x75a034c233067d 0x164107895110de 0x5ca051c2330302) (w 0xc0c17e80a30692 0x2542052c05d0602 0x8cc0c085d1098a 0xc042bd82fd02e6))) (q (q (w 0x29402e80e588e2 0x193c43a86f4814b 0x1bbc3f88b8f089e 0x1e8c21885330272) (w 0x29441a8af100ba 0x204c578801881eb 0x20d4218874b0fb6 0x3d402e87a30e26)) (q (w 0x10142e640f5814a 0x5063a884311376 0x6042e8865912a1 0x1c0a0a0c1410466) (w 0x1efc39687e50032 0x9b43568710829f 0x298c15541d184b2 0xefc43a85b103a2)))) (q (q (q (w 0x101422789d90c9e 0xaaa0a7c113029e 0xbec0a741d184da 0x50405280f515e2) (w 0x11c0528af101ea 0xbec495414f80ba 0x2bc407a8141029e 0x53e02e8047014a)) (q (w 0x3d457882fb0281 0x7c602e8047014a 0x9b415580cb100d 0xefc3c9420580ba) (w 0x1bec52b82050f42 0x193c43a814103e2 0x10c422786470c76 0x3d4578814f0f4a))) (q (q (w 0x14ec02e8047014a 0x1e4a0a0c05d029e 0x3d602e80f5080a 0x3c20a7ca050dad) (w 0x21f44bf85390116 0x295c1df87a1029e 0x1e4417f86fb020a 0x1e4c32788750c92)) (q (w 0x3d422786470c76 0x2bc40a087a50862 0x3c602e8047014a 0x29457880731965) (w 0x11c0a080f112fe 0x3c65788880814b 0x7cc441850d03b5 0x1c5207ac22d0602))))))))) (q (q (q (q (q (q (q (q (w 0x15aa0a0c7a510ae 0xa9c1fd80f704aa 0x150419b8a650162 0x2edc22a868d0a5e) (w 0x24ac09f850d125a 0x5042c48089074e 0x25fc1078073031a 0xc8c5dd81e503e6)) (q (w 0x59c02e830105fe 0x29407a822d02c2 0x67c3fe40b183ee 0x1cc42b85af0a1a) (w 0x7cc4bf88030e0a 0x1e54116830105fe 0x2bc2058c05d0162 0x32c50340f597b6))) (q (q (w 0x1c141048a568283 0xbf417d82911006 0x1a462387e30516 0x16f447980b10f8a) (w 0x1743ca80cb108e 0x1f140348c47177a 0x7dc052414f8162 0x10c4354419f829e)) (q (w 0x1c45f141f1877e 0x106c09f885f068e 0x15a425780ef007e 0x2c40cf869b157a) (w 0xbec5dd8bbd02c6 0xfe1908291120e 0x634486811b0cad 0x67a01fc16b007e)))) (q (q (q (w 0x241c148811b157a 0x5ac01f857d0646 0x248c0b9403f83ee 0x294077c03f0162) (w 0x2960a78b9303ee 0xab4009813901c1 0x1a407283111776 0x3bc11981810146)) (q (w 0x2c401f80a5033e 0x31c2b5403f80ba 0x13dc0d38341068e 0x38405b876f0552) (w 0x13da034c03f002a 0x150420d83411252 0x69c2b585670d12 0xfc00a8069055a))) (q (q (w 0x1a62aa8b0902e6 0x1e5435e80790599 0x76c0e983090ff6 0x159c4e686890a46) (w 0xab412c816f034e 0x17401f80470556 0xc240a087948147 0x28c3b780a583b6)) (q (w 0x5cc0d9804700d2 0x17418885551612 0x2941564069807e 0x1a40c3876f0147) (w 0x5cc01f805d008e 0x28a034c5551612 0x11c03481a3048e 0x2c240b9803f00ba))))) (q (q (q (q (w 0x28845cb40698aaa 0x26a051c09d0346 0x6b45e1862d03ea 0x217c070813f07c2) (w 0x2e5c05b853f121e 0xfc00a82a9055a 0x144405183030646 0x1742aa8b0902e6)) (q (w 0xd6437540a580d2 0xc242c987c70fda 0x1f8c1ac87fe8163 0xec03980b10dc2) (w 0x11c42f813f00e2 0xc0c19183fb0a22 0xdd420d83410676 0x2c601f801500ba))) (q (q (w 0x127427f8b130cf5 0x19941d6851b036e 0x1ff43fc87ff0ff6 0x17401f80470f2a) (w 0xb5c2298938816f 0x1e7c40e81dd1046 0x2dc18485930f8e 0x11c05882ab04b2)) (q (w 0x17404e8511007e 0x152c2bd82b503a6 0x29455e839d0a5e 0x1a4288809d0146) (w 0x2c2402e803f02e6 0x33c3f140698aaa 0x18042d7809d908e 0x54370811305b2)))) (q (q (q (w 0x28e02e803f0f2a 0x29635e88370d25 0x1fec0e988f100cd 0x274c2de88b11262) (w 0xc040f281f30206 0x11c052813b0e0a 0x28643fe805d0f2a 0xaa40b7803f02c2)) (q (w 0x28c12c82ab0196 0x19e03481c900d2 0x76a051c1c900d1 0x19c18480a30602) (w 0x19e034803f008e 0x1e54034c1a10fc5 0xc2400a86e10147 0x11c03388ff0163))) (q (q (w 0x220205bc05d007e 0x3be12580e581ea 0xaa43fd81a716b1 0xb6416d8259036e) (w 0x3bc6238a6112ca 0x16bc08980b70496 0x19c04e85bd1162 0x11c3ca80150dc2)) (q (w 0x3c2077c05d007e 0x311c455813f0606 0x1b8404e85af016e 0x19c0778795002a) (w 0x392077c05d007e 0x2742d780ef0482 0x1743ca80b700ce 0x27601f80150dc2)))))) (q (q (q (q (q (w 0x2bc2072c24101e9 0x2054072817304c2 0x11c04e83090b1e 0x2de05b8067007e) (w 0x2dc3a089c50fe1 0x1e8c37783030e26 0x274184858f15e2 0x5402e804700ce)) (q (w 0x2bc40344067807e 0x96413681a880d3 0x32942b48a1907f6 0xa443f180cf00d2) (w 0x58c00a87950dc2 0x17401f806705fa 0x1bfc1b389c280d3 0x16243d286f10fe6))) (q (q (w 0x11c17e80690612 0x174033803f002a 0x27617e806680d3 0x1fca05bc16301d5) (w 0xf1c41983fb0532 0x2bc437886ff016e 0x5402383090b12 0x1a404e806702c6)) (q (w 0xde2075c05d007e 0x2de0b180b7194a 0x54370805d0145 0xa4405b8af1007e) (w 0x27401f806701d6 0x163c3ca406980d2 0x76a04ec3930e82 0x19e034806705fa)))) (q (q (q (w 0x174a034c2390645 0x71a051cb310302 0x163c36440b78106 0x40c13340eb8d7a) (w 0x19c058804681df 0xab201fc05d007e 0x1ee2011c2a90046 0x1ed43d987ab0c4a)) (q (w 0x2c62588b8280bb 0x8a078c237184d 0x11c424f40f5830e 0x4ee44780608237) (w 0x149a033c06700c1 0x165462e41418a7e 0x67e2c48aa2829f 0x3282033c0671185))) (q (q (w 0x7cc04c41c782ca 0x81612786be8393 0x6ea104c16d062d 0x162450941bb8a22) (w 0x5f62cb817c841b 0x1072005c00b016d 0x39403040b78b1a 0x8e6256868c81cb)) (q (w 0x2fca12ac90b07e9 0x98625682f705e6 0x1e8a133c2170bb1 0xfda14bc79f0b1a) (w 0xa663fc87ff075a 0xc3215ac4070d1d 0x1c0444642d997b6 0x44c4e0888c8613))))) (q (q (q (q (w 0x1b8410d8794862f 0x70c144431b8ef6 0xc960d182ac863b 0xcde36981c10429) (w 0xa9415182830811 0x5260a487708507 0x1e143db82bb1059 0x6621980188677)) (q (w 0x18b21a0c3e30aa1 0x8d4568434583e6 0xd660c08a708693 0xb8a1b0c14312b1) (w 0x46c26a42e3846e 0x21f4028436d899a 0x36c3c043798786 0x41c01f801e8727))) (q (q (w 0xf062a18b1c820f 0xf521e3c4930bf1 0x135c34243d186d2 0x25bc41343d58a1a) (w 0x95a1ecc7b50f06 0x95e0b28169156e 0x190a1f2c1131891 0x16f21f9c4250f92)) (q (w 0x1bcc53543f78086 0x9642a243ff800a 0x1f744da852d0e3a 0x3c00987c10f52) (w 0x18419a80090666 0x2bcc24d86f88813 0x107606d87888823 0x20ac41186251039)))) (q (q (q (w 0x2ef410444258fda 0x30a4027443992fe 0x1e74229879a809f 0x110e5b087828883) (w 0x1d9a223c2890029 0xe541f044599122 0x2fd415743958a7e 0x2b5442a834c88bb)) (q (w 0x8c13f82a888ef 0x120e01f806688f3 0xb7436c82591675 0xfc43a85b11366) (w 0x1e3403085830362 0xfc392818b190a 0xb7601f878d0226 0xb74241c483008d))) (q (q (w 0x1226046889685bb 0x1eac16e87250906 0x16043de449d807e 0x135c304842b0ae2) (w 0x199c00084c3015a 0x1ecc25586a106fa 0x1ee423085150cba 0x1c8c3d38061052a)) (q (w 0x1ed416980170f56 0x302c142852f007e 0x5e0c58c850362 0x118432e8a9700b9) (w 0xfc03080171816 0x197454487b2802f 0x1ed403087b908c2 0x1ee41df8017007e))))))) (q (q (q (q (q (q (w 0x120c01f87ab1816 0x1eac39282dd093a 0x23143b04017807e 0x2b6001812680bb) (w 0x11944078beb0fc9 0x15c35e412788d6 0x2bd216ec6bb0d4e 0xfc030858300f2)) (q (w 0x18416e8047043e 0xab40c58015007e 0xdf60018005002e 0xdf61be802b0045) (w 0x119632e8c0b08c1 0x87c03c82cf0215 0x22042c182dd0b5e 0xfc0308047002a))) (q (q (w 0xc00280170217 0x3cc12b82e2859f 0xfc03082dd076a 0x1a7412c81a904d2) (w 0x22e40658b8f1816 0x62c10980090006 0xb3c046846510fa 0x122408541a986fa)) (q (w 0xc00280170352 0x200442687fc8217 0x6a640086e10596 0x95e2c18611175d) (w 0x5c12b80570fe1 0xfc0308003000a 0x95c02d86ea84af 0xc00280170352)))) (q (q (q (w 0xb2c0be41a9971e 0x207c40e87f90dce 0x1400b8b8f0352 0x2fec37741a98006) (w 0x11a12bc7f11062 0x10b408f41a98352 0xa344dd8351071e 0x17f432d8b8f0dc2)) (q (w 0x1b8c37386db0dda 0x23c01f80610dbe 0x24a08fc4f90216 0xfc0308b8f10b6) (w 0xc0028017023e 0x1fc402b88008127 0x1840d4811f0126 0x24e00a8c0b007e))) (q (q (w 0x1fb41658a4d0819 0x47e415882d0dd6 0x9245588bf50551 0x11945a0805b023e) (w 0xa1c156846f0196 0x24c0c8835d1552 0x5c01f8061008e 0x24e0858003000a)) (q (w 0x30d2056c0ad0975 0xaa412b82690596 0x1400b8b8f12c2 0x84c10b88fd0006) (w 0xfc03088810cb6 0x21c049818b170a 0x1a3400286050216 0x2e1439580ad1552))))) (q (q (q (q (w 0x62c08588cb010e 0x176c14640ad8126 0x11740b587e71022 0xcc4cf8031069e) (w 0x220432d80ad01be 0x24c0c58b8511fa 0x42c043803f00c2 0x4dc42585688127)) (q (w 0x31a056c0f901ee 0xcc0568417082a 0x2400188b90216 0xce04980df0556) (w 0x2423182f708ad 0x115c2a58abc815b 0x47c1d98844823f 0x9a40128087015a))) (q (q (w 0x302c0118a19181e 0x24c07a810b007e 0x64401140ad8066 0x2fea056c093015a) (w 0x17f432d856507f6 0x1f9c37289db01da 0x5ac236847302d2 0x24c07a803f015a)) (q (w 0x62c01140338066 0x1a019c0930066 0xc0198b4b1246 0xc2a049c08d0316) (w 0x6ac2e880ad921e 0xcc5a5803f0126 0x2340c582130006 0x24c0c589068127)))) (q (q (q (w 0x3d61e287948127 0x200a085c0930029 0x1baa08fc7fd021e 0x16bc02d81891366) (w 0x11c083803f0bfa 0xcc0018005002e 0xfd200bc10b0126 0xc3c00340938cb6)) (q (w 0x42e34e8ab704da 0x9fa0c4c1a10de1 0xcc00281870216 0x1423c41878d3a) (w 0x58425880ac8323 0x61c0c88bcd0216 0x5e00b8033007e 0x21ea056c0030ce1))) (q (q (w 0x9cc4da843b0172 0x61e1c2875a8217 0x1842c785890099 0xc0458696809b) (w 0xc57380588323 0xa240f281d70a1e 0x83a0d0c23b1702 0x62e0c581bf0462)) (q (w 0x2c7a0d4c1631321 0x3fc3fc425787f6 0x9a60e585f081ff 0x2f9213fc26d0875) (w 0x12940d042878642 0xb3e5e082868343 0xf5216ec2ed027d 0x24ac14384b115e2)))))) (q (q (q (q (q (w 0x15bc287832305da 0xbb4388430b9782 0x1e1c2c188750ebe 0xc3e00a86ed007e) (w 0xc3c190c13b0ffd 0xd760668692861f 0x27820acc2b302b1 0x44c01f878703fa)) (q (w 0xc3e18787a10642 0xdf6431843d0a19 0xc3c0308b0d0f71 0xb2c4e443b38dda) (w 0x9744e788331062 0x113c3278611042e 0xf1618787b900c2 0x135c29785731065))) (q (q (w 0x12944ee8ca5113a 0xf1418f82cb1062 0x193c324861111ba 0xc3c3dc8061089e) (w 0x20cc5bd82048597 0x2044165842b0862 0x25ac54280ec840b 0x20cc4978831094a)) (q (w 0x184445e868f0d0e 0x814230858313f6 0x81618787b900c2 0x90e431824306f9) (w 0x9ac156800b0c89 0x5c08e81970486 0x20cc497883110c6 0x216c34786870c0e)))) (q (q (q (w 0x1844088205117a 0x20aa005c30f0f72 0x1ee43b5800b00b6 0x2e543f7400b861e) (w 0xecc3c386ed0016 0x87c03088408017 0x1dac18787b90d8e 0x2e00a87ff0016)) (q (w 0x83451d85b907a1 0xc2a0cbc43f1102 0x9c43b42058476 0x2464005420d8056) (w 0x1ab44598856843f 0x8ec4c28b268487 0x5840d385d284d7 0x1e8419085ca8597))) (q (q (w 0x36c3d787868617 0x6fc4f080cb0fde 0x2c40881b10616 0x2d72185c7ff0276) (w 0x1cc3d78ad711fa 0x32c06d81310f0e 0x204444089e10b5e 0xc2c3ff813b0016)) (q (w 0x1d84155430f8fde 0x1e1c4c083071022 0x36c38880731066 0x6465981f90196) (w 0xc3c3d087ef13c2 0x203c3eb87470616 0xc2e3ff813b0016 0x2441fd89d50255))))) (q (q (q (q (w 0x4ec065860f012a 0x4dc3ff830b01fa 0x21404086450182 0x4ec50040818016) (w 0x44c3d040858ffe 0x115204ac30b0123 0xbc403281851702 0xaec418809505f2)) (q (w 0x84c0b788110546 0x21445e85ab0016 0x4ec09b83230f72 0xbc404840958ffe) (w 0x2543c38b8501da 0x216185800b010a 0x2c4088b850871 0x2540fe8786812b))) (q (q (w 0x1b1c04280cb0102 0x21608287108103 0xa0a040c30b0102 0x11403b821302de) (w 0x2c3eb892100e6 0xc2c0fe88bd0b56 0x14203bc7ff0276 0x1e1c4938bbb043e)) (q (w 0x2c3ec82d300ee 0x1de18580910102 0x206005826b0f71 0x4ec03b82171082) (w 0x2043ff40778ffe 0x85c3ff813b1082 0x103c1c889168103 0x310c2bb857906d2)))) (q (q (q (w 0x1a4437687d71376 0x10c43ff813b10b6 0x1dc41980918ffe 0x8643d040958502) (w 0x25417983050183 0x2c343c340958616 0x4ec00587d9067e 0x20403b86ed0ffe)) (q (w 0x302040c09501da 0x2043dc82ef0606 0xacc15040958616 0x22f404885ab04b6) (w 0x20cc3ff813b0f42 0x1dc37680cd012a 0x1dc176808480ef 0x1de01f87870616))) (q (q (w 0x1de03b80810f71 0x44c38880650f41 0x7ac0058811020a 0x2e03b81610616) (w 0x2a2a032c1391725 0xc540694077831a 0x21628387de8103 0xb8a048c4051191)) (q (w 0x25660c826304da 0x143a060c53109e1 0x8ac45440d38596 0x4ae0c6802281db) (w 0x4ee216842f0e5d 0x164c37785110dd5 0x7f62c486f10b1e 0x2da210cc2790015)))))))) (q (q (q (q (q (q (w 0x4fa10fc3350662 0x2c54052422b8112 0x1e142c9877a814b 0x9ae0fe86e084b7) (w 0x9e618c840716c5 0xa0e37580d10f09 0x14440ee85931605 0x13204ec047013a)) (q (w 0xd9a026c7fb0b26 0x18404e87950b12 0x27602681b703ee 0x6de62385890ea1) (w 0x144445581dd85d2 0x2bc2159c06105d6 0xf3c03082b305de 0x182159c061013a))) (q (q (w 0xbbc03042e3879e 0xb8e171809c8617 0x23c03082dd0139 0x2082047c0e90566) (w 0x52074c7f90b12 0x7f2159c6e103ee 0x1840fb82b3002a 0x162435e408f811e)) (q (w 0x218c0ee41fd8d96 0x18457882eb03fa 0xb8c04e808f0616 0x18417581dc811f) (w 0x7761358060813b 0x8643c883d0041 0xfc3bd85890f15 0x2684010426b80c2)))) (q (q (q (w 0x4a407786c08043 0x91c12580110b3e 0x35a077c061042e 0x309c346850d0af6) (w 0x2b0c13d873901de 0xbbc18183010a22 0xa2c0478061007e 0x14340f981b681af)) (q (w 0x1e40fe824b10c6 0x35c077c06115e2 0x25ac07441298516 0xb4c166831102ee) (w 0x1e92159c26b15e2 0x7a16ec7950b12 0x30a4074821d01b6 0x23c030803f013a))) (q (q (w 0x6da10ec26b04b2 0x5dc17f80e91852 0x87416e82cd0566 0x18409480d704d6) (w 0x136026828b04b2 0x50434681b517e5 0x2b0c13d80bf0a7e 0x23fc0ed82ef0602)) (q (w 0x2fe1458061007e 0x1134230404d809a 0x35e01f84a50d2a 0x1c12027c04f0a1d) (w 0x13a094c7150b12 0xfc252869501ae 0x3bc2f0404f80c2 0x2bc402780e902ee))))) (q (q (q (q (w 0x77406681f7011e 0x270462d40d784d6 0xbec16e81290206 0x35c135806105d2) (w 0x7f206bc08f03ba 0x36c280807904fa 0xb74094801f0206 0x35c01f82e905f6)) (q (w 0x35e047826b00c2 0x178c2d7849b003d 0x5dc06b80ef0406 0x2bc4135804f01d2) (w 0x23c0fb8061007e 0x35e296800a809f 0x13bc077c2fd0e71 0x1ce20a0c0610a22))) (q (q (w 0x1842888ac512fa 0x123c25480e50282 0x5bc0bb834f122a 0x31045c785e11212) (w 0x1e400a81dd003e 0x240c04781f701d6 0x1840278511007e 0x18417e804e81cb)) (q (w 0x5061fb812e81d7 0x25c001800f13dd 0x1784039809b03ea 0x27cc18181dd019a) (w 0x6b448a817700c2 0x3ac39c82490966 0x92c52c850d09de 0x1444481808f01ca)))) (q (q (q (w 0x25e030803f009e 0x26e030830101dd 0x13e030804f0a22 0x184123819d0a19) (w 0x1e52027c097009e 0x1c1204bc79f0b26 0x311a072c70f0b26 0x1da2035c06b0b26)) (q (w 0x80c0ff86b10446 0x13c0478061007e 0x1af42c9875481d7 0x14bc010407980f2) (w 0x2072010c4530982 0x96a077c7f90b26 0x676030804f007e 0x2c010870d1009))) (q (q (w 0x1e6436088ef0446 0xfc2368809101a 0x13c026808f03ee 0x860ce806105de) (w 0x23bc29f87590379 0x13c03c80ea836b 0x7c1a7828c80f3 0x28c425683fb0916)) (q (w 0x180445f865b00f2 0x1ac12f82d70bfe 0x6d40058461012e 0x134047803f0042) (w 0xbbc17e8301009e 0x772010c19d00c2 0x18042d78c5b13e6 0x6d4005825f05ae)))))) (q (q (q (q (q (w 0x25c03580e502ca 0xc04027804d011e 0x18418182ef05fa 0x23fa010c021033a) (w 0x13c0ed8021009e 0x13616887ce8043 0x55a027c3b90125 0x227c0054079954e)) (q (w 0x2afc4ca848e811f 0x5bc0bb80e909a6 0x24e030851104d6 0x3ae3e285890fc1) (w 0x1394175845f03a5 0x1e41a681b70a82 0x7dc25784a50962 0x11cc28880eb0042))) (q (q (w 0x90452a407980c2 0x30840db415780c2 0x8403c81570522 0x1a4a03cc0610a22) (w 0x92c06881fd0126 0x2a0428781dd042e 0x7c03c83e30ac6 0x1444075826b007e)) (q (w 0x6da03cc47300c2 0x18428880938522 0xd1c1ee806082af 0x55c25889cc833b) (w 0x8403c84e3033a 0x1e6030851101d6 0x296410b835d03f9 0x11c454081dd0a1e)))) (q (q (q (w 0x842b68a790a12 0x3294074817701d6 0x184288826b00f2 0x97c04e82dc82af) (w 0x6e431b85f5054a 0x1e465280e902ee 0x18428884b104d6 0x286a0cec15707f6)) (q (w 0x11fc295865f04b2 0x2c74063845107b6 0x3294074817703ee 0x184288826b00f2) (w 0x31e0ab84af0926 0x7c063819d0015 0x94a063c061007e 0x3a60fb8157095e))) (q (q (w 0x2a0400f80d103b9 0x9ac01f80c701d2 0x11bc030851101d6 0x1e603c856902ae) (w 0x221c2de81130085 0x3a63308a20818f 0xfc00f80c704b5 0x1840ed82ef012e)) (q (w 0x21d444340c780f2 0x124c0bb847f0cbe 0xe5c48780ef08a2 0x96c063800b0cc2) (w 0x25c01f801f0042 0x1e403081db05de 0x184177825080f3 0x2bc447f802103ee))))) (w 0x93c02940c780f2 0x1e447f802115e2 0x10c0c700c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1982578),(6,1026919682631073931),(8,1026919682631073939),(10,1425561),(11,16711606407),(12,38689316013368327199277085),(15,1491030),(16,1056815),(17,136901748514982),(25,12550856839),(28,7416311777693990502540),(29,524948239031931009697326416012),(31,1581239),(33,1878064270491967514),(35,1425454),(37,9298280512273448853643),(38,594280738954618907253807726639),(39,1932160244524965910),(40,873798942822842502),(43,70375254450201),(44,96768768655499),(45,7583834159),(46,1139531664017686696),(48,1572993),(49,1040455771689918624),(50,869290946692620441),(51,105565397712943),(52,106114617442449),(53,1080962878159519873),(55,4624914337871612715603280488677516),(58,1094500065857601704),(59,8523238035801190350995),(61,190222692925451),(62,123314123386405015691821122),(63,163421989087055435124835434502),(64,532536),(66,72846525437937515333279914),(71,1139547609016713330),(72,4464548962835020070934),(73,1135041807815868545),(74,8966203114341933703343),(75,131953878638650),(76,1062978719843836079),(77,139104865288321),(78,138551015833729),(79,1035927981531652239),(80,9597616154),(81,579424854020289055635369484460),(82,569507430616182910207161393174),(83,14942159963120948363279),(85,56826525278669262588713089981120331782),(86,1053944579668435079),(88,136905372328105),(91,544997684231733304),(95,131957100273793),(96,563016481593237611),(105,8892384588107202551977),(107,124258908258418),(113,12215058583),(114,131951865372700),(116,76473745663680669275308209),(118,68727060570129),(120,132506654728361),(121,1080966727188471920),(122,8633913975198041112623),(127,1035911484024758359),(128,12618437700773613142038),(131,1523798),(132,1932107467966832710),(133,133605830910135),(135,68727060570159),(139,1022419930287661190),(141,130304208887976),(142,1139547611097399488),(143,1135039053935681583),(144,1121523314097250473),(145,8707921674059747000488),(146,8633995071330502918279),(147,24832262245),(148,138548935139356),(149,1121523313359118511),(154,1134990677303369817),(157,14315123814493904764994),(160,517946396431826966),(162,133053390708902),(163,1819518574713471015),(164,9150449853955188408377),(166,203417369329699),(167,175929444278319),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(172,1000285776991254174422194733081),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(184,16309305525),(185,1026921332435419304),(186,7158178974346951868550),(188,1876057),(190,4464621025927824416824),(191,74962256293718159898493070),(195,129758144094347),(196,9297843630670040719419),(197,8892172917275381571719),(199,127005338452103),(200,1035930730847658123),(201,8523413684433464967302),(202,1035927981531660455),(203,21270183481376437168728594753964449818),(204,1035927981128999046),(205,1035927981531652230),(207,193522435891288),(208,616566985978876829632143212719),(212,1080969475833340048),(217,106114214764689),(218,626472924476845017257135718572),(219,1135006073687965825),(220,1540294300385599510),(221,76473745654670720771915970),(226,9335174031210079133848),(227,9187564028380759531673),(228,1058470169796796589),(232,133602945179798),(234,576524531696066610),(235,1053944578930204810),(237,16913399937),(239,576523978181894170),(240,75264229273503114548084790),(241,1558308698827866138),(246,918831641232777354),(247,129206173704365),(248,4612203985716688412694),(252,576529478290432059),(253,3288653839),(256,129207784300683),(258,1085473625619161213),(260,8412526041763293757582),(262,1058448728514551943),(268,1878069771741438011),(269,70372704051225),(271,129205704024239),(274,1288168044376326158),(275,626472924476872039954143109290),(276,9298240006267967234218),(277,788218455946100879),(284,1121524965713928361),(287,21270163250965454835942612282781663298),(289,32438948700174),(294,16175169705),(295,139104396075177),(298,36573253062157757336453142),(299,1540350375411466295),(301,131953610203190),(302,139104396075184),(304,9335174025712857014459),(305,127005875372207),(306,517962341498183702),(307,96218407903247),(308,8523238035801190285451),(309,16912490550),(316,8855121781695292579927),(319,1094498966547374226),(321,8855256894083166822423),(323,8412584595155720667297),(324,8486322025807343861928),(326,1540294300385599558),(331,1117024661466521658),(332,73148646198809851159380006),(333,8412557569709464420508),(335,1058448728514699406),(346,68725987008537),(351,1042415336882693115867868577814),(354,13651108582384124518455),(356,138551418642525),(357,8634125667475641458857),(359,72844901917263758749925537),(364,72846414500736553133547613),(366,138550948405306),(368,824242854582894678),(370,96218677321867),(388,1094443435437809678),(390,1135035756072149085),(395,3959767054),(396,131951596798041),(397,837769596450635872),(398,71032878224385271357874344),(402,100617193595030),(411,8633913992245639692430),(412,1597582),(413,9150666030035837517881),(415,873798944836411561),(416,1135043461982658740),(418,1139547611231649965),(420,96218610016391),(421,1288131757673406486),(426,208915598835809),(427,1468229558448218118),(428,1094477526070583465),(429,1040455770481967273),(431,8966176081197418266670),(432,475423382503541968087664427144),(438,1058470170803470504),(439,9150666051479267508390),(442,9335174016363987919017),(443,9298240006267967332527),(444,7158160958848662446218),(447,1121529364297031849),(451,128656552321162),(452,1026919682631073959),(453,70375254368282),(454,873798944970449034),(457,1035927976699158551),(458,76473745663674071266197698),(462,9335174031211019157671),(463,596758131740044746872449204366),(464,96768768680071),(465,1135007168165773366),(470,1053968764360220768),(471,129758144192651),(475,13208337187768711700553),(477,3959767062),(480,136905506963637),(481,100617461899411),(483,1612416770911297606),(484,14228807826),(485,16242073746),(486,62126769504303),(488,47189622319132746918350891294394654746),(492,792356587177400500632945508400),(496,136905574031512),(498,12483526683),(499,133605831123122),(505,50583038017558),(511,8929066404872709177479),(516,1117026311338459323),(520,1288129559455784974),(521,1135039057157169240),(526,1116992771199787031),(528,837753100084912186),(530,111834567619477442948628530),(531,13651712129607257571410),(538,702645111263797276),(541,133605830836370),(544,8634112156672665083962),(545,8634112154473641828406),(546,9335079443521531822237),(547,8486322025807008301209),(548,8389558369),(550,136905507012789),(554,76171514204273412018700455),(556,601709890642776143012215996550),(559,16242229475),(560,16242262243),(563,132506923409578),(564,97315369525304),(571,73450914551760238665105602),(574,517967838720778290),(582,8855274888140710928435),(587,139104932790453),(588,1080949682140356701),(589,157236001693710),(592,131953610326070),(593,21072666674),(595,1135039063197065312),(597,4722884455657577725994),(603,1080992019110232232),(604,623996742093032377854448730280),(610,16376553667),(621,13651712074081249280082),(622,8892366571509669814442),(627,1116998823010697336),(628,1139539913509134509),(629,1058458625931321514),(632,68727262290027),(633,9335151511563212128460),(635,1135039063399170220),(638,13557153863),(641,96768768655495),(648,139104932995265),(652,7084369463005371957271),(656,869289297358069856),(669,136351924822074),(670,100616656593031),(676,19194306582),(684,842259452384034902),(685,132504104591520),(705,3539072),(709,8412584591307429953678),(712,8120705080),(716,14351864145614343323654),(717,1121528813870129327),(718,14499438098204019736582),(719,837768498281513018),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,138546787590233),(723,15089733908562725388294),(724,15089887040847405711394),(725,3449143),(726,3481969),(727,3514655),(728,3547451),(730,9298276039463032750258),(732,3514653),(733,3383583),(736,15975673097583686279194),(739,134156727894237),(741,70372703944730),(742,98967590600790),(743,3187015),(744,1089973376687399081),(745,8633913992795529773222),(750,1932092074401251350),(751,1085468127255666827),(757,102266795638811),(758,391843957598208026),(759,19194372155),(760,1040432130981970062),(762,3547447),(765,9334894754700962349084),(769,157236001693722),(772,576523980396748826),(776,3547457),(777,14942313105852063088706),(781,139104060383445),(782,15052993570294320398402),(783,1035908187906162790),(785,50780788071051228687237254),(786,13651108587333000814642),(788,1085468127255675049),(789,9335174030110165246157),(792,3449175),(793,16309174453),(796,133605830647955),(797,3383643),(800,3514715),(805,3514721),(808,1927641255895326746),(809,1116972981198831736),(810,70729023424472431063023751),(812,138555110088899),(813,3514711),(816,9335174031210683621558),(817,3416427),(821,1053922586415644778),(823,8633913992245169700999),(835,3449209),(838,15705358563),(839,8389402712),(844,16712106073),(847,133603750527158),(848,3473536),(850,190221686292539),(852,50583038287894),(854,172627285393437),(859,131954281414720),(860,4611978784841981575194),(872,684627416971264024),(873,8633913992245169733770),(890,157236001726489),(899,1022423230030520473),(908,436899747295928368),(912,837749804301860922),(915,134156727894228),(919,14315123807345938333762),(921,80273610948704),(922,14832705692),(930,157236001693725),(932,128107668996248),(934,100613904359450),(936,1135006073687965820),(946,1116992773347090489),(947,1058448728716075162),(950,132506923163821),(951,136905372475561),(959,819754099772031030),(983,8412557571358933221526),(1001,1292580927314640918),(1007,8597218666330316988586),(1051,783705507583754289),(1055,1117019159009239136),(1056,8590467120),(1057,1121515066753458342),(1059,19193618454),(1060,1288165845353037846),(1061,134702188167317),(1065,12483035163),(1068,2892063),(1069,3383424),(1070,576527280542253112),(1071,10201784459),(1072,139104933011672),(1074,3481959),(1075,4722884455657577693222),(1077,544999334170386520),(1079,15839617219),(1081,8120705049),(1082,3547423),(1083,1058448728514674830),(1085,133603213631638),(1086,100617059246215),(1087,1080949679992873053),(1088,3506304),(1089,2351232),(1090,109413219557542),(1091,157236001726519),(1094,19193618446),(1096,8965991420966902775942),(1100,1040455770549117094),(1101,842269349196734603),(1104,1139543212648317130),(1106,3121505),(1107,80273610948694),(1112,3416379),(1117,1134987379708313724),(1118,3440768),(1120,1040455772025577647),(1122,16980418780),(1132,1040432131183337622),(1133,136351656386614),(1134,3416445),(1135,1121529912374952103),(1136,1116998272918749241),(1139,842269348726947979),(1141,1058448728581857446),(1142,1062978718233223343),(1145,3416411),(1146,9298280537558256320614),(1150,842269349196734606),(1151,16644964481),(1153,136351656714294),(1154,126457260597382),(1158,15503745190),(1159,139104933011688),(1161,10469769243),(1168,8590114830),(1171,102816619372691),(1172,132505715417264),(1173,16912711773),(1174,15772237997),(1178,3449203),(1182,9187523509178924023961),(1184,6510092344),(1187,1135037413930401964),(1191,824229104915537968),(1194,3416435),(1198,11879317569),(1199,4243016879570600378390),(1200,70373106712624),(1201,576524531696025650),(1205,136905372786861),(1206,6272586602632224104499),(1208,1139543212648317098),(1209,1080916691489529873),(1211,13651108582383788974135),(1212,79172421296214),(1214,139104060407989),(1215,11745468558),(1216,96218677321870),(1217,1414193508872806426),(1219,1711436585461702748),(1220,12282150963),(1221,3449191),(1222,1026942225639629000),(1225,9150670557827942875336),(1230,1139544311555645621),(1235,14563647585),(1236,1135012665723912256),(1239,4722803380417850695709),(1240,576514084523188246),(1241,157236001456153),(1245,70375254491224),(1248,157783878352922),(1253,190221015138363),(1255,136905372786864),(1257,157234122432534),(1259,13624533165),(1260,4722803382616941281306),(1261,1099011914909311159),(1263,3408000),(1264,8590147606),(1266,252231819058167830),(1269,13557612559),(1270,111063963148427),(1271,8486412110995305644166),(1275,396364600662482970),(1280,9597616150),(1281,576493191252230170),(1283,8590417942),(1285,576491542320398358),(1288,576529479565672540),(1296,9335174031211019157681),(1299,1914089222441812010),(1300,2515308503280075497729613917339700),(1301,1121529911972389045),(1302,14161469587),(1304,136904701575337),(1311,12987084355170791555159),(1315,12618009843415447429145),(1316,7158129430352400441490),(1317,12281339927),(1319,252561531298705554139634548742),(1320,19194404886),(1326,127005875314838),(1334,76473450479740094625972418),(1336,133603213631654),(1341,132506923581645),(1342,1135043453593067613),(1343,136904701657289),(1344,9187505488733100589209),(1345,136905372664009),(1347,576524531696156754),(1349,842273746773524627),(1350,136905372663977),(1354,102816485294234),(1356,136905506881717),(1357,28723388481),(1359,1121529911972421813),(1366,14020647011082321240156),(1369,103375185313602399407587400),(1373,842273197151985718),(1374,1121530463741853863),(1376,16644776141),(1377,102266796662930),(1379,1094477525197996179),(1382,133605831155925),(1387,1085463729074946190),(1389,14564352146),(1392,8486322025257252274310),(1393,32039338462675541940101126),(1394,1044962122311000233),(1398,1040428282691272873),(1400,16913465473),(1401,19193372686),(1403,132506990272685),(1405,873796744135131270),(1407,127005875363990),(1408,7158124910807975280774),(1423,1540279456911474743),(1432,8412526042313250930856),(1433,869297543963803744),(1438,102816283992218),(1441,1094503917638443174),(1444,139104597278893),(1446,139104395583661),(1447,1139539913509036205),(1448,138548934877277),(1449,837748703112208442),(1451,102265051127866),(1453,1135007168165814326),(1459,8412584595155854942355),(1460,1058470170803527855),(1464,1085496717980590253),(1466,130303873360038),(1469,1139543212648267957),(1471,1896078671618916402),(1472,136905372336297),(1479,16644243545),(1481,106114617516192),(1485,128104850071694),(1486,15570501721),(1491,869294794446397585),(1493,14564303000),(1496,13208386729564038815782),(1500,96768767614991),(1506,9187577558970112794774),(1509,1121523862846480534),(1513,1026919682631098536),(1514,1116991675178483832),(1518,85772310077578),(1521,792729751416569992),(1522,8412584595155787833512),(1523,132502896615595),(1525,1666395641519816791),(1540,102816619511955),(1542,8412557571358731862166),(1544,1139547611231699156),(1545,842270998598623371),(1547,96218878623883),(1548,127005875388591),(1556,132506654875817),(1557,8671010152272834715817),(1562,810742502202212376),(1564,100617059377302),(1565,70375254450205),(1568,12215058455),(1571,98967590600800),(1574,1035926881885814886),(1580,1396163716999208998),(1583,1116998272583467128),(1585,68727597703255),(1591,16711065689),(1595,1099011913835569335),(1601,19940793260981850140194676532354359330),(1602,96218677297287),(1605,127005875183751),(1606,837770148085809267),(1610,13208337187768711438383),(1614,96768768688267),(1620,9187573052624927580329),(1624,576514084792098875),(1625,8590417934),(1634,136905372786869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa029c25d11fd 0x180c00f40799736 0x184075c03f018f 0xfc12d80ef8b5e) (w 0x25c18180e50206 0x55e030851105de 0x2c0d88661044d 0x55c300898305b6)) (q (w 0x96c04b80e50206 0xc0c01f80530a22 0x84023806105de 0x8ec119806a80a7) (w 0x84023805302af 0x14e03082fd0602 0xc040108157008d 0x26a0abc06105fa))) (q (q (w 0x11c0ab88ff01a6 0x18417780530042 0x260c07786008137 0x1ac0b281b50016) (w 0x26c28880bf0602 0x40c030805305fa 0xc0c04d851101ca 0x144412d406b80c2)) (q (w 0x1ac030803f1206 0x1ac288809680d7 0xa5a04bc06105de 0x167c119809701a6) (w 0xbf4177805300d6 0x18401080470602 0x1ae2da800a80a7 0x2a04bc05315e1)))) (q (q (q (w 0xfc26e409b8a52 0x18401080470476 0x11c11d8097139e 0x14c0ed80610042) (w 0x39602981da817f 0x84023855b00c1 0x55e0f280be81df 0x14c2b48a8d0125)) (q (w 0x257a049c0e5012e 0x18042d7849b1772 0x2fc0d8825f05ae 0x8402380610476) (w 0x5de029826b01b6 0x24a04ecb810139 0x14c04e409382ae 0x8402380610476))) (q (q (w 0x18cc0db409d812e 0xf6c0ab850f0962 0x24c02989290836 0x27044e94093812e) (w 0x4a404e82dd0206 0x24c135813901b6 0x6c402980e501de 0x18401f801f017e)) (q (w 0x11c11d81da8127 0x24c02980610042 0xb740bb801e8043 0x14c030803f013a) (w 0x8607280210016 0x28410a40539106 0x3dc5c740618042 0x6644d781a507f6))))) (q (q (q (q (w 0x11d40308c090f12 0x843f88801000a 0x1e24029860280c3 0x3f4030881f11b2) (w 0x1fc405780bb016a 0x842030c1150e26 0x84500409392ba 0x139c3dd8093012f)) (q (w 0x2d9c62f40938042 0x2343298815041e 0x276010898105ca 0x1522050c0db0fe1) (w 0x28415285f30b5e 0x1840b782e704b2 0xb944c0808d0ca6 0x27604e81810f12))) (q (q (w 0x9c43c480a10125 0x18604e806105ce 0x25fc64e808d02b9 0x1f7454a8bd503d6) (w 0x1fc2050c061013a 0x24c0658c0d083a 0x292404e881503d6 0x18605087dd00c2)) (q (w 0x2482049cac70015 0x2a2c3c4409d8042 0x1fc404b80cb01b6 0x23432980610416) (w 0x8461d40a18116 0x2d63d687ab0dfa 0x82205dc0890029 0x7a05fc235045e)))) (q (q (q (w 0xf02072c1070216 0x9b400540ef88b6 0x4a6137800a822b 0x2a0abc5430015) (w 0x149c00541778a8e 0x6d6295800a833b 0x2a0dbc45b0015 0x144c23041bd9122)) (q (w 0x76e291800a83a7 0xc7a0eec5250015 0x8422741f58042 0x7fe29f800a83fb) (w 0x1582101c0210abd 0x144c1e5421d8042 0x89e01085728447 0x2a120c0210a09))) (q (q (w 0x1504005424784e6 0x92e13b800a8493 0x2a128c2750015 0x144c22f425391be) (w 0x9ae01089ba84b7 0x2a136c0211415 0x844ec426f9456 0x9ce010885a84e3)) (q (w 0x160a13ac02110b9 0x8445e42778042 0x9f601089de84f7 0x1a8214bc0211101) (w 0x8450142b38042 0xb461af800a859b 0x278216bc3e70015 0x1c9c00542db8042)))))) (q (q (q (q (q (w 0xb8e54c800a85bb 0x219a173cacd0015 0x144c22a430b8042 0xc560108a86861f) (w 0x2a18fc9db0015 0x1964005432194e2 0xd7e0108a1086bb 0x2a1b3cc770015)) (q (w 0x2a7c0054369921e 0xe464ce800a86fb 0x21021cbc021129d 0x218400543b38042) (w 0xf1621d800a8783 0x12aa1e5c6610015 0x32a400543cf8042 0xf760108cb087ab))) (q (q (w 0x26c21f3c021135d 0x841c543f78042 0x103601085ca8717 0x77a02bc02100ad) (w 0x8411f41df8042 0x5162898144847f 0x2a0e2c1c50015 0x144c2e8439d873a)) (q (w 0x10760108a06881f 0x2a21cc6390015 0x2884005443b8d3e 0xdfe289837e887b) (w 0x2a21fc0210c11 0x844b0407580ea 0x1156608800a889f 0x2a22bc4c50015)))) (q (q (q (w 0x8410d417182e2 0x116e5a1800a8437 0x62226c44d0015 0x8451f40198042) (w 0x7e601081f888bb 0x1d3222fc5c70015 0x21ec00544618042 0x84289829888c7)) (q (w 0x119601089628533 0x2a212c5130849 0x144c1ff4345868a 0x11ae0108cb287ff) (w 0xc6a204c4090015 0xd64005431b8042 0xc26184800a86b3 0x11a21ecc02107b1))) (q (q (w 0x840c444698042 0xe561ca800a8313 0x2a13fc27f0015 0x840ea446d88ee) (w 0x49e289812683ab 0x65a22cc4590015 0x42c00541978042 0x25604a800a8217)) (q (w 0x2a010c0211559 0x74400540e981d2 0x396072800a83a3 0x202005c0ef0015) (w 0xecc35b40ef8572 0x8d4117800c88df 0x85c2e0864e88e3 0x289a239c71903fa))))) (q (q (q (q (w 0x2ec223bc2b308a6 0x2d5c1354479892a 0x86c3bd44838f2a 0x12263158a6c8437) (w 0x122e14b865b0371 0x78a24ac01f1882 0x444098849d8092 0x9ac1b1813b0b32)) (q (w 0x16bc24580d501b2 0xa3424fc2970c82 0x1df400f82970cb6 0x1dec1fd87750e36) (w 0x12a612c81b4894b 0x9aa255c1b706ed 0x219415944b1880a 0x77e08181de8567))) (q (q (w 0x327223fc2b308fd 0x6fc14441c18382 0x223439044b382c2 0x11ac3b844bb80e6) (w 0x2de20280b6897f 0x35a260c2fd188d 0xa4c42580c90166 0x16b412040b387d2)) (q (w 0x3260a782210c1a 0x7a0a7c52f0951 0xf5c18a422180ae 0xdac1db4293877a) (w 0xef61df8ab2876f 0x1dea1f4cb9b0411 0x24d413d43a38746 0x1316078859e8953)))) (q (q (q (w 0x2d5c21980430df1 0x1e2a021c27d087e 0xa0a263c7730d72 0xa0e1368519079a) (w 0xae41df8a470f59 0x133653e8800879b 0x82267c5dd052d 0x237413e44d38d22)) (q (w 0x136423b44dd930e 0x2314218875088ef 0x5ac0b487f70856 0x5e4135416582ca) (w 0x2720b2c1650fee 0x2e3c1fa41698196 0xcc083827b0c62 0xee406580e1002e))) (q (q (w 0x10742cf416b8172 0x5540ae815f063e 0xf7c0b580df02b6 0xccc06583c90446) (w 0x1a341e2415f8172 0x22c1d5416b854e 0x5e60af885f002a 0x17c2f8816b0429)) (q (w 0x540458179070a 0x2e4111815f10be 0xd3c1dc84ce82bf 0x5e6134801482d7) (w 0x2414041816b020e 0x30620b5c3c90686 0xea40c6817f03ba 0x1f4c1a5417f802a))))))) (q (q (q (q (q (q (w 0x5fc04a8107008e 0x5fe0b2834f0772 0x5fa0bcc3a902f1 0x24140b581790ad2) (w 0xf24111834307be 0xb407080cb15b6 0x229a0b5c15f0172 0x5ac1a783b9099e)) (q (w 0x2e4065815f005a 0x5ae2d2883482bf 0x8342658ac305ad 0xeac1c38015190a) (w 0xb4015800301c6 0x88c0af80e7004e 0x9e05c83c9068e 0x1ff2016c41d0f29))) (q (q (w 0x97c5bf40a5814a 0x187c390845304f6 0x15403740b98cd6 0x59404189ed0706) (w 0x59417f8b3080ab 0x20e0b2834c80df 0x32008c1650021 0x594003400d82ca)) (q (w 0x38e0b28a6c800f 0x11120afc1651501 0x5944c6417982ca 0x7760b28be482ff) (w 0x3032091c1650245 0x59414d422382ca 0xa6e0b28bd284d3 0x264a0b9c16502e5)))) (q (q (q (w 0x5941cf42a782ca 0x8260b2820885af 0x162a03ac16500e9 0x5940dd431f82ca) (w 0x28e0b280a28377 0x1eba1a3c1650711 0x5941ca434b82ca 0xe0e0b2846c869b)) (q (w 0x24f2143c165050d 0x59405f438982ca 0x2560b28094817f 0x12221cac16508e1) (w 0x5941f4439f82ca 0xc8c11984c082cb 0x8cc29043a98602 0x19b21e4c2ff0646))) (q (q (w 0x77c3ca43df84e6 0x311c24982e9089a 0x8cc11687050482 0xf7c19183c9042e) (w 0x1ff401f877b094e 0xf2438241df8752 0x26c148806a8483 0x130c16a80ea8793)) (q (w 0xa5c2d783c908a2 0x129c3bd827d0cc6 0xfc0ef83a90f2a 0x1ab412040eb8ff6) (w 0x9dc2d880eb0483 0x96412040eb8f2a 0x9dc2d8879501d6 0x8cc1168b3281d7))))) (q (q (q (q (w 0x200c06080eb0646 0x1ff40ef88010752 0x682060c55b0ff6 0xfc5c0850f050e) (w 0xb2a075c23b0182 0x200c28784b9040a 0x31a0d0c0eb0476 0x1c1414b81030b5e)) (q (w 0x1dec17783030f2a 0x7943ef40c7807e 0x8ec063850f0342 0x97c03540c7807e) (w 0x1cc121848704b2 0x143c3ca8705041e 0xbac17f81e512fe 0xfc3bd81670602))) (q (q (w 0x3ae06380eb0476 0x1cc121825f0135 0x6861078211090e 0x40c0d081b10819) (w 0xa2c17d82910e0a 0x30a41438c470f2a 0x8ec060877b0a1e 0x30607580c7007e)) (q (w 0xbb4401892b09b9 0x1fec06087fd05de 0x31e06d841c8183 0x1e5401f877b003e) (w 0xf5c64140c18182 0x13c426e80810766 0x40e130868c81d7 0x6863df80db099d)))) (q (q (q (w 0x8ec03282fb00dd 0xcac19489ca80cb 0x682037c2970c82 0xdba0d0c32b064e) (w 0xe44274835b068e 0x6dc25581cd0796 0x816254851e83bf 0xb72116c2370425)) (q (w 0x1bc3c7424185ce 0x90e08b831280df 0x133c130c0cb08c5 0x6843ba832b064e) (w 0x133c3df42878f7e 0x1be143806e8517 0x1bc195832d0409 0xcac193828a80df))) (q (q (w 0x262403742058196 0x1be0d08775040a 0x21d40fa82670265 0x31bc24541a18c22) (w 0x61411641f588ca 0x1b8406682da840b 0x8b6079879e819b 0x662041c54f0105)) (q (w 0x8220ccc877053e 0x73414f897f152a 0xb6135802c84cf 0x5840f382110329) (w 0xc72038c07103da 0x12b422d419582c2 0x7b64b986bc83cf 0xb740d581030595)))))) (q (q (q (q (q (w 0xf040ff8369082a 0x8d410b846e8207 0x482108c2370466 0x28a090c185110a) (w 0x58c0c082a9048e 0x126c3bb40a382c2 0x1dec1aa878a850f 0x6f404d852f0936)) (q (w 0x7b42374287850e 0x15ac1fd84130d6e 0x140c039828683db 0x69c5cd82cb00b2) (w 0x9cc34880e503da 0x1a345c082970b5e 0x16610880a30242 0x27bc0af839b17c5))) (q (q (w 0x1f82143c4170112 0xfec14387c50d1e 0xd240448b9b0ad6 0xde00a8121006e) (w 0xfec03cc07300f1 0x30409c84130822 0x28c01b80590646 0x1a3407282970b5e)) (q (w 0x40c1088b810242 0x3b43fe4037802a 0x1663d686bd1006 0x105c0af838113dd) (w 0x15ac0c081830876 0xf545cd8213053e 0x1162051c015006e 0x58c10f8b690486)))) (q (q (q (w 0x1e4419f40e582c2 0x16bc24d888d0ee2 0x3960728107052e 0x14bc11381fd1005) (w 0x135c46e864707f6 0x16f42dd8253157a 0x24ac20888eb11da 0xc8c00f81390622)) (q (w 0x5840b180e5007e 0x234039803707aa 0x28c05883a70116 0xc5c24140e5802a) (w 0x6c4264858102f2 0x115c10788eb08aa 0xe741fd8415082e 0x2c407283c103fe))) (q (q (w 0xdc1ea80a300e6 0x10f40f640a3802a 0x8dc11982350356 0x5401b83d50146) (w 0xbb420e804c806f 0xc2026c03f027e 0x54c2688087074a 0xc441d782df0496)) (q (w 0x5840b181b3174e 0xc64378323007e 0x6b40188c410099 0xf8c2b38abd036a) (w 0xe0c01f832307b6 0x2eac0b084f710de 0xea018c0370ede 0x310402681b300e2))))) (q (q (q (q (w 0x6bc0cd809f0006 0xc420d837106e6 0x2eac27b886f0706 0xdc3b7803f02c2) (w 0x1c52018c32303ee 0x1a44082891306aa 0x1340d9827305b6 0x14bc62080370ede)) (q (w 0xc8c01885691462 0x292018c037007e 0x79c5ce8c410826 0xc40d181ab048a) (w 0x7dc01b876f007e 0x23c12c84a28063 0x106c13e83db1162 0xc0c1fd84b50906))) (q (q (w 0xc41e0836905de 0x13241074031806e 0x3a41f080470b02 0x7fc0e283cb073a) (w 0xc7a01dc76f007e 0x104c3ca404d812e 0x26041d384d080e3 0x13dc03883bb0362)) (q (w 0x69c1298b9d1756 0xc440d98c41009a 0x11c3b7816102c6 0xfc01880370076) (w 0xa7c176822a8077 0xc40238b930076 0x10d40fe4031806e 0xb6c32381051226)))) (q (q (q (w 0xdc01f8c4104e6 0x104a01dc2ed1256 0x30411982cb173a 0x9e4209404d8ede) (w 0x1ff441b80f480e3 0x7c026804700e2 0xc42026c76f007e 0x58c01d804d0366)) (q (w 0xee018803702c2 0x7fc5d583e109e5 0x1dbc018803b0782 0x8e41b44031806e) (w 0x115201dc037038a 0xa0c3b9404d85ce 0x32543b940718102 0xae40f040878f66))) (q (q (w 0x262c043805b0dd6 0x58c00f807104f6 0x1ff202dc49302c2 0x41c06486eb00ae) (w 0xb4402d836700ce 0xda41ce8493041e 0x23c26b84c904b2 0xc41a183db0c36)) (q (w 0xe0c21e804d08a2 0xdc5d5803b01c6 0xee1e081ff08ae 0xec20d837106d1) (w 0xe8a01dc0370782 0x3bc370404d87f6 0xc402689a70f5a 0x1bc2026c0370076)))))))) (q (q (q (q (q (q (q (w 0x13402dc80300ae 0x13601d8037003e 0xec3f9803700b5 0x1c6347811e80b7) (w 0x924033841b1252 0x69c0c08567008e 0x9440708325055a 0x16c1fd803b0062)) (q (w 0x21e0268017006e 0x143c038c07100cd 0x69c0d18181008e 0xec01880870552) (w 0x136026805b07f6 0x1b743e282b50fc1 0x1c6038804680b7 0x19c038810f0631))) (q (q (w 0x6243d24067808e 0x41c02d833f00ce 0x15ac12981ab0642 0xc401b8161151a) (w 0x1ef202dc04d0076 0x1ef43c582b90102 0x3bc3d640678de2 0x19c22486e10ef6)) (q (w 0x67c452822680cf 0x14bc03340718862 0x14bc22440678ad2 0x16c03340878ad2) (w 0xdc018803b009a 0x5ac0be87bc8063 0xe8c15d882f1006 0x7c20289a9033e)))) (q (q (q (w 0xeca01bc2970c96 0x1eec0508213042e 0xde01880368077 0x6c426184511131) (w 0x1fec253818515da 0x238413e866308d2 0x10b4514404d8f5a 0xa7a033c06f085e)) (q (w 0x2da40e48075074e 0x74527408f82e2 0x133c2018045021a 0xefc245809d05b6) (w 0x5fc275409780de 0x7941a6868d06e2 0xd1422f83690782 0xbd403a409f83fe))) (q (q (w 0x21a052c2f10147 0x1fa2043cb8f07f6 0x4f403440b181fe 0x15ac0d3802280d3) (w 0x1cc07e82668193 0x5d2070c49b0c06 0x216422e404b8096 0xc2c14e83f881c7)) (q (w 0x4dc036803881cb 0xa1403340398112 0x191c10181fd033e 0x16fc2dd83630d0e) (w 0xcec30189f70bda 0x1b641687851016 0x67c142836b00cd 0x191c101821d03fa))))) (q (q (q (q (w 0x27942df85bb0d0e 0x1bc2d34067825e 0x3b6037861281d3 0x1872077c06f0e5d) (w 0x1bc2cc40f580de 0x40e037859c81ff 0x8fa053c06f014d 0x1bc03e410f80de)) (q (w 0x66037801880fb 0xf4203fc06f00fd 0x1bc000411f80de 0x48603781968003) (w 0x127a097c06f0275 0x53c136406f80de 0xa41d5413b84ea 0xb4c0834029805e))) (q (q (w 0x4f62ac8106805f 0x2b6a09fc1f315ed 0x53e171826f145a 0xa820bac2b31761) (w 0x5e615d82030a2e 0x5436880570e65 0x229c0aa832f1182 0x82c19c417d82a2)) (q (w 0xcbc0aa81930922 0x1b420bec17d02a2 0x1ccc00a88a700ae 0xd74177840882ff) (w 0x5b60df816d0062 0x5b439081130599 0x35c0ce8259051e 0x54419981550362)))) (q (q (q (w 0x14343ea416d82fe 0x6fc335894708ee 0x22ec2358791043e 0x187c0b6833d0362) (w 0x5fc0a8820702fa 0x16bc57985fa82db 0x54423582970f22 0xcc419783ab02da)) (q (w 0xcc419789eb02a2 0x4841d9415182a2 0x5b624687848243 0x25041d985b9023d) (w 0x2cf208fca9b04d6 0x2fc109417d81fa 0x5fe0648374817f 0x2b20c1c1130f19))) (q (q (w 0x43416d41898066 0x6c00e830a821b 0x108412c817c8037 0x112c1ee81d5087e) (w 0x7fc29786e10dbe 0x64e5c786e1026a 0x65e36f825f03a9 0xbe41f981050869)) (q (w 0x1b840cb84211882 0xfec5c7817f0daa 0x1b8422586df077e 0x7fc2a68193186a) (w 0x1b8409a8b8f0a5e 0x5fe5c783fb0ad2 0x1aa432080cb0ca1 0x1b820c9c1130d4a)))))) (q (q (q (q (q (w 0x15a2043c17f010e 0x48421a417f8522 0x173417b81068243 0x2e3c043840702fe) (w 0x48209ac13507f6 0x12c59e80fd027a 0x1f9439687c1020e 0x15bc00f803f0f56)) (q (w 0x7c2e68135002e 0x101c1fd8b8f02fe 0x7c08380c9010e 0x21c5c783fb080e) (w 0x16bc37a80868243 0x4d609087e3052e 0x21c4d982f91225 0x1e543f182970b5e))) (q (q (w 0x26ca09ec121026a 0x5fc0258c4702fa 0x4d43ca813d002e 0x2e3c1fd82970b5e) (w 0x4843f187c5010e 0x2cf4178829a802f 0x33407e891312da 0xefc0fa879504b2)) (q (w 0x1dec0688b8f026a 0x4843f18087002e 0xf341768912802f 0x133c23d82a3019a) (w 0x1dec51880d10162 0xc5432d85f50192 0xefc14b82770f2a 0x4843f18087026a)))) (q (q (q (w 0x2e3c00b85690a5e 0x10dc07a401787f6 0xb1c16180210b52 0x200c13980810d22) (w 0x1eb462381d9027a 0x1cc41fd803f05c6 0x1f8c200840b0fea 0x2e3c00b8031010e)) (q (w 0x1e5410d80218242 0xb8a025c121010e 0xaf40ac408187f6 0x964023826d014e) (w 0x3f40398b3d12fe 0x1cc4066849b021a 0xa5c2d780d10fea 0x311c023c1d90fc6))) (q (q (w 0x12c010877b0102 0x5c0438b8f0062 0x21cc3d540178242 0x5c0dc40218fe2) (w 0x196c01f8021019e 0x12e00b8495052e 0x82040c3bf04a9 0x2002010c057007e)) (q (w 0xfc01087ad10e6 0x21e17e80748043 0x882053c1b7011d 0x13c09d40b18042) (w 0xb04068804f852e 0x5c05888010ef6 0x86010801f0096 0xfd2025c68f0de1))))) (q (q (q (q (w 0x1a1c2d5863102f2 0x1bc08440b18b7e 0x44c230406f9536 0x1b3417c86d7019b) (w 0x164413587650866 0x1b6437086ef002e 0x7ec62c40d18042 0x1bc400b868e81eb)) (q (w 0x84370802101a2 0x41417686cc81a3 0x8420e82db0dae 0x86068803f1882) (w 0x9ac21982f90e05 0x3463f18107002e 0x1fcc00b819f0fc5 0x34606882970c96))) (q (q (w 0x5c06880cf0915 0xfdc052870281a3 0x8400b805b0fc6 0x41c1308107003e) (w 0x82082c0d1003e 0x107c0164109829e 0xa5c32d82db07ea 0xb41238b3c805b)) (q (w 0x42403a82db01fa 0x33c010805b002e 0x159a02dc0d1020a 0xdf40bf83db0e92) (w 0x55c0678017005a 0x48608280d10042 0x1dea09ac42b0689 0xb402d8057008e)))) (q (q (q (w 0x33c018812100ea 0x5c01080d1020a 0x6840b782a2808f 0x8c0c0817280af) (w 0xe9c14f820880b7 0x7ac10740cf96d2 0x173c09740d1837e 0x196c1468363077a)) (q (w 0x122a082c29704d6 0xfc620801f002e 0x10ac1a280868243 0x5c177831b04d6) (w 0x840908031007e 0x1b8c00b8104810f 0x11d402386df0dc2 0x4ee03d80fe8243))) (q (q (w 0xd44374813d825e 0x10ac08e828d073e 0x36437888f30c62 0x9f413d826b01aa) (w 0x1b8c010848b0d1e 0xefc37086dd0d9e 0x48437380170dbe 0x124098411d808e)) (q (w 0x4bc07f81110852 0x36447988750762 0x9f413b826b01aa 0xefc08e86eb0916) (w 0x1b8436786e3002e 0xd12024c0470dbe 0x8402481ff07c2 0x11c37080170096))))))) (q (q (q (q (q (q (w 0xbe4378404b986a 0xf9c366868f005a 0x5c02481090daa 0x310402386e10dbe) (w 0xc402580490212 0x8602380210092 0x5c34780870de1 0x5e02380210dc2)) (q (w 0x239c010c92700a1 0x11e00b813300e6 0x236403b8c1702a5 0x63402380cb0696) (w 0x7c08387c10066 0x239c64580208067 0x4cc42380730a76 0x5c00a818d121a))) (q (q (w 0x840658afe8043 0xafa010c017002a 0x18840e981030296 0xd9400e835704ce) (w 0x1cc02280fd0a76 0x180c44384cf021a 0x8446d80db0936 0x9ec23a8017002a)) (q (w 0xcc1df82970b5e 0x5c00a82970b5e 0x1eb407a844e803b 0x126c13b85f511c2) (w 0xca010c2970b5e 0x1dea019c2970b5e 0x2bfc00a40218042 0x4140104045802e)))) (q (q (q (w 0x11413e8955024e 0x54019848b0196 0x7600e8475002e 0x512019c0b101c1) (w 0x5c00a818d0046 0x25fc1044045803a 0x12604e807302fe 0x741fd8a31002a)) (q (w 0x2b8c098404b802e 0x19042d7838b03c6 0x2aec2084051852e 0x12f4028812d0bd6) (w 0x36406a82970b5e 0x108a03bc0db0e36 0x3fc03e812f06f6 0x1dc3c1807b01d2))) (q (q (w 0x36438d877b0806 0x12c1f680db01aa 0x741fd8a31024e 0x9f44aa82970c82) (w 0x1dea00ec045003e 0x49c24580db020a 0x7c13e8955003a 0xd2a00ec475008a)) (q (w 0x11600b810705c2 0x402019c0db0065 0x38401985bf0c62 0x36c040403381b6) (w 0x1e8c3c681490ee2 0x992025c01f0a76 0xbe017808181b6 0x83c10a83a703dd))))) (q (q (q (q (w 0x2d3c11440878386 0x3864eb892c8163 0x11f42df8451057d 0x97c06d83bf110e) (w 0x116022801e81eb 0x3f62cf81811919 0x2c0416b80dd1871 0x20a080c01706f2)) (q (w 0x167c1c48569095e 0x5c3c881c702be 0x13845bd81228107 0x21bc1d381008207) (w 0x40610084e11142 0x5c3c8837901f9 0x22ec1e1875081fb 0x5c43e840f002e))) (q (q (w 0x47621881928213 0x3f602283bf01fa 0x1f141bc840f188d 0x21f4080810901fa) (w 0x7412d8b710402 0x1cd207ec017002a 0xa9c081829b060a 0x25c443781bb049e)) (q (w 0x96c5b88a7b09c2 0x40600b8015003a 0x236c0b580db03e1 0xbc5ad82708207) (w 0x12c1df81030226 0x96c1008b71008a 0x3f400b8015003a 0x36c0fa402f8202)))) (q (q (q (w 0x40e1df878b04be 0x10c4352863b09a5 0x114081c3bf0206 0x7412d820116e2) (w 0x1352084c017002a 0x24009833102a2 0x3f41bc80ce8013 0x96c5b882010012)) (q (w 0x4e00b8015003a 0xbc041815f0211 0x29ec10080090202 0x5400e825b16e2) (w 0x1dea017c013002e 0xbc041c795018e 0x96c1008b71008a 0x4c00b8015003a))) (q (q (w 0xfec01984a4805f 0x9403080c501ee 0x21dc1c483ff041a 0x33c1d380850332) (w 0xbc0e68b690132 0x29ec5b880450026 0x5c00a82010012 0x2c2009c01d04b6)) (q (w 0xe9c104402f8386 0xde4067840f06da 0x261008009002e 0x142019c0c711b5) (w 0x36c06a80d90e36 0x12c019811304ca 0x241008045097a 0x7412d8013005e)))))) (q (q (q (q (q (w 0x1fa028c017002a 0x2741a98111076a 0x196c1fc82db021a 0x1c7c3b8829701b6) (w 0x540fb879f0f36 0x59203fc3bf002e 0x125c235856b00e6 0xbc02280090206)) (q (w 0x7412d82010026 0x1292042c017002a 0x1fc04283fb0102 0xbc0048201008a) (w 0x5400e825b0026 0x1140418051002e 0x4c01780090402 0x5c00a801d04b6))) (q (q (w 0x33c17983768013 0x54009802f0012 0x2600e825b002e 0x209c15582590c49) (w 0x3fa009c107080a 0x210a028c0d501b2 0x109a040c56b078e 0x3a2041c3fb07d6)) (q (w 0xe2c03e80d501b2 0x208203ec105012e 0x10ac21882ab00ba 0x44c13282710196) (w 0x125c08e88f4810b 0xfec202881f0ad6 0xefc3cd8c4d010a 0x32c4244085820e)))) (q (q (q (w 0x16bc08384050026 0x4e13e8955052e 0x2ec410b8557089d 0x13344d4830d03aa) (w 0x17412c816f0972 0x9ec4c582ab055a 0x10ac083848b0196 0x103c042801304d6)) (q (w 0x7427c8017002a 0x4425d40998012 0x5c00a800d0412 0x110418683dc8163) (w 0x20424b808308a6 0x9f44aa810707f6 0xc32040c27b1316 0x5bc041c4931762))) (q (q (w 0xaac1568bcb00ba 0x122c13580cb0856 0x262c05880990102 0x41c14b827b0b5e) (w 0x54207808510fa 0x7400484f9002e 0x1f4320807a810b 0x2d344104099852e)) (q (w 0x541df879b023a 0x214083801d002e 0x5d4631882681d3 0x1cc112850f0926) (w 0x2dd40f4816f15ae 0x8c40838b4d15ee 0xa5c2d78017002a 0x9641c640fd8012))))) (q (q (q (q (w 0x5c3ce87910c4a 0xb641ee4101820e 0x114c26d8bb08207 0x41c1df81010206) (w 0x9ec4c5827d12aa 0x3f40b38c8d02de 0x21411881c10012 0x2160748017002a)) (q (w 0x2143ca885308c1 0x32c5288a94810b 0xd2c0e582e5001a 0x16bc09f8045808a) (w 0x72c03040e9852e 0xa4402d40fd8ca6 0xfec20280fd0ad2 0x122c00b834b01ba))) (q (q (w 0x3a40c4834b0196 0x5409f8017002a 0x37c023405b802e 0x1f1400b80150196) (w 0x62c60b8732808f 0x54023834b1516 0x2a408640df802e 0x1ec18a82850002)) (q (w 0xc2c1a983bf0c4a 0x19044aa80df02de 0xeb414b827d0b5e 0x1f8c39887fb0ff2) (w 0xa5404282d300b6 0x195202dc009003a 0x8dc069402b8056 0x2a606d84a4810b)))) (q (q (q (w 0x7c025888711b5 0x34c54189ee81a7 0x3c14b85af07f6 0x740458ae100be) (w 0x16c0018017002a 0x3c27e828c801f 0xc0458ae100be 0x16c00f8017002a)) (q (w 0xe00e82970cb6 0x12ec061816901ed 0x2b84058803d00e6 0xa5c2d78017002a) (w 0x3e00481d7003a 0x3e407b80c50285 0x19bc003802b004a 0xa24541823d001e))) (q (q (w 0x541fd80d3151a 0xa5c2d7805b002e 0x2400181d7003a 0x114c4bb84be804b) (w 0xae004804b07b2 0xa2411e8a83001d 0x5c00a81d700b6 0xac0548009003a)) (q (w 0x9cc3038ae100e6 0xfc41c9827d12aa 0x122c14b865b051a 0x2141448217003e) (w 0x75c00e805b004a 0x5c00a80090006 0x25f40418508801f 0x5bc01483870732))))))))) (q (q (q (q (q (q (q (w 0x214007866f000e 0x122c13583930856 0x9ec4c58003004a 0x2400e8017002a) (w 0x111a001c05b003e 0xc0b0823117ce 0x16c00e8017002a 0x9f44aa82c48007)) (q (w 0xc3ca877b075a 0x16c00f8009003a 0x3e11884b28007 0x9639d8393012d) (w 0x3fc1e7837b01dd 0x1ec0d8801b021a 0x1d2c06d849b077e 0x7c46d8061104e))) (q (q (w 0x49c14b86410b5e 0x200dc27d12aa 0x1dfc312807b0502 0x35406c871b0f06) (w 0x2a3402483ed01b6 0x7c00b80150036 0x255414b864105a6 0x100c000c3fb04fa)) (q (w 0xa600f840507fa 0x35438d813d0f05 0x190432d801f163e 0xa341a8835307e2) (w 0xa4015c48b04d6 0x3c00f8127004a 0xc02d8017002a 0x9f44aa82970cb6)))) (q (q (q (w 0x2014c009003a 0x3942aa836507a6 0x18940108b1f062a 0x1fe43bd83ad077e) (w 0x196c4aa80290ff6 0x7c004829704fa 0x16c00b8015001e 0x262000c01d0006)) (q (w 0xefc40d879b0226 0x20400940038e76 0x255409381070006 0xa5c2d780b104fa) (w 0x540c4840f003a 0xc32007c009002e 0x10945e284cd08f2 0x964147805d02de))) (q (q (w 0x32c21582ab055a 0x2c4007848b04d6 0x9ec4c582970b5e 0x5c00a840f0312) (w 0x255409381070006 0x74004800104fa 0x35406c813a801f 0x1d2c1df83dd025e)) (q (w 0x101429d8849104e 0x1072009c1070806 0x11fc240844107de 0x15ac646849302de) (w 0x19042d783fb0026 0xc13d898b052e 0x9f44aa8127020e 0x3c0b3801d0012))))) (q (q (q (q (w 0x114c29783148027 0x29f44138b49077e 0x1bc3da40298856 0x1d0c037404b8e7e) (w 0x51c23c405b8f6e 0x3b402d80b710d6 0x12c2298293076e 0x9ac1c7827b1316)) (q (w 0x12e13e8955024e 0xaac297825903a9 0x12c014805b978a 0x4c245826b0196) (w 0x41c001800f03b2 0x25540938017002a 0x74004800104fa 0x229c44d89788007))) (q (q (w 0x16bc00b8045124e 0x324024400f852e 0x122c1fd840501fa 0x6241a580cb01ba) (w 0xc3a009c017002a 0x1014030802305ee 0x182011c1bf02ce 0x32c082804b00b6)) (q (w 0x7640df80230916 0xc079800f0026 0x5c00a8189024e 0x74000827d12aa) (w 0x292c31240038012 0x9f44aa8795083a 0x11c157400f8fc6 0xa6455e883e8027)))) (q (q (q (w 0x964297801302de 0x3c1df8625062a 0x1fec3fc87fd075a 0xa5c2d780030fc6) (w 0x74000827d12aa 0x5b421240038012 0x1e72007c27d12aa 0x142009c783110e)) (q (w 0x1074097807b0e36 0xefc03f82c507ba 0x7c0128453024e 0xa5c32085af0026) (w 0xc00f827d12aa 0xec400e80090002 0x2400e8001001e 0xb143ca40018006))) (q (q (w 0x2554000877b075a 0x7c004801d04fa 0x1e402440018006 0xa5c2d780db0936) (w 0x1a642978bea801f 0x5400d800f0886 0x7c13e8955002e 0x4e1fe840307f6)) (q (w 0x7c0128001080a 0xac00e80030012 0xa5c32d8127004a 0x2400e827d12aa) (w 0x3a000c003003e 0x1dec1df802104ae 0x196c001801f0002 0x600b8015052e)))))) (q (q (q (q (q (w 0xe3c588870f49 0x236c12e8b5104e1 0xfc00f83bf0ef6 0x2d5c1f940098002) (w 0x2406d8141001f 0x401f801f077e 0x8ec07881dd07ca 0x400b80650b36)) (q (w 0x1f424e846a8013 0x19043bd87710bd6 0x9f44aa814d052e 0x25c429401b877e) (w 0x53400d80db0c06 0x9f42d78955024e 0x6e00f83bf052e 0xfc00b80690941))) (q (q (w 0xf94007401d8002 0x1c1c031859e801f 0x3c17d82ff0272 0x5c00e80db01ea) (w 0x401f801f077e 0x1c1c1748268801f 0xbbc1bb82eb1856 0x240078001002e)) (q (w 0x11d401f801a8013 0xba4000400f8002 0x7617580008037 0x4176801b04d1) (w 0x61411988988037 0x74c007801d0036 0x5c00a80010012 0x36c021877a8013)))) (q (q (q (w 0x401f801f05b6 0x1dc05c400f87ca 0x1c3bf83bf083a 0x311c006859f0022) (w 0xbec17f81391726 0x401f801f001e 0x1e00b80150012 0x143c0b284b10141)) (q (w 0x58c1bf80cf0182 0x8ec4958323059e 0x96c01f801f00ca 0x5400e800105de) (w 0x1174009400d802e 0x191c060802504d6 0x96c177837704e6 0x1c0068017002a))) (q (q (w 0x401f801f0012 0x400382ef0592 0x63408a82a88003 0x6437c40078002) (w 0x1df438d877b0ee2 0xf9408382db01b6 0x3600080948013 0x177c31480dd02a1)) (q (w 0x3e00b8c390a7a 0x704035825102b9 0x8c434680ad06ba 0x3c03a876d169a) (w 0x47c37d400f8002 0x1e543cb871f16ae 0x241f2846107ca 0xe545a94011816a))))) (q (q (q (q (w 0x306457f826315f6 0x1c3ca822d1916 0x5c00a818d121a 0xcdc039888c8027) (w 0x5c00a818d010e 0x297200cc2970b5e 0x400c80750bde 0x54003800d0026)) (q (w 0x1e14b85af002e 0x1e5429d80710f49 0x60c04887ba801b 0x13f408383970f5a) (w 0x85c2978177001a 0x73c64e81b509ae 0x1a340c3808b070a 0x21f40aa80cb004e))) (q (q (w 0xf0c0e8811504fe 0x3600b80150002 0x14ec116868f021d 0x1e543cd87970f46) (w 0x33400b80150002 0x3400b8015001e 0xe4359400d800e 0x2bdc11684b7076a)) (q (w 0x15ac297835f09ae 0x10c434783fb0ad2 0x1e543c8809f0f4a 0xc403a8017002a) (w 0x340668001029e 0x13a003c011000e 0x1e8c0a4853b01b6 0x3608380010ee2)))) (q (q (q (w 0x36c0fc83050f15 0x41c006841d0042 0x1041d880aa801f 0x116c3698785069e) (w 0x5940c28205091e 0x1df408380010efe 0x196c46d897f0e36 0xe2c03980db01b2)) (q (w 0x11ac20e8021052e 0x5c00a800d0226 0x15a007c00f020e 0x1cc23940138bea) (w 0x441a84cd0612 0x660898017002a 0x192443a82190005 0xe08380010c9e))) (q (q (w 0x205c06d82bb00cd 0x221a00dc19f0f16 0x1dcc3dd843101c6 0x8642de401d8f7a) (w 0x446d816b110e 0x8c00d80188047 0x44c08380010006 0x2262001c107003a)) (q (w 0x1d40c28ae50356 0x6600081b7005e 0x3e0088007001d 0x1d411b825d0109) (w 0x1e2200dc001169a 0x763c0877d021e 0x6c019806d018e 0x54001856f060a))))))) (q (q (q (q (q (q (w 0x41c0008011002e 0x1c0068113001e 0xe00381070042 0x36662896b0989) (w 0x417183fb0059 0x168c152400f820e 0xcdc15882b702de 0x9dc03985f50026)) (q (w 0x640ec810d013a 0x54006800f00ea 0x1e5c0008031002e 0x3608380db0e3e) (w 0x1684152817b01fd 0x3c03a81d90b46 0x4c08882b1056e 0x43413b82db0bea))) (q (q (w 0x1c7c06d800d0f36 0x543b8878d0f2e 0x40188107002e 0x33144b58074801b) (w 0x1b4a007c0010062 0x6a409b80bb00aa 0x159c24284870ba6 0x55c00584150482)) (q (w 0x4007816705c6 0x1e2a005c017002a 0x31c0fc83dd026a 0x3ac3fd40138002) (w 0x1cc43fa87fd1006 0xc1c009801b8f5a 0x3c00580750032 0x10ec0838017002a)))) (q (q (q (w 0xc00680310aaa 0x2e0008011000e 0xd3c08989f7098d 0x143410b82070756) (w 0x119c1c084e30362 0x159c182868d096e 0xfec20b815f0482 0x5c00a82e302ae)) (q (w 0x4018843b020e 0x46c57b400f801a 0x5c00a8231088e 0x421d809e8033) (w 0x16411781948047 0x5c00a80010036 0x1d400c80230026 0xc4006800b001e))) (q (q (w 0x4400380030aaa 0x22001c001020e 0x1e001803f05f6 0x26001803f0011) (w 0xbfc09c8b9300e9 0x5400080070012 0xc82001c003002e 0x9a2003c001031a)) (q (w 0x3c4179800985ee 0x21d43a287128017 0x9ac13b88db080a 0x3e495800d803e) (w 0x54001800b000e 0xbcc007400b802e 0x5c00a8003000e 0x4e0a186228023))))) (q (q (q (q (w 0x2fa004c0090005 0x6600b80150176 0xc00384990019 0x640058017002a) (w 0x4400b8015030a 0x2c004800e8017 0x5400180070022 0xbc40014009802e)) (q (w 0x3c405180090017 0x5c00a80030002 0x4051400f8012 0xea00cc2f10023) (w 0x640c282f9006e 0x40038009001e 0x260018017002a 0x84c007c0890025))) (q (q (w 0x30c2438719042e 0x2b6c2b3892b000a 0x55c179802707f6 0xc1be817105c6) (w 0x2400080b50062 0x25fa002c017002a 0x2f7408c80af001e 0x159c0ed8b3d1826)) (q (w 0x6fc0c780d1090e 0x14000803100ea 0xc0048017002a 0x421c8092801f) (w 0x39c01e83608027 0xc403a81bf0026 0xc00b80150002 0x4c05d88fc8027)))) (q (q (q (w 0x6fc0c7800f14fe 0x54095800500ea 0x2401880170006 0xc400180a50002) (w 0x642002c0010012 0x2f401381190446 0x1a341488767036a 0x58c0b381710252)) (q (w 0x38434640098002 0xa22007c0010216 0x1d40df800f03d6 0xd62007c0090002) (w 0x15ec0da40138002 0x6f44768313017a 0x2341d3815b08b2 0x419a868d053e))) (q (q (w 0x4c0c881610012 0x10240ad401b801e 0x15ec03540238002 0x8c125809b049a) (w 0x4c0c882370742 0x49420c40258002 0x2cc07d8ac105ce 0x50c1b08027033a)) (q (w 0x56c0468349006a 0x540008003011e 0x2c7c00e4027802e 0x112c43f856f0772) (w 0x3403580d70cb6 0x1024013824b052e 0x7c0c8801b004a 0x4004800f0026)))))) (q (q (q (q (w 0x140018017002a 0x5c00780148037 0x6c018800f8006 0x29400dc0050002) (w 0x116200ec0010006 0x1a3414f808d022e 0xb7c4c0401f866a 0xc41e28023011a)) (q (w 0x740098191003e 0x400180050036 0x1aa011c017002a 0x7c011824b05f2) (w 0x7401880130322 0x1400d82f10002 0x1600b80150006 0x1dec38280530e89))) (q (q (w 0x5c00a8003000e 0x2c00dc0050fc6 0x2e00d80030022 0x3c40ef82f90099) (w 0x1c00d800b0062 0x140018017002a 0x4c01040078002 0x54007800b8062)) (q (w 0x1c0008003002e 0xa003c0050fc6 0x4003800b0032 0x1f8c0018017002a) (w 0xba40014005800a 0xc40064007800a 0xbac01f800700ea 0x14177892b0002)))) (q (q (w 0x405340078006 0x2c00380c08017 0x54001800505da 0xd0407b4007802e) (w 0x2f405781a5036a 0x1a343b388eb17ba 0xe840ad81bd00d6 0x24018823306ba)) (w 0x40038191001e 0x1417682ef007e 0xb80150006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h16 h31 h40 h45 h55 h59 h61 h79 h92 h94 h95 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4139 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2227,Z3595⟩,⟨Z329,Z1288,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u15 Z620 15),(R u94 Z1541 94),(R u40 Z2875 40),Z3948⟩,⟨Z948,(R u103 Z1881 103),(R (R Z3224 u125 125) u128 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,(R u45 Z2294 45),Z3644⟩,⟨(R Z405 u104 104),(R (R Z1364 u31 31) u59 59),Z2665,Z3884⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1646 94),Z2946,Z3986⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3323,Z4062⟩⟩,⟨⟨Z194,Z1223,Z2348,Z3739⟩,⟨Z486,Z1404,(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),Z2994,Z4008⟩,⟨Z1052,(R u45 Z2077 45),Z3464,(R Z4082 u107 107)⟩⟩,⟨⟨Z244,Z1251,Z2539,Z3793⟩,⟨(R (R Z560 u79 79) u107 107),(R u94 Z1479 94),Z2781,(R Z3931 u112 112)⟩,⟨(R u82 Z906 82),Z1799,(R Z3096 u59 59),Z4026⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3540,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1161,Z2231,Z3615⟩,⟨(R u103 Z336 103),(R u18 Z1303 18),Z2636,Z3861⟩,⟨(R u45 Z628 45),(R u94 Z1547 94),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3954⟩,⟨Z952,Z1905,(R u63 Z3267 63),Z4048⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3691⟩,⟨(R u1 Z420 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2680,Z3896⟩,⟨(R u94 Z705 94),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1008 82),(R u111 (R u103 Z2002 103) 111),Z3328,Z4066⟩⟩,⟨⟨(R u1 Z207 1),Z1227,(R (R Z2377 u109 109) u112 112),Z3759⟩,⟨(R Z510 u66 66),Z1412,Z2733,Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z3001,Z4012⟩,⟨Z1059,(R (R Z2112 u107 107) u109 109),Z3489,Z4089⟩⟩,⟨⟨Z277,Z1262,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z565,(R u94 Z1527 94),Z2788,Z3935⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1810 34) 40),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4030⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3559,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u95 95) u119 119),Z2242,Z3619⟩,⟨Z380,(R u94 (R u82 Z1332 82) 94),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R u45 (R u15 Z633 15) 45),(R u94 Z1551 94),(R (R Z2911 u104 104) u128 128),Z3958⟩,⟨Z963,(R u40 (R u34 Z1917 34) 40),(R u63 Z3271 63),Z4052⟩⟩,⟨⟨⟨Z139,Z4165,Z139,Z139⟩,Z1212,(R u45 Z2332 45),Z3719⟩,⟨(R u65 Z440 65),Z1395,Z2691,Z3901⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2966,(R Z3999 u112 112)⟩,⟨Z1023,(R u40 Z2028 40),Z3339,Z4072⟩⟩,⟨⟨(R u65 Z225 65),Z1231,Z2488,Z3765⟩,⟨Z522,Z1420,(R (R Z2750 u119 119) u125 125),Z3921⟩,⟨(R u82 (R u65 Z862 65) 82),Z1754,Z3016,Z4016⟩,⟨Z1069,(R u34 Z2125 34),Z3496,Z4094⟩⟩,⟨⟨(R Z298 u66 66),Z1273,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z600,(R u94 Z1532 94),Z2795,Z3939⟩,⟨Z922,(R u98 Z1839 98),Z3194,Z4034⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2185,Z3575,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4152,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1184,(R (R Z2270 u107 107) u112 112),Z3635⟩,⟨(R Z401 u104 104),Z1344,Z2655,Z3880⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1628 u30 30) u31 31),(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨Z967,(R u98 Z1937 98),Z3317,Z4058⟩⟩,⟨⟨Z185,Z1216,(R u45 Z2339 45),Z3726⟩,⟨(R u65 Z447 65),Z1400,Z2697,Z3905⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),Z2989,Z4004⟩,⟨Z1043,Z2064,Z3456,Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2513,Z3787⟩,⟨(R u15 Z530 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2755,Z3925⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1778 103),Z3087,Z4020⟩,⟨Z1076,(R u34 Z2137 34),Z3521,Z4098⟩⟩,⟨⟨(R u15 Z308 15),Z1282,Z2598,Z3840⟩,⟨(R Z616 u92 92),(R u94 Z1536 94),Z2859,Z3944⟩,⟨Z936,Z1852,(R (R Z3201 u30 30) u61 61),(R Z4039 u107 107)⟩,⟨Z1132,(R (R Z2196 u47 47) u59 59),Z3589,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4140 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1155 u31 31) u55 55),Z2228,Z3596⟩,⟨(R u103 Z330 103),(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u15 Z621 15),(R u94 Z1542 94),(R u40 Z2878 40),(R Z3950 u107 107)⟩,⟨Z949,(R u103 Z1882 103),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4158,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3651⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),Z2673,Z3885⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2947,Z3987⟩,⟨(R u82 Z997 82),(R Z1955 u104 104),Z3324,Z4063⟩⟩,⟨⟨(R u1 Z195 1),Z1224,Z2349,Z3741⟩,⟨Z488,Z1406,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),Z2995,Z4009⟩,⟨Z1053,Z2080,Z3465,(R Z4085 u112 112)⟩⟩,⟨⟨Z247,Z1256,Z2541,Z3803⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1481 94),Z2782,Z3932⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1800 34) 40),Z3111,Z4027⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3542,(R (R Z4115 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2232,Z3616⟩,⟨(R u103 Z342 103),(R u94 (R u82 Z1319 82) 94),(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨(R u15 Z630 15),(R u94 Z1548 94),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨Z960,(R u40 (R u34 Z1906 34) 40),(R u63 Z3268 63),Z4049⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2329,Z3697⟩,⟨(R u1 Z421 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2681,Z3898⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z3992⟩,⟨(R u82 Z1009 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3333,(R Z4068 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1228,(R u40 Z2446 40),Z3762⟩,⟨Z512,Z1413,Z2745,Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z3003,Z4013⟩,⟨Z1063,(R (R Z2116 u107 107) u109 109),Z3491,Z4090⟩⟩,⟨⟨Z282,Z1264,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z595,(R u94 Z1528 94),Z2789,Z3936⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1811 34) 40),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4031⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2172,Z3560,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1180 u95 95) u119 119),Z2247,Z3620⟩,⟨Z382,(R u82 Z1334 82),Z2647,Z3874⟩,⟨(R u45 (R u15 Z634 15) 45),(R u94 Z1552 94),Z2912,Z3959⟩,⟨Z964,(R u40 (R u34 Z1918 34) 40),(R u63 Z3272 63),(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z172,Z4166,Z172,Z172⟩,Z1213,(R u45 Z2333 45),Z3721⟩,⟨(R u65 Z441 65),Z1397,Z2692,Z3902⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2969,(R Z4000 u112 112)⟩,⟨Z1025,(R u40 Z2029 40),Z3341,Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1232,Z2499,Z3771⟩,⟨(R u15 Z524 15),Z1447,(R Z2751 u125 125),Z3922⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,Z3017,Z4017⟩,⟨Z1070,(R u34 Z2131 34),Z3505,Z4095⟩⟩,⟨⟨Z300,Z1274,(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R Z612 u92 92),(R u94 Z1533 94),Z2802,Z3941⟩,⟨Z926,(R u98 Z1840 98),(R Z3198 u61 61),Z4035⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2191 u47 47) u59 59),Z3578,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4153,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1185,(R (R Z2271 u107 107) u112 112),Z3639⟩,⟨(R Z402 u104 104),Z1349,Z2656,Z3881⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨Z969,(R u98 Z1938 98),Z3318,Z4059⟩⟩,⟨⟨Z186,Z1217,Z2341,Z3733⟩,⟨(R u65 Z449 65),Z1401,Z2699,(R Z3907 u107 107)⟩,⟨Z817,(R u98 Z1730 98),Z2990,Z4005⟩,⟨Z1046,(R u45 Z2065 45),Z3460,Z4077⟩⟩,⟨⟨(R u65 Z237 65),Z1236,Z2525,Z3789⟩,⟨(R u15 Z531 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2767,Z3926⟩,⟨(R u82 Z901 82),(R u103 Z1779 103),(R Z3092 u59 59),Z4021⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3524,Z4099⟩⟩,⟨⟨(R u15 Z314 15),Z1283,Z2610,Z3841⟩,⟨(R Z617 u92 92),(R u94 Z1538 94),(R u40 Z2871 40),Z3945⟩,⟨Z937,(R u45 Z1860 45),(R u94 Z3221 94),(R Z4041 u112 112)⟩,⟨Z1135,Z2223,Z3591,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2229,Z3613⟩,⟨Z332,(R u18 Z1297 18),Z2623,Z3859⟩,⟨(R u45 (R u15 Z622 15) 45),(R u94 Z1545 94),(R Z2881 u55 55),(R Z3952 u112 112)⟩,⟨Z950,(R u103 Z1894 103),(R u63 Z3265 63),Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4159,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3661⟩,⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),Z2678,Z3886⟩,⟨Z698,Z1659,Z2958,Z3988⟩,⟨(R u82 Z999 82),(R u111 (R u103 Z1995 103) 111),Z3325,Z4064⟩⟩,⟨⟨(R u1 Z205 1),Z1225,Z2374,Z3756⟩,⟨Z497,Z1407,(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z830,(R u98 Z1737 98),Z2997,Z4010⟩,⟨Z1057,(R u45 Z2083 45),Z3467,(R Z4086 u112 112)⟩⟩,⟨⟨Z275,Z1259,(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R (R Z563 u79 79) u107 107),Z1490,Z2783,Z3933⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R Z3118 u123 123) u128 128),Z4028⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2158 98),Z3543,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1176 u95 95),Z2233,Z3617⟩,⟨(R u103 Z345 103),(R u82 Z1322 82),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u45 (R u15 Z631 15) 45),(R u94 Z1549 94),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3956⟩,⟨Z961,(R u34 Z1911 34),(R u63 Z3269 63),Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,(R u45 Z2330 45),Z3716⟩,⟨(R u1 Z423 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2682,Z3899⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨(R u82 Z1012 82),(R u40 Z2025 40),Z3335,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1229,Z2447,Z3763⟩,⟨(R u15 Z518 15),Z1415,(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),Z3004,Z4014⟩,⟨Z1064,Z2117,Z3493,Z4092⟩⟩,⟨⟨Z287,Z1265,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z596,(R u94 Z1529 94),Z2793,Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z3123 u92 92) u128 128),Z4032⟩,⟨(R u82 Z1114 82),Z2174,Z3572,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4150,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2265,Z3632⟩,⟨Z384,Z1341,Z2652,Z3875⟩,⟨Z650,Z1606,Z2921,Z3960⟩,⟨Z965,(R u34 Z1922 34),(R u63 Z3273 63),(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z175,Z4167,Z175,Z175⟩,Z1214,(R u45 Z2335 45),Z3722⟩,⟨(R u65 Z443 65),Z1398,Z2693,Z3903⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2977,Z4002⟩,⟨Z1037,(R u40 Z2031 40),Z3385,Z4074⟩⟩,⟨⟨(R u65 Z227 65),Z1233,Z2511,Z3773⟩,⟨(R u15 Z525 15),Z1464,(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u39 39),Z3071,Z4018⟩,⟨Z1072,(R u34 Z2132 34),Z3506,Z4096⟩⟩,⟨⟨(R u15 Z302 15),Z1277,Z2594,Z3835⟩,⟨(R Z614 u92 92),(R u94 Z1534 94),Z2804,Z3942⟩,⟨Z934,(R u98 Z1841 98),(R (R Z3199 u30 30) u61 61),Z4036⟩,⟨(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3579,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1187,(R u45 Z2281 45),Z3641⟩,⟨(R Z403 u104 104),Z1355,Z2657,Z3882⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨Z970,(R u98 Z1948 98),Z3319,Z4060⟩⟩,⟨⟨(R Z190 u66 66),Z1218,Z2343,Z3735⟩,⟨(R u65 Z450 65),Z1402,Z2700,(R Z3909 u112 112)⟩,⟨Z820,(R u98 Z1731 98),Z2991,Z4006⟩,⟨Z1048,Z2067,Z3462,Z4078⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2537,Z3791⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),Z2768,Z3927⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),(R Z3093 u59 59),(R Z4023 u107 107)⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3538,Z4100⟩⟩,⟨⟨(R u15 Z317 15),Z1285,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z618,(R u94 Z1539 94),Z2872,Z3946⟩,⟨Z938,(R u45 Z1872 45),(R u94 Z3222 94),Z4042⟩,⟨(R (R Z1151 u31 31) u55 55),Z2224,Z3593,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,Z2230,Z3614⟩,⟨(R u103 Z333 103),(R u18 Z1302 18),Z2624,Z3860⟩,⟨Z624,(R u94 Z1546 94),Z2898,Z3953⟩,⟨Z951,(R Z1903 u109 109),(R u63 Z3266 63),Z4047⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3670⟩,⟨(R u1 Z417 1),Z1381,Z2679,Z3895⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z3990⟩,⟨(R u82 Z1000 82),(R u111 (R u103 Z1999 103) 111),Z3327,Z4065⟩⟩,⟨⟨(R u1 Z206 1),Z1226,Z2375,Z3758⟩,⟨Z498,Z1411,Z2732,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2998,Z4011⟩,⟨Z1058,Z2088,Z3488,Z4088⟩⟩,⟨⟨Z276,Z1260,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1499 u95 95) u125 125),Z2787,Z3934⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4029⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3553,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4147,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1177 u95 95) u119 119),Z2236,Z3618⟩,⟨Z353,(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R u15 Z632 15),(R u94 Z1550 94),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3957⟩,⟨Z962,(R u40 (R u34 Z1916 34) 40),(R u63 Z3270 63),Z4051⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,(R u45 Z2331 45),Z3718⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),Z2690,Z3900⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2965,(R Z3996 u107 107)⟩,⟨(R Z1021 u92 92),(R u40 Z2026 40),Z3337,Z4071⟩⟩,⟨⟨(R u1 Z213 1),Z1230,(R (R Z2458 u16 16) u47 47),Z3764⟩,⟨(R u15 Z519 15),Z1418,(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z3007,Z4015⟩,⟨Z1065,(R u34 Z2119 34),Z3495,Z4093⟩⟩,⟨⟨Z288,Z1268,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z598,(R u94 Z1530 94),Z2794,Z3938⟩,⟨Z917,(R u98 Z1828 98),Z3177,Z4033⟩,⟨(R u82 Z1115 82),Z2179,Z3574,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4151,Z88,Z88⟩,Z1182,Z2269,Z3633⟩,⟨Z400,Z1343,Z2654,Z3879⟩,⟨Z652,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2922,Z3981⟩,⟨Z966,(R u98 Z1936 98),(R u63 Z3274 63),Z4057⟩⟩,⟨⟨Z184,Z1215,(R u45 Z2337 45),Z3724⟩,⟨(R u65 Z446 65),Z1399,Z2696,Z3904⟩,⟨Z814,(R u34 Z1719 34),Z2978,Z4003⟩,⟨Z1038,(R u40 (R Z2034 u39 39) 40),Z3452,Z4075⟩⟩,⟨⟨(R u65 Z231 65),Z1234,Z2512,Z3774⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2753,Z3924⟩,⟨(R u18 Z890 18),(R Z1769 u39 39),Z3086,Z4019⟩,⟨Z1074,(R u34 Z2134 34),Z3517,Z4097⟩⟩,⟨⟨(R u15 Z305 15),Z1280,Z2597,Z3837⟩,⟨(R Z615 u92 92),(R u94 Z1535 94),Z2805,Z3943⟩,⟨Z935,(R Z1850 u104 104),(R (R Z3200 u30 30) u61 61),Z4037⟩,⟨Z1129,(R (R Z2195 u47 47) u59 59),Z3582,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R u45 Z2283 45),Z3642⟩,⟨(R Z404 u104 104),(R (R Z1363 u31 31) u59 59),Z2664,Z3883⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1631 u16 16) u31 31),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),Z3321,Z4061⟩⟩,⟨⟨(R Z191 u66 66),Z1222,Z2345,Z3737⟩,⟨(R u65 Z452 65),Z1403,Z2707,Z3910⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1732 98),Z2992,Z4007⟩,⟨Z1051,(R u45 Z2076 45),Z3463,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,Z2538,Z3792⟩,⟨Z546,(R u94 Z1478 94),Z2779,(R Z3929 u107 107)⟩,⟨(R u82 Z903 82),(R Z1796 u107 107),(R Z3094 u59 59),(R Z4025 u112 112)⟩,⟨(R u18 Z1088 18),(R u98 Z2151 98),Z3539,Z4101⟩⟩,⟨⟨(R Z323 u39 39),Z1286,(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u15 Z619 15),(R u94 Z1540 94),Z2874,Z3947⟩,⟨Z940,(R Z1875 u39 39),(R u94 Z3223 94),Z4043⟩,⟨(R (R Z1153 u31 31) u55 55),Z2226,Z3594,(R Z4138 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
