import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2569561 : Store4 := (node (node (node (node (node (lf 286739) (lf 102266796662930) (lf 827491) (lf 3277179)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 63228563054643) (lf 15435874339)) (node (lf 32437673615379) (lf 14564270217) (lf 3285391) (lf 136354877866086)) (node (lf 1368201) (lf 9003002018649834406036) (lf 3227973) (lf 1368201))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 1908841) (lf 126453501706256)) (node (lf 14161207443) (lf 138551150198940) (lf 139104933028083) (lf 105565330604086)) (node (lf 10478164998020038606868) (lf 13758980237) (lf 3391773) (lf 10478164998020038606868)) (node (lf 11745452171) (lf 119311441764505) (lf 3391829) (lf 11745452171))) (node (node (lf 2885787659) (lf 35737953542169) (lf 16040681643) (lf 138548666662936)) (node (lf 30238650327047) (lf 614467) (lf 136905574121656) (lf 136351925076026)) (node (lf 19193389082) (lf 6510223377) (lf 3162411) (lf 19193389082)) (node (lf 166029477404714) (lf 14966939803) (lf 3228003) (lf 166029477404714))) (node (node (lf 112710479093899) (lf 4094124075) (lf 7315726385) (lf 12214255646)) (node (lf 101715094462613) (lf 118210990497927) (lf 68727329235005) (lf 14362083414)) (node (lf 1368103) (lf 14430134419) (lf 3522871) (lf 1368103)) (node (lf 35737416605713) (lf 16980353229) (lf 3482023) (lf 35737416605713)))) (node (node (node (lf 1204363) (lf 4094074931) (lf 1892455) (lf 3416479)) (node (lf 7674638256168252850312) (lf 35738221977629) (lf 133605898215603) (lf 100067235512366)) (node (lf 10537361555) (lf 1679563) (lf 3449251) (lf 138555109113976)) (node (lf 1908913) (lf 188022327394326) (lf 3162443) (lf 1908913))) (node (node (lf 7305658333200028598407) (lf 828762948696850582) (lf 13282196222757368004680) (lf 85772107743256)) (node (lf 29139004497941) (lf 1441187618913452080) (lf 136355885498580) (lf 12214640694)) (node (lf 86322065875085) (lf 14832738445) (lf 3473695) (lf 86322065875085)) (node (lf 4094009387) (lf 136903762026649) (lf 3490135) (lf 4094009387))) (node (node (lf 10403029131) (lf 12953526455) (lf 130857723052202) (lf 100066027552796)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 1024115) (lf 12885688384)) (node (lf 106113677893785) (lf 6510223377) (lf 3408175) (lf 106113677893785)) (node (lf 792729753094504590) (lf 122060556288154) (lf 3359079) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 3959775259) (lf 202317388120112) (lf 14362001438)) (node (lf 119307280490633) (lf 126457260597382) (lf 139104664395965) (lf 136353804124246)) (node (lf 10847144912192639614982) (lf 1744981) (lf 3391803) (lf 10847144912192639614982)) (node (lf 11879702673) (lf 139103053652125) (lf 3309941) (lf 11879702673)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 1612345848116068390) (lf 9663922192)) (node (lf 1812127763) (lf 68723839311901) (lf 133605831098546) (lf 117659421818926)) (node (lf 12550627475) (lf 5436448843) (lf 3383707) (lf 12550627475)) (node (lf 1044936280432230536) (lf 119311441748119) (lf 3440975) (lf 1044936280432230536))) (node (node (lf 110510650499207) (lf 100617260679318) (lf 16040960227) (lf 102264782405656)) (node (lf 116558434312338) (lf 106115557171361) (lf 206716307144808) (lf 138550679928886)) (node (lf 121508719730829) (lf 22415016010) (lf 3195173) (lf 121508719730829)) (node (lf 7315267629) (lf 14967087315) (lf 3375457) (lf 7315267629))) (node (node (lf 11476787339) (lf 16711622839) (lf 8389501005) (lf 10469769244)) (node (lf 118209782161559) (lf 14228750536) (lf 2072701) (lf 136352327729216)) (node (lf 105563922071704) (lf 1728595) (lf 3522863) (lf 105563922071704)) (node (lf 1071953480082833550) (lf 68725987057749) (lf 3539303) (lf 1071953480082833550))) (node (node (lf 95667176464518) (lf 103916399583387) (lf 1990771) (lf 16241279006)) (node (lf 7969822190145161576596) (lf 7047028745) (lf 139104597278908) (lf 16241279072)) (node (lf 12282290311) (lf 14564368595) (lf 3375425) (lf 12282290311)) (node (lf 63225610018867) (lf 23623114844) (lf 3424633) (lf 63225610018867)))) (node (node (node (lf 11208302727) (lf 31339772698647) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 12013707411) (lf 139100906021021) (lf 66528306159669) (lf 133052584837166)) (node (lf 33537051025421) (lf 7315628109) (lf 3522833) (lf 33537051025421)) (node (lf 10994466657705893576714) (lf 999917878962176150) (lf 3162451) (lf 10994466657705893576714))) (node (node (lf 13490069641) (lf 66524279136309) (lf 15906660523) (lf 10201333784)) (node (lf 47830836387863) (lf 106115490054304) (lf 136905641238745) (lf 12483035194)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 3326245) (lf 8117414157133615939724)) (node (lf 90673421238059478307651596) (lf 14832787611) (lf 3490145) (lf 90673421238059478307651596))) (node (node (lf 13624500363) (lf 136902151184537) (lf 16913375436) (lf 136349911810076)) (node (lf 963853893275631750) (lf 6912925767) (lf 8389501021) (lf 15435874371)) (node (lf 352291) (lf 14430150867) (lf 3359031) (lf 352291)) (node (lf 3288719405) (lf 68725987057693) (lf 3285391) (lf 3288719405))) (node (node (lf 1225023082331250696) (lf 103366643761306) (lf 64329148424243) (lf 12214255651)) (node (lf 1269787) (lf 13490512009) (lf 1949918) (lf 16241279077)) (node (lf 127005338427527) (lf 16443449557) (lf 3506497) (lf 127005338427527)) (node (lf 102816619585683) (lf 1859683) (lf 3539321) (lf 102816619585683))))) (node (node (node (node (lf 9518817198302440800262) (lf 133053390700723) (lf 860261) (lf 3342715)) (node (lf 7674566190327676371080) (lf 35738222026797) (lf 13651113095330339110962) (lf 16241279011)) (node (lf 32437673615371) (lf 8560262142083443769480) (lf 3293443) (lf 138553901154406)) (node (lf 1908903) (lf 1761367) (lf 3260741) (lf 1908903))) (node (node (lf 11208417415) (lf 101717107957927) (lf 8121032807) (lf 133050571571216)) (node (lf 12013756563) (lf 138551351550108) (lf 136905641320661) (lf 12214362166)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 3522845) (lf 10478164998020038606860)) (node (lf 12550758539) (lf 136903762043081) (lf 3359063) (lf 12550758539))) (node (node (lf 2885902347) (lf 66524816023605) (lf 15235375275) (lf 10469228572)) (node (lf 47830836371463) (lf 680003) (lf 136905573990584) (lf 138550948364346)) (node (lf 19193389078) (lf 663569) (lf 3309867) (lf 19193389078)) (node (lf 166029477404710) (lf 14161633435) (lf 3260771) (lf 166029477404710))) (node (node (lf 112710479126669) (lf 4094124059) (lf 7315529777) (lf 12482723870)) (node (lf 119307280507029) (lf 127007083520135) (lf 14020088509751603462204) (lf 14362124374)) (node (lf 56628540203047) (lf 133605092909203) (lf 3211577) (lf 56628540203047)) (node (lf 4362477613) (lf 14832738461) (lf 3506545) (lf 4362477613)))) (node (node (node (lf 9799024774) (lf 7852171315) (lf 57731273252903) (lf 3383707)) (node (lf 7674638256168252833928) (lf 68723839311925) (lf 134156727894226) (lf 102266258800686)) (node (lf 102814874558603) (lf 13758980235) (lf 3482023) (lf 102814874558603)) (node (lf 1515657) (lf 1540278906820018198) (lf 3244363) (lf 1515657))) (node (node (lf 1188989885655097350) (lf 101167352135846) (lf 136904835915977) (lf 10200793112)) (node (lf 46731190542357) (lf 175926223011896) (lf 138554908754132) (lf 126456051843126)) (node (lf 103914386186389) (lf 15906480269) (lf 3490079) (lf 103914386186389)) (node (lf 3020251149) (lf 136903761928345) (lf 3539287) (lf 3020251149))) (node (node (lf 11476770955) (lf 106115288719513) (lf 129757540335786) (lf 102265050841116)) (node (lf 118207768879251) (lf 1679561) (lf 1024059) (lf 12885729344)) (node (lf 106113677893777) (lf 14027423944) (lf 3440943) (lf 106113677893777)) (node (lf 1071953480082866342) (lf 120960373571738) (lf 3424615) (lf 1071953480082866342))) (node (node (lf 96216999387271) (lf 11584825526706189451290) (lf 1657384043480219696) (lf 786462)) (node (lf 119307817394313) (lf 1646665) (lf 139104127525053) (lf 138552827412566)) (node (lf 12282355879) (lf 7852433491) (lf 3522875) (lf 12282355879)) (node (lf 12953460881) (lf 1135028616360984732) (lf 3342709) (lf 12953460881)))) (node (node (node (lf 4764917767) (lf 7852171285) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 5570224147) (lf 95509714816837451367415836) (lf 2007157) (lf 11677728814)) (node (lf 12550627467) (lf 7315497035) (lf 3178761) (lf 12550627467)) (node (lf 1400875) (lf 122610110881943) (lf 3457359) (lf 1400875))) (node (node (lf 10268778631) (lf 1515577) (lf 16040960203) (lf 105563317338136)) (node (lf 116558702747794) (lf 106115557105825) (lf 1693419988130267192) (lf 105565599039546)) (node (lf 6936696433977169445004) (lf 22415016006) (lf 3227941) (lf 6936696433977169445004)) (node (lf 4094009357) (lf 14967087307) (lf 3408225) (lf 4094009357))) (node (node (lf 13624270987) (lf 136901614297241) (lf 8389500973) (lf 10469810204)) (node (lf 118209782145171) (lf 1630279) (lf 8389566573) (lf 138551351017536)) (node (lf 105563922071696) (lf 63227757764691) (lf 3162419) (lf 105563922071696)) (node (lf 1071952929991475342) (lf 53332555767837) (lf 3342697) (lf 1071952929991475342))) (node (node (lf 95667109314694) (lf 102816351084699) (lf 7852679267) (lf 16643981342)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 139104060407996) (lf 16643981408)) (node (lf 15503646887) (lf 14832804051) (lf 3408193) (lf 15503646887)) (node (lf 32439284424723) (lf 193520556802128) (lf 3449251) (lf 32439284424723)))) (node (node (node (lf 13355786375) (lf 1396146674501828646) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 14161191059) (lf 139101174472861) (lf 68727597867093) (lf 136351119769646)) (node (lf 51129237069837) (lf 7315496973) (lf 3293463) (lf 51129237069837)) (node (lf 10994520700901422022666) (lf 999917878962077846) (lf 3277139) (lf 10994520700901422022666))) (node (node (lf 13490135177) (lf 35737953558553) (lf 15906463915) (lf 126454038577176)) (node (lf 47832447000599) (lf 106115489988768) (lf 136905641107641) (lf 12483076154)) (node (lf 8117414155484147122316) (lf 663629) (lf 3162407) (lf 8117414155484147122316)) (node (lf 1433647) (lf 14832722075) (lf 3514795) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 16711622809) (lf 1958119) (lf 138548935098396)) (node (lf 963870385950048390) (lf 5839052807) (lf 8389500989) (lf 16241279043)) (node (lf 417827) (lf 133605092925651) (lf 3424567) (lf 417827)) (node (lf 35737416622097) (lf 12839492372788570325020) (lf 3375473) (lf 35737416622097))) (node (node (lf 79724190736521) (lf 846779546229620890) (lf 7718330451) (lf 12482723875)) (node (lf 17044376608787) (lf 14564335817) (lf 3162371) (lf 16643981413)) (node (lf 127005875298439) (lf 14564368533) (lf 3522881) (lf 127005875298439)) (node (lf 133603213631667) (lf 13060808269526108487714) (lf 3187075) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 133053122240658) (lf 893029) (lf 3375485)) (node (lf 7674638247921714299016) (lf 35738222026781) (lf 134706483716275) (lf 16643981347)) (node (lf 10404224881745549475850) (lf 1663051) (lf 3326211) (lf 136355683172466)) (node (lf 1515697) (lf 188022327492678) (lf 3293509) (lf 1515697))) (node (node (lf 13355901063) (lf 101717107957911) (lf 7047274569) (lf 136349106503696)) (node (lf 14161240211) (lf 1581121) (lf 139104664576213) (lf 117659958689846)) (node (lf 103914654638235) (lf 15906513101) (lf 3359007) (lf 103914654638235)) (node (lf 102266259726474) (lf 119311441666201) (lf 3424599) (lf 102266259726474))) (node (node (lf 5033385995) (lf 66524816023577) (lf 130857723248842) (lf 10469269532)) (node (lf 47832447049751) (lf 811075) (lf 1121530463204868280) (lf 12885450816)) (node (lf 157232243359766) (lf 6510223437) (lf 3375405) (lf 157232243359766)) (node (lf 166029410254886) (lf 122060556353738) (lf 3309923) (lf 166029410254886))) (node (node (lf 112159850864778) (lf 3959840811) (lf 7047094321) (lf 12885426206)) (node (lf 88520954929289) (lf 127008023044231) (lf 139104664527069) (lf 126458199326806)) (node (lf 10846928735012479320070) (lf 16309182611) (lf 3277113) (lf 10846928735012479320070)) (node (lf 4362477585) (lf 16980353181) (lf 3539313) (lf 4362477585)))) (node (node (node (lf 1105927) (lf 4094107701) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 1204243) (lf 35738221912093) (lf 134156727894194) (lf 105564793733166)) (node (lf 10537361547) (lf 1663115) (lf 3514795) (lf 10537361547)) (node (lf 1908921) (lf 122610110882003) (lf 3342667) (lf 1908921))) (node (node (lf 84122371432583) (lf 101167352135830) (lf 16712016103) (lf 95667712540696)) (node (lf 86321931657363) (lf 175926223011888) (lf 138555110105300) (lf 133053121708086)) (node (lf 103914386186381) (lf 8707854109071898132620) (lf 3522847) (lf 103914386186381)) (node (lf 7315234859) (lf 977398781112287384) (lf 3244381) (lf 7315234859))) (node (node (lf 13624254603) (lf 136902151184567) (lf 130857051963562) (lf 105563585773596)) (node (lf 100615582834823) (lf 1745097) (lf 942139) (lf 126456722931776)) (node (lf 106113677861009) (lf 14027423888) (lf 3457327) (lf 106113677861009)) (node (lf 8781442908838841073806) (lf 122059885199514) (lf 3457383) (lf 8781442908838841073806))) (node (node (lf 79174434898054) (lf 103916399648939) (lf 202317387923504) (lf 827422)) (node (lf 6789122479188201341064) (lf 5436416071) (lf 139104597410012) (lf 827488)) (node (lf 11745419399) (lf 7852499029) (lf 3277117) (lf 11745419399)) (node (lf 105564995960976) (lf 1827031) (lf 3252619) (lf 105564995960976)))) (node (node (node (lf 4765048839) (lf 1499191) (lf 131407143526567) (lf 100065222246416)) (node (lf 5570256915) (lf 106115557187741) (lf 68727597867123) (lf 11677769774)) (node (lf 837755303000948874) (lf 6241787981) (lf 3457297) (lf 837755303000948874)) (node (lf 32438747504683) (lf 119311441649815) (lf 3490127) (lf 32438747504683))) (node (node (lf 10268844169) (lf 35737953558581) (lf 16040960171) (lf 10201096216)) (node (lf 1237015) (lf 106115288670369) (lf 206716307144760) (lf 12482797626)) (node (lf 8117288054694580748428) (lf 22414966854) (lf 3260709) (lf 8117288054694580748428)) (node (lf 7315365933) (lf 14967087259) (lf 3440993) (lf 7315365933))) (node (node (lf 11476885643) (lf 12953526425) (lf 13429788191944442740780) (lf 126454307012636)) (node (lf 118209782145159) (lf 5839069255) (lf 8389566557) (lf 14362001475)) (node (lf 105563922038928) (lf 12470512450370236071954) (lf 3277107) (lf 105563922038928)) (node (lf 1450033) (lf 68725987057741) (lf 3244397) (lf 1450033))) (node (node (lf 1187857) (lf 103366643826858) (lf 7852679251) (lf 16912449566)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 1139544861982818492) (lf 16912449632)) (node (lf 100617059360903) (lf 16443416787) (lf 3440961) (lf 100617059360903)) (node (lf 63225878470707) (lf 23623114832) (lf 3473785) (lf 63225878470707)))) (node (node (node (lf 10134610055) (lf 1396146674501828630) (lf 1071984270166769830) (lf 9664462864)) (node (lf 10403111059) (lf 105565801365660) (lf 68727597867061) (lf 138550143057966)) (node (lf 51131384569883) (lf 14832738507) (lf 3424537) (lf 51131384569883)) (node (lf 102816082649227) (lf 999917328870719638) (lf 3293523) (lf 102816082649227))) (node (node (lf 1138699) (lf 66524816023607) (lf 16040878283) (lf 133051108442136)) (node (lf 30238650327059) (lf 106115221553312) (lf 136904835801273) (lf 126456320278586)) (node (lf 157232243359766) (lf 6510223433) (lf 3211559) (lf 157232243359766)) (node (lf 26941189349415) (lf 14967005387) (lf 3539297) (lf 26941189349415))) (node (node (lf 1155085) (lf 1531963) (lf 1958063) (lf 286750)) (node (lf 1253401) (lf 6912794631) (lf 8389369917) (lf 16643981379)) (node (lf 811043) (lf 16309199059) (lf 3473719) (lf 811043)) (node (lf 4362477615) (lf 16980353237) (lf 3441009) (lf 4362477615))) (node (node (lf 114908697059469) (lf 102816283967642) (lf 7718330419) (lf 12885426211)) (node (lf 17044376608779) (lf 15638077641) (lf 3187075) (lf 16912449637)) (node (lf 1450151) (lf 16443482325) (lf 3547567) (lf 1450151)) (node (lf 133602945163411) (lf 16309346531) (lf 3219847) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 133053390676114) (lf 958565) (lf 3391869)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 134706483585203) (lf 16912449571)) (node (lf 102814874558611) (lf 1486229663507824650) (lf 3350935) (lf 138554706460786)) (node (lf 1450121) (lf 188022327492630) (lf 3342661) (lf 1450121))) (node (node (lf 13356032135) (lf 100617327796375) (lf 8121032777) (lf 138548129792016)) (node (lf 14161436819) (lf 35738222010417) (lf 139104933028053) (lf 12214599734)) (node (lf 121506840682651) (lf 15906611405) (lf 3440927) (lf 121506840682651)) (node (lf 3288703019) (lf 136903762043033) (lf 3473751) (lf 3288703019))) (node (node (lf 9597722763) (lf 11511308765289750364184) (lf 130857723248810) (lf 95667980976156)) (node (lf 84023517438318590189256710) (lf 696397) (lf 136904768684216) (lf 117660629778496)) (node (lf 88521223381137) (lf 6510223433) (lf 3359023) (lf 88521223381137)) (node (lf 96218744414351) (lf 122060556353690) (lf 3342691) (lf 96218744414351))) (node (node (lf 112160656171146) (lf 3959840795) (lf 202317388120144) (lf 548894)) (node (lf 119307817394327) (lf 117661167575174) (lf 139104664527037) (lf 133055269191766)) (node (lf 10847144907794593103878) (lf 1089988771796639890) (lf 3359035) (lf 10847144907794593103878)) (node (lf 12953460911) (lf 139103053717661) (lf 3359091) (lf 12953460911)))) (node (node (node (lf 1543577607) (lf 7852204085) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 3422724115) (lf 68723839311917) (lf 134156727763122) (lf 11677491246)) (node (lf 12550643867) (lf 1679437) (lf 3547567) (lf 12550643867)) (node (lf 1908873) (lf 119311441748167) (lf 3359055) (lf 1908873))) (node (node (lf 9731907719) (lf 101167352037526) (lf 16712016073) (lf 100065759117336)) (node (lf 117108525703317) (lf 175926222979120) (lf 2039929) (lf 136351656640566)) (node (lf 121508719763613) (lf 183623811153990) (lf 3178789) (lf 121508719763613)) (node (lf 4094042157) (lf 1117012018828214424) (lf 3318163) (lf 4094042157))) (node (node (lf 10403045515) (lf 12416639129) (lf 1941613) (lf 117658213859356)) (node (lf 118207768879239) (lf 1745101) (lf 207816020082746) (lf 133053792796736)) (node (lf 88521156264080) (lf 14027391120) (lf 3506479) (lf 88521156264080)) (node (lf 1071953480082866318) (lf 1810525) (lf 3506535) (lf 1071953480082866318))) (node (node (lf 95667176464522) (lf 103916399648923) (lf 202317119488048) (lf 15435874334)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 139104597409980) (lf 15435874400)) (node (lf 15503581351) (lf 12544308438262509879316) (lf 3350935) (lf 15503581351)) (node (lf 1466419) (lf 193520556802128) (lf 3375481) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 31339772796951) (lf 1071984270166999238) (lf 102264245534736)) (node (lf 5570453523) (lf 139101174472891) (lf 66528306159701) (lf 126455514972206)) (node (lf 1286173) (lf 7315529805) (lf 3490065) (lf 1286173)) (node (lf 32438747488267) (lf 999917878962176198) (lf 3539279) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 31339772813337) (lf 15906660555) (lf 117657945423896)) (node (lf 30238650343447) (lf 106115490054320) (lf 206716307046456) (lf 117660227125306)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3309861) (lf 8117414157133615939732)) (node (lf 7315234829) (lf 14832787659) (lf 3473761) (lf 7315234829))) (node (node (lf 13624369291) (lf 16711688377) (lf 16980484301) (lf 133051376877596)) (node (lf 819738705199775878) (lf 6912811079) (lf 8389566525) (lf 786499)) (node (lf 319523) (lf 12470512451469747699730) (lf 3309875) (lf 319523)) (node (lf 35737416622125) (lf 53332555702301) (lf 3342701) (lf 35737416622125))) (node (node (lf 1225023082331250700) (lf 103366643826842) (lf 7852679219) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 1958111) (lf 15435874405)) (node (lf 127005875364007) (lf 14832836821) (lf 3473729) (lf 127005875364007)) (node (lf 92487031319405306755432466) (lf 193520556802128) (lf 3506553) (lf 92487031319405306755432466)))) (node (node (node (lf 11208351879) (lf 1396146674501730326) (lf 1071983720075411622) (lf 9664503824)) (node (lf 12013723795) (lf 138551351550138) (lf 112434676543674628493180980) (lf 102266795671606)) (node (lf 51131384569869) (lf 15906480331) (lf 3244315) (lf 51131384569869)) (node (lf 12550791339) (lf 136903762043093) (lf 3342675) (lf 12550791339))) (node (node (lf 1812045835) (lf 66524279136281) (lf 16040878251) (lf 136349643374616)) (node (lf 47830836371475) (lf 581699) (lf 136905574121688) (lf 133053390143546)) (node (lf 157232243359766) (lf 794705) (lf 3309863) (lf 157232243359766)) (node (lf 1360113478899417126) (lf 14967005339) (lf 3162467) (lf 1360113478899417126))) (node (node (lf 86321394720907) (lf 4094124083) (lf 16040911023) (lf 11677319198)) (node (lf 1261038683667218452) (lf 127008023060679) (lf 68727329366109) (lf 16912449603)) (node (lf 1315106070263595042) (lf 16309215443) (lf 3506487) (lf 1315106070263595042)) (node (lf 3288719377) (lf 14832803997) (lf 3457393) (lf 3288719377))) (node (node (lf 97317584773261) (lf 1548349) (lf 7718199347) (lf 14362001443)) (node (lf 32437673631771) (lf 15638143177) (lf 3227907) (lf 133056342933606)) (node (lf 1515687) (lf 16443416725) (lf 3178821) (lf 1515687)) (node (lf 133603213598867) (lf 16242229475) (lf 3244411) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4a385c35f072d 0x1152386c61d03be 0x794346470f880a 0x77430c471183be) (w 0xcba309c7110c26 0xbec1684711867e 0x1c5630585c88e27 0x1c6620987178ae2)) (q (w 0x15c438dc60b0a49 0x152a38fc13f0e3b 0x1c8e2e587218be6 0x1c9637784230de5) (w 0x15ea393c60b0ae1 0x14342bc457b8a1e 0x9da394c52b055e 0x17cc2f8472b81f2))) (q (q (w 0x1772397c5750e5b 0xeba2eec5f10be6 0x143c2fc473185f6 0x105a399c52d096a) (w 0xe94168473587fa 0x1ce630585468e6f 0x17c439dc5f30b69 0x12d439ec3f50be3)) (q (w 0x1d0621184b08e7f 0x50c3a1c71b0b61 0x1d1e30585ee8e8b 0x17ba3a4c60b0b61) (w 0x1d04206874b8e2a 0x182c2b3474d8846 0x1d3e28585cc8acf 0x8c43a8c17f0459)))) (q (q (q (w 0x1c9e39385468ea7 0x176a3aac7470ab1 0x17c425a47578c16 0x1d6e2d883f48eb3) (w 0x504296c50f0a59 0x14cc2f685d48ebb 0x16ec28b445588aa 0x14ce0cf81d28a2f)) (q (w 0x9e23afc163037d 0x70407c87618326 0x144429285470282 0x151e0fd822c8a23) (w 0x1d8e0668175045d 0x9e23b2c7390bb5 0x7ec13a476781f2 0x1dae0ee82ae8ed3))) (q (q (w 0x1db62a685e10a51 0x1dbe32f819f0cc5 0x2a3b8c0cf0735 0x17ec2a9477383fe) (w 0x1dd611e821a8aa7 0x5023bbc7570b91 0x1dee0e287798eda 0x1caa3bec26104c6)) (q (w 0x2dc0a1472b84fe 0x1e060a486c88eff 0x131a3c1c1770831 0x12842474785874e) (w 0x1e2638e81428f0f 0xa54361478b855a 0xa64359478d8da6 0x3b23c6c78d0536))))) (q (q (q (q (w 0x16ec2dc478f849e 0xfcc3c9c5790f23 0x1e5e2f085928f2b 0x153c2cac5bb0b29) (w 0x1426284855a8f33 0x2a3cdc74307e5 0x15a23cec109021a 0xa6437a45698c12)) (q (w 0x1e54156479f8d72 0xb2428385868f2b 0xe8439b47a18a72 0x1cde0bb81ca8743) (w 0x15323d1c7930559 0x15dc0e1854d8a16 0x1e9e30585588f4b 0x15c23d4c72f0969))) (q (q (w 0x1eb610f87ab8f4e 0x87c3d7c50d0abd 0x17cc2d247b18a56 0xe243dac5270f67) (w 0x1ee630585a28f6f 0x1d5c29247bb8bde 0x1ef628485268a4b 0x1efe237850f0bc9)) (q (w 0x1f0629587af0441 0x15423e1c09d01b5 0x1ecc2c847c58a1e 0x1f2619983890f8f) (w 0x1b1c352823d0dd1 0x1f361f082d08f97 0x181a3e7c7b90b61 0x143429546078c12)))) (q (q (q (w 0x1b2411e86f28a1b 0x17f4298452b8d4e 0x4f22b1c15f0ac6 0x14042aa413d8f6e) (w 0xb22280c53503ee 0x141c29c45558afe 0x13c0e9450782be 0x15fe25084c28a73)) (q (w 0x131a3e8c11304f1 0xa5c13b47d38306 0x9dc02a82748fab 0x1f6639c85b08faf) (w 0x67400547db8386 0xd841cc47dd8d26 0x1f860cf81ca8fbf 0x57a3f1c19f0891))) (q (q (w 0xff4223445588aa 0x1f9e3d282ac8fcb 0x16c43f4c60b0b1d 0x14a23f6c3330fd7) (w 0x1c842ad47ef8f2e 0x1c863db81428ab7 0x10723f8c5f30b21 0x198a3f9c17708be)) (q (w 0x1324265867103f6 0xa1432d47f58cea 0xa1432a47f7850e 0xa1435f47f98d7a) (w 0x108c20847fb8cae 0x1ffe39481428ffb 0x200628585930665 0x9e22b1c563048d)))))) (q (q (q (q (q (w 0x14e627b819d0a72 0x4d23e4c7c90d8d 0x6740e7480387c6 0x70c3b68142900b) (w 0x19bc07f8654900f 0x7e411648098d7a 0x142c2ef480b8192 0x203e1928458901b)) (q (w 0x11a2408c1db055d 0x43c0a747658eca 0x179e30585e69027 0xfda40ac10f0545) (w 0x156c0e243f78be2 0x14bc2fd84fa902f 0x12ca40cc15f0006 0x125c25a481b8842))) (q (q (w 0x20762b882ac892f 0x207e0e087270559 0x13ee27e84fb0005 0x87c27ec755096d) (w 0x20861b983ea8eab 0x208e11d823d0c7d 0x1a24412c23d0d19 0x1d8613f8760904f)) (q (w 0x12d2287c50f0ad5 0xfde1fb856b847e 0x1572414c1630825 0x15c226482b8a16) (w 0x14c226482d80aa 0x8f4157482f80a2 0x20ce21184b69063 0x15da3abc7570b1d)))) (q (q (q (w 0x124c276450b8a16 0x142e28585de906b 0x177e249827f09e1 0x1f3241bc23d0cc9) (w 0x20e61e287cd87ba 0xf3241dc7650381 0x12a241ec11106c2 0x1eac10e483f86f2)) (q (w 0x9e2420c2ab0f57 0x124c27848438772 0xf1a423c3cf108b 0x20ac2e648498222) (w 0x212e1ba83669057 0x13ca426c16f0835 0x214613f884f889e 0x1662429c1630435))) (q (q (w 0x17ec2c445998bf6 0x215614b84f08b13 0x1b4242bc7b90bb5 0xd7c1e64859847e) (w 0x21762f985ca90b7 0x217e01180270739 0x163a430c37705a1 0x8bc35047478e8e)) (q (w 0x6fa431c233047e 0x1d2c207455b8ab6 0x21963d385da8e97 0x20ae208882b043d) (w 0x219e25f818d0985 0xf32434c189098d 0x15340e0486b861a 0x15463df855090db))))) (q (q (q (q (w 0x12b23dfc5090439 0x61415c486f89d2 0xfe424648718576 0x21d60fd823090e7) (w 0x57a43bc1fb04f9 0xde427647a18f42 0x21ee1b883c490f3 0xa8a43ec42f097d)) (q (w 0xbd4173487f89d2 0x1e8e3d183f09103 0x178a441c34907e9 0xd7c1cc48858b76) (w 0xf8418483c8910f 0x1dc61d087709113 0xd741e3837d0915 0x10bc1d184be9117))) (q (q (w 0xe7417a8398911b 0x11dc280815e911f 0xca404245018416 0x116c3f248918646) (w 0x4fc3da83868fcb 0x22563a183f09127 0xf1407c83cf027e 0xd7c1f6885b112f)) (q (w 0xf3418e83c69133 0x28c13781149137 0x227e05c813e913b 0x122a450c1fb0921) (w 0x1ef40a148a387fa 0xa4415548a5843a 0x22a624384a8914f 0x12c23d4c7a90555)))) (q (q (q (w 0x105c24584210926 0x22b63e783f49157 0x52415c48af8712 0x1d0e3a183f49163) (w 0x22d61a088b38282 0x12da45bc0ff027d 0x1eda39ec4230e7a 0x111245cc89f0172)) (q (w 0x22142dc48bb88ae 0x22f6186844c910b 0x80245fc3fd09ee 0xff445f84910346) (w 0x1fac19748c18012 0x1ebc2d448c387ea 0x9fc13c47af843a 0x1ef63de821c918b))) (q (q (w 0x1cec1f848c7827e 0x23261c4873b8b4a 0x197c1e782d9018a 0xfb41e586910d26) (w 0x232e34488c10d2e 0x23361c387b50285 0x119a467c743027d 0x31409e48d1867e)) (q (w 0xb6434880f90cbe 0x232c34483ed0d22 0x21da460c8c10d2e 0x129422c48cb8346) (w 0xb3c1fe88d38916 0x235e19e83f491ab 0x1a7246cc1eb0579 0xf2c1ee88db8996))))))) (q (q (q (q (q (q (w 0x232c46fc68b11bb 0x59420948e19182 0xe142d485bb0b9e 0x15bc29f859f06aa) (w 0xc28185050b5e 0x19dc34780c3017e 0x3e401e865f027a 0xda4238869105b2)) (q (w 0x15422683f9042a 0x238446a869709ee 0x230618688c107da 0x1dcc248843904f9) (w 0x132c34548df91be 0x129434e811111c3 0x2c46f80a3091e 0x1dcc47048df9182))) (q (q (w 0x122c252869d0922 0x230646088df086e 0x3340b8824f045d 0x22c2471c62d11bf) (w 0x5c443a48e5852a 0x161e2c382c891cf 0x8ac08782490545 0x8c13a827d094a)) (q (w 0x7ec4738439091e 0x129446d48e79142 0x3e445c88e291b7 0x239c345865f11ba) (w 0x237634882d90d12 0xfc2471c0f9027d 0xa6c45848e7879e 0x239c47183ca91d3)))) (q (q (q (w 0x182c2f985b10a4e 0x3141c485a30b4a 0x1a4416c88dd0cbe 0x1a5c46083ed0d26) (w 0x228446d868a8b4b 0xa5432348db8916 0x12d4271882707b2 0x168c30585ef0c0a)) (q (w 0x31413c838904fe 0xb6446d86890402 0xf0434886930cbe 0x129434d869d07da) (w 0x122c24884930946 0x1a5c2d284370876 0x23544608007089e 0x16961fc844c8b47))) (q (q (w 0x8741f887490ab1 0x2ec4574559816e 0x119c3bb840c8c0b 0x16a23bbc423067e) (w 0x68c3b945a98b76 0x80400481a49183 0x236e174839691ab 0x23762de857b114d)) (q (w 0xe622b0c57d0ac1 0x13e2475c397004a 0xdf424588ed8862 0x13e2477c5a3078a) (w 0x168e2d188ef0866 0x23be1c485e10b4d 0x23c6233888507dd 0x882479c2730349))))) (q (q (q (q (w 0x23ac46d48f58ac2 0x23de19f846c91b7 0x2d420988ef0b99 0x944115822d02c2) (w 0x113402a88f28b9b 0x43c32348ef8922 0x3e406288ce8c8f 0x1a240fd88e091e7)) (q (w 0x1a4432f869311e6 0x1734479868891f3 0xfe43bb869b11f2 0x197c16c833f11de) (w 0x13dc1f686910d26 0xc7c22783c50796 0x1a5c22b869d064e 0x2352477c5a305a2))) (q (q (w 0x106401381731182 0x1134256842d082e 0xff422d848b0922 0xb4418f845711de) (w 0x215c1c245a38b46 0x215e19f82d908ce 0x235619f88ad0709 0x23ce1a888ef85b2)) (q (w 0xd7c34886970b46 0x4fa47cc6930b46 0x16bc2f448fb818a 0x23f6164849f0b0a) (w 0x8ba47fc4230819 0x1ecc1c34901830a 0x92411549038b6a 0x241e050822c920b)))) (q (q (q (w 0x242620f80250461 0x10b420c817f098d 0x1062486c3fd1217 0x2446216890f82e6) (w 0xb9a2c0c5810591 0x105c489c419004e 0x245e0c1841e922b 0x23543484919882e)) (q (w 0xb4c2d1835106be 0x23e41fe845b1232 0x128427645a38d26 0x64c182844891ab) (w 0x197c05a889891f3 0x1a2248dc2e9073a 0x226405a80b710ea 0x132c42f868b0cbe))) (q (q (w 0x236c1d3862d1236 0xc241e287cd0d3a 0x217e1f6869305a2 0x197c062879b11c5) (w 0xc241e283cf067e 0x1a2434882d11136 0x226621f84908f37 0x1e6e42f879b0d25)) (q (w 0x1a7448dc7cd11a9 0x94c066822c923b 0x2c32f88b90c5a 0x1a2c089811103f6) (w 0x226c07c86910996 0x217c34882d905a2 0x168c48e879b0d2e 0xe243e783ee8f37)))))) (q (q (q (q (q (w 0xf6432383ca8f9f 0x132c34587cf079e 0x1a5c16c833f018a 0x23840fd85cc8c8f) (w 0xfe416c86470d12 0xc2434984450cbe 0x168c42f869105a2 0x24743cd84f70d2e)) (q (w 0x161416445cd8b46 0x10342d782d70b0b 0x122c0af83f90a6e 0x1d04249849b093a) (w 0x16e42dd85f70b9e 0x108c47883ef08a6 0xc241e242d7867e 0x1a4c16b83cf0937))) (q (q (w 0x1a5c34a86770d1e 0x173434d82d1061e 0x16ee256848a8b73 0xfbc3a083cf1069) (w 0x20e2323c5b10bde 0xb442dc869d0612 0x191e323869c8b73 0xfbc3cdc5f10961)) (q (w 0x13cc27783cf0926 0x191c26f83ee906b 0x1d342e4860b0b62 0xb6419f840d0eee) (w 0xc24349844507f2 0x16e427b83ed0d22 0x168c2e6869b0846 0xfca2dcc2d10d2e)))) (q (q (q (w 0x5022e6c3310fd6 0x164e2c985e10a52 0x1fb41fa46478666 0xf12470c2d910bf) (w 0x10f4433891d86ee 0x248608983cc923f 0x128c245891f09f1 0x2e4457491f8b72)) (q (w 0xcfc1d4862d1247 0x197c34b82d910ce 0x247c1f686910d26 0x1d0248fc5b90946) (w 0xb643a3c7110e8e 0xf1418288db0d22 0x124c34b891f0d36 0x1a4c2dc837d06f2))) (q (q (w 0x249e22888f0924b 0x122c27c843d0789 0x24a649285b906ee 0x1a4c495c33f07dd) (w 0x182c2d883c5079e 0x108c16c840d0b92 0x1a5c21e88db0d22 0x122c1fc891f0d36)) (q (w 0x13b2492c929124a 0x13e2494c69d07ba 0x23741f84925924a 0x24b647f869691bb) (w 0x108c16b833f124d 0x1ddc26f874c85af 0x172a16bc2d905ae 0x24b438884df8fe2))))) (q (q (q (q (w 0x1a3c16b89288b97 0x122c1fc86950cee 0x13b434e474d8d2e 0xfd43a485c88eef) (w 0x1a6c3a686928b93 0x168c2dc891f0d22 0xfe418284448e93 0xb5e16c82d70e8e)) (q (w 0xb5a3a3c3051185 0x1a5c34a86770d1e 0x129434e869309ee 0x249434887490926) (w 0x247c2d185b90d36 0x9da16bc92507da 0xf3c1f745b9852a 0x1d3616c87108e93))) (q (q (w 0x12c23f8c26d0349 0x247e34d89150842 0x23ac492c09f0015 0x17bc48f83ed0732) (w 0xc14388858f0c16 0x128c02c891905a6 0x122c249869306f2 0xff422287e50922)) (q (w 0x163e16b845b0b46 0x163c305c30905a1 0xb5c1fe845b088a 0x1eec1c242d78b46) (w 0x1f9607c827c8b1f 0x8aa48fc23b055d 0x2ca493c22d0046 0xfb442d49298132)))) (q (q (q (w 0x24be152861290b7 0x662437c37d10dd 0x101c24f419982b2 0xc1e1608306893f) (w 0x10a20cdc1590335 0x56c0fb44298806 0x5960ab816483ef 0xd521abc2c306ad)) (q (w 0x55c0b443558586 0x59e0ab816682d3 0x218a0aec15d07f5 0x101c28043fb848a) (w 0x14062818002880f 0xa281c5050005 0x14bc0af400389fe 0x1416298815e89ff))) (q (q (w 0x57a297c53502bd 0x15140dc415f8a6e 0xb262c182c88373 0x133a1b7c5a106dd) (w 0x180426745318bfe 0x133e30184ce8a6b 0xdba290c6090a41 0x17cc28e436f8c12)) (q (w 0x14562f085148a3b 0x148a28cc57d0a31 0x17ec2df45238afa 0x14ee2fd853a8a6f) (w 0x14122a0c5fb0a81 0x17b42e045058bfa 0xe2f680028a8b 0x170a2bec5ed0b01)))))))) (q (q (q (q (q (q (q (w 0x176429745818bb2 0xb262ec82c88a5f 0x167228dc5af0a35 0x16bc28045838b5e) (w 0x16162d785848a03 0x572281c56f0a05 0x22a20aec401058a 0x56c203440186ea)) (q (w 0x101e2c7874082b7 0x1d4a2b7c2850555 0x15ec156458f8142 0xab4285846c8b3b) (w 0x12d43dd83868b43 0x16fe39684b68b5f 0x170624683750921 0x140a2e1c5930669))) (q (q (w 0x17660a180c3017e 0x11b22f0c28f0a0d 0x140c2e345ed901a 0x17ee39784b68be7) (w 0x14b40a145fd855e 0x18060b0841c8bff 0xd0c2c9c5930661 0x18260f788728c07)) (q (w 0x13ca397c17b0015 0xd441c34863852e 0x22a605c889290e7 0xaaa498c2e50739) (w 0x2ec2d749338af6 0x24d622784448b5f 0x231a49bc37509e1 0x2d41cd48c783ea)))) (q (q (q (w 0x24ee05d83869273 0x16ba49ec01f0015 0x177c25a45af847e 0x15ec2f785df8556) (w 0x2a49fc5ab0f72 0x25061cc88eb013a 0xf1c04e80570015 0x250e1cc88eb078a)) (q (w 0x33c005494586b2 0x114c22887a0928f 0x114e253886688a3 0x13b23d0c0f90791) (w 0xc141e24949894e 0x142c237494b86a2 0x12543bb450b855e 0x29c2c747778926))) (q (q (w 0x25360f782768b1f 0x13b24a7c0210739 0xfa416849518952 0xddc43c495387ce) (w 0x1cd622d873490f3 0x11124aac3fd0b75 0x256622d895787fa 0x256e25b820f093d)) (q (w 0x2576252835b0915 0x8ba4adc95b0961 0x24c1aa495f82e6 0xb22049c3850712) (w 0xd442cd82d705d6 0x1a3c34a83850126 0xd7416b42c98d32 0x10dc1e5459b85a2))))) (q (q (q (q (w 0x258e3c883f492c3 0xf6e2be85ad07b5 0x250a2d6c0d51261 0x174a498c3ed06be) (w 0xc242cd45d38a0e 0xd4439d83849287 0x4341f5473b85a6 0x1e4c1f8496590b6)) (q (w 0xb5a4b4c2ab12cf 0xe5a4aac955059a 0xb5c16f873505fe 0x25b61f684f892d7) (w 0xc3416582cd12c9 0x16f24b2c35f05ae 0x22cc32f496f8eba 0x25c61e783c701f2))) (q (q (w 0x21aa397c80b0e5d 0x1cbc20e486b8226 0x12d425882330842 0x25ce22d84f88963) (w 0x11dc21086010ee9 0x1a2441384b5096e 0x44c18683c88c03 0x1a3422d8600904f)) (q (w 0xe1423a87408c03 0x16c42da87b90e5a 0x11cc3a7892c92eb 0xd441c284070b4e) (w 0xcfc4ba83ef12e2 0x1a6c4b9869705b2 0x642203c6990d22 0x184c1278173006a)))) (q (q (q (w 0x119c236842103aa 0x1ddc278844f052e 0x1a2c264869d0926 0xc341e5474f899a) (w 0x1d3c25847778226 0x9e24b8c4cd0d16 0x238c27983cb0876 0x1a2430080c5052e)) (q (w 0x1ddc264869d12e2 0xcca471c4cd0d16 0x1cb4471897185a6 0x14b42b087e9101a) (w 0x16f42d885b70b6a 0x25de19f83cf07ea 0x12d4119872f045d 0x2d406284750d12))) (q (q (w 0x238c16987cf070a 0x14b4266868b0eee 0x16c43dc85bd0ac2 0x16d439685b7101a) (w 0x10e420b472f87de 0x13ac23382790842 0x93c11648e3889e 0xe1c3f880b512f3)) (q (w 0x12c4249847509de 0x1a2c0d184c90d3a 0x12a427747f1899a 0x11243f88601052e) (w 0x132434e869b11c6 0x180634c84cd0d16 0x8cc116892901e5 0x31423a8689096a)))))) (q (q (q (q (q (w 0xbe43e78385016a 0xed430082d305ea 0xf743e683e50766 0x1ee4406872d0e5e) (w 0x16c42db85b50ac2 0x1a6c4bb83ef0b7a 0x1a64264869d0d22 0xcfc203865f09ee)) (q (w 0x1cbe3a283f48c03 0x120a3e7c33f0172 0x113413e83f903de 0x1a243a784b10346) (w 0xe1c1c280c505a6 0x1ee42f3880d0e5a 0xfd42d885b70b6a 0xd441d883bd077e))) (q (q (w 0xcfc3e7862d0c02 0x133434586910d36 0x101c32f84f70d32 0xcfc4ba83f4880f) (w 0x101c34b848385b2 0x101e34c86910d36 0x59a258c3050661 0x11d41c341678a7e)) (q (w 0x168c16584588a7f 0x107a2f3c45b12ae 0x108439a460185c6 0x18060bd86008e9f) (w 0x116c1fe81fd0016 0x1c4416988aa8fe3 0x16c42da87e90e5a 0x28c1e5830507ea)))) (q (q (q (w 0xff4248833f08b6 0xc3402a83ca91c7 0x238c10087f1117e 0x1fc61fe82d70922) (w 0xe1423382d30e9d 0x16c42db87b9101a 0xef44ab844f07ea 0x25cc3f8874f86a2)) (q (w 0x23d23f8c33f08b6 0x22ac20f85f902c2 0x1dcc34482e3018a 0x1244450877703de) (w 0x1d3c22d83fd05ae 0x116c3f889730cbe 0x101c348869b067e 0x25541db85e68e9f))) (q (q (w 0x107c17b84188fe3 0x255c1d984f89157 0xff422d848b09ca 0x108419f88f0917f) (w 0x1cec4ab8735089e 0xf3c3f888bf076e 0x101c348845b0e9e 0x1cee14b8278880f)) (q (w 0xcfc119875907dd 0x123c20a84930456 0x105627c81fb1142 0x5023a7c90307e1) (w 0xf2c296875981f2 0x230c1fa83050b7a 0x1a5c16c865f067e 0xcca3f8c691080e))))) (q (q (q (q (w 0x1fb41f748e38fd2 0x240e16c88f5867e 0xfac437810f04ed 0x7ec16582cd091e) (w 0x1a74265868b05ae 0x1fc41e7890292ab 0x1fc634884070d2e 0xcca4bac3050669)) (q (w 0x25ee3cb8977867e 0x101c3f888f30d2d 0x2d41ce44078d22 0x197c46188cf05a6) (w 0xf1c1e280f9060a 0x258c2f147f187da 0x113c479c4670bc7 0x1a5c211833f12a2))) (q (q (w 0x1fc41ac89730d36 0x132434e83ed067e 0xe6a4a8c4070d32 0x81413e497d85ca) (w 0x2606170839a92ff 0x25441af833f0fe1 0xb1c4ad47f1880e 0x141c2eb85eb0e1e)) (q (w 0x1d0425b81b1041e 0x16d4406872d08de 0x108c1f788f10b6e 0x22fc34b833f041f) (w 0x132c34c869d06be 0xf3c33b8695099a 0xa5c4128164858f 0xb7427f88350a76)))) (q (q (q (w 0x24b420781b1089e 0x12642378467096e 0x1a5c3a0842308e6 0x1a7433b869512e6) (w 0x2034396833f0992 0x16c42db85b50e2a 0x1a641f6833f07de 0x1fc4163868b079e)) (q (w 0x9f20d8c69b080e 0x87216ec2e10ee6 0x7bc0fd8689047e 0x18b411f873c8933) (w 0x172c1698397074a 0xfe4087885b060a 0xb3434b85bb07d6 0x1a2416b896b0596))) (q (q (w 0xd7c1f6869b12aa 0x105434445cb867e 0x124c3a083f70d2e 0x15843968499091e) (w 0xfbc31685bd0b6a 0xe5c1ce83a5016a 0x83a1fbc33f079e 0x1a5c19f86770d2a)) (q (w 0x1056186885a841f 0x1f341fb82df041d 0x11c41af85cb09a2 0xf3c163868b0362) (w 0x101c34d83ed0fe2 0x42e08582788363 0x2941b3420f8346 0xd441c242c78792))))))) (q (q (q (q (q (q (w 0x101e39a869687ef 0xf2224cc4590889 0x7ec11545cb860a 0x6c60d886928baf) (w 0xb422f5c3d907e5 0x11621efc3e307be 0x1a562228677864e 0xcfc3f8c2d90665)) (q (w 0x20d63ab846c904b 0x8c245fc24d056d 0x13ac13c492d840e 0x255616c833492a3) (w 0xe7e1d1839f05a1 0x11344adc0550349 0x260e06a897c92d7 0x2c16f8361072d))) (q (q (w 0x2616184830d05a2 0x261e20b82f51229 0xeac4c4c3a905a1 0x3e405c88ce9317) (w 0xdc41d483cb0c5a 0x263e12c82bc931b 0x1c4e1bb83230e25 0x1072163c2c70789)) (q (w 0x25f4172842b0046 0x116c184898505a2 0x261612d84c692fb 0xb424c8c3ed12e5) (w 0x2656279899388ae 0x13ca4cbc259098d 0xc2445d49998536 0x266e088800a9177)))) (q (q (q (w 0x25f417288270792 0xb4c302869107da 0x5fc3168689083a 0x10b4263825b04a2) (w 0x25f622d8453067e 0x94431685590d11 0xed413b81ef04b6 0x6c41e7823312e6)) (q (w 0x10ac26384bf09d2 0x15660d8897d0f9a 0x25f63cb85b707e9 0x1a224cec33f0e9a) (w 0x96c128862d0c0a 0xb4427b88ba933f 0x131c182842f058e 0xcfc4cf8453133a))) (q (q (w 0x1a5c1ff869105b2 0x1a2c0d886930ab2 0x9c4225499d8d3a 0xc24444845709e6) (w 0x9e40518204933f 0x268e27389a184ea 0x1e2415549a5886a 0x13cc4d4c27f134f)) (q (w 0x1a2405b896d134a 0x96c128868d0c5a 0x10bc263823304ae 0x2514433899f05a2) (w 0xffc0d8899d07da 0x1a74266868b0ab2 0x251634986990992 0x1fa42ac87f10d2d))))) (q (q (q (q (w 0xf3c19f83f30b62 0x267605a81428ab3 0x1a224d2c2f70736 0x96c128862d0efe) (w 0x1a441f689a5098e 0xfcc2de852d0ab2 0x25141e787cd067e 0x1334345865f0d26)) (q (w 0x6c434c84c90d3a 0x233c27387668ab3 0x18b40bf80b90982 0xb4417a83ab083a) (w 0x115c21b8439131a 0x1a223b3c42d08b6 0xe1c05080c5045a 0x9b41e5835106ce))) (q (q (w 0x1ee4258844904e2 0x12ec1fa85b10fd2 0x1d9c27684f310f2 0x116c2168987067e) (w 0x267a258c6910362 0x26243b3c8bb09ee 0xcfc491862d0756 0x12c434b83ff05b2)) (q (w 0xffa258c1b10d22 0x251627c887988b6 0xfb41cf89898ece 0x1a22258c1b10962) (w 0x10740b0822102e6 0xb6423f869708b6 0x248c2b087b9070e 0x1a442de85b10172)))) (q (q (q (w 0xbfc1d183ef0c5a 0x1f3419f82f50756 0x1a2c2ac84b1079e 0x197c26484cd0d3a) (w 0x12c634c81b10d26 0x131a2acc1f90461 0x94440498d84a2 0x261c1c782d6933f)) (q (w 0x1cd41fe845b05ea 0xb5c17b8396934b 0x179a4d5c35f07da 0x12422f3c42b1286) (w 0x2dc09f494386ca 0xc9c18f83c4935b 0x26c61f088d4935f 0x233a4d9c1510115))) (q (q (w 0x5ec11749b5867e 0x26bc1cf49b7819a 0x9da4d7c35f07da 0xe8c16b49b983f6) (w 0x26ee25881b106be 0xc244ac88ef0d2d 0xb5c2d1859b06a2 0x1a44258869305fe)) (q (w 0x248c32f459b9376 0x18b616b83ab0c5a 0xd441c288010b4d 0xb64349833f0c5a) (w 0x6c42cd89a50d2e 0x166e4dd86910962 0x18b61cf89af1361 0x101e16982d9080d)))))) (q (q (q (q (q (w 0x1a442f389030d2d 0x238c2ed48019356 0x136416c89a588ce 0x179c19f88010d2e) (w 0x1a7421089ab0d22 0x124422182dc8bcf 0xe5c4a0877310b6 0xfb44b288eb05ae)) (q (w 0x23d216bc93106be 0x1a2c16b8691080e 0x1a4c2f3869d0996 0xb5e0d884b10b36) (w 0x11c44bd85a70591 0x1a4420383d507a2 0x1a7416b83cf1262 0x6c4349859b0bce))) (q (q (w 0x128443342c98962 0xb24258859b05af 0x14dc27f41b18362 0x129c16842c982ba) (w 0x1f344a482d085bb 0x50407e85d8880f 0x14de442846c8963 0xfc22cdc3df0791)) (q (w 0x78c28345d98be2 0x11e623c821c8bcf 0xae22f8c0c50285 0x44c465468b84aa) (w 0xd8c06983988d2f 0x2006251848a8d3b 0x9f247ac35d0915 0x1e6c1fa494183fe)))) (q (q (q (w 0x252621689848f37 0x220c4b2c88508dd 0x12543d4497b8692 0x26ae3b98276930b) (w 0x191a4d7c0b90285 0x2dc45249b185b2 0x26f605383669377 0x12aa4dfc1d5056d)) (q (w 0x270e26089c186f2 0x14de1a485371105 0x12324e2c96507e9 0xc8403249c787fa) (w 0x27261fe89188643 0x2a4e5c52b0965 0x9e24e6c0230142 0x67413c49cf8346))) (q (q (w 0x274e0c981c093a3 0x1e8a46ec3d911b9 0x1aba4eac29107b2 0x16f41f949d7848a) (w 0x276e0cf827c93b3 0x11324eec0550015 0x132c34f49df87fa 0x278e122896893c3)) (q (w 0x140a4f2c7270381 0x13fa4f3c1010206 0x75c0af49e983ae 0x27b6087827893d7) (w 0x27be1e580f91169 0x27c61bc83710915 0x9e24f9c06b03a1 0xff44f849f5833e))))) (q (q (q (q (w 0xf2405283c493ef 0x27ee05c872093f3 0xaf24fec7eb0661 0x28060f589ff84aa) (w 0x41e14c8107026d 0x17f60ee84230bf9 0x16d4269872d0e81 0xfbe21183ef11e2)) (q (w 0xb42478c45912ad 0x116c4fb898705fe 0x1dcc4a1495787fa 0x5bc0e54a038016) (w 0x9e40518274940b 0x28262d883f0940f 0x17a40fb84cb093d 0x1bc2105c20b0aae))) (q (q (w 0x132c26486b903f6 0x14ac1d38638893f 0x1f341e345578476 0x282e0b081c28bd3) (w 0x1f140e04a0d8f8a 0x70a508c193141f 0xddc1e345518aa2 0x89c13e4a1385a2)) (q (w 0x1eb63d682ae942b 0xba250bc2010921 0x28661ce839905ea 0xd7c2484a1b86c2) (w 0x287e0d48818943b 0x284a510c35f142d 0x5dc1174a139136 0x1eb611d87ac9447)))) (q (q (q (w 0x11322abc5570d4d 0xbfc20e4a25834a 0x28a61f2864e944f 0xb7c1684a2b850a) (w 0x28be0ef8616945b 0x6fa48fc1dd123d 0x1e9c10d47278e4e 0x10f448e4a318ae2)) (q (w 0x28ce27484aa923b 0xc241e483270895 0x7c010841e946b 0xe6416f8a12946f) (w 0xb7c1cd4a39873a 0x28ee0ee881e85bf 0xf22508ca110b79 0x28f6490836706e6))) (q (q (w 0x28fe0ca81971031 0x1bba520c37306cd 0xd742f44a4382c6 0x24dc2f44a4585a2) (w 0x6fa49bc2cd07ba 0x9b42254a4782c2 0xede27684ef076e 0xf22421c4eb1085)) (q (w 0x13e2524c44d09ee 0x2922525c433077a 0x210e42184f104de 0x9b427c83b109e1) (w 0xedc5258843086a 0x123424580a70402 0xc7c22643b78942 0xd0c323431f888e))))))))) (q (q (q (q (q (q (q (q (w 0x292630b86631087 0x1b3241dc1dd1075 0x20ec36386c910ae 0xe3422785a31077) (w 0x10841a884f9088a 0x28ea42bc2ff0916 0x1bd432886c90522 0x1b1c3f886cc9497)) (q (w 0x1fa40e081dd08c6 0xfc42de85b10f8a 0xf3c1f1883b1496 0x10841a8885b0792) (w 0x122c4f882ff05a2 0x20ee1a1846e88c7 0x215c27b84630361 0x9cc13682b70612))) (q (q (w 0x12f41db8193033e 0x8040c489f105a2 0x123424580a705fe 0x215e19f88f288c7) (w 0xfd2479ca430d4d 0x28d24fec33f13fa 0xbfc168831f09ee 0x3143c54a4b93e2)) (q (w 0x293e1488a4d83ba 0x1bd432886c90dc2 0x294642b866b0d4e 0x168a529c0c5070d) (w 0x43c225844f14a2 0x8041db830906be 0x1174246848b014e 0x80413782b7063e)))) (q (q (q (w 0x292c25e848d014e 0x27c4168818908c6 0x118e21082ff0916 0xb2c2d1c25b0759) (w 0x169c3cb83349497 0x295616c838514a3 0x86c2ae87970661 0x1a443708163067e)) (q (w 0x15761198a550d4a 0x18ec05d87af1275 0x15743d7c6e50d56 0xc141de84f908ba) (w 0x1576119835103de 0x1a9a429c8530361 0x15843cb885312ee 0xb641c285ab0b4e))) (q (q (w 0xcfc4b1855e9277 0x24ec35286e110a6 0x157424c845d0f5e 0xd7c52585a30756) (w 0x27c41a881ef076e 0x122c23184c10466 0x132c37a4463891a 0x10b44c344998d72)) (q (w 0x122c4b9845b071a 0x314452438d88c6 0xe361c6886688c7 0xcc22aec35f0915) (w 0x116422345a3867e 0x20d438847af863e 0x11342238305089e 0x11ec2064711867e))))) (q (q (q (q (w 0xb643dc8715070a 0x150e280854288f7 0x73c0e5804f1279 0x214e13c8a07106b) (w 0x12a241ac1111069 0x24ee27984ef06fa 0x24f60ba80cd0461 0x292e24685c10959)) (q (w 0xb9a2ecc5d90969 0xff420f4a559156 0x1b3416c86c694af 0x296e1fe841894b3) (w 0x29760c2817f0395 0x103a52fc2d3083d 0x81413a4a618e2a 0x29963f4833094c7))) (q (q (w 0x8c2533c3631431 0x116c20e4a6982ea 0x29b625084ee94d7 0x14ca537c2d90d55) (w 0x67c226453388ba 0xf34053827694e3 0x67c52e4a738222 0x29de12b82bc94eb)) (q (w 0x35a53cc365091d 0x27ca53dc39911d6 0xa8c13c49f382da 0x5b403581c894fb) (w 0x28c41544a7f83d2 0xc9417e834a8553 0x7401181d09463 0x8ac49284f71503)))) (q (q (q (w 0x60c2604a83845e 0x12ac1bc87d2950b 0x4341e44a87950a 0xb2c1a74a89861a) (w 0x108c234434d869a 0xcba545c1dd069f 0x27b23e3c3850f8e 0xa5c15b49ed8532)) (q (w 0xab4428846c951b 0x16dc2bd880d10a3 0x53a547c3f50b7a 0x15c08a4a9187ca) (w 0x2a5612b8a8c9527 0x19c254bc6050c55 0x1f342784a99899a 0x2a7608783c69537))) (q (q (w 0x2a7e17f82f50e69 0x5bc10080091449 0x116c24888c102e6 0x10b420c4aa187fa) (w 0x23c622d88f09547 0xb9c51cc3ed1471 0x116c0d2816f1156 0x28c04f805907fa)) (q (w 0x802552c007014e 0xd7424584a50fea 0x2c171830905a2 0x2a9602c83fd154a) (w 0x19ac079833f152d 0x255c1ae848b06fe 0xb4c1fe830905a2 0x9448a818d0cd2)))))) (q (q (q (q (q (w 0x198417282e30036 0x116c55281fb0ee6 0x2a1bfc05907fa 0x2a4abc2e506c6) (w 0x170430582e306ca 0xff402c837f0922 0x2a5e186800a86ff 0x1e640e14aa586ca)) (q (w 0x19940ee8710954f 0x5bc32f82b70cd6 0x16ec273817f02fa 0xb8c4558aa50916) (w 0xdfc22382d3059a 0x234a388c3fd08b6 0xb4422388d386ba 0x116c1bf831f0e22))) (q (q (w 0x2574478437f87fa 0x16ea388c3fd059e 0xff44ab87111326 0x234a388c37f12b2) (w 0xd0c4d248d3859e 0xc940c480850c22 0x6c46982d10656 0x24541738421146e)) (q (w 0xdfc4ac844f05a6 0x1c4200dc3fd08b6 0x113400d885b00aa 0x6e1fe845b06fe) (w 0x184419983410cd5 0x132c33a4325810a 0x16540be83248e23 0x12c32f81c50a9e)))) (q (q (q (w 0x64c169882f0342 0xbe4179837f089a 0x116c00d88ab02c2 0x13941e548d387fa) (w 0x122c24885bb0146 0xb8c469800b06ca 0xdfc4ac801b059a 0xbd4485401b87fa)) (q (w 0x6c1fe845b06ff 0x23c6216891491a7 0xff422d895711a6 0x9c55048d38036) (w 0xff422d842d0832 0xb4418f83090036 0xff400d84a308b6 0x1dcc2658662922b))) (q (q (w 0x234c248891505c6 0x23c2469c67507fa 0x255c053800b05c6 0x116c469848b091a) (w 0xeda171c01b07fa 0x234e1fe845b1222 0xff422d89110035 0xc7c1bf82d091e3)) (q (w 0x116c25182011182 0xb8c004800507fa 0xe34478801b11a6 0xdfe00d83fd11e2) (w 0x60419287990389 0x12c407865f02fa 0xc960b081930342 0x1422d8aa50899))))) (q (q (q (q (w 0x124400d88d305c6 0xc921bfc3fd06fe 0x1644ac882f05a6 0xb8c1bf842d0832) (w 0x116c1fe801b11a6 0xb8e1e784f28037 0x1cd41fe845b122d 0x198a00dc01b064b)) (q (w 0x934263437f8e22 0x234e12482bc9183 0x23c624380a7040d 0x24461cb82f711b5) (w 0x81a48ac0510395 0x245e117822b013e 0xe6a4abc45d09f1 0x24540e8495987da))) (q (q (w 0x25761958064922b 0xd040e088f90661 0x19c247cc65f0c22 0x60c0e849938036) (w 0xbdc26349a58312 0xb644574397872e 0x9e40ce89249543 0x117c27c4aa584ee)) (q (w 0x96414a82b89553 0x24a414a82009557 0xcfc4594aad8132 0x2ac619f83f4955f) (w 0xeb23cac2850f29 0x28ca559c2cb059e 0x1341904a3386fa 0xc861f6870a809b)))) (q (q (q (w 0x2802385c45d0fc5 0x52455547e3829a 0x82e23b820a9557 0x29a255ac45f1409) (w 0xa942ab4a6981aa 0xe5e1d183968aaf 0x1c2202c40508a1 0x1d9a037c06f000a)) (q (w 0xf844c4407187c2 0xb641a0833288a3 0x12b614b84ac8ecf 0x4524a7c01d129d) (w 0x244a4c4c005000e 0xfc2489c73507fa 0x540b24ab78f22 0x5961a08626802b))) (q (q (w 0x1baa55cc3410c1d 0xb643814abb8996 0x2afe1fa866a957b 0x1fca560c01d045d) (w 0xcfc3354ac385a6 0x1c0c2118708958b 0x111402c81a4958f 0x174c2144ac9888e)) (q (w 0x174e1a1861c8853 0x108421184c10ce5 0x1bfc21187049597 0x295652a841e959b) (w 0x2b3e37384950dd5 0x13c2568c19f10a5 0x27406b4ad387ca 0x238e16c88e295ab))))))) (q (q (q (q (q (q (w 0xcac0334ad78b62 0x2b6e1c983ac95b3 0x19aa56ec09d04ed 0xee42794adf87b2) (w 0x2b860c982748773 0x188a571c3750955 0x14bc2b64ae58686 0x2b9e0f382b68adb)) (q (w 0x108c2594ae984ae 0x67c22e885295d7 0x2bbe1af88ea95db 0x2bc607e80fb0a05) (w 0xffa579c10f0791 0x44c13e4af582e6 0x202c3b1800a95ef 0x2bee03581d295f3))) (q (q (w 0x21e622488790895 0x8b457ec09d04f9 0x175c011822c95ff 0xfb41ce4b0183f6) (w 0xe7417a88609607 0xbd41d748618732 0x2c1e089800a960b 0x130a584c3490e7d)) (q (w 0x2b02585c4a706ee 0xbec2634ac1803e 0x7ec2554b0d85fa 0x2c3e0ba81d28957) (w 0x113257fc1f915fd 0x11744174b1188ba 0x77c3084b138a66 0x2c5e069822c962b)))) (q (q (q (w 0x1d0258cc1770455 0x5cc52a474b8e96 0xfac22183ca9637 0xeb405082cb0922) (w 0xfae073839301b2 0x13e40d189cd1131 0x13041bc89c107d6 0x5c414b82951182)) (q (w 0xaf4138822d0306 0x1d2a1f5c24902fa 0x273424784230926 0x19c452583f91196) (w 0x19d41f586730992 0x5cc3378161052e 0x9c61388249045a 0x9c413e809d160d))) (q (q (w 0x8ac0b88249045a 0x35411742718492 0x9c414b87f487d7 0x1d2e0f38ab484e3) (w 0x22664b687f10cd1 0xb4c16c83210cd1 0x273626384210822 0xfe42028425081d)) (q (w 0x9bc0908a1d0152 0xe8c3158a1301f2 0x1fc4334835f074e 0x19c413f865d0cce) (w 0x48404a83568153 0x1714055858306de 0x5340ae82d90c56 0x29dc308840f0822))))) (q (q (q (q (w 0x70c0ea81df08c2 0xcfc27b84d30152 0x16f429187c50b66 0x1c5412b89cd0fd2) (w 0x197c0b1892b0b62 0xf64264867108ba 0x9fc33582950c86 0x9c433082970cea)) (q (w 0x138c2498aca812b 0x181c12b809510ae 0xf6413f892b0b66 0xa5432182970cea) (w 0xfbc33940958cd6 0x19ac1ec833f012a 0xa5432182970cea 0x16c43f48898812b))) (q (q (w 0x19ac1ec833f1256 0xa5432182970cea 0x264a04ac66f012a 0x19d404a80a98992) (w 0x27042634095852e 0x95c21680ab8982 0x9c60cf874a8243 0xd5e11f80bb0ea9)) (q (w 0x16602a805910b5 0xdbe127816b045d 0x13021f7c7230385 0xa5c13a44058942) (w 0x118614b84ee884b 0x134e06280b70c6d 0x1ada271c1631055 0x148e31886630172)))) (q (q (q (w 0x134c31780b90d49 0x58c05b863a89a7 0x16ce3ec81c08b07 0x1c02303c163100d) (w 0xf1a391c6af02c6 0xfb41af889b10c2 0xbcc17d83208e97 0x1f663a2892a8eab)) (q (w 0x26b2399c7331359 0x11cc207482b81fe 0x124c30444738966 0x21742598775081e) (w 0xab2304c72d0a12 0x8ec155489983ba 0x2c760b8822e939b 0x7ce04881f30441))) (q (q (w 0x8aa195c32b08b1 0x13243784b1f849a 0x274a591c6f51643 0xfb437049d38a9a) (w 0x19ac06286e0964b 0x2b4c3274b2787da 0x61c0414b298dd6 0x11744ad4087810e)) (q (w 0x1116222844b00e2 0x231a4adc1fb091d 0x1612463c6a509a6 0x9141554b2b87a2) (w 0x178614585e0965b 0x2034597c33f08dd 0x67c4f64b318aee 0x133414182c89667)))))) (q (q (q (q (q (w 0x108c2fd82aa8593 0x161a59ac2430502 0x2caa59bc3d507a2 0x11c448b4b2b87aa) (w 0x2cee1e78af29673 0x106259ec1890f05 0x8e428349a5934a 0x2d0645582d0967f)) (q (w 0x203423684d907e5 0x2d0e2bc87910aee 0x1f424b1c9630af1 0xd9442447d18346) (w 0x23fc00a840e968b 0x6840e740158846 0x17ee21185fa91ff 0x13fc38a853b0029))) (q (q (w 0xaac25b82810bde 0x108c0ee81e30bf6 0x14ec2e480148503 0x78c140824309fe) (w 0x28dc173428183ba 0x20122e4c8ab083e 0x40c27d45fb80d2 0x28de26586b6900b)) (q (w 0x11741fe816f1545 0x2d2607f864e968f 0x8825a5c1e51075 0x5244ff4b4d82c2) (w 0x2c243704b4f83ce 0x8ec3d589cc9613 0x1eae352863709a6 0x220a5a8c0c109f5)))) (q (q (q (w 0xb8a5a9c5790f22 0x11b4171c3f3089e 0x15dc2bc880d0f22 0x13c4193898a96ab) (w 0x2d5e25084c314da 0x1b8240dc4931035 0xfd43704b598692 0x15e45adc79116b2)) (q (w 0x117c0b78a5a96bb 0x12cc21084230dca 0x1f2c15585750e5a 0x13b446a84930dd2) (w 0x2d7e3638a370dd6 0x108c4e3c9c70dc9 0x15dc406833f08ce 0x1b1c37487cb0556))) (q (q (w 0x219c22b898a88cf 0x2d8423386e096c3 0x9fc5af844f09ce 0x1bac1f28a370dd6) (w 0xff44554467946e 0x23425afc6e502de 0x108c25985f5101a 0x113c22b82d116be)) (q (w 0x1ba42528b5f8dc2 0x13c427984930942 0x1f2c22e8a370dd6 0x28dc37584f10942) (w 0x28dc375846707ca 0x2d8e38d814088cf 0x119c14e4b658ae2 0x2da619f879496cf))))) (q (q (q (q (w 0x1ba43e5845d16bd 0x13cc24984a1094a 0xec42474b5f89e2 0x2db65af84f916d7) (w 0x2db425087cb12d1 0xa145af83cf0dc2 0x2d9c22e86c70c9e 0x28dc37586b708ce)) (q (w 0x26a64d486c688cf 0x1bac4d483e516bd 0x18dc11d84d3146e 0x4fa4d4c6a50d8e) (w 0x1efa5afc71b04ce 0x1efe09f852704be 0x26a43344b6784c6 0x15c44e649a988ce))) (q (q (w 0x3fc5b6c9ad0e36 0x18dc4d4864f050a 0x1b1c35286b708ce 0x2d7c2b844678cd2) (w 0x134c5b387ab139a 0x1eae35286370476 0x1adc4d4c4cd0dcd 0x5025afc467139b)) (q (w 0x168c3704b6781fe 0x29c05183cb060a 0xaac2b887e90402 0x23525b7c6c70f96) (w 0x27345b784a116c2 0x2d8651b8b5f0dd6 0x4dc09d814712b9 0x285c00480a30132)))) (q (q (q (w 0x13c4279848511e2 0x9fc142864f0406 0x1bac35b8b5f16c2 0x1b9a101c6c7146e) (w 0x1adc0f781f508ce 0x1eac33444678d4a 0x80e35b82030d8e 0x66405e80c10a85)) (q (w 0x48c0d58041116e 0x1c6c2b3852104d6 0x10607f85710ae6 0x128426183e11315) (w 0xaac11987cb1352 0xf9432780410d8e 0x6ec352867f0daa 0x1b1c51583cf0cd2))) (q (q (w 0x193c14288408083 0x18dc269823b07ca 0x1adc23382030082 0x1b1c51b86eb0d4a) (w 0x128427840418cd2 0x186c4228b088247 0xaec15b814b0466 0x1ba451b86eb0536)) (q (w 0xcfc39e41998082 0x14b44158a288357 0x1a9431b83f10b7a 0x186a101c6e1079e) (w 0x95415e814d116a 0x271a15dc6b701fe 0x12dc10e842303de 0x1b9c249872d0a12)))))))) (q (q (q (q (q (q (q (w 0x20ac46387330a4e 0xaec31b84d3047e 0x1a940cc864f01fe 0x1b8435b804103ce) (w 0xfca0ccc6690dd2 0x186c15dc34912de 0xf3c12a82bd029a 0x1adc5a7864f01fe)) (q (w 0x1040cc81e70406 0x1b8435b8a370dd6 0x2a140e541998cd2 0xedc46a84a10872) (w 0x255c27b84cd0dce 0x1bac0cc81e704ae 0x80e02086b7146e 0x15fc20282ff0f99))) (q (q (w 0x95c26686e708cf 0x1bac02081990406 0x1ada020c6b7146e 0x10ac26341999576) (w 0x148610c81428407 0x20122a1c1630389 0x116443c45678202 0x1cce05e8b508ae7)) (q (w 0x150a3d5c15d081d 0x1ce43d3877504ca 0x1f2c0b182ab0ae2 0x201635286c70dd2) (w 0x104348877b0cd1 0x58c3bdc26704ca 0x1adc02086910d4a 0x262c22b891a9057)))) (q (q (q (w 0x15fc31b88c78756 0x77415482330476 0x201426686e71056 0x1a4435286b702c6) (w 0xaa636381990082 0x1a943ba877b0d6d 0x1ba415585710f4e 0x23d23bdc6c70f96)) (q (w 0x58445582d1094a 0xff445d877b100b 0x1adc26686e708b6 0x1dee15486e50332) (w 0x1b9c415c3fd076d 0xaa4372877b099a 0x1dd2154c1990d6e 0x1dee0b18a8b10ca))) (q (q (w 0x22ac0b0855b0ee9 0x1dec372845b07fa 0x113c22b82d103ba 0xf9427884f3094a) (w 0x133412f82610dce 0x10434886a50dd2 0xa14327827f0332 0x156e36386b70552)) (q (w 0x133459484a10dcd 0xaa413f82850ab6 0x66426886b70d8e 0x156e39986688553) (w 0x10440ae80130be5 0x152c2a145f3881e 0x19a22dfc6e90b7e 0x7142a7850d028a))))) (q (q (q (q (w 0x16fc10b826702c6 0x104348842304ca 0x16fe35286e90d6e 0x58c27ec4fd0435) (w 0x108c02086910d4a 0x31a3bac5bf0dd2 0x17cc2e281030a36 0x10440f9801302ba)) (q (w 0x21741358221081e 0x15242a585690a12 0x58c33f86d50a86 0x156c1104013847e) (w 0x57420785d10ac2 0x65459f84ff0b8e 0x1dd411c8013032e 0x1b540b184230b7e))) (q (q (w 0x1a44352867f0dc6 0x1adc26686e90082 0x31e0e286908027 0x3d407981490165) (w 0x2d439a82f904aa 0x15ac10f84210c6e 0x152c39685090966 0xb4454f86a5018e)) (q (w 0x1b941fe845b1176 0x31e02080c683e7 0x31c2a7850d0289 0x124c1b281f3042e) (w 0x99424684910b82 0x10435281ef04ce 0x1b9433483fd0332 0xaa435b84cd0dce)))) (q (q (q (w 0x1ccc11c84fe818f 0x14b42b081450436 0x277c18285a30b2e 0x7640c9819704d2) (w 0x1b8c36a81c3038a 0x1b9c22d86e10cfe 0x1740dc4197899a 0x7642798139089e)) (q (w 0x13fc14d83e50292 0x3e407f85670c9e 0x19fc37186d504d6 0x30426980bd147e) (w 0x142410d82210472 0x15242a587390ad2 0x1b8c36a80c7032e 0x66434886a50cfe))) (q (q (w 0x1b9415486690dd2 0x201402086b70026 0x1b9422d83fd1176 0x1adc26686e70026) (w 0x176c46840138332 0x103c48d8715089e 0x15fc202842105fe 0xfe4372816304ae)) (q (w 0x133437383b71056 0x1a4435286b70026 0xaa437081990082 0x6bc0ca81be8027) (w 0x11c421187aa80bb 0x6560538200818f 0x1f3416884a509e1 0x6d43b2805c832f)))))) (q (q (q (q (q (w 0x1f140e2405d835e 0x2cfc2e380c70ba2 0x58c211805d09fa 0x1b9c352867f0dc6) (w 0x584455819680bb 0xff445d86690efa 0x1a4402e86e508b6 0x97c13f81990082)) (q (w 0x1334373801304c2 0x119c09140418d6e 0x1b9c02086e904ae 0xaa4009827f099a) (w 0x2d02009c1990d6e 0x10622d83fd094a 0x70202ec4d30cd1 0x2cac4f540c78eda))) (q (q (w 0x1ce4505822e832f 0xab43c58571016a 0x245454089248373 0x7660bb8a230456) (w 0x4a0f9c9151505 0x8cc0d5421784a2 0x8e637486e10dca 0x1e0c154c3fd1351)) (q (w 0x4c35b8239031a 0xbe6064800a8473 0x5211cc2390d21 0xa0c28282c90a7a) (w 0x15ec15782ad0486 0x1d6c23787150bca 0x1adc33f86e3067e 0x562118013042a)))) (q (q (q (w 0x5742e38b350bcd 0x54266833f0502 0x1adc33f86e30dca 0x563748013042a) (w 0x540ec82a91679 0x4c34886e10d6e 0x101200ac6c70472 0x1adc4d482398312)) (q (w 0x48c17f89528503 0x742141c57f080a 0x5ac54142a982d6 0xaa615484f9105e) (w 0xffc2508a8503e5 0x4c27c82810552 0x2d1c48b4281842e 0x4c10b828102ee))) (q (q (w 0x560cc8691002a 0xab210bc18d121d 0x774370827f1662 0xa0621180150d8e) (w 0xf3c1f28b690c9d 0x702154c6e109e6 0x119e15682c984c2 0x2a2c2f2857b0f8a)) (q (w 0x77414082a9089e 0x66437486e50d6e 0x1042140c0150d8e 0xcfc4b142a982c2) (w 0x13c422b80408967 0xa14327895309e6 0x22ac25982ad04fe 0xff40ee86b702e6))))) (q (q (q (q (w 0x1adc14089a90026 0x540cc86c70dc2 0xf3c22788d48083 0x101421087a308d2) (w 0x133437382510503 0xab42bb880d0026 0x77437086b704fe 0x1043638199002a)) (q (w 0x203414086e689fb 0xa061568577099a 0x193c282c2831351 0x1adc1288281050a) (w 0x13f40ee80130dc2 0x5436381990082 0x10ac1d584c6802b 0x15ec233404184a6))) (q (q (w 0x1d6c23787390bca 0x116c37286e90846 0xcfc22e869103ba 0x1adc128828088cf) (w 0x8cc28242818026 0xa145aa864f055e 0xcfc233828104fe 0x1adc22e869103ba)) (q (w 0x215c227891a8503 0x1b1c14086e088cf 0x250a00ac0150332 0x5ac48b428183fa) (w 0x58405a822e89fb 0xb1a28dc1430a0b 0x70229ec4a70866 0xaaa2a4c6d303b6)))) (q (q (q (w 0x1b4c358855b847a 0x15a626a87a88acf 0x73a2dfc3410eb5 0x281435545c5833e) (w 0x171e1a087f1033e 0x8f4155827f15a1 0x1fa42e385f10cca 0x16f42d8857b0a5a)) (q (w 0x1c6c2df45c79106 0x19cc3b2c5f10be7 0x171e2e387758d5e 0xab411a81e102bd) (w 0x2cdc59585e10556 0x1c6c2d8857107e6 0x76c41841e18be2 0xab43b081c08ef7))) (q (q (w 0x16f42bd87c50ec3 0x76c3bec34107ea 0x1d9433247838d42 0x20165a9877b0f57) (w 0x1dd4402810f0f05 0x171c418c1b10f07 0x9fc2ce45c782a6 0x67c1fa82790b7a)) (q (w 0x1a8408781d50682 0x8f45a982ae8b3b 0x16760ea859d0f56 0x2014350810f0ef9) (w 0x1dd40ea859d0362 0xdba2cec1530b8e 0x291a2e3c143016a 0x2d413c822f0326))))))) (q (q (q (q (q (q (w 0x5040a1827f01f2 0x15ec3e2852d055a 0x17ce2f985c68eeb 0x1dd43bec5bd1105) (w 0x17cc0d881db100b 0x1fc4054866e8be7 0xd041fa85b10fd2 0x2d44af45f38be6)) (q (w 0x1fa43b381430d9a 0xfd42de85b10a5a 0x17ce2f986650682 0x2452432c17503e5) (w 0x2196432800b02d6 0x16f447ac16507e9 0x21940d881db0eea 0x202c2f986d30cea))) (q (q (w 0x42e0ce810a8be7 0x171c332486595f2 0x14b4432827f055a 0x75444185bd0af6) (w 0x219605a878a8b8f 0x20160d881d51009 0x20140be87f50455 0x1b3a2e3c5f30b8e)) (q (w 0x5f42eb88058992 0x171e2f985c70da6 0xfc22f9c1530b3a 0x16c425a82ab09c2) (w 0x149c38d872d0ae2 0x13842f8861089c3 0x18643138615047a 0x2d42a38622921f)))) (q (q (q (w 0x16f429681430992 0x243c2a3c6111562 0x17ce2f986270c4a 0x1674487c90f0c49) (w 0x2a2cec5f3049e 0x281c53f85f380d2 0x24560f4819f039e 0x23ec1f8811d0555)) (q (w 0x1e9c28687910ae2 0xa8c48a455f8abe 0x250e1518276922b 0x15c425b8465055d) (w 0x233c293871b0e5a 0x1c6c2f84465827e 0x9fc2b389538ae2 0x7bc23280f904ee))) (q (q (w 0x8f4062855f043a 0x2576358865b0cea 0x24562ce81471229 0x16f44b7c52d0be1) (w 0xf644e3c3f11353 0x1b4c32686a1140b 0x3f42804a0b8cca 0x50c0a080c3017e)) (q (w 0x16f40af8a298a5a 0x23741f881d70486 0x19241ec89d51457 0x28de35486790d46) (w 0x416001851f0209 0x8f406284e10285 0x237251bca370a3f 0x28dc3308643047a))))) (q (q (q (q (w 0x3e40f78942946f 0x157c2328a3f843a 0x28dc4ae4465818a 0x1abc50286728abf) (w 0x6c42af87090cb2 0x16740a38a0b122a 0x7ec2648656922b 0x1db40e2495d9286)) (q (w 0x64c51bc1430edb 0x584540c0b5148f 0x2a0e115822d04fa 0x237c15189cf0015) (w 0x2a55dc80b1517 0x68c53e4ad19602 0x2c2646f800a95f3 0xb5446b833d0fd9))) (q (q (w 0x5ec1ff844c8fdb 0x334116822f04e6 0x44c1e0800b1602 0x1c1255dc80b1576) (w 0x51c55d4b298992 0x20160fd88049577 0x24562ce8abb1229 0x190c27085f10c91)) (q (w 0x2572598c23311ba 0x190c598875911ba 0x138611988dd09c2 0x125436783bf12b5) (w 0x16d439684b50926 0xf6440283f11286 0x8cc270864d1416 0x1b4c1198464892b)))) (q (q (q (w 0x93c35844658cb6 0x119624a867508ca 0x250a24ac5f10d5d 0x125459481fb0eb2) (w 0x19cc45385710e36 0x119436887090cb2 0x16740a389150466 0x1386231866a892b)) (q (w 0x9dc13f89530555 0x43c27081ef0cd6 0x138636486a70a56 0x2d40b081db100d) (w 0x202c116822b0fba 0x127c13e824f11be 0x43c364866b0c3a 0x54c24a86f509c2))) (q (q (w 0x7de26481f689c3 0x1c6c3d38a3f11f5 0x14ac06288a70ae2 0x1b24328866b0d4e) (w 0x127c4a1459d8dea 0x33458348058dea 0x127c48ac80b045a 0x1674402824f0dea)) (q (w 0x125624a84e1028e 0x1852270c3410c29 0xb0c1c5459d83ca 0x67c0d84805857e) (w 0x16745a182ac92a7 0x76c40f459d89c2 0x18540cf81b112bb 0x28fe2f88a0b8326)))))) (q (q (q (q (w 0x187c0cf81db0361 0x44f589528c3f 0x2cac2aa859906aa 0xfd41ea83d105da) (w 0x20141f88a530712 0x187c1558235018a 0x15c42d88001855a 0x28fc293871b0f66)) (q (w 0x9dc13f84c91416 0x72c497435584fa 0xab40ea84c90002 0x15c42d8822102c2) (w 0x149c38d85090f66 0x60f785f1018a 0x16721eac4850f5d 0x2042000c3550002))) (q (q (w 0x16f40d882470af6 0x14bc1f9819f0aca 0x1aa433c861509c2 0x17c2123c4af138e) (w 0x9e21aac1db018e 0xa3c14584dd048e 0x14be06e800104fe 0x15960878495028e)) (q (w 0xc143dc83f70795 0xb641fa88c30b62 0x2a4337810f0682 0xfde0a385650c22) (w 0x130a149c56d0525 0x1d0c2f843d587aa 0x19d40a381650acb 0x8ba1fbc3f70d62)))) (q (q (q (w 0x130c26080e70306 0x12c09d456d84a6 0x24bc3c5459984f2 0x62411780b50396) (w 0x166413f826d0306 0x2bc26388df0016 0x7ec2b684ab1382 0x1666129880b028e)) (q (w 0x8b411580e70fa5 0x94c08785990b3b 0x16722ccc3f7092a 0xfdc12985990fea) (w 0x128c49443f7892a 0x27aa2ccc4c301e6 0x161442082ad046a 0x137432986450c92))) (q (q (w 0xfc417683d907a2 0x1ecc2b885b10712 0x224c293871b0586 0x2752176c13f119e) (w 0x31432483d183ba 0xf544c5830f05da 0x7bc07c8a7f0362 0x1dcc051820504e6)) (q (w 0x44c176c0a3040a 0xc3e24a83f702a6 0x23ea1eac2a304e9 0x28ec0d8461f912a) (w 0x19241488645833e 0x4a9c1930c3e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,323979887704914766548307296090220705316895),(1,14647012050793696149510),(9,117660227911766),(10,117660630597718),(13,16309346334),(32,1121523314298642585),(38,13624279181),(44,133605092581515),(46,963870386016665623),(55,11678122127),(56,139103389196475),(67,936836693155233932),(73,12619095225769386475590),(74,106115557187614),(84,15503171614),(85,1135044011537268920),(99,157783140196394),(130,163425615864559321056148537350),(131,76472675500278829288685715),(133,846779546028187787),(144,1135044011537260737),(145,1139547611231649980),(158,391851652568793110),(173,526953045662466066),(174,23757471843),(175,1819509228529090594),(178,1134986279256858705),(179,1819510327638024198),(180,1324114369164140550),(202,116010960470195),(203,170157800778040553344717729201773397532706),(204,138552827920470),(205,1342104577746755594),(213,66527366488120),(216,1425454),(220,55617339503370884081901599),(236,8781690611767021273263),(240,1393932703973586538351159781845928571465621521),(249,71939314343690258917744806),(251,11289970354952994185234),(257,1121523315305423032),(261,1819518576525467666),(263,103366643654795),(267,1071983720075305143),(284,1139547611231355057),(291,22746704598392217565568853878891462391034139631640),(312,127006546550959),(320,133605830877331),(321,9335174031207529119901),(329,307039355139028688265558638620),(340,1612380482799722566),(349,436899743470403601),(355,8929224051753341321418),(356,1360120626530353199),(363,139104933011672),(366,1139547611365736648),(367,8523395679932774949014),(369,12987647341958657744976),(374,103679292556968572650233863306338626443474238614410845313745559583),(380,824242854582894726),(387,181424519471114),(391,103678740080090820432844234529490133861151697552767762013585154079),(399,130857051988138),(400,133605160050886),(402,16309346502),(405,16913375373),(422,1712272),(423,1657391190574424112),(426,26296534901071587639025681),(427,4464580488031405129753),(439,100617059246230),(447,16912957470),(454,1121530463943147702),(459,9187478466036227449016),(463,136903762043084),(464,119311441690777),(475,1139547611231699126),(476,1139540462258323611),(488,563003284097720349),(490,9298023807094353117340),(493,307039356319737415769300418588),(495,14832697501),(501,968375087236694151),(503,197365558796326),(507,2810217880884860237293549267878609263992168513),(509,7084297404314104045593),(512,136355885244595),(514,1139547611231748280),(515,1139547610761756872),(522,133605092442251),(530,1139516821147631786),(532,297137347494842340577020051490),(546,9335115475067665465499),(552,1139543761531543739),(553,139104932790485),(554,37480722248663320767070242),(560,1139544861982597307),(561,391843957598208031),(562,41875205319991963512625425046213238871),(563,9335174031208333770849),(569,931039112868091513011654033446),(572,93696068076206599713513494),(573,1860049875002777687),(577,544998783743434839),(586,5111781310319020875172311242842199),(587,1693419988063002680),(588,16912957536),(589,122060556353741),(591,100617327452256),(597,9298262511619103187123),(598,9150688559029829476539),(600,123623216985055448724135965),(601,2629729),(615,224308694499386),(617,963870386016215063),(623,2941263),(624,819734303528853558),(625,31435871654542306642878486),(637,14351864145614343323654),(638,1089973376754573487),(639,1747451634491162658),(640,14942159955973048975366),(641,15089733908562725388294),(642,101167350997015),(643,1842027226665943074),(644,3449143),(645,468418346074177584),(646,3514655),(647,3547451),(648,15237857384421594095647),(650,3481873),(651,3514641),(652,3547409),(653,1288130660778958879),(654,3449113),(655,37783396411919996394332191),(656,1288060833200660511),(657,963872585039691799),(658,3023135),(661,1116998272918749241),(662,3547423),(663,2776766757104767495890466016437325233406877727),(664,217711624732730),(665,102816082608270),(666,219910647988282),(667,59380137852945),(668,8228094636420488282251),(669,3186983),(670,5132066197919072488653884682371286),(671,1540295401709166614),(672,3186987),(673,1360143716006092842),(674,3252579),(675,56524071293040944067911696),(676,91283197404676953634848785),(678,3481903),(680,468418344933253158),(681,3186995),(682,14315123807345938333762),(683,8006855301971831169081),(684,842273746773524627),(685,1441218405574606903),(686,134156727894231),(687,41874576552913337690645148595244245039),(688,3547447),(689,297135834677153679078179749912),(690,436896997979906079),(691,96723363592974675926261820),(692,4612231005113952993336),(693,1693419988129865753),(694,1121530459916083353),(695,1441187618846343197),(697,1135040160696189098),(701,3547457),(702,14647165200672710262850),(703,1139547611231617208),(704,3285347),(705,69518842685763405895426071),(706,14942313105852063088706),(707,15052993570294320398402),(708,3187019),(711,14161469587),(713,43985431420954),(714,3514703),(716,5050921695457142097615672568889480),(717,999910181373714586),(718,9187307311656053514393),(720,486432744583692336),(721,22415155274),(722,130855441088611),(724,3514711),(726,8523395679382683443335),(727,4464634531228745654297),(729,194067023913002),(732,869297544366366874),(733,9298276039463033012434),(735,27649646609),(736,133605831123122),(737,40686628102170),(738,1071959527463968910),(739,23021304880204122664504039387504347270826867482641),(740,8781690634858845749391),(741,122060555894859),(742,53332488618058),(745,9664462929),(747,1094477526137757862),(748,544999333096554552),(750,3088753),(751,113650834099513976659910712),(752,15089999657227778498594),(753,24763965520),(755,15089887047994768236578),(756,1139532765609918618),(757,1585335794821365789),(758,233653469315120),(760,157236001693727),(761,788210208870621318),(765,8781492448984833335435),(766,544992184123195439),(767,29058392086),(768,8781690634857973473415),(769,40684010815505),(770,3579060207452397428761),(771,3800277003555106447382),(772,8539496118570289373311757392994342),(773,14228742344),(777,105564794388529),(783,3579082729297818148890),(790,1139547611231625431),(802,842267142925025322),(803,43985162985498),(827,16913375453),(837,106115489857689),(842,1135037963149484234),(843,133603213631627),(846,8966117537701804040339),(901,129755929600175),(902,95667176079409),(903,1639378441399271468),(904,16911917086),(905,14832836817),(906,3383655),(907,2941249),(908,1445712111812001830),(909,3383583),(910,2629919),(911,176473696845846),(912,47833453682710),(913,9150620988537844391975),(914,136354877743200),(915,1445681871819456550),(916,157784281120816),(917,102816283074587),(918,3449209),(919,53331682910230),(920,1117012018828288152),(921,117570471175457090184601610),(922,133606233923782),(923,8781690611216795689130),(924,3383599),(925,1139516821147566234),(926,544992186270875704),(927,544999333096456248),(928,206716307144807),(929,19261038672),(930,23689682966),(931,111606940434502),(932,193528878342224),(933,133605092442262),(934,1504258906900848714),(935,436899747228958742),(936,100617260687510),(937,12282380438),(938,133605092892873),(939,3023183),(940,19194404895),(941,27649646672),(942,29058392090),(943,11142297321521979711530),(944,96725208244848651621761071),(945,828762948495417479),(946,436896996301987857),(947,1504258906900848657),(948,1094478076094898346),(949,175926222979119),(950,157783073046566),(951,94012136865822),(952,8191322754810400415879),(953,1094477525801844870),(954,1072112598092432315570832400415),(955,120960373448843),(956,20334239770),(957,11806461178466844139537),(958,28991823889),(959,157233854013465),(960,725165861937872960),(961,5030513007204697240109697426907153),(962,1121523864993988761),(963,1139547611231568050),(964,21542199318),(965,292766964349394966),(966,851266649557827642),(967,6752228991040782237832),(968,3514721),(969,2892097),(970,29319845686888028321480733),(971,3481935),(972,2744623),(973,544999333566357584),(974,10537361542),(975,851266649558089786),(976,122060556288027),(977,436899745752383536),(978,176474837868582),(979,3383607),(980,544999330948808760),(981,7083986621301373984785),(982,2398324453952576495638),(983,138554438860970),(984,1292563883072208918),(985,3449175),(986,2810143),(987,157785757630486),(988,3383639),(989,3088727),(990,1292563883072307222),(991,18438295717155610424459286),(992,1292563332980850710),(993,963870386218524806),(994,3547439),(995,391858252927287366),(996,7896071198661306482710),(997,9150548936445525671993),(998,16980353224),(999,53332152672281),(1000,12617998475),(1001,136903694680231),(1002,1139516821147631770),(1003,103366643826827),(1004,53332488216598),(1005,194067023912998),(1006,6899852479376994861102),(1007,999917878961684627),(1008,1071959527463968934),(1009,12953264273),(1010,102816283967515),(1011,292766964349526054),(1012,3383631),(1013,2892111),(1014,6510272585),(1015,2744607),(1016,183625354764368),(1017,1044962120432017583),(1018,138550747488286),(1019,1134992872366907451),(1020,8486340029205837258813),(1021,8929061886975671803965),(1022,1612355193964904486),(1023,292764765326139414),(1024,1121529913046376658),(1025,7563885732483294199948),(1026,188022327369750),(1027,216198623187427350),(1028,1035930179346415643),(1029,842274297670213779),(1030,3481969),(1031,16913375441),(1032,1441187618644942865),(1033,842261651407437968),(1034,1135012671898738843),(1035,170977212579878),(1036,247607957051759257103510880262),(1037,1693488165703065656),(1038,226503757889584),(1039,292766964349526058),(1040,1135028616293875868),(1041,1116976274834137143),(1042,183625354846295),(1043,122060556165259),(1044,13208332681418425950255),(1045,1139547611231740086),(1046,130857051578507),(1047,130857051480203),(1048,5030513007204697316703877112455185),(1049,206716307038264),(1050,8781492448984833540251),(1051,864757652734271518),(1052,1139532765609935048),(1053,202317119225873),(1054,999917328333758611),(1055,136355885498585),(1056,2398346976349900914710),(1057,38484987559953),(1058,139102986403957),(1059,139100838338653),(1060,999920077649698963),(1061,1103514963975757970),(1062,8781695141208057757871),(1063,139102986403949),(1064,111232982460284715559034928),(1065,8781496958631842013354),(1066,1139544860908855483),(1067,7248609377),(1068,9150449786876590481433),(1069,133605092835482),(1070,3449191),(1071,6510215238),(1072,8191349782456284315798),(1073,1139540462862344379),(1074,680079281887772703),(1075,16712106200),(1076,136903694680241),(1077,122059885076619),(1078,233649442512938),(1079,136355885326525),(1080,12953551008),(1081,188030649032726),(1082,1094477526070509718),(1083,1094477526070542490),(1084,133056746307754),(1085,999920078119674058),(1086,136905573990601),(1087,1103503417627091100),(1088,119311374540934),(1089,23623114769),(1090,3023201),(1091,1094496769738989718),(1092,139103120760986),(1093,1094498969164882074),(1094,136905573982409),(1095,999917328870744214),(1096,8154384215269987958920),(1097,391858249638559766),(1098,19261038684),(1099,67103131530935220597678102),(1100,175926223011887),(1101,122059885224090),(1102,851278746333962378),(1103,1288077324264357913),(1104,1094498968359362743),(1105,134156727935186),(1106,252231819058208790),(1107,1441220604597829661),(1108,391858249638559769),(1109,1071983720075436198),(1110,23019135056),(1111,436896997980028950),(1112,869298094524833945),(1113,53331682910234),(1114,53328394534929),(1115,1288061931101593622),(1116,391851652568793113),(1117,139104194674893),(1118,130857051701387),(1119,1121502422705299632),(1120,1121523865061171383),(1121,53331683262534),(1122,102815746965565),(1123,1139547611231625369),(1124,436899747228860438),(1125,1094477526070411403),(1126,47834258989078),(1127,436893146400636950),(1128,202317388120161),(1129,106115154444448),(1130,1139547611231781084),(1131,23623114825),(1132,106115221422225),(1133,8486502191785355919560),(1134,563003284097794077),(1135,12282175623),(1136,56631359103056),(1137,227056064061520),(1138,869297544769020057),(1139,23624130657),(1140,1139516820946133145),(1141,999917878962176135),(1142,15906660574),(1143,56631359103058),(1144,134704335896755),(1145,1035927976296177703),(1146,1585405616964206689),(1147,202317388062768),(1148,6775072595343180205263154313560094),(1149,1288077325875011610),(1150,2515308503280075497729613917339700),(1151,1071953480082636939),(1152,100617193570454),(1153,56631359144023),(1154,106115154460838),(1155,950360688727310483),(1156,71939609680746622754275463),(1157,1121527164602958040),(1158,1121529913851830488),(1159,623996740285017224165987115024),(1160,8597218688323234226386),(1161,8966189604093008986312),(1162,6899911046516069064857),(1163,1089973376754573478),(1164,130857387704518),(1165,1139547611231781064),(1166,8818566106408933826770),(1167,1441187618577834009),(1168,999914579554689163),(1169,3579060207452397232153),(1170,98416425255046),(1171,101167352135815),(1172,116560246309013),(1173,23623114844),(1174,8929061901822569136274),(1175,95667175825457),(1176,133605428494551),(1177,238048629981240),(1178,130857051963501),(1179,1139532765811146906),(1180,999917878962077719),(1181,1139547061408858300),(1182,824256600088977543),(1183,12655605966224876904504),(1184,1094477525197996179),(1185,9298023807094353002650),(1186,16242204894),(1187,968358042658816138),(1188,136904701575321),(1189,122060555313227),(1190,103366643630131),(1191,999917328870269063),(1192,9335119975917305544858),(1193,254561453862444394805916394796792695480346),(1194,183625354764362),(1195,1818799),(1196,118761685827734),(1197,1099011913835569335),(1198,292766964282376209),(1199,127005942538390),(1200,1067477921022230682),(1201,21542740048),(1202,194070782279728),(1203,21542740060),(1204,436899745752383544),(1205,8781668103664690380955),(1206,1949911),(1207,238050106335263),(1208,22415990864),(1209,1892574),(1210,22416023622),(1211,22415155270),(1212,100617260572822),(1213,57181114597393),(1214,22482264144),(1215,8929066404872709161106),(1216,8191327264457543041159),(1217,8523395679932774801543),(1218,4612231017208580898872),(1219,8781695141208057913558),(1220,102265051635847),(1221,136903761952921),(1222,136904768684215),(1223,1121502421899804825),(1224,1892567),(1225,15503081502),(1226,1139531666232508604),(1227,1121523865061171353),(1228,1139540462862344349),(1229,102814740201606),(1230,19194372127),(1231,119311374540951),(1232,1089974476467519658),(1233,76473598085222827482857642),(1234,8781690634856228503694),(1235,292766964886265878),(1236,194069641224223),(1237,8965964399367460831366),(1238,1288059732078313497),(1239,157236001497113),(1240,463918595743932442),(1241,515041091276016255618669183112),(1242,53328394534934),(1243,1040432681274515591),(1244,1094478076094898330),(1245,252231819058208793),(1246,1089988771796639923),(1247,106115490054193),(1248,138554908754137),(1249,9298280542513307263160),(1250,57181114859568),(1251,436899747228737567),(1252,133606636576966),(1253,931005870027791519697861410912),(1254,133055269781590),(1255,103366643630219),(1256,846779546028163211),(1257,233657696911407),(1258,563003284097728541),(1259,9150404751430072582169),(1260,237501021913168),(1261,102816284008602),(1262,94018647244934),(1263,1094505566838538410),(1264,102266796220470),(1265,4464548965583463874585),(1266,176474837868586),(1267,123615100291544634567647238),(1268,117269494144196338226946082),(1269,122105197422654854925770786),(1270,139100771664029),(1271,8117513259411134734353),(1272,133605831155925),(1273,1071953480082661511),(1274,103366643802266),(1275,133606166700245),(1276,122060556288147),(1277,47833453682713),(1278,794698),(1279,106114684551321),(1280,106113610752145),(1281,1094498966815457414),(1282,4612122915423689891869),(1283,103366643761299),(1284,27649646684),(1286,238055474987055),(1287,238047489024042),(1288,194075278311471),(1289,999918428382363802),(1290,6899906535768877908119),(1291,8966135548799832473746),(1292,8486502191235264069766),(1293,8486502191231237513350),(1294,133605831139506),(1295,2028404386888390116771249403281414),(1296,8966135551548611543186),(1297,1040432681274695830),(1298,8781668103664690380938),(1299,8781690629910171271334),(1300,130881162227832766645657629),(1301,11419330872861255675187733209323914194412005220381),(1302,1040449725651321031),(1303,837748699420827695),(1304,15906709713),(1305,134706416558269),(1306,1017935575335125146),(1307,211692274780987414),(1308,1040449725516693654),(1310,599230082293228958457462407307),(1312,1089992620221554834),(1313,1035880694544719911),(1314,9335146998065966678170),(1315,770141377353998358),(1316,837748700226207770),(1317,1135043461848514738),(1318,3210026235790281269279),(1319,37782141889190202674765853),(1320,23018946630),(1321,1540278906819895327),(1322,8781690634858845749382),(1323,1094505566838505638),(1324,1035945574924869696),(1325,1094505566905884838),(1326,130854300278954),(1327,1071983720075149383),(1328,1860043827621675046),(1329,8929070911221921038482),(1330,27716616266),(1331,73450730043779953600913542),(1332,968374537145409671),(1333,127558852591782),(1334,1139547611231781052),(1335,1035927975692394550),(1336,1071980969685639343),(1337,999910180568653971),(1338,130854434578607),(1339,136902151110816),(1340,134156727500947),(1341,67103352950441142543122578),(1342,9298023807093816131738),(1343,96218677125255),(1344,770198552562679839),(1345,56524071293059637711331359),(1346,136905573728423),(1347,1135044011536875687),(1348,122060555919499),(1349,623979815139079688820968595602),(1350,1139516821147680944),(1351,9335043346546737815600),(1352,1139532212565377168),(1353,914332989407846546),(1354,1139547607875936432),(1355,13624295558),(1356,16240828446),(1357,139104597115068),(1358,999920077649698973),(1359,133606166700233),(1360,463924093772234774),(1361,1121527164602957990),(1362,6936818041062713122950),(1363,184171419263014),(1364,15503966383),(1365,1121502422637977753),(1366,7822288785896996495509),(1367,6509813786),(1368,2883681),(1369,119311374590104),(1370,127005405601962),(1371,28790497372),(1372,702640713217220636),(1373,41875509632889811954562973164960424081),(1374,1135033558256771143),(1375,23622975518),(1376,101167351849095),(1377,1044962119425318983),(1378,663582),(1379,1135043460975263849),(1380,1071986468854382766),(1381,1098979471195430942),(1382,1117025763930816617),(1383,9298249001915302977622),(1384,8965959894120512241802),(1385,139104597016733),(1386,819740354534367366),(1387,194070715228240),(1388,130302598029450),(1389,8228225254555254980759),(1390,846779546229465235),(1391,68725718106141),(1392,103366643826731),(1393,138554908754131),(1394,133050571571281),(1395,106115490054319),(1396,136902151209135),(1397,1693419988130259000),(1398,103366643810479),(1399,1094496769738989703),(1400,123615100178952994481725446),(1401,999920077112828061),(1402,133056142172327),(1403,102816283967627),(1404,9298023807092876591243),(1405,8781438402490166026375),(1406,842270998262898835),(1407,842274297670353043),(1408,1094477526137757831),(1409,118211594469526),(1410,1117012018828206232),(1412,100615582793866),(1413,1139547609755197624),(1414,136903225057464),(1415,8781474434036232470663),(1416,124258371362986),(1417,1017916331868340363),(1418,79168125919262),(1419,968375087236792467),(1420,1040432681274720431),(1421,8781690634858845888646),(1422,101167351906439),(1423,1121502422369714342),(1424,16241369184),(1425,16913416288),(1426,14966063190),(1427,122601989398551),(1428,136355683213432),(1429,122408351372412926619615298),(1430,1441218405574606873),(1431,202317119627312),(1433,139100771704989),(1435,123315045737123898500644930),(1436,837770698042949747),(1437,999910180501299293),(1441,1445724206372880432),(1442,1094496770007195795),(1443,136905507004591),(1444,7895909072372517560347),(1445,202317119365137),(1446,1396207697397170198),(1447,106114617417881),(1449,21542739985),(1450,11843949209387860099120),(1451,9335174031207529119897),(1452,117653516197905),(1453,235859606159377),(1454,176485978259473),(1457,27716214810),(1458,21542199322),(1459,157234122448925),(1461,1099011914708263090),(1462,2398346975798534291481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569561,get4 s2569561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2174505c2d91051 0xff429381b10caa 0xf6432488fb033e 0x254e24883f912a6) (w 0x195c35683d90c3d 0xf541df89530992 0xfdc187861f81f2 0x254e06289b4861f)) (q (w 0x7740e04a3b81f2 0x28ee51d86b0947f 0xc3e24a825b061e 0x240e05489030cdd) (w 0xc3c33a864315be 0xa9c436430f87ee 0x50c452886d8a52 0x9e40c9819f0362))) (q (q (w 0x67c57d4adf84fe 0x2c1e0ee81b095f7 0x884156816115f6 0x149c38d85090ae2) (w 0x7bc0ff800b0be2 0x195c062894315f2 0x271c1ec84c909ba 0x2cc61fb8153061e)) (q (w 0xf2c24384890719 0x2d42cc898b0612 0x7fc005802d0fb2 0x19241ec894315f2) (w 0x125459884c90d5a 0x96c1fb8153061e 0x10bc2634599892a 0x262c598c2d115f3)))) (q (q (q (w 0x2cf62cc8902966b 0x2cf459fc3d90c85 0x17c22ccc3f70b32 0x21b606288a510da) (w 0x2cf60f780c515bd 0x253613f894d15bd 0xb5616a833d115d 0x67c0d889eb0f15)) (q (w 0x210411a82a304f2 0x1bf44a181ef167a 0xb542c280c50d0e 0x1b7c4e383d307ae) (w 0x1ac4062865b0dfa 0x19d41fb830f0b32 0x202c584430f8b32 0x334005459984a6))) (q (q (w 0x166608985988dbf 0x2a2e129880b1516 0x2b7e40581131611 0x12541fb8a8b061d) (w 0xd044d483f2861f 0x19943b2861887ef 0x54c4d4c6a1028e 0x2cf61ec87d89517)) (q (w 0x199406286d30c9a 0xc3e18786a11352 0x2a2cec2530b39 0x15b442588df0eee) (w 0x16740fd82531016 0xc3c24ac4950706 0x16762848b4c861f 0x2d324d4c1db0f15))))) (q (q (q (q (w 0x67c13e81cb03de 0x149c0ea81b10a12 0x25342f8878b1352 0x2c9c3358153021e) (w 0xc3c35386c90c3a 0x2d060ee878a929b 0x29f40898a7f0ee5 0x1bd40cf84c90de2)) (q (w 0x6c40cf83d514ff 0x51c328866b149e 0x1bd436486a7129a 0x149a187c495061e) (w 0x2ae41fa43d58b3a 0x12541ec88f4892b 0xff452f449587e2 0x1f960cf87e48b3b))) (q (q (w 0xfde35883f70c4d 0x23d63248ab90ac9 0x19bc1a08ad707e5 0x19d459f86110152) (w 0x1aac16989c8929b 0x138435687f10666 0x1ac24e4c4c90be2 0x14b43f489c90be2)) (q (w 0x253424a85bd0b62 0x1bfa4a6c14d0292 0x50c3f880b512be 0x16f42d8852d0fd2) (w 0x188c1a083d907e6 0x27260fd84c90cae 0x1fc405a895f0e05 0x16c429687e90286)))) (q (q (q (w 0x27240b283f50b7a 0x2d43a284949393 0x5244e48495845a 0xc3c4a6824b029a) (w 0x9d406689dc94bf 0x2543fa822d04ee 0x2534125880b14be 0xb4c1c44a5f861e)) (q (w 0x1fc255cc3fd083e 0x2ae45904ad78ba6 0x8840b08ad70dde 0x14a428487b30f2e) (w 0x31437a85f10a4e 0x2ae60f7866b0d4e 0x1692551c3fd1545 0x71420983050326))) (q (q (w 0x16960b182d912aa 0xe343e984b9130d 0xe22551c3fd1546 0x2a8c3784b3f85b2) (w 0x1ecc59f84c90dde 0x1bd41c185f10a4e 0x9da551c6a7018a 0x12342e083bf095a)) (q (w 0x2b5c37783fd0922 0x2c842f885290f2e 0xefe35386f51546 0x53452f8ab90cd6) (w 0x12b61878255061e 0x1f722e0c49f0de9 0x245413e87dd9506 0x92c405822d019a)))))) (q (q (q (q (q (w 0x297c33584ad0b82 0x10b420e430f861e 0xa3c1458246895b 0xfdc1e780dd0002) (w 0x49c13c83cf1516 0x91e1878153025e 0x49c13c819f1061 0xc3c1238153025e)) (q (w 0x271a123c247121e 0x64c322428b879e 0x1a84324829114fa 0x91c0a383b50516) (w 0x271c3584247861e 0x91e18783cf048e 0x19d418783cf1205 0x49c13b4247848e))) (q (q (w 0xed44a1428b825e 0x132433a43f78516 0x12aa418c6710c8b 0x91c2b6890386fa) (w 0x171c2a3456d861e 0x189a2a3c147048e 0x51c12385470b8e 0x91a2a3c247049e)) (q (w 0x171e2a381531576 0x171c2328b290e11 0x15b42a3824703f6 0x1fd2123c30f07ee) (w 0x92c0a4814d1392 0x2521fbc247129a 0xed41fb8277092a 0x5240a6894d0496)))) (q (q (q (w 0x1a4a123c30f048e 0x18740c9819f06aa 0x4bc0a3812704f2 0xc3c123866b0d92) (w 0x29fc5278692824f 0x1b2437a81530ca2 0x49e09382470cd6 0x1bd4093849f0d4d)) (q (w 0x123c5904127848e 0xed413b887f025f 0x1bd4093828b0762 0x2ae2093c30f048e) (w 0x21bc097428b8b82 0x19ac1d886f51546 0x1f72097c3b504ee 0xac4097880b11be))) (q (q (w 0xed4145827d04ee 0x91c3358127029a 0x2ec4204127861e 0xbfc1d6412f8476) (w 0x91e26184c106ee 0xb42187c42f05a1 0x275c317435580c6 0x216431943f79046)) (q (w 0x2ec31544659046 0x18f224ac38309a6 0x15b632085478992 0x171e0b5890103a1) (w 0x2b409d845700c9 0x48c27982050012 0x24a404f80f280cb 0x219c2bf84a7040a))))) (q (q (q (q (w 0x3ca3eec03504b6 0x16c2411c03504b6 0x6a40e0485994c2 0x12d442383f090ff) (w 0x15d42bc872d0f22 0x1dd41198810908f 0x9da487c1db0af6 0xa64087806580ca)) (q (w 0x1f7248ac15307ca 0x253622b89439316 0x271e27b8127028e 0x250e46a83e11285) (w 0xf2a4e4c33f151d 0x262c3e689d78612 0x44405387dd0756 0x51c4e38943040a))) (q (q (w 0x271e27b8127122a 0xab42bb880d11ed 0x6240424a5f83ba 0x131c3e1801d1462) (w 0x262c12d80351046 0x2b6427884a70166 0x9dc3eb83b50222 0x297a3ebc4570706)) (q (w 0x51c22787d704fe 0x13dc09381b1122a 0xed413b4823938e 0x2dac46a4a6189e6) (w 0x1e445584a7f8942 0x77425982ac9517 0x298455cc27f1547 0x6c44e388231577)))) (q (q (q (w 0x12b2411c4f7024e 0x16c455849c79102 0x2c862f8871b15af 0x208e4118b298d42) (w 0x81400389c70fb9 0x58c377894d1286 0x13dc0f7822102c2 0x149c2848b270706)) (q (w 0x1bba4a1c6a70be2 0x115c2d2898b1292 0x1e5c2a6852710ba 0x49c35385f10a52) (w 0x9fc44c494d89ee 0x250c4a68a61138f 0x1a9c2f8871b0ae2 0x24540a388230d92))) (q (q (w 0x208e27b81270362 0x1f344a1c1dd1391 0x6c40a387dd0756 0xcfc2f1846c8fbb) (w 0x2aec2f1c44f03ba 0x208c33586650fba 0x6c427b8127122a 0x64c2d983f28fbb)) (q (w 0x16ce2798279079e 0x208e312823d0c29 0x100448ac43b0795 0x43c278827709e6) (w 0x27b4200c3e50532 0x17b62f68528929b 0x1daa4e4c3b51285 0x29860ee833f16aa))))))) (q (q (q (q (q (q (w 0x2aee3ad87390381 0x9e40c981dd067e 0x2d362758942964f 0x250c15583cf12cd) (w 0xf3c5474b51847a 0x9fc0ee833f0f46 0x6c44e4c9c9164e 0x2c9c5948664964f)) (q (w 0x2d7e0ee87fe964f 0x1b24353852b018a 0x49c3ee8b270cd6 0x24523eec1b109ee) (w 0x13c409184f31096 0x27b41f28299021e 0x23de0ee88f6964f 0x237c5b0c1a30015))) (q (q (w 0x202c2cc8b6984f2 0x10bc16e459984a6 0x262c16ec4c70986 0x2dbe129845716d7) (w 0xf841be82531669 0x112259ac4f309de 0x249c0054b71861a 0x2dc25b9c11304de)) (q (w 0x2ae459a4b7589ee 0x2c725b7c1b116de 0x2a58ec253019a 0x108442b4b778fa2) (w 0x113c2cc84e70982 0x9b45ba4b7984a6 0x2c7400581131506 0x2dbc3328b79166a)))) (q (q (q (w 0x2c760d882531016 0x9fc59ac1dd0371 0x19ac364859916df 0x6c43ee8253163a) (w 0x2da22ccc4f7024e 0x2a8258ec80b15be 0x5cc042866f066e 0x2c025805102fa)) (q (w 0x9f405a80e51506 0x7ec2eb8b01045a 0x2a5c226404b9016 0x8bc46f817307fe) (w 0x146136880b09ee 0x3340058b4d16e9 0x13dc093826d00a2 0x2d8413e4aa19016))) (q (q (w 0x2dcc0258aa1124e 0x2a8640581b1163a 0xb3421082e70839 0xffc1b3885702e6) (w 0x113c275844d0796 0x9b40058b75061a 0x2dcc541804b11be 0xe0c5508665163a)) (q (w 0x16644a681530362 0x1f7440584f7024e 0x257c1ff88bc8097 0x2d45a0459989ee) (w 0x7ec13685991543 0x237c541800b0b33 0x1b2458e827f16e6 0x6c4405804b0cd6))))) (q (q (q (q (w 0x12e3ee824f0fba 0x1f7647b88851255 0x221619f89651255 0x22124b2c4850899) (w 0x1e4c3b54b4d83ba 0x14840e147939256 0x15ec3e2852d1022 0x16f41fa452183b6)) (q (w 0x186c5b0c3410a42 0xfb436386a50cd2 0x12c59281b10096 0x2de626486e696d3) (w 0x1b1c32783d10dd5 0x51c5928b7b87da 0x2df60d8804b16d2 0x1bac3e588dd0c9d))) (q (q (w 0x14844ec4b7f8d8e 0x6a414945218682 0x1925c0c20d13b3 0x90c4ec40658532) (w 0x1f1440882ad0382 0xfb436349d98af6 0x144628885709707 0x16f410c87c50385)) (q (w 0x86619f83f30fb2 0x13cc0a0844f0bd9 0xab410c83cf023a 0x77419f8a6116aa) (w 0x108420e86e48433 0x11bc0b0816305a6 0x1fa440681c30666 0xab42b885770e72)))) (q (q (q (w 0xcfc0ee821904fe 0x1b1c35286690c9e 0x51c1f685ed89ee 0x14441574b85964a) (w 0x6c410c86a48a23 0x24ac18c83068433 0x161a18cc8f70b46 0xfc45c3c3d707a6)) (q (w 0x235c0608af11713 0x1c6c3c881430282 0x9fc15585710af2 0x1f2c334864f0432) (w 0x19fc37086c70d4a 0x2da210cc6d50dc6 0x12c0d88b7d170a 0x2df62de874896d3))) (q (q (w 0x1b84334890f0ef9 0x8ba3bec61b0d8e 0x2da2487c5bd141a 0x1df602581b10efa) (w 0xfc2506c75110e9 0x144411987750b7a 0x19a40ee87a304fe 0x235c5c347758362)) (q (w 0x50438d85070b62 0x2e16144828d023a 0x3f40088503170d 0x5040e188d70122) (w 0x15e438d87390f22 0x2e14156878b0ae2 0x193c334877503ba 0x1b84363877d028e)))))) (q (q (q (q (q (w 0x2da436a86e30cfe 0x2762025c04b0362 0xfb4025477583b6 0x1df606289a88097) (w 0x1a9c30e86b9050e 0xb540f049d98dea 0x185c36180c50682 0x1a7c33d86b50d76)) (q (w 0x152413089a883c3 0x14a4265854d0c4e 0x1ac22a4c0c50be2 0x7842a48b698996) (w 0xdfc0f0c01513b2 0x1d963b286168a93 0x26a24ecc69f0d72 0x18824d4c1db0592))) (q (q (w 0x26a431185a51056 0x133442e854d0f2e 0x3142f885270a52 0x113c52f45a589ee) (w 0x2e1609188d504fe 0xf942d284cd0d5a 0x2e2c2d286a69717 0x540a985a593b2)) (q (w 0x2e143384b8b8a92 0x198c0a983e5099a 0x12c0d885491716 0x12c0d88b8b0cd6) (w 0x58c55387f08a93 0x1b0c502864a954f 0x1c42502c69f0cc6 0x28145b487f7149a)))) (q (q (q (w 0x2e162838b88940b 0xa3435d86b50cf6 0x16c406282d50512 0x2e125c4c5f10e36) (w 0x1e2c15581d7046a 0x1c6c2b885b11712 0x192c06285f105aa 0x198c33d86b50d76)) (q (w 0x97c4364b858d3e 0x2e265a0825f84c2 0xfe45054b8b818a 0x1c5441583b70cde) (w 0xab426685710ce2 0x2e2c321828503ba 0x1c6c2b888989717 0xa1407f8b8d8282))) (q (q (w 0x2e145c586610c92 0x2e3e0a381b1140a 0x1ae432882851499 0x6c45c786a70cd6) (w 0x12c00a8549028e 0x189412f855a8a93 0x1c6c2a685711352 0x26a606285f10a52)) (q (w 0x22d4134826312b9 0x27644d486a70c2a 0x2d4c3bd495d802a 0x198433986110cd6) (w 0x152402581b112ba 0x294c04b815a92bb 0x75c39687b3096a 0x17c43ff84630a4e))))) (q (q (q (q (w 0x25e06286c1047a 0x2e1a0adc0c51712 0xfc412181d70a0e 0x15c42d882ab055a) (w 0x3fc3f681410e36 0x1a7c3578649050a 0x1aa433c86a30d4e 0x19d20adc01502b6)) (q (w 0xa1411e88dd16a2 0x19cc33586610cc6 0x25740a3815b0c86 0x152602581b10a92) (w 0x5430c87ab0d41 0x1eae02585490d92 0x1a8432680ff12a5 0x1acc3d581470cca))) (q (q (w 0x12c00a85490d92 0x2a8c26e8b4c8a93 0x1eae0d884c70842 0x2376073890f07e9) (w 0x1284487c183122d 0x131c26187ab0d86 0xd040ed825311ba 0x12c0d886170a92)) (q (w 0x131c2bf890e8f57 0xfc419e8b8691bb 0x14343c884b107ea 0xa2414685628963) (w 0x243e2bc82ad055e 0x2576258895383ba 0x19ec257821501ba 0x26a632586bb0d6a)))) (q (q (q (w 0x1eac0d88663028e 0x1eae2a4804b002a 0x189c4ecc2631169 0x94c0dc828714a7) (w 0x76c2658626850f 0x1fdc0dc4287850e 0x94c143814703ba 0x276431142878362)) (q (w 0x6e4266827f0246 0x94c0a983e5125e 0x15243d582870362 0x9fc5ab87fa93b3) (w 0x77412981b9099a 0xa1c4ec814716a3 0x1eac2a4804b0362 0x1014210897a850f))) (q (q (w 0x133430881dd0ce2 0x1eac14382530e22 0x2a8a4ecc1b10a92 0x27640a38643050a) (w 0xa1e0d887ab050e 0x133413f82830de1 0x18740a981db0372 0x19441428b348507)) (q (w 0x132c37a8283028e 0x1ae42a482530362 0xa1c335804b050e 0x15c41348b628507) (w 0x1412143c2ad103e 0x20440e181430466 0x16f42bd87c50a5a 0x51c30b834107ea)))))))) (q (q (q (q (q (q (q (w 0x28aa282c9d50c96 0x185c0a3864b07b2 0x1ad433d850503b6 0x1dd42de45058d76) (w 0x54c1a0811707ea 0x1dd635d867b0c2e 0x8bc5c380b50fb1 0xa3411981610a0e)) (q (w 0xab415781c30512 0xfc451485bc8f57 0x153c0ee87aa9023 0x51c32584b10af2) (w 0x1aec3f685050eea 0x54360867b0d6a 0x14a42a682c88a0b 0xb2413181408593))) (q (q (w 0xa1e0ee82870593 0x152402581b10a0a 0x1de40e042838506 0xa0c14386b88a0b) (w 0x2a3a141c04b0362 0x1844388834107ca 0x12c141866302a6 0x19d41e7894282a7)) (q (w 0x190c14284cb0f46 0xa0c3318153028e 0x6c40ee804b0362 0x15fa0a9c2830cd6) (w 0x16743664283918e 0x7143b3833302c2 0x16c436787c50fd2 0xfd413484cd0b7a)))) (q (q (q (w 0x152627b8341116a 0x19342cec0ff155d 0x6c42a48619028e 0x54c35986c9002a) (w 0x12e0a986650096 0x8ba0a9caf5122d 0x70c15781610466 0x1c6c2a685710a93)) (q (w 0xfb402547758a52 0x158e35485628097 0x15a23bcc87f0525 0xdec494456989ba) (w 0x1ac243fc0f501da 0x184c3c58001018a 0x1ac2000c10f09ee 0x7bc0c9886d0a5e))) (q (q (w 0x413f827704f2 0x608781b109ee 0x14be30d8b610d49 0x1892000c1b10002) (w 0x118a3bec6af0efa 0x147c31348c7847a 0x148228fc7830c2a 0x1894384877d09ba)) (q (w 0x1dea28fc51f0d5e 0x1bac0ed83411686 0x147c30d86a50dd2 0x192000c1b10002) (w 0x4087894d07ca 0x15c40ee87608003 0x17c4294871b0a9a 0x834147856280cb))))) (q (q (q (q (w 0x9e40c98511103e 0x10c082451f8cf2 0x15c438d81410ef7 0x147a05fc0bf0efb) (w 0x147e35884af03ba 0x1e2c15680c3017d 0x9fc0ee80bf903e 0x19433c86a30a3e)) (q (w 0x43c08b825d01ba 0x41402285a28a3f 0x16540a081430122 0x9740e0854f0a1a) (w 0x340d882790326 0xab405e877c8f07 0x1e0c13f881f0f16 0x1e0e0d8825d001a))) (q (q (w 0xf4494c0ad0015 0x50c05a873301da 0xa3c2a784ff0a1a 0x64c11a881f0382) (w 0x1b8c36a82790a22 0x3043be428f8cfe 0x207c3c582ad017a 0x7743c1828f04fe)) (q (w 0x19fc35286eb006a 0x6c412e851f0daa 0xa3e12d810f022e 0xf9459380ad020d) (w 0x65c44a428f851e 0x1c2411a80bf032f 0xb5436e86fb0d0a 0x17c4463846310da)))) (q (q (q (w 0x2adc2a7451f818a 0x1b7605f81c109ba 0x13743bec4d70bb1 0x1144aa4783854e) (w 0x50c0b48091020a 0x14b43f481c50282 0xfc42de85b10f8a 0x27ac4f48b2b0a76)) (q (w 0x90c24e87a8820b 0x1b743c1810502d3 0x1a8c35886af0fda 0x64c28f86a90cf2) (w 0x97413b827903de 0x253408781170362 0x65c384449d801a 0x8f411a86fb0d0a))) (q (q (w 0x1ecc2b888050556 0xb543c585270e36 0x1d720cbc0c50be2 0xfc40cd85bd0086) (w 0x27a40828b2b0a82 0x5a4082c1d713d6 0x1ac435780bf0fda 0x65c35486790d46)) (q (w 0x974006849d04fe 0x66e4a681170362 0x1d840f782a708c5 0x9fc2a6857104ee) (w 0x17c40cb85290e36 0x9dc107877285ab 0x2cac06187d8893b 0x5a4082c9eb020a)))))) (q (q (q (q (q (w 0x1ab424e827f017e 0x1ac435787ed0992 0xb5435486790d46 0x45c0d8825d0336) (w 0x66e147894d021e 0xfc216ac1dd0a21 0xaac2bc87910ad2 0x1f2c37582d504fe)) (q (w 0x25340d8819b0dd2 0x60258001051e 0x2dbc0cdc20f0015 0x6c412788df1016) (w 0x148430740018002 0x6a414884dd0ac6 0x704156820d02b2 0xf6444a41a98a22))) (q (q (w 0x9fc0d4428f8c1e 0x12bc14781db055a 0x1c6c2b885290a9a 0x5960b287428353) (w 0x76c1f98791121d 0x192430a84e107b2 0x6a42f886a90cf2 0x47c1f941a9895e)) (q (w 0x192430a84e100ee 0x153c43685170f22 0x70208fc1c1103e 0x81413a81930c26) (w 0xab2147c1b10246 0x15c4147827f125e 0x14a438d81650a9a 0x3e41da81110282)))) (q (q (q (w 0x7bc0c9811e82cb 0x192208fc27704f2 0x31435486a30962 0x207c3c5857902b2) (w 0x24bc08f827f055a 0x6c406e81a902ca 0x47e00081b10a5e 0x13dc26882ed0c3d)) (q (w 0x13cc10287d682cb 0x4441da8a3b0246 0x15c44e3811302ca 0x6c407c81410e36) (w 0x192208fc11f0002 0x1aa433c86a312ba 0x47c25780dd00ca 0x19612d80010362))) (q (q (w 0x6c403285ed16f5 0xa4438440658002 0x27242af81970cb2 0x27242af411f8362) (w 0x40d8811f0d5e 0x8645bf411f80ca 0x60008065023e 0x249c117801910fd)) (q (w 0x93c56f4019819a 0x9fc550805080cb 0x6c454181fb163a 0x47e258857880a3) (w 0x4032824f00a1 0x1465bc86ea8003 0xfc413084dd0d85 0x22c0ea81c1055a))))) (q (q (q (q (w 0x6c40438073005a 0x3dc00b87c2805b 0x18c094898b01e2 0xb4407844880cb) (w 0xf040f0804b09ee 0x16c42b885290a9a 0x6c407c81410e36 0x1940868001034a)) (q (w 0x12c0d8800103c2 0xa7c09c402d84b6 0x4dc057830e80cb 0x18c4c5829f098e) (w 0x10845a6408780ca 0xf3c1f1898b098e 0x784016825b010e 0xb600081b10096))) (q (q (w 0x2daa043c4f70891 0x694043845704b6 0x22a043c10d0782 0x29fc51880e90312) (w 0x275a074c4050afe 0x18c40180e906ce 0xf941008b6b059e 0x18c4c580f681d3)) (q (w 0x3a40568135006a 0x1694043825b07ca 0x540d8804b005a 0xdf409b402d8002) (w 0x130c21782d1015e 0x94c4c5829f098e 0x3a61298b6a810f 0x81c094c1830809)))) (q (q (q (w 0x4d4071822d045e 0x237446f800b00c2 0x3b2071c3e904a6 0x2b4064822f0302) (w 0x2d340d840e381c6 0x137452986c282cb 0x184c21081b902ca 0x94c0d8898b098e)) (q (w 0x9fc494813682cb 0x19403086130372 0x1e740d8816507c6 0x192030c25311be) (w 0x184043806307c6 0x38a030c8df0f3a 0x3a446f879d04a6 0x4025802d00c2))) (q (q (w 0x5450281b0805b 0x504286895280c3 0x1aa433c864901fe 0x3740308b851716) (w 0x12bc00080150362 0x132435f4061805a 0x1b0c1e8864a80cb 0x1fdc55140878362)) (q (w 0x6c2043c1b1010e 0x1840438b511352 0x400a81b1005a 0x18604b869e805b) (w 0x15c4384825f0acd 0x2da42f8871b0996 0x18600a81b100c2 0x1840d883e51285))))))) (q (q (q (q (q (q (w 0xaba030c1b102b6 0x26742a44087908e 0x16f42bd87c50a5a 0x275405f84dd07e2) (w 0x27ac1ec8810812f 0x25c3c18169020a 0x1de204bc7ed042a 0x38e2bd87c50f56)) (q (w 0x38c074c5bd1561 0x19ec13f80870486 0x21e36186bb0d6a 0x21c05f811f0559) (w 0x1ad435d80970fda 0x21e36081dd0cf6 0x6c4164824f0371 0x1840d88087160e))) (q (q (w 0x60008015005a 0x1dd440f82690281 0x61f68000805b 0x7bc062886d1681) (w 0x2c9c4a640618326 0x1a9c24f81f90dea 0x6c413b827900c2 0x1a9a030c10f0dc2)) (q (w 0x93c5414087949a 0x9fc3cf8087093e 0x974370810f00c2 0x298a030c1b10002) (w 0xed408881930246 0x25e0ee87610382 0x6c404b852b0ed5 0x1c6c2b885290a9a)))) (q (q (q (w 0x25e00086a70be2 0x1a9c04b8a4f0de9 0x25e00086510362 0x202c00cc01916ed) (w 0x25e0258097049e 0x2a0a05fc27f010d 0x202c0058b730b32 0x9fc05f824f11be)) (q (w 0x1b840d88061012e 0x205c11040618002 0x1a9c12f8086812f 0x14a42a68a3e810f) (w 0x2fe13182610282 0x77405f88650059 0x13dc1fe8b1a805b 0x1ae40168086817f))) (q (q (w 0x40d886e100c2 0x6340bf84188003 0xfb4000402d89ee 0x18601a80ec8003) (w 0x2a4337833f154d 0x197c33486610cea 0x13dc2e440878002 0xed42f184f28153)) (q (w 0x176c17188f681c7 0x153c39c833f0f22 0x38c13c81930382 0x21c33180010cbe) (w 0x7e458440878002 0x190c107810f04ee 0x62071c67513aa 0x66129880b164e))))) (q (q (q (q (w 0x25e4082c0cd05f1 0x47e3b481fb0346 0x6408f85e31275 0x12c000865f01c6) (w 0xfb400080870cc6 0x66000865f03ba 0x2a9a025c23d096d 0x4d2043c6110682)) (q (w 0x2ae432f40e38e26 0x1c4400cc0190002 0x238c2ed411f8002 0x56e211813588de) (w 0x6c3378165867e 0x19cc26681dd0ce2 0x58c1f78a0a82d3 0x6c1db866f07f2))) (q (q (w 0x5433084cd0ce2 0x47c0ee801904ba 0x19c20c0c0010cbe 0x60412984cd0506) (w 0x5a40008019023e 0x97400a80010cbe 0x13dc56440198032 0x122c0ca848c823f)) (q (w 0x19ac1f6801882d3 0xc142d140018002 0x242a00cc4f7089a 0x10b427b8181930e) (w 0x65e1a883ca832b 0x1b241f68b210d8d 0x6a600086650d42 0xcfc19982d30649)))) (q (q (q (w 0x2c0d188bc8373 0x1acc12788df1016 0xffc36784f7099a 0x2a0f0c0010352) (w 0x2c0440582198d2e 0x1b4c26586b304bf 0x6a400082530506 0xa0e19f87c884c3)) (q (w 0x64c00c428f816a 0x662a68797038a 0xd4424584930e81 0x642fa85a7070a) (w 0xe0c147822f02c2 0xa0a00cc6cd05b2 0xa0e36682d90706 0x104c2e785951049))) (q (q (w 0xa0c05a822f02c2 0x1b3416c801907f2 0x98436886c9049e 0x434681a903c2) (w 0x234200cc0011706 0x132c35941e1926a 0x1ddc3d9887284c3 0x21e40a184eb0a4e)) (q (w 0xc343e881a3016a 0x1b4c405800b12be 0x26dc26684c90d66 0x1b1c36780190352) (w 0x1aca000c0010cca 0x93c0004283899a 0x2c6a000c3ed0352 0xff40d484f7136e)))))) (q (q (q (q (q (w 0x6a412780190002 0x1fc4337400187da 0xfc4508873a8033 0x1b9a0d4c3cf076a) (w 0x5f420c428f87da 0x95415e829f8312 0xa5c34542c989ee 0x50400c866885ab)) (q (w 0x16f42d8852d0fd2 0x70c0a08b1485c7 0x8ba176c7c50a5a 0x2d9c33542f982fa) (w 0x1952187c1490ca2 0x2192c649154e 0xff432b437d9402 0x4c19284cd0592))) (q (q (w 0xb2615e81d507da 0x19bc192c01b1531 0x2d9c3308087810e 0xb241f680130e86) (w 0xaf4474833f03aa 0xfb42b280128593 0xcfc164869f0cc6 0xb2600081b106fa)) (q (w 0x15345358a430385 0x504323852905a6 0x5f42e9866b01fe 0x1ae43288a010312) (w 0x75447482c90d4e 0xb2600081b1057a 0xdf635885650ce9 0x132c34f85650cc5)))) (q (q (q (w 0xb24009833f06fa 0xb26164849907da 0x19843318b15010d 0x23d407f88b2810f) (w 0x1d9434f437d867e 0x524009808706fa 0x4164814d0362 0x1084235408787da)) (q (w 0x1124377844f14d6 0x64c0b0816305a6 0x7040e18647060a 0x153438685d30c06) (w 0xc3c07f8529101a 0x1ae4328861d0cd6 0x5240a680870d4e 0x40d884f70592))) (q (q (w 0x13342658706810f 0xb2403286c28593 0x412a808680cb 0x1ebc242827c810f) (w 0x1f1407c81c10326 0xfd448985bd05c6 0x265c26083ab1382 0xcfc27b81d50312)) (q (w 0x5840c842c984aa 0x1f144cb81c301d6 0xfcc44285bd0842 0x1bac30d83d903be) (w 0xb2415e81270c9e 0x954472833f09ee 0xdec55640eb8fc6 0x2d413e80ed01ea))))) (q (q (q (q (w 0xb260a0814301f2 0x75416481931575 0xaf40c38743057a 0x1b920c3c33f04aa) (w 0x16c421187e90372 0xfcc44281b98dce 0x186c1ec84c903be 0x49c32786eb0dd2)) (q (w 0x13dc19f80eb030e 0xa5c3f1825511ca 0xa2c1df4187812a 0x2541f681870dc2) (w 0x9540d884f7052e 0x61e00087e3010e 0x184429b81a9109d 0xf044b284f08353))) (q (q (w 0x1cec4d08275076a 0x113c2d9428b89ee 0x6a40a0846d01f2 0x176c2a7850d067e) (w 0xa2c0c981c10e72 0x6a615b81d50362 0xfcc44284c90371 0x193c37586e907b2)) (q (w 0xcfc0d4812701d6 0x75415c88e509ee 0x1f8c0c382b707da 0x40d8808704aa) (w 0xa2c4e9852881d7 0x19ac37081270be2 0x7541f680eb0d4e 0x9540c382b9056e)))) (q (q (q (w 0x427b81b1010e 0x185c07f860e810f 0x2d2435b40eb83be 0xcfc39787f4824f) (w 0x8bc11580b50932 0x52414d82bd02fa 0x25ec30841878496 0x108439781a9962a)) (q (w 0x8bc05a80e50322 0x1e6400c40e5867e 0x6e658a86690386 0x6e407582e307e9) (w 0x1fc4404428b867e 0x14342ca8141024e 0x6e414581c30a9e 0xcfc072816102e6))) (q (q (w 0x2fc37840e587da 0x191c16c86ef099a 0x1b8432885d301fe 0xaf407286b90cd6) (w 0xfb43f188df0496 0x404381b1030e 0x19bc0b2867281cb 0x113c23641b98cd2)) (q (w 0x15340e081930892 0x6e40a18529101a 0x26c20dcc4f7067e 0x194437785d301fe) (w 0x6e435c866b0dc2 0x2fc2028a970373 0x8bc48b80b50192 0x3940ea818902fa))))))))) (q (q (q (q (q (q (q (q (w 0x92c1f681870542 0x21c0d887e311be 0x265c0dc40e58002 0x32407380bf152e) (w 0x8bc48b80b501a2 0xadc0ea818902fa 0x6c407282b91162 0x21c3f188df0496)) (q (w 0xcac02d40e58002 0x2c08981a316ea 0x92c4058a97052e 0x3944058b7711be) (w 0x92c46f87e300de 0x8ba000c001010e 0x91c278405b81ce 0x10b42028916810f))) (q (q (w 0x7ac0a740e582e6 0x18a42ce8630830f 0x6ec00087cf0373 0xa2c0938aae8517) (w 0x61c15b428b852e 0x414581878572 0xa2e1f682490376 0x61a164ca990cc5)) (q (w 0x6c00c430f8002 0x16c426687e90ce2 0x19a4331833f07ea 0x92418780950033) (w 0x6e1f681bb0516 0x1f14296851b0385 0xadc0ea80e90517 0xc3e00d829b0492)))) (q (q (q (w 0x14da195c42312f5 0xadc0ea83e5109e 0xa6c15c814b0c22 0x6e187801b0492) (w 0x3a429689af1705 0x400d86650c66 0x108c366401b8376 0x19044d78674861f)) (q (w 0x198c4d7863086f7 0x16f4296837b0996 0xefe4d7862886fb 0xf4631884cd0c79) (w 0x184447c844f0a6d 0x1f1427b81bb0516 0x2ac42de85b10fd2 0x92415b81d503d6))) (q (q (w 0x7ac0a582bc8517 0xfbe13481c487d3 0x2d4291822f02c2 0x1f1429681430282) (w 0x6ec0008ab10b7a 0xfb4124828b052a 0x1126145829506fe 0x18f21bdc37b0dd5)) (q (w 0x2a0c0fd86e7135e 0xfb41bd82490992 0x16f4296814101f2 0x112415080951562) (w 0xa2e0dd80010516 0x1992130c2610da5 0x6c14586330f9e 0xa2c5c181bb0002))))) (q (q (q (q (w 0xcfc397401b8036 0x27c421783ac8517 0x2282150c4050afe 0x163c04e8941087e) (w 0x8b4235c0d90893 0x12760fd8b0109f2 0x25ca258c2d913f5 0xf32270c2a50036)) (q (w 0x24dc4de4511813a 0x43c1f28a9d04ee 0xe740138a188a37 0x225c1e6451f845e) (w 0x14be4f885ba8a43 0x14820ccc7cf0331 0x2d406a80d3152e 0x9241af89730a3e))) (q (q (w 0x664152801b0a77 0x150616783ae8333 0x14ee124853b0939 0x374152801b0332) (w 0x157e1a086228333 0x4da2b1c19900c9 0x2a5c2b9456584fe 0x2d41454567946a)) (q (w 0x9b413785668ae7 0x5c40be81f9056e 0x6c2b9822f045a 0x13841ff8249054a) (w 0x29920ccc1990ac6 0x11322b1c5b10682 0xd7c28f444d8346 0xb8c14d81268acf)))) (q (q (q (w 0xcfc0be83f5056e 0x8bc152801b0ace 0x15cc27081990f9e 0xe64582839c824f) (w 0x49e12481268b33 0x8b428f858f040d 0x1696152801b0ae6 0x49c3e789cd0492)) (q (w 0x924568412789c2 0x15421f88a10b1e 0xa5c3b481fb04ee 0x169e2b982f8887f) (w 0x16ee12485b3951a 0xa5c45f81891181 0x178e1e788268b93 0x49a17cc2f91519))) (q (q (w 0xdfc093c1990b76 0x2b2c17f84668333 0x93425084050afe 0x198c2708a990cde) (w 0x9aa233c199024e 0x11bc07c840f037a 0xf341fc827f03de 0x123c2878715101a)) (q (w 0x16dc54b848b09de 0x35424985bd0b62 0x1e6c1fa844f01a6 0xd7c19f88570a3e) (w 0x66421186630032 0x138433782a50036 0x92409384670ce6 0x66609386631532)))))) (q (q (q (q (q (w 0x9d4116809d13b9 0x2c0404a81bd84ee 0x119e418826b83f6 0x143e12481270332) (w 0x7ac1cf851b029d 0xae454680710b92 0x9ae13583ff052e 0xcfc1fa847b0b61)) (q (w 0x25ec0f5861088f7 0x6c13586730846 0x143c54681d5054a 0x138433780dd0332) (w 0x190206ec249024e 0x374093c6310996 0x941ca88808333 0x3ae07581c284d7))) (q (q (w 0x14b4117814102c2 0xa2c2de80b50f8a 0x169c15e439587ea 0x1c240b287028a1f) (w 0x52428741658996 0xcfc1ca41498332 0x53446c41498292 0x5260a48199072b)) (q (w 0x66635e84cb0e05 0x49a0a4c14906fd 0x52606e81490496 0x241421988f10789) (w 0xf9427884f302fa 0xadc152801b09f2 0x52612481490536 0x52406e81b90c55)))) (q (q (q (w 0x4a402d898e8373 0x16e125857f0472 0xfba287c0d10acd 0xfd42de82e30f8a) (w 0x2d41178161067e 0x13840dc824b0516 0x143e125850e87df 0x1adc2b3c33f11c1)) (q (w 0x6c28783ef0d7a 0xfbe27081b9054a 0x1bfa2d3c17d0579 0x209435e45bb904a) (w 0x5022ddc5bb099a 0x5842d3814d01d6 0x14b40a180b5045e 0x2732075c24b0f8a))) (q (q (w 0x138407585970b76 0x16940a481b907de 0x13840dc83ef0496 0x6c287801881d7) (w 0x3ac27081b9054a 0x151a00cc0eb0592 0xa9400d86410a76 0x97a075c01901ba)) (q (w 0x52600c80eb0496 0x21aa0dcc1890831 0x116212fc8271482 0x106622583ef946a) (w 0x5f415b826d04de 0x2a5c2b9822d045e 0x5241ff82a50036 0x64125880b09c2))))) (q (q (q (q (w 0x1baa075c0eb11be 0x16cc07541498992 0x119a075c2490032 0x6406e862b0496) (w 0x92c1ca446781d6 0x230407382f8872b 0x143e12582970572 0x143c33984230351)) (q (w 0x2a34270866f0312 0x18ac125839508ce 0x6606e801901d6 0x2bbc2cc891d13e1) (w 0xfb457740dd86be 0x6a60dd861281d7 0x12521cac45b13bd 0x13dc2e34467842a))) (q (q (w 0x138622d8912892b 0x2972287c09f15b9 0x117c0ec453b88ba 0x7ce27b81f283b3) (w 0x10a212fc00904bd 0x94446e44038806 0x39612880e48853 0x9e228dc2990a35)) (q (w 0x117457d45478776 0x97e12f80648b4b 0x28f2222c4570889 0x10c446a45a780a6) (w 0x234a2d9c2470542 0x37450c45bb83d6 0x6459140dd86be 0x172608785b88b8f)))) (q (q (q (w 0x132c35c82490939 0x127600c85c70dea 0x5842f6c70d100d 0x127c116822b016a) (w 0x1bd424e824b029a 0x127600c81bb0cd6 0x1af22fac2d90cdd 0x64335460385b2)) (q (w 0x146e28d814e8c27 0x5040c980f90e75 0x17943e2852d0382 0x24ec392844f08d2) (w 0x146c1258a8d03aa 0x92e24e82970032 0x534234c4b10c71 0x184c4b986ef0496))) (q (q (w 0x1ae2125c0190dc2 0x1bc4125851b899a 0x133430b424b8032 0x18c232fc6230c3f) (w 0x25cc377468b899a 0x1b844fd86388d6f 0x194407f86468dbb 0x1b740a687810ba6)) (q (w 0x1adc21f82d90d72 0x184c00c82a50dc2 0x92e24e824b09f2 0x17542be83530709) (w 0xbc40db831b0e1e 0x1e403b883b08da 0x1fa428c87b30bb6 0xb643f885970b22))))))) (q (q (q (q (q (q (w 0x187438686b70ba6 0x1b8437686d70376 0x642e384d10de2 0xa960f58a8c836f) (w 0x171c0db84cd0d72 0x64125824d0de2 0x13e425085b2836f 0x9340db849d00b6)) (q (w 0x1e5c3f8405b8496 0x92e28d86f0836f 0x1fc218dc4170d79 0x6424c43538686) (w 0x10fe40286d4882f 0x4d224ec0190d71 0x1b8435b87250ba6 0x9242dd82bd03aa))) (q (q (w 0x16e4b9805b0032 0x4d61a785dd0e81 0x14660b5845d0fc1 0x6c22bec1f90015) (w 0x16ee02d85b392ae 0x19d43208abd13f5 0x117422345d58dd6 0x1e440a18abe8bbb)) (q (w 0x1ade2fc85f70a5a 0x6c236bc4c90e11 0x77c31045c78b8e 0x2c0458b82188dbb) (w 0x16ec2e381fb0492 0x171e1a186208b77 0x16ea376c2d31271 0x12740d845bb92ae)))) (q (q (q (w 0x12762dd89570996 0x255c0d880190de9 0x7ac2e9449d893a 0x1c3e406846f0b77) (w 0x6c23a0c35f0789 0x92427e4417882e 0x1d7602d81b08e87 0x34c0f5819b029d)) (q (w 0xad417c80d101aa 0x66e24e875d052e 0x12740cd82491519 0x66c12482b88337) (w 0x14620cdc49d052e 0x92a0cdc19b03ce 0xad60cd81b10032 0x2d40a1870f0a51))) (q (q (w 0x19ac392835f0a3e 0xadc0ea805b0032 0x1c3e12482b50362 0x1243aa80390109) (w 0x2a5c42d8839009e 0x354069814f0016 0xac41af851f01a2 0x16c387829b0566)) (q (w 0xe624e82b50362 0x3fc23785250281 0x19ac32885bb0e4a 0xaf414d81d50d72) (w 0x127401c80190572 0xe6124819b0362 0x1bfc024c4cd0d79 0x19ac195861080b7))))) (q (q (q (q (w 0x1334360419b8ce6 0xe2159c7050563 0x2c5a01cc97312ae 0xc3429042b583f2) (w 0x1a447f432b86be 0x123c1bc8598893b 0xd8c34e81fd01a6 0x14960698a1a8a3f)) (q (w 0x2a2ddc2450bf9 0x1f64338425f84be 0x16f4296837b0992 0x28442483cf07e2) (w 0x2a2c2a7437b816a 0x8a40b081c50d3b 0x44413e819306f6 0x8a612f81b103f2))) (q (q (w 0x1cb43b5830f096d 0xfd42de85b50af6 0x8a411981b1067e 0x276a114c03900ca) (w 0x97c187c1f90222 0x2832114c0650452 0x13e4235825f83f6 0xdf455842298452)) (q (w 0x8a61148039002a 0xc340d183ef10f1 0x1d4a1bdc3ff0226 0x2a1bec1f901a6) (w 0x8a41be837b86f6 0xfbc28f821887df 0x1fdc4f143ef8452 0xf3c331862b0cca)))) (q (q (q (w 0x216c1e28521021a 0x2c06e830d016a 0xe44b6835f0a3e 0x3761f7822900ca) (w 0x324405817f0ab1 0xdee06e837b0453 0xfbe26b84d50f45 0x3741bd82290431)) (q (w 0x2862114c0650433 0x13643d1437b86be 0xfbc35e813509b6 0x59400a41358996) (w 0x1b0c01c80d102cb 0xdec01c816488d7 0x77409a86c308d6 0x8a401c81b104c2))) (q (q (w 0x3764ab821901ba 0x2bda09ac7510ab1 0xc3451e4165833a 0x19942f187d88433) (w 0x1b1a114c00b016a 0x199411480d30f9e 0x254443c42298c66 0x97c0d18827061a)) (q (w 0x2c08982290016 0xdf423d86c684c3 0x97c367826106f7 0x8a636684230452) (w 0x2c08988cb0431 0x21e2130c0d10192 0x27f442b8305089e 0x1b34211800b0346)))))) (q (q (q (q (q (w 0x98412f86cf06f6 0xe411486cd0846 0xa2c315422981ba 0x2d42fe824504c3) (w 0xdec145866e86f7 0x11ae22784f486f7 0x11ee0ee85e30f45 0x6c423d827f139d)) (q (w 0x9fc40f447b8452 0x147e13e82770326 0x77423d800b03f2 0x266a114c1b10452) (w 0x8a6114847b8226 0x862290c27f1039 0x9da10cc8cb0012 0x1c9c15645598afa))) (q (q (w 0x2d414586648bc7 0x2d40d8803906f6 0xd441e7874e86f7 0xc34387c3cd0792) (w 0x2d41bd80d1002a 0xb8a1bdc2290072 0xfc4326833f01fe 0x1d2c1e483cf07ca)) (q (w 0x199426686cf061a 0x1c9e26686ce85c7 0x2712171c2e30d65 0x1d3e21181dd067e) (w 0xc341e483cf1109 0x1d460d881dd0846 0xf3c1f287f90f45 0x1d5618289fc8ea7)))) (q (q (q (w 0x1d440ee87530792 0x37401c837b05c6 0x1b3a171c2290362 0xc1426683cd06ca) (w 0xe400586b313fa 0x6c21bdc2e30452 0x1d4c1e347518e9e 0x2c26686ff06ca)) (q (w 0x8a406e87510d7a 0x6c41bd81dd05c6 0x3e4557866485c7 0xe40d8874f06f7) (w 0x2d94156475185c6 0x3e43a8866f0ff2 0x8a41bd810d03ba 0x1d4617180390362))) (q (q (w 0x2c3a9875513f1 0x1d440d881dd0e9e 0x37411482e306f6 0xb641c240dd8072) (w 0x11740d088bc8453 0x3764ab80dc85c7 0x1d460cf81f904f9 0x1c623a9c3e5078d)) (q (w 0x34c3a5471985b2 0x127622e849c8ebb 0x7940ee86250d36 0x196419f879503aa) (w 0x1c241e483cf07ca 0x86436084cb061a 0x77428f42198da2 0x2c0fc87510d36))))) (q (q (q (q (w 0x37401c86d10432 0x24ac3f5874c8ec3 0xf1c1e683cf060a 0x2c3b082b306ca) (w 0x37438086e90432 0x5ac0e442198072 0x189434d8069033a 0xab40ea81e503ba)) (q (w 0xf3c49585bd0af6 0x18964e7827f104e 0x105631284150565 0x34c1be874b0565) (w 0x1b4410c84150016 0x11ec10cc03901ba 0x1fc42ca890e86fb 0x1c5c156441583ba))) (q (q (w 0xfe40b081d50826 0x117458881d3039e 0xb6449184150d36 0x1a1410a86e9067e) (w 0xcaa209c7010df6 0xf141658861016a 0xa14209835f1072 0x15408686730cb2)) (q (w 0xe43688057009e 0x58438c82aa80af 0x1ba411682310466 0x286438080390da2) (w 0x124432c83f9050a 0x28c04e80a50212 0x132c38480570016 0x8641be86c10566)))) (q (q (q (w 0x15e01c80dd0da2 0x2a06ec1f90269 0x5ac0e5410d8ea2 0x8664e88558826b) (w 0x180a118c0a7120d 0x1932142cabd0996 0x1242195c6d307b2 0x236a1bec0a3014a)) (q (w 0x1c9c359441386ee 0x11ee18285c2882b 0x28f22acc10f0275 0xf22312c0090226) (w 0xba2185c30b0226 0x7743d242e985ee 0xd8442442f78ed6 0x19660ea81ca8c9b))) (q (q (w 0x2d2a02ec46700b9 0x2cc0774467901a 0x1a1623286a08167 0x199436686070d41) (w 0x8400e839a8d37 0xd042b183f28df7 0x1c5e05b87d88ac7 0x1c6612b886914ed)) (q (w 0x1dc2393c0190b65 0x3544c0476185c2 0x27cc08589aa8ecb 0x117c0b784ac8217) (w 0x75413f8852895b 0x8f430447758556 0xdce1b984128c13 0x1ffa209c7b10285)))))))) (q (q (q (q (q (q (w 0x14742ba477983ca 0x15d421186088f03 0x1e5605b84128f07 0x21623bac775055d) (w 0x58c3ca479987f2 0x67c0f388528f37 0x61411c479f852e 0x26e402a87688473)) (q (w 0x5ac52e822e8ed3 0x740e947a589ee 0x1eae0fc82270016 0x19823d8c01d161d) (w 0x25a02ec4d300ba 0x1ed41c5409782c6 0x19bc23186aa89a7 0x181c37247b58dca))) (q (q (w 0x1bc23e1c6690d4a 0x1bb419947d7867e 0x1fae0f2878a8ddb 0x8cc0ea81d90361) (w 0x1fb615688990556 0x584296899d045d 0x1fde41d85510bca 0x1e23fccb650555)) (q (w 0x28540e448038692 0x168a402c19d0226 0xfb41cc480f8fde 0x205e5aa82ae9023) (w 0x50a292c3ed0a49 0x2406c40c7818e 0x1e0406f481d800a 0x3c40c47818ed6)))) (q (q (q (w 0x504048803f0366 0x8340a1807700f2 0x10c0088a1e801f 0x5040e181c10122) (w 0x83429687c50286 0x440218502807f 0x5040e181c10122 0x4638d87390286)) (q (w 0x1e6003858f1431 0x15ec157803f0559 0x15ec3e28548807f 0x140e09086fe8367) (w 0x192030c25500c1 0x27f4378458f953a 0xb3441c8819860a 0x2cb22c7c3710b1e))) (q (q (w 0x18f437887050966 0x177a418c3a1073e 0x149c38d872d0ae2 0xe7a423c2450bbf) (w 0x2bcc032484f8612 0x2166259876a90a7 0x21861d0863d048a 0x15c41578b810559)) (q (w 0x7740a085050e36 0x21a640c8af290cb 0x1ab4436c0b70515 0x18f4378803910e7) (w 0x13cc22b83a1073e 0xb1c42986710536 0x1c1243fc58f1032 0x21861cf86f110c2))))) (q (q (q (q (w 0x694430845710f1 0x211439f48618d32 0x914418833f04fe 0xe7c31e86f10e0a) (w 0x115c27948318742 0x63c0768730908b 0x4b419684ad031a 0x107442281250256)) (q (w 0x115c45d83ff02f2 0x1b3c430845d1062 0xe441c7800b10fe 0xf144fc82c70792) (w 0x163c40c885310d2 0xd1447e458f9512 0x109c1f7836d0426 0x12dc25a83f507e2))) (q (q (w 0x15d42bc872d0f22 0x774122876b0f02 0xd6422282d08427 0x1f341f683c50792) (w 0x13d40088520884f 0xbbc22783130b0e 0xccc198846f08da 0x165c1b483750fae)) (q (w 0x1a0c0ee803f0bca 0x1412177c6f90db6 0xc1443c81930f42 0x9a42674313889e) (w 0x14b400881c10282 0x11b42f285db0f8a 0xcc434186db0626 0xda619f885e8627)))) (q (q (q (w 0xab447b827f08d5 0x16f42db857b101a 0x111619f81dd07ea 0x1afa148c2911131) (w 0x77c0e0446b833e 0x8ac3d5822e8a43 0x161e22e819f02d6 0x9fc05a878b0ce1)) (q (w 0x7540f385390d9e 0x14640b58a5d0b0e 0x161e0cf84f70f4a 0x1c1405c88470285) (w 0x13f412782510c7a 0x1b9c1f287430d9e 0x161c032867107da 0x13f411987f88f03))) (q (q (w 0x3fc3a186cf0ff6 0x19c435f87810cae 0x7e457e45878b0e 0x8b40ba857c8e87) (w 0x1d5c1984781845e 0x1fe6128822c8f43 0x15fa40cc01b0d91 0x5ec48448318c5a)) (q (w 0x134c0a2484589ee 0x214e0008ada908f 0xb4c16c841d0ddd 0x1fbc47d485f89ee) (w 0xf1c18280f9065e 0x80c1ff432f878a 0x18cc05d86a08407 0x1a161fb868490c3)))))) (q (q (q (q (q (w 0x12fa3e4ca590f91 0x252c19a48699222 0x14a43d987970716 0x21fe2f880c50a4e) (w 0xc14440c0f90b85 0x194244ac3c50bd2 0x225e36486b90ade 0x2286128816b03e5)) (q (w 0x2692458c0b9070d 0x227a054c4f70152 0x15ec29682ab0e56 0x227e1248ae68e57) (w 0x1b40f4845d0395 0x131a45ec0070012 0x19a245fc22f133e 0x1ec07748c18282))) (q (q (w 0x1e3a03dcaa50266 0x2392099c033019a 0x43c009478f84aa 0x13dc2e28012918f) (w 0x38a2e2c00103d2 0x1dcc53c407d80fa 0x26143d486e70926 0x4dc083827f0dd6)) (q (w 0x42c56740e38016 0xf3c09883e50bb2 0x262c37487cb01c6 0x51c03e808b00c6) (w 0x1e3c36380350dc2 0x2b40f488c70026 0x38e034806b0016 0x9fc11980b5134d)))) (q (q (q (w 0x38c03d80f701de 0x1ac034800b015a 0x51c27b80010b8a 0x4c3c786c7006a) (w 0x7da03dc669118e 0x6bc14984ff0aa6 0x2342b882ab0412 0x22943ff80db0e36)) (q (w 0x8cc05a801d0286 0x19fc37180f701de 0x1b1c08b825d0d4a 0x23633480130f1e) (w 0x8cc3488b3b0f25 0x2c07a806900a6 0x4c3c786c701b6 0xd404680ad00f6))) (q (q (w 0xd5206dc1470dc2 0x1dea071c08b0606 0x1c6c0a18141017a 0x7743ad87390382) (w 0x6140c680e3066e 0x74010869101ea 0x2bc06d800d00d6 0x1a9436a867f011a)) (q (w 0x1b840a3811704ba 0x4c3c786c7006a 0xfc074408d8cd2 0x1b8436a867f0dc6) (w 0x2f6009878f0d8e 0x1b1c035869103ba 0x17e206dc0130f1e 0xf3c08340e38bfe))))) (q (q (q (w 0xfbc2de86eb07e2 0x2aa434881dd007e 0x12d425b84230dca 0x3d636a867f0dc6) (w 0xfc413f83cf026d 0x17dc2bd87910556 0x1ba43e580f50bf2 0x18c005898b015a)) (q (w 0x1b1c3708147008e 0x1ec46380130f1e 0x1ee334808d01b6 0x15ec03488990d21) (w 0x2b42de827f0016 0x1c4c03e83f50272 0x51c03d808b066e 0x1e3c36380350dc2))) (w 0x23406d88c70026 0x7b8cd2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,14647012050793696149510),(7,389328223537849340062758766730644623187985),(8,124836680609126723541549087),(9,117660227911766),(10,117660630597718),(12,106115153797167),(13,1004403328727646255),(22,127008761438393),(28,136354341593271),(31,1072086299601892661888882589727),(32,1121523314298642585),(36,126456320385126),(37,1693419987324641335),(38,13624279181),(40,138554707198038),(43,9150621010532305518689),(44,133605092581515),(45,133056343523430),(46,117659959230487),(48,7121163872514973270161),(50,16913416378),(55,11678122127),(56,139103389196475),(60,8486502191233452130451),(61,529893349432896286493905117270),(67,76473745668169972097417368),(73,12619095225769386475590),(74,106115557187614),(75,3800277004654618165270),(84,8523413698179507806374),(85,1135044011537268920),(89,534854175943384603354314457224),(94,529893348731901960454282797087),(95,8966158073946673963142),(99,216198623455862806),(110,102816619348115),(113,25300295702),(114,1139547610426065079),(116,3539041),(117,133605160050823),(130,100615582834826),(134,6899906538516784431238),(143,1062973771840176302),(144,1135044011537260737),(145,1139547611231649980),(147,138550948593688),(148,1139547611231355047),(151,3210026235790281293849),(153,824246703007891591),(154,1071957328440713386),(158,391851652568793110),(164,138552827338838),(169,1089995916877168823),(173,544992185599787056),(174,23757471843),(175,1819509228529090594),(178,102816284008587),(179,1819510327638024198),(180,1099011914909302966),(192,9187550532977523704022),(195,869298094524825752),(202,1121523315976691926),(203,120959836307539),(204,138553901662310),(205,1116971879337689118),(212,105562780344367),(213,66527366488120),(216,1425454),(217,15975704609032015052847),(219,233653133828176),(220,1071983720075239590),(222,6936818046012461826182),(236,1040432681274704047),(240,13577875619219914948705),(249,8228076619823022727334),(257,9187568544626247278776),(261,1819518576525467666),(263,103366643654795),(265,2454453842597533643989636115275798),(267,1071983720075305143),(268,6936818045462168944774),(276,188023401275474),(280,116010826260627),(284,139104933011633),(291,9187577548526832779416),(293,16241868896),(303,133603213631638),(304,83569393467414),(309,14564253847),(312,127006546550959),(320,133605830877331),(321,105565599457344),(322,1135033562417520711),(323,35738087710751),(325,6509813782),(327,133055873171542),(328,1441220604597755933),(329,307039355139028688265558638620),(335,130857387704497),(336,76473745663672971284643992),(338,1139516821147680913),(340,1612380482799722566),(344,136351925076083),(345,136355683713144),(346,968376736571383955),(349,436899743470403601),(355,8929224051753341321418),(356,16241868830),(362,1139516821147484313),(363,139104933011672),(366,1139547609419579576),(367,8523395679932774949014),(369,15168037003),(372,128108541304966),(374,1950137806643052570),(375,5132048859201666083413908529733663),(379,35737886384166),(380,9334921798841802350742),(387,181424519471114),(389,999920077314154635),(391,102816619552915),(393,55500177716856194336070171282511355935),(396,911230266710077252138818723850),(397,71939646574243017046933562),(399,130857051988138),(400,133605160050886),(402,15502630942),(405,9298023790046486437952),(407,549711876110812014770576089119),(422,1712272),(423,1657391190574424112),(425,183625354764305),(427,4464580488031405129753),(436,794694),(439,100617059246230),(441,8486502194534135013576),(445,105563518935104),(446,133605830647955),(447,16912957470),(454,1121530463943147702),(458,133606166577322),(459,9187478466036227449016),(463,136903762043084),(464,119311441690777),(475,1139547611231699126),(476,1139540462258323611),(479,10552240255272455757852),(488,133053390454808),(490,1292624905967648790),(493,307039356319737415769300418588),(495,14832697501),(500,106115221397649),(501,968375087236694151),(507,1116992773347090489),(509,7084297404314104045593),(512,1139547057717338269),(513,36271648864101102147436578),(514,1139547611231748280),(515,1139547610761756872),(521,252231818252902422),(522,133053793386560),(523,1135013221453193390),(524,9298176948724747813018),(530,1139516821147631786),(531,1139534964968734920),(532,1139547609419432119),(543,188030850195478),(546,9335151500558900666415),(548,8966194082950402990227),(550,1071980969685639307),(552,1139543761531543739),(553,139104932790485),(554,37480722248663320767070242),(560,1139544861982597307),(561,391843957598208031),(562,1116998270905163831),(563,233653200756753),(564,684603774652309535),(565,1089967328567640122),(569,931039112868091513011654033446),(572,93696068076206599713513494),(573,111605128093722),(577,544998783743434839),(586,1004403333962842254),(587,1693419988063002680),(588,16912957536),(589,122060556353741),(590,96768768483467),(591,100617327452256),(597,9298262511619103187123),(598,136904701427887),(600,56630687555609),(601,2629729),(615,224308694499386),(617,1292580927314640918),(623,2941263),(624,1094502268303753416),(625,31435871654542306642878486),(637,14351864145614343323654),(638,1089973376754573487),(639,1747451634491162658),(640,14942159955973048975366),(641,9298280542510689173606),(642,216198623455862810),(643,1842027226665943074),(644,3449143),(645,468418346074177584),(646,3514655),(647,103366643605651),(648,999914579554394259),(650,3481873),(651,3514641),(652,102816619561135),(653,12483190880),(654,3449113),(655,6899884008967802060847),(656,166029410254865),(657,963872585039691799),(658,1035946124077326470),(661,1116998272918749241),(662,3547423),(663,9298276039463033053394),(664,217711624732730),(665,102816082608270),(666,219910647988282),(667,59380137852945),(668,8228094636420488282251),(669,12416573610),(670,5132066197919072488653884682371286),(671,1540295401709166614),(672,1117012018358452376),(673,1360143716006092842),(674,3252579),(675,995407130697097386),(676,96725208226832054089023535),(678,3481903),(680,468418344933253158),(682,14315123807345938333762),(683,8006855301971831169081),(684,8117414171977022865548),(685,1441218405574606903),(686,134156727894231),(687,1089950282312065105),(688,3547447),(689,53332488568849),(690,8117288054694580748349),(691,6913007703),(692,563016480116449336),(693,1693419988129865753),(694,138554706690072),(695,1441187618846343197),(697,10134233119),(701,3547457),(702,842273747645841542),(703,1139547611231617208),(704,3285347),(705,69518842685763405895426071),(706,14942313105852063088706),(707,1089993717652512882),(708,3187019),(711,8929224051753542197362),(713,43985431420954),(714,3514703),(716,74961592138866218084008086),(717,999910181373714586),(718,53330273624093),(720,486432744583692336),(721,22415155274),(722,842269348726972551),(723,599230082293161386320573096075),(724,3514711),(726,8523395679382683443335),(727,4464634531228745654297),(729,1818670),(732,869297544366366874),(733,544992184123121689),(735,27649646609),(736,138550747488352),(737,40686628102170),(739,126453501706321),(740,106115422896285),(741,122060555894859),(742,53332488618058),(745,9664462929),(746,1135033564297101436),(747,1094477526137757862),(748,544999333096554552),(750,129757540114602),(751,10589570629969407123512),(752,15089999657227778498594),(753,2398346971951317467174),(755,15089887047994768236578),(756,1139532765609918618),(757,1585335794821365789),(758,52593586247901002751795222),(760,157236001693727),(761,788210208870621318),(762,126449676247070),(765,8781492448984833335435),(766,544992184123195439),(767,29058392086),(768,8781690634857973473415),(769,1035930174715650106),(770,3579060207452397428761),(771,3800277003555106447382),(772,1042418959786412277015595376678),(773,14228742344),(777,106115153387550),(783,102264246001680),(786,8929224048454000926859),(790,1139547611231625431),(802,16912375838),(803,43985162985498),(806,999920077985243283),(812,1071952929991475249),(815,133053390389264),(827,16913375453),(834,1116998272919207993),(837,102264782872600),(842,1135037963149484234),(843,133603213631627),(845,69520318997255801788555286),(846,2482273),(859,25300697110),(875,138555109081203),(878,1035907085977919535),(879,824242854582960266),(886,12323424959116941590551),(893,999917878961627271),(901,129755929600175),(902,95667176079409),(903,8191264180520675368982),(904,16911917086),(905,14832836817),(906,3383655),(907,436899745081057305),(908,136903694753952),(909,3383583),(910,2629919),(911,176473696845846),(912,47833453682710),(913,9150620988537844391975),(914,136354877743200),(915,122058744193121),(916,157784281120816),(917,1072112597870639041122626953241),(918,3449209),(919,53331682910230),(920,1117012018828288152),(921,117570471175457090184601610),(922,133606233923782),(923,8781690611216795689130),(924,3383599),(925,1139516821147566234),(926,544992186270875704),(927,544999333096456248),(928,1094496770007425226),(929,842273747041968275),(930,23689682966),(931,111606940434502),(932,193528878342224),(933,133605092442262),(934,1504258906900848714),(935,544992186270752815),(936,842273747377537171),(937,1139532765609566362),(938,1663073),(939,3023183),(940,19194404895),(941,27649646672),(942,1094492919233200275),(943,11142297321521979711530),(944,8191322754810601742471),(945,828762948495417479),(946,8191327264457543311495),(947,1504258906900848657),(948,1094478076094898315),(949,175926222979119),(950,157783073046566),(951,94012136865822),(952,8191322754810400415879),(953,1094477525801844870),(954,96722847061618768717815864),(955,120960373448843),(956,292764764185214993),(958,4612231007314788196408),(959,157233854013465),(960,6899911046515867697290),(961,97025262686685998235443238),(962,1121523864993988761),(963,1139547611231568050),(964,21542199318),(965,292766964349394966),(966,851266649557827642),(967,106115422724249),(968,3514721),(969,436899745752350767),(970,252231818252902425),(971,3481935),(972,1589895470011703334),(973,3800281511003024515097),(974,10537361542),(975,1139541560561983663),(976,24763826250),(977,436899745752383536),(978,1004403333963006102),(979,3383607),(981,589315982734222566295573029002),(982,2398324453952576495638),(983,138554438860970),(984,8781474434036232544391),(985,3449175),(986,8486466144289054720050),(987,157785757630486),(988,3383639),(989,3088727),(990,1292563883072307222),(991,18438295717155610424459286),(992,1292563332980850710),(993,69521130654007139636731926),(994,3547439),(995,391858252927287366),(996,8486466149785136529430),(997,9150548936445525671993),(998,16980353224),(999,53332152672281),(1000,12617998475),(1001,136903694680231),(1002,1139516821147631770),(1003,16241279057),(1004,53332488216598),(1005,194067023912998),(1006,486442092244508719),(1007,999917878961684627),(1008,1071959527463968934),(1009,12953264273),(1010,102816284008475),(1011,292766964349526054),(1012,3383631),(1013,292766963208470545),(1014,1441278886633021500),(1015,2744607),(1016,183625354764368),(1017,1044962120432017583),(1018,138550747488286),(1019,455617246650550392140830334993),(1020,136901480038550),(1021,8929061886975671803965),(1022,1612355193964904486),(1023,292764765326139414),(1024,1121529913046376658),(1025,1225032428180086792),(1026,56524034368044643432644747),(1027,216198623187427350),(1028,1035930179346415643),(1029,842274297670213779),(1030,3481969),(1031,19261038666),(1032,118761685926038),(1033,842261651407437968),(1034,1135012671898738843),(1035,76471494503290158774157360),(1036,1004408282301333551),(1037,1693488165703065656),(1038,117657945956491),(1039,292766964349526058),(1040,1135028616293875868),(1041,9150404794861318774800),(1042,183625354846295),(1043,122060556165259),(1044,13208332681418425950255),(1045,1139547611231740086),(1046,130857051578507),(1047,130857051480203),(1048,1139547611231609016),(1049,206716307038264),(1050,8781492448984833540251),(1051,864757652734271518),(1052,1139532765609935048),(1053,202317119225873),(1054,999917328333758611),(1055,136355885498585),(1056,2398346976349900914710),(1057,38484987559953),(1058,8523413698177427456135),(1059,3210102802479893921814),(1060,999920077649698963),(1061,1103514963975757970),(1062,8781695141208057757871),(1063,136903762043083),(1064,111232982460284715559034928),(1065,8228225254555255160983),(1066,1139544860908855483),(1067,7248609377),(1068,53330676482095),(1069,133605092835482),(1070,3449191),(1071,8560293644184043839559),(1072,7084369463005371957271),(1073,1139540462862344379),(1074,2515266398507848811362589645963290),(1075,16712106200),(1076,75264635318068610969821394),(1077,122059885076619),(1078,53330005188633),(1079,136355885326525),(1080,12953551008),(1081,8929043849486277009433),(1082,1094477526070509718),(1083,1094477526070542490),(1084,133056746307754),(1085,999920078119674058),(1086,136905573990601),(1087,8191345208478516305951),(1088,85217117782047),(1089,23623114769),(1090,57181114957872),(1091,1094496769738989718),(1092,139103120760986),(1093,1094498969164882074),(1094,136905573982409),(1095,999917328870744214),(1096,8154384215269987958920),(1097,391858249638559766),(1098,76472749435901402505855007),(1099,11806781000567619321912),(1100,175926223011887),(1101,122059885224090),(1102,851278746333962378),(1103,106115490046127),(1104,1121518915044114607),(1105,134156727935186),(1106,252231819058208790),(1107,1441220604597829661),(1108,391858249638559769),(1109,1071983720075436198),(1110,23019135056),(1111,436896997980028950),(1112,1540278906819698713),(1113,53331682910234),(1114,53328394534929),(1115,1288061931101593622),(1116,391851652568793113),(1117,139104194674893),(1118,788223404419473551),(1119,75264192524140601371189414),(1120,157244524773402),(1121,53331683262534),(1122,102815746965565),(1123,963870386352775254),(1124,436899747228860438),(1126,47834258989078),(1127,436893146400636950),(1128,202317388120161),(1130,1139547611231781084),(1131,23623114825),(1132,106115221422225),(1135,12282175623),(1136,56631359103056),(1137,227056064061520),(1138,869297544769020057),(1139,23624130657),(1141,999917878962176135),(1142,15906660574),(1143,56631359103058),(1145,1035927976296177703),(1147,1657384043010334767),(1149,1288077325875011610),(1152,100617193570454),(1153,9298262516566905512115),(1157,1121527164602958040),(1158,1121529913851830488),(1162,1067474072060125338),(1163,1089973376754573478),(1164,130857387704518),(1165,1139547611231781064),(1167,1441187618577834009),(1168,999914579554689163),(1169,3579060207452397232153),(1170,98416425255046),(1171,101167352135815),(1173,23623114844),(1174,8929061901822569136274),(1176,133605428494551),(1177,238048629981240),(1179,1139532765811146906),(1180,999917878962077719),(1181,1139547061408858300),(1182,824256600088977543),(1183,12655605966224876904504),(1184,1094477525197996179),(1186,16242204894),(1187,968358042658816138),(1188,136904701575321),(1190,139104865443997),(1191,999917328870269063),(1194,183625354764362),(1195,1818799),(1196,118761685827734),(1197,1099011913835569335),(1199,127005942538390),(1200,1067477921022230682),(1201,21542740048),(1203,21542740060),(1204,436899745752383544),(1205,8781668103664690380955),(1206,1949911),(1207,238050106335263),(1208,22415990864),(1209,1892574),(1210,22416023622),(1211,22415155270),(1214,22482264144),(1215,8929066404872709161106),(1217,8523395679932774801543),(1220,102265051635847),(1221,136903761952921),(1222,136904768684215),(1224,1892567),(1225,15503081502),(1226,1139531666232508604),(1228,1139540462862344349),(1230,19194372127),(1232,1089974476467519658),(1233,76473598085222827482857642),(1238,1288059732078313497),(1239,157236001497113),(1241,515041091276016255618669183112),(1242,53328394534934),(1243,1040432681274515591),(1244,1094478076094898330),(1245,252231819058208793),(1247,106115490054193),(1249,9298280542513307263160),(1250,57181114859568),(1253,931005870027791519697861410912),(1254,133055269781590),(1261,102816284008602),(1264,102266796220470),(1265,4464548965583463874585),(1266,176474837868586),(1267,123615100291544634567647238),(1270,139100771664029),(1271,8117513259411134734353),(1273,1071953480082661511),(1274,103366643802266),(1275,133606166700245),(1276,122060556288147),(1277,47833453682713),(1278,794698),(1279,106114684551321),(1281,1094498966815457414),(1283,103366643761299),(1284,27649646684),(1285,13208332681419566800943),(1287,238047489024042),(1289,999918428382363802),(1291,8966135548799832473746),(1292,8486502191235264069766),(1294,133605831139506),(1296,8966135551548611543186),(1297,1040432681274695830),(1298,8781668103664690380938),(1299,8781690629910171271334),(1302,1040449725651321031),(1303,837748699420827695),(1304,15906709713),(1305,134706416558269),(1307,211692274780987414),(1308,1040449725516693654),(1311,166030618255402),(1312,1089992620221554834),(1314,9335146998065966678170),(1315,770141377353998358),(1316,837748700226207770),(1317,1135043461848514738),(1320,23018946630),(1322,8781690634858845749382),(1323,1094505566838505638),(1324,1035945574924869696),(1325,1094505566905884838),(1326,130854300278954),(1327,486442090432528431),(1328,9334899231357655253039),(1331,73450730043779953600913542),(1332,968374537145409671),(1333,127558852591782),(1334,1139547611231781052),(1335,1035927975692394550),(1336,1071980969685639343),(1337,999910180568653971),(1338,130854434578607),(1340,134156727500947),(1341,67103352950441142543122578),(1342,9298023807093816131738),(1344,770198552562679839),(1346,136905573728423),(1347,1135044011536875687),(1348,122060555919499),(1350,1139516821147680944),(1352,1139532212565377168),(1353,914332989407846546),(1354,1139547607875936432),(1355,13624295558),(1357,139104597115068),(1358,999920077649698973),(1359,133606166700233),(1362,6936818041062713122950),(1363,3800421136335905357871),(1364,15503966383),(1365,1121502422637977753),(1367,6509813786),(1368,2883681),(1369,119311374590104),(1370,127005405601962),(1374,1135033558256771143),(1376,101167351849095),(1377,1044962119425318983),(1378,663582),(1379,1135043460975263849),(1382,1117025763930816617),(1385,139104597016733),(1386,819740354534367366),(1387,3375201),(1388,130302598029450),(1392,103366643826731),(1393,138554908754131),(1394,133050571571281),(1396,136902151209135),(1397,1693419988130259000),(1398,103366643810479),(1400,123615100178952994481725446),(1401,999920077112828061),(1404,136903694819512),(1407,842274297670353043),(1408,1094477526137757831),(1409,118211594469526),(1412,100615582793866),(1413,1139547609755197624),(1414,136903225057464),(1416,124258371362986),(1417,1017916331868340363),(1420,1040432681274720431),(1423,1121502422369714342),(1424,53332152868895),(1425,16913416288),(1426,14966063190),(1428,7084369432768802193439),(1430,1441218405574606873),(1431,202317119627312),(1432,1121515068699803832),(1433,139100771704989),(1435,123315045737123898500644930),(1436,837770698042949747),(1438,563003281815871510),(1439,188023401275414),(1442,1094496770007195795),(1443,136905507004591),(1445,202317119365137),(1447,106114617417881),(1452,117653516197905),(1453,235859606159377),(1454,176485978259473),(1455,292764765259030550),(1459,157234122448925),(1462,2398346975798534291481),(1464,130857722790027),(1468,133055269281878),(1470,237509343453264),(1478,292766964282286106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569561 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7540f480bd0d21 0x16f203dc66900f6 0x2f4334407d807e 0x2360f4869103aa) (w 0x1b1c3b584c70f95 0x1dac23782330842 0x64205ec6c703ba 0xbcc0b6802901c2)) (q (w 0x2b4168800b05fa 0x267407740db815e 0x15ec05e81b101b6 0x16dc40685bd0a5a) (w 0x4c3c7833707ea 0x2bc2b282aa817b 0xbec4c582d10f96 0x16f42bd80bd0e26))) (q (q (w 0xcdc02f806307ea 0x51c04680890102 0x1e3c36380350dc2 0x1ec33488c70026) (w 0x17e14a8278806b 0x25ca031c0010759 0x1daa03dc3fd032a 0x1072044c1dd13ca)) (q (w 0x117c55a818912e2 0xa7c546408d82de 0x2be22d83fd005a 0x26ec05ec0010c6d) (w 0x2bc1fe8a4b03de 0x17410940af92e6 0x1b8c37080010c6e 0x1b1c34886e90daa)))) (q (q (q (w 0x11c43528669015e 0x2be009897300f6 0x1a94057823f0179 0x1ee4b9807b0dd2) (w 0x67c0b781b91569 0x4c1fe845b00f6 0x58432c834e80f7 0x15d42bb8609101a)) (q (w 0x1b1c3e584230eea 0x113c1db879f0dd2 0x1a940cf84470f5e 0x13dc03d86e50026) (w 0x108c5ac850a815f 0x79436386e90f96 0x205413a40bd8d8e 0x1014260848513b6))) (q (q (w 0x29740f38189017a 0x13dc37281e90c36 0x4c03d80af033e 0x13dc41a89da817b) (w 0x136446840db833e 0x1e442ed86e11256 0x38620785cf0e2a 0x1ba4542848501b5)) (q (w 0xfe437280e10846 0x13dc0cf81cb02c2 0x1ba43c1877481b7 0x1e7c09486c70f96) (w 0x1b9435280db0dd6 0x2f40e5817f02c2 0x13dc00980af033e 0x262c2bf40af80f6))))) (q (q (q (q (w 0x50407e8732817b 0x1b5433f86690f86 0xa3427f80db8d4a 0x18dc28680350c9e) (w 0x1f9c11d82350a9e 0x1b1c0ee82f70386 0x58c204867f0dc6 0x1c5a070c6910d4a)) (q (w 0x75454686eb07b2 0x193c31b805d0f86 0x1b840a5814d0cd2 0x102400980e111b2) (w 0xaa070c6910d4a 0xd24401855105e2 0x77c0e1854f0a2e 0x143406d85130dc2))) (q (q (w 0x3040b181c30a9e 0x186c0ef87c3016e 0x1a94204869101c2 0x2d64007402b8cd2) (w 0x239436382f70fce 0x1f0c02e802b0c9e 0x19fc37180130cd2 0x143428b84090daa)) (q (w 0x186c0ef81c30a9e 0x1a44352816301c2 0x1b9403d8b78801f 0x2d6c2a7402b801e) (w 0xa5c4d081930a42 0x1a4430d802b0dd6 0x3c372801300f6 0xac15280508057)))) (q (q (q (w 0x3c372801300f6 0x17411d87fe8057 0x81206dc6a50c6e 0x25cc37240e1814e) (w 0x406d400f801e 0x1b1c0ee800f0cd2 0xfca007c6910056 0x2d743b5402b8692)) (q (w 0x186c348800f0466 0x2bc42c6831881b7 0x5040e080c10086 0x77436a867f0ffe) (w 0x15c43f487390e36 0x15e43c88577101a 0x1a9432786e10ed6 0x19a4348800f0466))) (q (q (w 0x50a01ac0db006a 0x19a401a80db80ba 0x1a443b585710e36 0x104a01ac00f0466) (w 0x1b940b1825500ba 0x8cc34886a500f6 0x1ee01a86c7001e 0x11dc293872d0ad5)) (q (w 0x1a9437489bb0286 0x3c03d86e70466 0x3c12b805d0c6e 0x3c12a80350d8e) (w 0x3e33480350d8e 0x1b9c01ac0af12ad 0x11743ba407b801e 0x3de2b880f5833e)))))) (q (q (q (q (q (w 0x41e22b83090e15 0x42e2ee8203080d 0x262c08589a30985 0x11c4007819f020e) (w 0x8ec31b87cb0466 0x14400986c70d4a 0x2d2a03dc07b08e2 0x1ec07b410b8842)) (q (w 0x3de009800f0d8e 0x276c098c0f91181 0x1c6c3d3821b03de 0x4c00786a501ee) (w 0xd4007407b80f6 0x1ebc13883fe806b 0x268422e819f052e 0x3c03d819f006a))) (q (q (w 0x79c0e540358026 0x4c007819f08ba 0x1f9203dc03502c2 0x19a445e8141040a) (w 0x9fc15685710e36 0x6140c484051342 0x754299807b0d8e 0x584009819f0396)) (q (w 0x3de007845d006a 0x117427c80af00a1 0x812028c0f7001e 0x4c0cf8533117a) (w 0x276c007803502c2 0x3d42b8871b0262 0x1ec36380510f96 0x13e2009c013001e)))) (q (q (q (w 0x3c22e8013015e 0x4e2f082aa801f 0x2bca01ac00109f1 0x1742ff40518612) (w 0x1abc41986aa80f7 0xdac23a8092815f 0x16da049c59f070a 0x3de03b83f50a2a)) (q (w 0x4c61e28a93078d 0x4e600281130431 0x1eaa0cac71f0555 0x13e11381d3009e) (w 0x6be06980d50015 0x6e6360823d0d65 0x1bc20dfc1dd037d 0x22642bc87911256))) (q (q (w 0x3fc32b41f7879e 0x162401e83068407 0x8263d0846c807b 0xb4417089391369) (w 0x1bc407c845706b2 0x22b41c342138b1e 0x9c61f28af28437 0x2d43eb88cf0de1)) (q (w 0x212c16882e10736 0xf144fc858f06ea 0xf941e480f90ce2 0x1a6214fc87908ae) (w 0xd9c4a28b1105de 0x13c414d86cf0426 0xf243388879053e 0xf941e289f90016))))) (q (q (q (q (w 0x84c4ab81a48427 0x13cc14d86ce8427 0x13e434c8433050e 0x19c435f83e512ae) (w 0xcfc10442138426 0x113c0ea8839060a 0xa961f28994853f 0xb86035816d0399)) (q (w 0xbbe18289fd0495 0x13c41ba82f19072 0x1af2152c3e5054a 0x1f1c16982d91232) (w 0x10cc4e6824b067e 0xd441ac8305086e 0xbce1f287530792 0xd2c32f802f0115))) (q (q (w 0x92c167829f116a 0xb243ce80f90786 0xcc077429f85e6 0x22a444983d1016a) (w 0xd441b88359139a 0xb2414f83c50067 0x1e740958125025a 0x3be1f282f301f2)) (q (w 0x494164803305e1 0xce07c879d0256 0xcc3a9837509d9 0x133415283e501de) (w 0x33c07640338426 0x29ac1e8818f031a 0x1a7c1ff8b6d05ca 0x1174534816d1176)))) (q (q (q (w 0x21e41648207034a 0x4240958125058e 0x222418480f90f3a 0x1e3401982d108ae) (w 0xf9426882a504fe 0x2192019c213099a 0x16cc33d86bb09a2 0x1e3408b80f90592)) (q (w 0x3be10984cd09a2 0x3ca103c251045d 0x1e141b380a10136 0xb2c01d898b04b6) (w 0x2cb201dc42f059a 0x26e15983d112c6 0xf9407782ef0791 0x12a2077c3e509e6))) (q (q (w 0x872079c033059a 0x149c149850903e2 0x2dc266813f16da 0x10ec170800a83e3) (w 0x3e43a983c906c2 0x78c0d8845d03e2 0x1acc0aa881703ba 0x131c1198257030a)) (q (w 0x1aec1f284d1022e 0x13344c6869f0cf6 0xb6448586bc82ab 0xb1c49184370866) (w 0x10bc0aa829f939a 0xb34125833f07a2 0xcc27380f307ca 0x55610984cd01de))))))) (q (q (q (q (q (q (w 0x10dc21982d90635 0xbd44e682c71246 0xcfc0aa82a58746 0xf94166824b085e) (w 0x133401980ef01e6 0x2c20aac3d10426 0x3e43a9813706c2 0x1acc40b81e303e2)) (q (w 0x45c263823304ae 0x19ec35d83e509a2 0xa7c266898d0d3e 0xf44266833f07ca) (w 0xcfc2178155054a 0x3cc1f282cd0496 0x1334077803309ce 0x55616483d10426))) (q (q (w 0x273416482d9065d 0x26341cb86bd0d3e 0xec4c5825b1292 0x10bc125833f02aa) (w 0xf9401982cb01e6 0x2b4c079c213099a 0x7c6165876082ab 0x78c11e82350805)) (q (w 0x1d3446882ad0556 0x1c6c40687970ae2 0xb1c47d83050a52 0x4cc34f81f1139a) (w 0x3e43ce812b024a 0x9fc17582cd0cf6 0x13443c683e50496 0xb4c42686bc824b)))) (q (q (q (w 0x215c46184210846 0xacc52f81b1067e 0xec18284370866 0x92c09287530792) (w 0x13440aa827f0f1a 0x3bc227803307ca 0xf6a092c213099a 0x278c04d8497062a)) (q (w 0x1cb426686b50d76 0xacc12282ab0aea 0x45c446824b07a2 0xd44466409b85d6) (w 0x6c4170879d0ea6 0x197c3c581d503ba 0x148c21d84330fd6 0x1e3404d89cd058e))) (q (q (w 0xb341f284d104fe 0x84c26680ef0066 0xf94278812501e6 0x24aa019c2c901e6) (w 0x1ffa03ec1dd00fa 0xc4a04dc23b016e 0x1b6c341803f0b2e 0x5f429940ef8df2)) (q (w 0x3ce0cf845d039e 0x1412092c4930e7d 0x147c13a80f90326 0x4ce19d83068257) (w 0x4ac07c827f1719 0x16ba095c1dd0a3e 0x11ca0aac47708fe 0x17c20f1c5d10bf2))))) (q (q (q (q (w 0x21e2109c0c509a6 0xa7e56c80670612 0xa961e488210799 0x6c4159c0190b81) (w 0x7ec1ff8b1285d7 0xb3c22c42ef844e 0x9ac26288790956 0x7ec17784ad085a)) (q (w 0x9ae029819d044a 0x14ca177c45d14e1 0x8942be8ac1044e 0xf94087813685e3) (w 0x20e04180670532 0x1fc14c83e50ab1 0x1fe0f5808302a2 0x1bbc33584690dc1))) (q (q (w 0x20c00c81ec8107 0x2b040c8807f0362 0x2ac17f8b0d0596 0x89c0fd82ff14d6) (w 0xbc4012801701aa 0x33416680b1044a 0x89457c81f90afa 0x18f425886e680ff)) (q (w 0x1112058c6ff0ce2 0x22ec3e682d1094e 0x1bac55e83688323 0x13dc041801b0322) (w 0xbc405881b10992 0x3541ff80cd00fe 0x91a00dc1fb0afa 0x10b4535407f9206)))) (q (q (q (w 0x15f401282270036 0xd9c1b884c28037 0x6a459740b195c6 0x14a414f880d0102) (w 0x6240a887f5027e 0x5c56080b50032 0x3e454e80ab0842 0x7e405883c704e6)) (q (w 0x33406a807f03f6 0x5e00d82250afa 0xf24425843309d9 0x11041e6407f878e) (w 0x91c274836704f2 0x21e203fc07f1616 0x20612384e50776 0x204279853d09e1))) (q (q (w 0x1fe03f826f04e6 0x7e40fd84f9002e 0x6c06a80cd044a 0x7ec59140178afa) (w 0x1fc27c4017802e 0x6c11281f9002e 0x15f406a81fb019a 0x5c29981b0802f)) (q (w 0x8942be8ac1044e 0xe7c4c580d8802f 0x13a41c8887c8037 0x9ac1e489210f9a) (w 0x1410c83ed00a6 0xc2a03fc0170226 0x131c260801b1466 0x86403f88050312)))))) (q (q (q (q (q (w 0x7e40fd811307da 0x3641128017000a 0x6c40fc8017000a 0x6c409c801680ff) (w 0x9ac0c481c88103 0x89c11281fb0156 0x226a055c017033a 0x9bc0ce81d309ee)) (q (w 0xcb2058c227002e 0x139c0588053008e 0xd3400d884b1466 0x6240f484c70982) (w 0x34400281f903f6 0x20400b822500fe 0x722023c1b10156 0x9bc02388a10b4e))) (q (q (w 0x89c0fc81fb0102 0x5c0ce807f01a2 0xfb406c40478362 0xe44490407f8002) (w 0x2ae3e880168103 0x1892058c1dd0da5 0xbfc18e88530102 0x130c260801b06ee)) (q (w 0x209a00dc0051466 0x2ac00d800500fe 0x89400b80470376 0xcd200bc1fb03f2) (w 0x174a00dc1430fde 0x5c1034047867e 0x2041118a868103 0x25340a7408183f6)))) (q (q (q (w 0xbe40f580170157 0x92400082b9056e 0xacc09cc297113e 0x64444f81b08323) (w 0x13dc0f381348323 0x4e40c8826d05d6 0x4e60cf85dc826b 0x6f20c8c50f0015)) (q (w 0x2bfa0cec135124e 0x6c404a807f148e 0x584493816b033a 0x4d411680b50456) (w 0xec424541358492 0x5ac12481f2833b 0x2d9c33a41bd83ce 0x105a0e4c6c30cb6))) (q (q (w 0x245a0f6c1bd026a 0x2352103c17d0472 0x91c44e848912c2 0xe4c250881d0542) (w 0x458f822f122e 0xadc14d8429037a 0x7b41268135040e 0x139c0a9811e8433)) (q (w 0xadc10c8a850252 0x4d40de81ed040e 0x5cc52b411f849a 0x1b841c4808305a6) (w 0x92c29383ed0f66 0x6430984f7027e 0x6f400081350362 0x54c05c8b2482a7))))) (q (q (q (q (w 0x194407f80010c72 0x1ae4309824907d2 0x4d40de81b10032 0x10840b9885e826b) (w 0x1b843fb808313f6 0x1c3430e83ed0ba6 0x6431c8249026a 0x6f40d886130002)) (q (w 0x54e1a18332826b 0x2a0f6c0bb0711 0x4d401c42198146 0x88e00b822e8073) (w 0x21d2112c24d163e 0x97a012c027004a 0x22a436340278892 0x19c2113c6650c66))) (q (q (w 0x129c54d424981de 0x88c115426b859a 0x9b63dc853e8447 0x9be16683590bd1) (w 0x21fa14fc1d50f15 0xe7c3b242b385b2 0x94411142eb85a2 0x1da40c842f182e2)) (q (w 0xbce05c88cc8323 0x1d0217ccb190001 0x116c52d42fd87da 0xc2e1f6864c8607) (w 0xb82189c0070a49 0xb341b942e183d2 0x13e139804e859b 0x73e0cf845d039d)))) (q (q (q (w 0x9ba18ac4af00ad 0x34c03c426f87da 0x82e2c2820a80f3 0x82a18cc93f070d) (w 0x108c1ab408f811e 0x2ac4335420b82c6 0xc7640781428637 0x19aa196c8370cc1)) (q (w 0x81a197c66512d2 0xaf4103c039049a 0xa8219bc039049a 0x10c448d433b9062) (w 0x101427c82ff0676 0xe412689170afe 0x8bc48b857f01ce 0xe41128337049a))) (q (q (w 0x64094824a81cf 0x2a3408f81b101ce 0x47c4ab8039049a 0x4a610380e78072) (w 0x39c094817d0445 0x1442073c039049a 0xa0427c822d087a 0x2a1c00581fd0462)) (q (w 0x934073813502e2 0x127c58f41298072 0x6437a80390252 0x255a00cc0e70362) (w 0x126200cc019037a 0x47e01c811f0e4e 0x640738697150d 0x47c01c824d0446)))))))) (q (q (q (q (q (q (q (w 0xa14206401981ce 0x7fc24840398e2a 0x5f448040e786c6 0x1c004806c823f) (w 0x1bcc39289ca8013 0x4d619686728253 0x1cf20dcc1b90d3d 0x26ec31941bd848a)) (q (w 0x6ac36842078d42 0x1992112c6c90d9a 0x7943084207840e 0x7a427b89f28463) (w 0xcde0f28816849b 0x5ac28c81850bad 0xd2e11f81aa8677 0x21020ffc1ff14f1))) (q (q (w 0x29041e6434d847a 0x137c3fe43558792 0x31433743638666 0x95c14e436b8d56) (w 0x1a7c26686ac86e7 0xb3c256806286eb 0x14040b343778596 0x92a0b3c5610442)) (q (w 0x109a1c8c2c91642 0xe7c1d183ff0612 0x6c21c9c3ed12e6 0x161c1648397850e) (w 0xf6e00c86cf0d7e 0xf6c4b988e100b5 0xe44356824b067e 0xe460328393139a)))) (q (q (q (w 0xcfc4b987f100b5 0x273455885b10fd2 0x2a240194393873e 0xe7a019c06507ca) (w 0x154163887908ae 0xc341e283c906e2 0x115c0d2887887b7 0xf841ed83e98612)) (q (w 0xf6c1c9824a87b7 0x6c21c9c06512ae 0x148c14543db895a 0xe4426686631316) (w 0xfbe1c9824b07da 0x9341b389ef0cbd 0xffc1bb82e7000e 0xc241f088bb00c6))) (q (q (w 0x92c1f782cb059e 0xe4c27b83ed0cc6 0xdde0328391099a 0x222402a895707d1) (w 0xc24032845710f2 0x840e881a48723 0x61453582e7000a 0xffc21684c702fe)) (q (w 0xe4427b83ed1176 0xb2c184845710f2 0x16a0e8c37700ca 0x27ec16982d9095a) (w 0x10bc263825b07a2 0x19443384a705a2 0x273416481d106ee 0x1f3c1e8405b87da))))) (q (q (q (q (w 0xfb44e682c90002 0xb6c0b342e78496 0x40c133810105b2 0xfd446788af0b7a) (w 0x133434186db018a 0x16e02d82e68203 0x130a0b3c47f070d 0xb44253826b06e6)) (q (w 0xcc0e8837700ca 0x1aca0e8c42f00b6 0x1fec0fb42db8f26 0x133416d41f78d9e) (w 0x92c1e7803303ee 0xb6e1a4833683ef 0x13cc4ab81f70361 0x15408a41f780ca))) (q (q (w 0xb9e21d89f90792 0x27e419bc3050639 0xb2403480b70016 0x73622e81cd05c2) (w 0x197c0e68a610361 0xb9c125806505b6 0xddc4c6837509e6 0x6140bf823303a2)) (q (w 0x194019837307a2 0x16c12d8257082a 0x12fc27281f6839b 0x95c11981d106ee) (w 0x19402d803306e6 0xddc0e884c7039a 0x7364f086b080b7 0x5600a8019001d)))) (q (q (q (w 0xeda0e8c2d700b5 0xe8c123825111da 0x16c25081d10756 0x74602d8a6d0f9a) (w 0x7de12b83e50539 0xbfc2bf41d183a2 0x16c3e681d1080a 0x92e05c837e83a3)) (q (w 0xb6e2d887b90712 0xb8637e84cb0d75 0xfe41fe840d0331 0x541d1832085cf) (w 0x16c1698735050a 0x49c16d801486e7 0x131c1d583a307e2 0x10bc1b983cf0932))) (q (q (w 0x14b40e442db83a2 0xf7c265892b0b7a 0x74424c82db079e 0x3e43a580148393) (w 0x1f640a085f1016a 0x14b402d8019039a 0xdfc24c892b0b7a 0x1acc03e85b286ef)) (q (w 0x1ad433d82e106ee 0x724170c37f0932 0x1b4a0e4c1d1079e 0x16f42bd856f04ae) (w 0x72411984cb1256 0xf3c1ef865b0932 0xdfa0e4c1d10996 0x8cc15582630282)))))) (q (q (q (q (q (w 0x24ac2de852d0af6 0x49c38b837e86ef 0x1b4c00c8259039a 0xf3c24c84cb06ee) (w 0x7260e881c905b6 0xb4c14283210029 0x7241e782e084b3 0xdbc00041c983a2)) (q (w 0x2d40628523039a 0x7461bf83ed002a 0xfb41e788c90029 0x7460e481d10932) (w 0x74414283fd0d29 0xfb400a84f70766 0x6720e8c05b0392 0x7240e884a107fa))) (q (q (w 0xfb400a860300b6 0x96c05e42db8392 0x198c19f89230c62 0x5416d83e10d72) (w 0x16c0e881c907da 0x81c3c98082817b 0x29b421c8a5d0362 0x8cc12b825103ee)) (q (w 0xff416b898b048e 0x6741f684f7079e 0x1e1c0f783e10942 0x20e02d81c90762) (w 0x49c0e8c33f1245 0x7de142849906fe 0xfb400a83b11146 0x81e0e4808300b6)))) (q (q (q (w 0x130421080391411 0x541e7820704b6 0x6741fc849907da 0xec402d88a30332) (w 0x1cd201cc0830392 0xb4c14283df0856 0x1ee445b83890cb6 0xfc42de85b10a5a)) (q (w 0x541e781270172 0x2f4265805b07da 0x20c0e4849906fe 0x173c2ca8332817b) (w 0x108434a833f05ce 0x2434142825b098e 0xecc1f6801509ee 0x16c04181c90932))) (q (q (w 0x159c0cc419d817a 0x6741d584b909c2 0x20c24c8039017a 0x16c0e483ed002a) (w 0x3141b781cc8073 0xdfc1f68015016a 0x248c09388af0002 0x12641f68015067e)) (q (w 0xfb400a828506fe 0x2f606287208107 0x16c0318b470105 0x18e1d383a90756) (w 0x66424c88ad0451 0xe418483c506a2 0x5419f805b168e 0x23bc0cc40838932))))) (q (q (q (q (w 0x140d2819d872a 0x6720d2c309002a 0x16c0d2800b00aa 0xd441e489f9002a) (w 0x20c01c8309078a 0x262c24c83a700c6 0x18e0e8837e80ab 0xe0c1d689f703ed)) (q (w 0xdfa041c05b00aa 0x66402a81270962 0x15602d8083153e 0x15400a884f05f9) (w 0x13e202ac03900b6 0x1d1c24c4083887a 0xdca0cec499067e 0x24c400a82850856))) (q (q (w 0x69602d803900aa 0x2004168819d833a 0x20e184805b0106 0x16443d9824b0715) (w 0x154498801512ea 0xb440d283510072 0xc2402d808306ba 0x108415441c9824e)) (q (w 0x104263822f0332 0xdfa020c05504a6 0x2d402081cd018a 0x16443d9885d0716) (w 0xb440d281c912ea 0x54041835106ba 0x16c01c80551262 0x2e41c440418612)))) (q (q (q (w 0x94c2e781270b52 0x9642108201081a 0x130c25f80990332 0xe041fc83fd091e) (w 0x67416888010946 0xc2402083bd06fe 0xe402a8931002a 0x18c00a404180b6)) (q (w 0x16c01c80551262 0x196a031c1270932 0x2a041c64b0996 0x20b44b5841f02f2) (w 0x27e412c845b07fa 0xb4c020819d8792 0x16c01c805500c6 0x13dc4868284834b))) (q (q (w 0x5403181a50393 0x16c01c80551262 0x24c40e4801480c7 0x67402d803900aa) (w 0x16c01c805505a6 0x314423419d8082 0x8ac0e641a586fe 0x219c3e981a5090e)) (q (w 0xf1407c835104b6 0x15449880150792 0x18c020805b0072 0xb9c0f041a5833a) (w 0x16443f4885d0bb6 0x131c210833f0666 0x10402a805b04b6 0x126403184f7033a))))))) (q (q (q (q (q (q (w 0x28c1e54041834a 0x6a42d040558402 0x4b400e8085008e 0xa741e5807f1462) (w 0x640fe8819045e 0x1e1c0e581b100aa 0xa841b884370872 0x6240c1818f075a)) (q (w 0x9fc22782ff097a 0x262c1f684f70246 0xe443388d508ae 0x18e02d80410942) (w 0xedc21b80550f0d 0x18c20288d504a2 0x15602d80410072 0xaac364833f0f91))) (q (q (w 0x1741c385ab0af6 0x944181805506a2 0x1014119817f04ae 0x235422b898b00c6) (w 0xfb400a812304fe 0x104250803910ce 0x24cc2d5405580b6 0x3e41a88387044e)) (q (w 0x18e1e483c500ba 0x1fe05280a30f0d 0x9441db843700c5 0x48c13f823304ae) (w 0xe7c00a898b00aa 0x128446a845710ce 0x18e020803900b6 0xbfc21b887b05a1)))) (q (q (q (w 0xe7c03184050542 0x15425088671316 0x16c02088d508ae 0xb641b540398072) (w 0x2cda020c387070a 0x1561f883f5067a 0x16e31582450ce5 0x18e16c80c509c5)) (q (w 0x29630a8aa70c41 0x2a2096c1df154d 0x5cc111418f82de 0x69605a8494833b) (w 0x72600383ed14cd 0x1e44015811b00ed 0xdf203bc3490a2e 0x6dc294411b87fa))) (q (q (w 0x1a820dbc1430682 0x251a0e6c63310da 0x1fa450441e18196 0x7f622d8a5683ef) (w 0x8061f6835f129d 0x8a2103c8e70789 0x4103c20706a2 0x255445c83050c66)) (q (w 0x22cc1a0861900d6 0x1c6c3d987970b62 0x19940a085270a52 0x80452c86cd0d8e) (w 0x89e00f802103fa 0xc1c125ca510451 0x1ecc11442598b1a 0x96419c87f10b22))))) (q (q (q (q (w 0x21d435989e70206 0x19f436282130d42 0xf3c0fb83348207 0xd441e683c7060a) (w 0x18641a088e083ef 0x27ec319800100d6 0x89c07c810303ee 0x1b1c332801d001a)) (q (w 0x7f41008a590d9a 0x76364801f0042 0x1a8200fc77313b5 0xdec36440218426) (w 0x29641b486c88207 0x8061c1840903ef 0x20bc52a816f00e5 0x804366845b07fa))) (q (q (w 0x1b22100c01d0706 0x124c36886850bb2 0x7c3ae848f0072 0x1cc00581e1124a) (w 0x216c1e38053079e 0xfb41af81030e96 0x7600e82010d8e 0xb4200fc2391529)) (q (w 0xfa029c9f7153e 0xfd4377407383b6 0x76e2dd86388207 0x8ba100c52f11d5) (w 0x73a10bc17b042e 0x1d5c41d422783ce 0x18e41ab86f28453 0x11743d742598d4e)))) (q (q (q (w 0xc142b1425b833e 0xa161e383cd079e 0x2dc02f8193018d 0xa14000863d029e) (w 0x1ab434c81df0de2 0x29c05186710032 0x6244e1405f8c46 0xae415e8719052e)) (q (w 0x26ec11f82330e0a 0x6435680010c7a 0xa16338805f03de 0xa5c14ec1630a05) (w 0x149c28482b90442 0x8fc0a182330e0a 0x6435680b71376 0x3c41808a128543))) (q (q (w 0xa8431e825501da 0x7bc34c805f050a 0x29c04f80a30ce2 0x534030405f8132) (w 0x884546829c80c3 0x1dfc293850903d6 0x26ec119823f0e0a 0x17c030863d016e)) (q (w 0x1ab434c809f0132 0x17e33881ef0032 0x148428280770a9d 0x8fc3de406183be) (w 0x81203bc0b7135a 0x154202fc01900be 0x1bfc56681df02c6 0x64356897315ca)))))) (q (q (q (q (q (w 0x1a643f180010c46 0x77c3ed802a8133 0x4841ec86ff02c6 0x6435682970e0e) (w 0x29e06286e68147 0x1bc40518ae100c1 0x1f8c32b86230ce2 0x17c34c80991556)) (q (w 0x2dc14586f080bf 0x18631e80190d5a 0xdb41a38345011d 0x15ac1f883f501be) (w 0x184338408f847e 0x64439405f80be 0xcc2ce865680c3 0x18431e80010d7e))) (q (q (w 0x17e378805f0ce2 0x18614d814b10e1 0x1b3c12288590d31 0x133a04cc63d00be) (w 0x136c0da80a38a0e 0x1dac44c82410fba 0x1a0c1f885bd0af6 0x17c36786990df2)) (q (w 0x1c1431e803904ba 0x137412440df8132 0x17c36781dd079e 0x6b405140ed8d32) (w 0x3b42f18a5f09b2 0x8cc120822302c2 0xe412e86f90d06 0x1a6402f86cf03ba)))) (q (q (q (w 0x216436740a3867e 0x201a076c69900be 0x58433886e70172 0x8cc051822307da) (w 0x1b3c34c81dd01da 0x247a051c03900be 0x37c05186ad0966 0x18f434c80990e0a)) (q (w 0x266378805f0d9e 0x1f41e783d901dd 0x1be436d8683067e 0x77404c80010de2) (w 0x28e34c805f0d9e 0x165c1e785cb0b45 0xcc087803f00fa 0x1b6c34180a30cae))) (q (q (w 0x26400086f10df2 0x1a6402f86cf03ba 0xc141e785cc80bf 0xf1204cc3cd078e) (w 0x1c6c18285b10e92 0x26407c81410b26 0x17e02f86708147 0x115206fc9f50d7d)) (q (w 0x10ec27940ed862e 0x3c649289da81df 0x8b2090c23f043d 0x97401c414b84a6) (w 0xfb405386ac835b 0x1bc2053c05f0b0e 0xcfc0464249955e 0x13dc52e805e850b))))) (q (q (q (q (w 0x99c4ed86be853b 0x1ab4284822103de 0x29c0a185870a4e 0x13dc02f81cb02c2) (w 0x1c12150c24901f2 0x1afc01c82630ab6 0x1c6c356819f0ae2 0x17c0e3814303e6)) (q (w 0xd3438241c78492 0x1afc01c826304ce 0x17c2c381cf0d5a 0x27fc36782a1038e) (w 0xa3a0e3c249028e 0x29c0e341f3818a 0x7cc1b786ac838f 0x11aa0f9c05f016a))) (q (q (w 0x1ab452e88a504ce 0x71c11981f3049e 0x188c12484f700be 0x17c0cf829c838f) (w 0x7ce12480ff0d7e 0x72c0f783d50285 0x1ab4062819f13b6 0x3e4126800b1016)) (q (w 0x1b9c27b805f0bf6 0x92407f86bf07da 0x188c0e3865703e6 0x29c2af872e838f) (w 0x1d637881c700ea 0x188a0e3c3410e5d 0x17c05381c703d2 0x1d603a81c78de2)))) (q (q (q (w 0x3e402f826301bd 0x80c35f40df84fe 0x157c03086ce83e7 0x99c0808657025e) (w 0x1b9c4fa86bf01fe 0x6ec2c383ed0d5a 0x1bc412480f900be 0x1dfc35640618c7a)) (q (w 0x1d403041018032 0x276a030c24901be 0x8ec420803903de 0x17c45086ad016e) (w 0x1d431e824901f2 0x23c10e40df838e 0x1cb428e87910d5a 0x15e42c380a70f4e))) (q (q (w 0x2cb412285710aea 0x1be436d80df0e0a 0x1d431e86f100be 0x7ca047c06104fe) (w 0x23c36782970536 0x194030c24900c2 0xa5459e8656811f 0x18438386f1011e)) (q (w 0x18f400c86ad016e 0x13541f8408f80ea 0x1c6c39685b1096a 0x40411987050a4e) (w 0x17c04782b715d2 0x71c03a863d0de2 0x192047c0610e0e 0x92407c805f13ea))))))))) (q (q (q (q (q (q (q (q (w 0x9142b440a780c2 0x9fc06f870513c6 0x1c1c04786cf014e 0x1bc403a863d00c2) (w 0x17e02f89570ce2 0x2c62030c1790b49 0x6140e540758a76 0x23e0cf817708be)) (q (w 0xd0c0a187ef0119 0x2d400580690c32 0x19940478a231582 0x67c0bb853303f2) (w 0x10540cf80750032 0x762034c0190d1a 0x5dc1818189031a 0x1a600c868d00d2))) (q (q (w 0x1b2203ac22902a5 0x17a046c6650516 0xedc02f408f83fa 0x37e50e805e814f) (w 0x4060f3829715d9 0x21c454a81eb1521 0x204c13b412f852e 0x2a540f5829710e2)) (q (w 0x1a9c096861c82f3 0x61602386930dde 0x5e407082731229 0x7c09788631342) (w 0x19ba00fc2970032 0x18ac33086730416 0x1bbc2118258825f 0xa2c0bcc6f311e6)))) (q (q (q (w 0x4040d8812f00ba 0x4be00c800f003e 0x1a9c02e828b0cc1 0x55433941c78032) (w 0x9dc07c88fb0c56 0x14b42b0821d03de 0x106c16983890b56 0x17c4d0893b0872)) (q (w 0x5fc0c6845b0606 0xa5c0f582b70466 0x7c007805d0032 0x2ac0e3812f0032) (w 0x7e14b8871003e 0xd600f81010069 0x11c0c285370149 0x3c22781b108b6))) (q (q (w 0x151c242844a814b 0x754052886309de 0x644d08275006a 0xae40a68a8d0202) (w 0x29600f829704aa 0x11c0c28a0f16f9 0x64c22d843510c6 0x640d8800f014a)) (q (w 0x53454681d50202 0x7c14b82550572 0x124402f401f806a 0x2964b6801e806b) (w 0xd441fc84810069 0x2ae3c3805e806b 0x4b2080c39f05b9 0x250402f412d8686))))) (q (q (q (q (w 0x5fe0e4805e825f 0x6940c6c33f115d 0x1b243638a59003a 0x206403481b107da) (w 0x1b1c33286c91652 0x13dc39b41a587da 0x7261af805e838f 0x17a0ecc48d00bd)) (q (w 0xff402f41f3891e 0x80e244805e83fb 0x17a102c4710409 0x129402f420b8942) (w 0x9261ad805e8453 0xd9a12ac35d00bd 0xd9402f425988e2 0x7ee0fd805e84e7))) (q (q (w 0x212a13ac85b00bd 0x11c41ff428f88e2 0xa6e238883e852b 0x17a14ec88b00bd) (w 0x1cd402f42a191aa 0xae6316805e8553 0x114215ec471058d 0x288402f42c788e2)) (q (w 0xb76238892c85b7 0x17a170c38d00bd 0x11c44bf42e7948a 0xc5e501805e85ff) (w 0x17a190c4711465 0x157402f40eb81d6 0xcf6580805e8673 0x17a1a2c5d700bd)))) (q (q (q (w 0x11c449d434794da 0xd364ad805e8693 0x17a1abca1700bd 0x246c02f405980b2) (w 0xd763a5805e86b7 0x17a1afc47110f1 0x20ac02f41238246 0xd9e5a2805e86cb)) (q (w 0x17a1b6c4711341 0x2fc02f416982d2 0xdc6451805e817f 0x13f2032c47100c9) (w 0x97c02f437388e2 0xa06140805e84bf 0x17a164c4710591 0xbf402f437786fa))) (q (q (w 0x8e611c805e85fb 0x2b8a1bdc87700bd 0xc0c02f437d88e2 0xe064dc805e8607) (w 0x17a01dc4710075 0x11c42b641918322 0x9e013805e871b 0xd52012c02500bd)) (q (w 0x11c41c8435588e2 0x1fe03f805e8723 0xca1bac47106e9 0x39c02f403388e2) (w 0x7fe0ff805e81cf 0x17a19dc33b00bd 0x14c02f411b8236 0x7600e805e80a7)))))) (q (q (q (q (q (w 0x17a16bc2d700bd 0x221c02f43938d2e 0x38623880e0872b 0x17a100c20100bd) (w 0x208c30c405f834a 0xe3c1808028834b 0x512014c599075e 0xcfc46143018f82)) (q (w 0xea626486b0871f 0x6c21d6c39f07c2 0x1a84342879301ea 0x8cc4df8884875f) (w 0x25cc35580af0846 0x1f341d283af052e 0x16d41f6857b0e5a 0x1abc1e783f10b7a))) (q (q (w 0x2be1d683a90d4e 0xa6e1d4829b10a9 0x41c1d043ad815e 0x1a9a1d7c4c90d62) (w 0xebc1fb80f50966 0x1ac21d6c3ad0d42 0xeb41cf84c9020e 0xb1e1f682c6875b)) (q (w 0x1a821d7c3a9073e 0x1aac353829b0e9e 0x6c41d786af1322 0xd7a057c0af075a) (w 0xb2c2a0429b8612 0x2be05783748597 0x67c55a87f10d55 0xeb60ea81dd0362)))) (q (q (q (w 0x7c350833f10a2 0x1fa4266880d0d3e 0x16f42d885b70af6 0xf3c057800f1562) (w 0x2bc00f8374875f 0x1e8c08c80f68763 0x185419f81e50576 0x44c030800a81ef)) (q (w 0x108c4fa8a070d56 0x20343d1846f04fe 0xeb40cf83f10b6e 0x1abc19f807d0362) (w 0x1a8c33c86a91316 0x3dc1f885b10fd2 0x1a84057800f06ea 0x18632483af0762))) (q (q (w 0xb3c18483e10579 0xe244b98a6e80fb 0x16c43dc806100ba 0x3c1d7807d07e2) (w 0x36a03ec661015e 0x2bc1ba810700c2 0xebc1f885bd0a5a 0x26bc31740618cc2)) (q (w 0x1f433080610002 0x3c1f885bd0a5a 0xea435383af015e 0x1f607c819680c3) (w 0x238a057c2f5144d 0x27c1ae40db867e 0xb6c07bc0df06ee 0x1a9c2b986608233))))) (q (q (q (q (w 0xe7416985c2832f 0xbf41828661032e 0xfb40e483c701f2 0xeec4ce835c832f) (w 0x1a9c1f885bd0a5a 0xaee3308197079e 0x198415d875904e9 0x1a9c1f885bd0a5a)) (q (w 0x1a9a0cbc197079e 0x60c15442bb86d2 0xb4c16c86ab011e 0x60e0cb800f0576) (w 0x22640da820d0525 0x16f42bd88f70ed6 0xaa655885b7101a 0x7c2e4830b0409))) (q (q (w 0x2ccc34482a90d42 0x133426486b107ca 0x45c33c86a906ea 0x1a2030c6a700c2) (w 0x259c2ad42a99032 0x1f140f142bb89ae 0x12da15ec4230ebe 0x2ec09042cf8f76)) (q (w 0x48624981f28177 0x3142b7871d116d 0xbd61f6895685b7 0xc2e36a80c5087d) (w 0xb20f9c86f03e5 0xafc528402d8872 0xafc41443698582 0x217422d86d9058a)))) (q (q (q (w 0xb0415f83350b22 0x199c02e801a858b 0xdde16082bf0002 0x1a3c1bb82c509f1) (w 0xb144b64215842a 0x199a10ac68f042a 0xafc1c242c58616 0x255c10a42c38586)) (q (w 0x1ecc162421587da 0x85416083350b22 0xc245124215857e 0xb0415f8880858b) (w 0x2d400d430b8cce 0x199c185835d06ef 0x6a185c2c1057e 0xafc00086350172))) (q (q (w 0xda4161401b8582 0x10fa161c30b0daa 0x1e92185c3ed06d2 0x1a8c26686b5033e) (w 0xc2c05a82c3042a 0xfb400d86d48587 0x2a00dc2c30cce 0xafc1bb42c3861e)) (q (w 0x6ca185c6670582 0x1a3c19a859703ba 0x1b1416082bf12ae 0x6c10a86a30032) (w 0xb8c161401b8616 0x25dc28d421582ea 0xb6420885cf0b2a 0xc4c15880150846))))))) (q (q (q (q (q (q (w 0x5d410a800b0072 0x102414a82e302c2 0xac4241851a82eb 0xafe17a80150072) (w 0xb6408688810cd5 0xcfc02386e100d6 0x113c18281d50412 0xbbc4b685330396)) (q (w 0x5d415f819f0272 0x102414a845d05c6 0x1bd400f86c8821b 0x18cc05b808c82eb) (w 0x2360d888190d42 0x8261bc83e709e9 0x11b215fc7290281 0x14a4406810d0b8e))) (q (q (w 0x72c22781d50282 0xa5422e819f0272 0xab402788c48273 0x8cc2b8822b045e) (w 0x7540a082bf0e36 0x6ec034819f0396 0x119a027c45d02ee 0x50420e85290842)) (q (w 0x13c524861f05a6 0x6ec266806902ee 0x1d6c28d422b88ba 0x187c0a083430e36) (w 0xb0410a81388583 0xb0a09cc22b052a 0xb8c10a81390b4a 0x12608680488273)))) (q (q (q (w 0x146a086c2950272 0x436086804f155e 0x4e60d1830d0831 0x6436980b10a91) (w 0x14a438d854d0ae2 0x35408681b10282 0x444089800b0cea 0x436264806501f2)) (q (w 0x91413e80170dad 0x344005838d0346 0x132400c86d301aa 0x19411982b5021a) (w 0x2c14a813881a3 0x344117817102e6 0x1941f68233056a 0x25a437a40d1821a))) (q (q (w 0x209c10783cf04fe 0x28e209cc0190da6 0x1e603c836101a6 0x2bc1ac860b0b35) (w 0x116c4c185ad02f6 0xbac2fe86d6815f 0x1c0c00c86d30612 0x4e403c800b015e)) (q (w 0x19426483ed01a2 0x8442ec40d3821a 0xbac15582930dae 0x16f42bd81b303ae) (w 0xf3c1f186f507e2 0x1b4c37e8687099a 0x2c06a81170032 0x34409c810d00f2))))) (q (q (q (q (w 0xd6426483ed00ca 0xd6416683c6822f 0xf3408b83c882f7 0x2c057817b01a6) (w 0x13241f6813900f2 0x1e6068810d00ca 0x222057ca7d00c9 0x6436980af0326)) (q (w 0x43406880790992 0x1c2c33b83c880f3 0x35452e8780815f 0x1d44057830d0016) (w 0x1e40d8845d033e 0x1e603283ed021a 0x132418289fd0de9 0x2bc22c835e815f))) (q (q (w 0x3e455786f481a3 0x132419383c90cea 0x3441f680af06be 0x1c0c34e854281a3) (w 0x1ac437a896d08b6 0x67c0d8819300f2 0x19606880650992 0x1e61e489f90229)) (q (w 0x29d2068c4570535 0x13dc3f040d389ee 0x4560fe8180821b 0x45e05a822f00b9) (w 0x9440b988bf0839 0x76209cc42d09ee 0x5840fe83031036 0x1cb410e821f03de)))) (q (q (q (w 0x14c16f41738a12 0xe720bdc3ed05a2 0xfb417281818392 0x5ec124839883b3) (w 0x37a029c3ed00a6 0xc7c02c835d0432 0x7f422d81d900a6 0x7f40b7841e80a7)) (q (w 0x210c1a9810305a6 0x14a43cb84f7008e 0x18740a0871b0b62 0x1ae432880ff0a36) (w 0x41f680150cd6 0x1fc440488b280b3 0xfb400a897d01bf 0x23843374103808e))) (q (q (w 0x11c1f680150206 0x40c0fe818e8207 0x5ee02c800107da 0x63e000824f06e5) (w 0x1a206fc0df0591 0xb4c1ba87f30216 0x203430f81530be2 0xfd42de85b70a5a)) (q (w 0x11c06f82c90376 0x41f6897d002a 0x1660bd804700b2 0x148a034c3bf0c85) (w 0x19aa06fc14316ce 0x91444b410b9106 0x48425a41538d92 0x1dc11f81ef03ea)))))) (q (q (q (q (q (w 0xd440a980190d4e 0x1c6c46686b70ae2 0x19440a186f301fe 0x2e401c83f50d72) (w 0x11c1f680150216 0x198c19281028217 0x14b403480df0cd6 0xfb402c80150b7a)) (q (w 0x42c441863880d3 0x233a034c05900d2 0x183c07f80b9008e 0x187430686170c22) (w 0xfb400a805900d2 0xe9c1f687de80b3 0xb9404740698196 0x5fa011c1d90046))) (q (q (w 0x1f8c02c408f813a 0x37e13f855a813b 0xa013c02709f1 0x6c28040038036) (w 0x42e00d85548207 0x2bc2090c01b09f5 0x6c39941538036 0xfe00d803e82f7)) (q (w 0x152008c01b0021 0x6c03940558036 0x1ce087837a8037 0xe520ecc3cf0fb1) (w 0x6415441f587da 0x8661f6883c841f 0xcba05fc3ed017d 0xa44321422b826a)))) (q (q (q (w 0x1852117c6650cea 0x1902015c6a70056 0x2040b242498f9e 0x94c3b1880b0016) (w 0x6b436140818002 0xa2c37a40818102 0x1bac33a86b1018a 0x73e0f481ce835b)) (q (w 0x17520d6c3ed0359 0xfb40d680810272 0x1bac00082488103 0x92437542538dea) (w 0x2b1c56180928493 0x12dc10885e70842 0x1bf439f82ab055e 0x6436987090d0e))) (q (q (w 0x14e413186c28127 0x9fc05a8925119e 0x5dc3f68a2305f2 0x1cb404982330ec6) (w 0x15ec2d887b90b6a 0x1bac19f8ab10b7a 0x6436982530492 0xfb433a86f50102)) (q (w 0x20406d87028103 0xfb43758ab10b62 0x25bc2fc40818dea 0x20604081ac8127) (w 0x46206dc1c9078d 0x7ec09540e781ce 0x5de36180190da6 0x6c40d6c19f0a75))))) (q (q (q (q (w 0x5de33a86c302ee 0x1ca108c08109f1 0x58405a82a3148e 0x7ec0bb8345045a) (w 0x92612e81b10032 0x7ec19e81910459 0x64412e81768323 0x59400542498492)) (q (w 0xcf4116819f0e86 0x9740bb824903f6 0x3140db41778cea 0x94e37586750493) (w 0x6c0d8845d0421 0x1bf433a87f10b2e 0x1b4c37583410d0e 0x6e12986b10032))) (q (q (w 0x84611e84790969 0xd5a090c12109fd 0xcfc051425383fa 0x6860d08b708523) (w 0x2d4149c27f0f15 0x394128819c8537 0x606169818081cb 0x6761f6888f05a1)) (q (w 0x1072065c0cb02fd 0xc1a0bec17d0312 0x35a001c0030b16 0x37c278417f81ce) (w 0x1cfc2de84930af6 0x34c59840df87ea 0x13240404189820e 0x8840f780348553)))) (q (q (q (w 0x50a01ac1631416 0xfb433481d90bbe 0xb413c41d9848a 0x176413f849309de) (w 0x9141e783b513c6 0xad642c81b0805b 0x2d400a895f01a6 0x1b1c375824503b2)) (q (w 0x7661f686e90032 0x764160c1ab0dc9 0x1b8436382450992 0x76600c83ed0dd2) (w 0x1bcc161c7cf0ce5 0x176413685b0859b 0xcfc39f426d87e2 0x9b41e7831908ea))) (q (q (w 0x9b612284c90102 0x1cb43d9853f0969 0x9b44d7866a85bf 0x9b612282df0a4e) (w 0x1eda166c20f059a 0x19cc38089af05b2 0x29640e842df84da 0xb7c0e8c6c90cca)) (q (w 0xb3600c83ed059a 0x6c419f81250889 0x19cc4af802d01a6 0xb600c866500b6) (w 0x19cc01684830cdd 0x2d405c85230cd6 0x13242668081059a 0x872016c3ed03b2)))))))) (q (q (q (q (q (q (w 0x34e28487b302ce 0x26bc00f85270d0a 0x3c33986c10d5e 0x118a092c4cd00ba) (w 0xdd41648155047e 0x1b240e6866482ab 0x55400f826d02cf 0x1742648081024a)) (q (w 0xb61f6802d001e 0x5f205fc005017d 0xd441a6412585a6 0x17e445884b50926) (w 0x9140fd872b0b56 0xfb416186e882ab 0x7f4422831682fb 0xfb400a839303f6))) (q (q (w 0x1b1c122802d0582 0x7360be83ed0032 0xdc424980e30969 0x2e412282f306a2) (w 0x732071c20f1326 0x6f433741d98f9e 0x73407181d9067e 0xfb40e8802d02fa)) (q (w 0x5f40e680e30032 0x1df44f140e3805a 0xb420bec2450ad2 0x22ec114800b0c02) (w 0x7f405f83710502 0xf9432841cd89ee 0xe2409e893f01fe 0x3fe33583ed0dc2)))) (q (q (q (w 0x3fc16c81cd0ddd 0x1ae424c82f306a2 0xb433580b902aa 0x1bcc12283ed0dc2) (w 0x38e00c80e30d92 0x63207fc05d0515 0x1f3c4c9813d8bea 0xfb402e800f005a)) (q (w 0x12c4355415581c6 0x7b420586ee839b 0x1ecc0b984b70176 0x2ee11f872d0a12) (w 0x2ec29381430cd5 0x1740aa86a70de6 0xfb4071800f005a 0x2ee1308638805b))) (q (q (w 0x2ea071c1ad0569 0x8441c340bb805a 0x55639685090f66 0xa542be8a970899) (w 0x8b44af817103f2 0x17405a84f7022e 0x38c31c411787da 0x1a2c08b82330c66)) (q (w 0x2a071c02d0176 0x7f405f8281042e 0x159c31d40bf89ee 0x18dc07180bf02e7) (w 0x17405a802d0c72 0x18aa05dc3ed0176 0x2ec31c801901fe 0x1b82016c02d07da))))) (q (q (q (q (w 0x45a05dc3ed0516 0xb405d80bf84a2 0x2ee1f68015001e 0x2ea071c0390059) (w 0x12c437740ff8f9e 0x2ec01680ff01ca 0x34c29340ff8552 0x5d435389af0476)) (q (w 0x38c1f684d10f9e 0xaa405d80b901fe 0x67c51b81b08173 0x58406c8aff0326) (w 0x9441788223045a 0x3c00a81fb005a 0x2d412f40bb87da 0xfb400780150176))) (q (q (w 0x7742f140bb8172 0x23406c8aff0326 0x6c412f827f02c2 0xcec17881910446) (w 0xb41f682510072 0x10b408a408d8172 0x2ea069c3ed09ee 0xb6405e40e38f9e)) (q (w 0x38c35380bd8dde 0x2ec04680b901a6 0x5ac111408d805a 0x216416983da8173) (w 0x198411d833f0c0a 0x19a4016866b0272 0x2ee046866507da 0xcfc45780bf00b9)))) (q (q (q (w 0x19ac33485f50072 0xfb405d808d005a 0x6c41238444817f 0x82c11c88a104a2) (w 0x3fe335802d07da 0x1fd43fc80b50319 0x17d4335802d01fe 0x23433283ed0cd2)) (q (w 0x181205fc0bb017e 0x198433585f5067e 0x2341f680bf001e 0x7c01c408d8176) (w 0x23415483ed005a 0x20205dc02d01a6 0x4f205fc4c9003e 0xfb402e800f01c6))) (q (q (w 0x38e04680bb0032 0x2f635380bd0cd5 0x6400780bb01c6 0x1ea046c3ed011a) (w 0x2ac41c685bd01ca 0x18ac1f68639005a 0xfb431b8173011a 0xb203dc08d0c72)) (q (w 0x2bfa05dc07b01a6 0x1fe40d881611502 0x2e417883450016 0x94401c839303f6) (w 0x1ec046862b005a 0xb402e8720805b 0x18ac05d863b05b2 0xb604683ed0c6e)))))) (q (q (q (q (w 0x2d455281d50525 0x1e940e380f9136e 0x67c107804f035a 0x3d2027c02d0002) (w 0x17c438d85710a56 0x54027866880f7 0x63a046c3ed001e 0xa12027c02d009e)) (q (w 0xdd40cf8ad70fd2 0x15d205cc28b018a 0x1ae407a80c502aa 0x1bcc364852b0d4e) (w 0xb4000804f0172 0x22ba027c08d099a 0x71c19f80b5024a 0x1dbc01684f706de))) (q (q (w 0x3d205cc4cd0376 0xb2405c81350966 0x23402786650cd6 0x2522027c02d0002) (w 0x132404081071316 0xb4000804f0072 0x233c03e821a809f 0xb4082836e80fb)) (q (w 0xb41278b388103 0xfb4040800e811b 0x2360b5808c8103 0xdbc3d8806d0a65) (w 0x13dc046819f042a 0x185a046c2e3005a 0x2e635e869f0492 0xf04079800905fd)))) (q (q (q (w 0x2e4004c19f05de 0xb8c040808d052a 0x13340168001052a 0x2340044081809e) (w 0x133401680010d72 0x260278081052a 0xdbc1e085a501e1 0xb8c01682ef042a)) (q (w 0xa5401680010092 0x1af424186c08103 0x2343aa82ee811b 0x3c14a802d0002) (w 0xfb402780090102 0x1ae403d86a6811b 0x204007808d0d92 0x13c016800107da))) (q (q (w 0x1852004c4cd0012 0xe4004407b8ece 0x262c22981888103 0x2040cf825b063e) (w 0xb400084f70012 0xb24004c04f052a 0x19a42fa838e8103 0x20417783050cd6)) (w 0xb400083ed0012 0x4c04f052a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,2804242887868810346502),(4,14966849651),(7,14362787926),(8,15238852603523117629471),(9,123624471534807940591976482),(10,14362820694),(11,1121499123834839191),(12,1581239),(13,9298122851646505230353),(14,105562713768000),(15,139102583791803),(16,58035154348203282918801439),(17,127008022519922),(18,896319142465953906),(19,999901933895573618),(20,41210571101595367365678629146781139079),(21,1585367134056972342),(22,1826968),(25,122058274218099),(26,886458763679773548573985464342),(28,2039994),(29,1121512319182119027),(30,213864340357195),(31,130869909614858717284810783),(32,1540357528612429906),(35,1179729),(36,1035930181158953075),(37,1693419987324641335),(38,13624279181),(40,999920077314154653),(41,127008022642802),(42,1837662170403078241),(43,9150621010532305518689),(44,122608030023824),(45,1116976274834137118),(46,117659959230487),(47,122608432332864),(48,119309226369078),(49,31435871731103500308176927),(50,16913195123),(52,136903627317395),(55,11678122127),(56,139103389196475),(57,842273747042017394),(58,57179302658065),(59,4464359791307088150553),(60,8191345271708220358794),(61,100952021201239344065208374),(62,66498373000307381247402006),(63,1139547605325471858),(65,138550948626460),(67,76473745668169972097417368),(68,35737886384170),(71,1035946122198278258),(73,207263780757535),(74,106115557187614),(75,3800277004654618165270),(76,999914576332726352),(77,292764215570325529),(78,1004408832259227801),(81,999914572507381791),(82,139104194404539),(83,1139547610090487922),(84,8523413698179507806374),(85,1139547609016713330),(87,16913096819),(88,1135012667535532079),(89,534854175943384603354314457224),(94,126456051794007),(95,1004420377601335411),(99,216198623455862806),(101,1035946122064060530),(104,139101979623539),(109,999920077984972914),(110,102816619348115),(111,626464155263030182689959772215),(112,116010692010099),(115,1017931725500735602),(116,3539041),(117,118761685311602),(118,37480722248666069546139682),(119,1139531665628430507),(123,124259243548786),(128,1139547609352470712),(129,1823976541990764550),(133,1747451636638908488),(134,1004405533053411494),(140,1017931725769457778),(141,127003996086386),(143,12282372246),(144,30225064149926471671037958),(145,1139547609687883890),(147,138550948593688),(148,113648177664769181986226272),(149,842270991215616031),(150,463918594066341905),(151,842266599142613106),(152,8191345276106266869906),(153,181424855015434),(154,1116998272918429726),(158,1035881246447878166),(164,138552827338838),(165,1121496924475826326),(169,15089589791726120427526),(173,544992185599787056),(174,23757471843),(175,1819509228529090594),(178,102816284008587),(179,105565331324992),(180,1099002566376079474),(187,1135009922716500082),(188,74961887138119616733831215),(189,14351814606019314769930),(190,563016480384884761),(191,68312241727916948677771378),(192,999917324843499591),(193,12214747190),(194,8486322024705751253079),(195,869298094524825752),(198,53332152991766),(200,846779546632380530),(202,2398346976348290105366),(203,118209714733110),(204,138553901662310),(205,1116971879337689118),(206,968390482211733654),(208,130857722830987),(210,9150449851753615007760),(212,105562780344367),(213,66527366488120),(215,118209782145162),(216,1425454),(217,15975704609032015052847),(219,3800466176178858934289),(220,9150449853955188408377),(222,4464575989931013840921),(223,1360122824748253222),(228,14430134386),(230,8486321976870955114521),(231,102816082436238),(237,5608355190593907335215),(240,118207768879242),(241,130568453148416927244681254),(246,1540278906014588953),(248,999917328266371207),(249,9150580471538992431218),(250,118761685434482),(251,126458200064064),(253,102816619585650),(254,15504007282),(255,134152969150578),(256,623996741539576004203577925746),(257,124808731189362),(258,100067571810419),(259,106398090698943959571112023),(260,9335115470120399896733),(261,139104933027954),(265,391858252256043039),(268,118211057508499),(274,1117019164310503480),(275,106115422871694),(277,9150449851750125371422),(279,11807051219843796033566),(280,79169199677470),(284,139104932470898),(291,9187577548526832779416),(293,463918595878502470),(294,122607291736199),(297,8523341620242357043314),(298,14295916658),(300,963886882650996851),(303,102816619348082),(309,139104932765884),(311,139102651064474),(312,1139532765072941213),(313,14161174642),(314,118211057238130),(321,105565599457344),(323,35738087710751),(325,6509813782),(327,1103499570611110003),(328,122059884339231),(330,15436898419),(333,851263347063390239),(334,1017935575871864946),(335,797172872199266326),(336,1139547610761887858),(338,9298158924430633566362),(344,136351925076083),(345,8191345217275750178847),(348,1139547609486778482),(349,37783396501997488311902263),(350,2454456319382793896898171861549094),(351,292764765326139418),(354,8781668105313957822602),(355,1139528916983570547),(356,12483190814),(357,136354006147224),(359,188574365188152),(362,1139516821147484313),(363,139104932790386),(365,26296534919090934823247901),(366,6863013045421294633075),(368,1121530462801936498),(369,15168037003),(371,9335052412577918435442),(372,128108541304966),(373,75263823593769874975285383),(374,1950137806643052570),(376,136901748514951),(379,35737886384166),(382,120960709116018),(383,6899902032168378056819),(384,2029367048982220718102),(393,126458267099283),(394,8486502173637977514081),(397,2883614),(398,53331280257046),(400,134705007009907),(405,9298023790046486437952),(406,864791192133902366),(411,111606940033046),(412,134155586953330),(414,842274297670066290),(418,842274297670320242),(419,1139547610761625714),(420,1139547061005811827),(421,544992186270670873),(423,1657391190574424112),(426,8191318250108308570227),(427,8338874179505261527154),(429,1139547610761724018),(430,118207835979890),(431,129755929460851),(433,544992185129943078),(434,1139547610426032242),(435,999920076105867378),(437,1035927976699158551),(438,846779546498056307),(439,100617059246230),(442,102266796138550),(445,842273747041992818),(446,138554908500083),(447,16912957470),(448,846779546565034098),(454,138548666589208),(456,122059549524083),(457,102816619257970),(459,95661874176031),(463,136903762043084),(464,119311441690777),(476,1139540462258323611),(495,14832697501),(501,968375087236694151),(509,7084297404314104045593),(512,1139547057717338269),(521,252231818252902422),(530,1139516821147631786),(546,9335151500558900666415),(553,139104932790485),(560,1139544861982597307),(562,1116998270905163831),(573,111605128093722),(577,544998783743434839),(588,16912957536),(589,122060556353741),(590,96768768483467),(600,56630687555609),(601,2629729),(615,224308694499386),(639,1747451634491162658),(642,216198623455862810),(643,1842027226665943074),(644,3449143),(646,3514655),(653,12483190880),(661,1116998272918749241),(662,3547423),(664,217711624732730),(666,219910647988282),(674,3252579),(678,3481903),(680,468418344933253158),(683,8006855301971831169081),(685,1441218405574606903),(691,6913007703),(692,563016480116449336),(693,1693419988129865753),(695,1441187618846343197),(701,3547457),(702,842273747645841542),(704,3285347),(705,69518842685763405895426071),(714,3514703),(721,22415155274),(729,1818670),(732,869297544366366874),(735,27649646609),(737,40686628102170),(748,544999333096554552),(753,2398346971951317467174),(757,1585335794821365789),(758,52593586247901002751795222),(760,157236001693727),(761,788210208870621318),(762,126449676247070),(767,29058392086),(771,3800277003555106447382),(802,16912375838),(803,43985162985498),(827,16913375453),(834,1116998272919207993),(842,1135037963149484234),(845,69520318997255801788555286),(875,138555109081203),(878,1035907085977919535),(879,824242854582960266),(886,12323424959116941590551),(893,999917878961627271),(903,8191264180520675368982),(904,16911917086),(905,14832836817),(906,3383655),(907,436899745081057305),(909,3383583),(912,47833453682710),(913,9150620988537844391975),(914,136354877743200),(918,3449209),(920,1117012018828288152),(924,3383599),(925,1139516821147566234),(930,23689682966),(937,1139532765609566362),(943,11142297321521979711530),(949,175926222979119),(950,157783073046566),(952,8191322754810400415879),(955,120960373448843),(956,292764764185214993),(959,157233854013465),(964,21542199318),(965,292766964349394966),(968,3514721),(970,252231818252902425),(971,3481935),(972,1589895470011703334),(973,3800281511003024515097),(979,3383607),(982,2398324453952576495638),(985,3449175),(986,8486466144289054720050),(988,3383639),(991,18438295717155610424459286),(994,3547439),(998,16980353224),(1002,1139516821147631770),(1004,53332488216598),(1006,486442092244508719),(1009,12953264273),(1011,292766964349526054),(1012,3383631),(1013,292766963208470545),(1016,183625354764368),(1022,1612355193964904486),(1023,292764765326139414),(1027,216198623187427350),(1028,1035930179346415643),(1032,118761685926038),(1039,292766964349526058),(1042,183625354846295),(1043,122060556165259),(1044,13208332681418425950255),(1050,8781492448984833540251),(1052,1139532765609935048),(1060,999920077649698963),(1068,53330676482095),(1070,3449191),(1072,7084369463005371957271),(1075,16712106200),(1076,75264635318068610969821394),(1077,122059885076619),(1078,53330005188633),(1080,12953551008),(1086,136905573990601),(1092,139103120760986),(1095,999917328870744214),(1096,8154384215269987958920),(1097,391858249638559766),(1098,76472749435901402505855007),(1100,175926223011887),(1101,122059885224090),(1106,252231819058208790),(1107,1441220604597829661),(1109,1071983720075436198),(1113,53331682910234),(1131,23623114825),(1135,12282175623),(1136,56631359103056),(1139,23624130657),(1141,999917878962176135),(1145,1035927976296177703),(1149,1288077325875011610),(1164,130857387704518),(1167,1441187618577834009),(1170,98416425255046),(1173,23623114844),(1179,1139532765811146906),(1182,824256600088977543),(1191,999917328870269063),(1194,183625354764362),(1195,1818799),(1196,118761685827734),(1206,1949911),(1220,102265051635847),(1221,136903761952921),(1222,136904768684215),(1225,15503081502),(1228,1139540462862344349),(1239,157236001497113),(1241,515041091276016255618669183112),(1242,53328394534934),(1250,57181114859568),(1261,102816284008602),(1270,139100771664029),(1285,13208332681419566800943),(1289,999918428382363802),(1292,8486502191235264069766),(1302,1040449725651321031),(1303,837748699420827695),(1307,211692274780987414),(1311,166030618255402),(1322,8781690634858845749382),(1324,1035945574924869696),(1327,486442090432528431),(1337,999910180568653971),(1341,67103352950441142543122578),(1350,1139516821147680944),(1355,13624295558),(1363,3800421136335905357871),(1364,15503966383),(1365,1121502422637977753),(1368,2883681),(1369,119311374590104),(1374,1135033558256771143),(1378,663582),(1379,1135043460975263849),(1386,819740354534367366),(1387,3375201),(1397,1693419988130259000),(1401,999920077112828061),(1409,118211594469526),(1412,100615582793866),(1424,53332152868895),(1439,188023401275414),(1447,106114617417881),(1455,292764765259030550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569561 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13e0ac81570389 0x24040c09d0059 0xb40008009169e 0x261f68009017e) (w 0x1a9c29582db0ca1 0x2761f284ec811b 0x241f681fd0151 0x2a6016800102de)) (q (w 0x40f4849d0015 0x8c40cd40b9805a 0x1f6023807d0cde 0x2ee30c81b70d99) (w 0x191a03ec07d0cca 0x187416c87eb04c6 0x1b2435c866b0dde 0x16402383e500fa))) (q (q (w 0x2d40648a970172 0xb4000836f11be 0x2fe05483ed002a 0x68424c867700f9) (w 0x3240058a970172 0x2fc1b788df016a 0x54016800109ee 0x60a05cc0a907da)) (q (w 0x7940d240bf818a 0x1e2405d82ad0556 0x134056813b04fe 0x2fc03e83c1152e) (w 0xfb400a8009005a 0x13602c80b90152 0x19cc330813501bd 0xa7c00e40bb8cca)))) (q (q (q (w 0x13cc0e981cb04fe 0xef41ab84370886 0x13403e800702da 0x427b80bb017e) (w 0x2a41f68015005a 0x2402c83e50172 0x2fc3bc401d808e 0x1b24335852b0c3a)) (q (w 0xfb400a8009003a 0x1ee4020401d8172 0x4fc59f8808809b 0xfb400a8009017e) (w 0x16c43dc85bd0a5a 0x19bc211804a80b3 0x1cb402c86730cc2 0x2402f8ab10b6a))) (q (q (w 0x19aa02cc0a90172 0x17c02c86b9011a 0x2e41f680150012 0x139c21b816880b3) (w 0x2fc19b405f8012 0xfb400a833f0176 0x2c08482730796 0x93400481e9093a)) (q (w 0xf940168001003a 0xcd203ec0590172 0x1bbc2f782d90fd2 0x274249807d0252) (w 0x4dc1e5830500be 0xf940a38109015a 0x1274005827300b2 0x400e81e9049a))))) (q (q (q (q (w 0x2a41f68015005a 0x66200ec0090172 0x542ff85ab167e 0x5400480bf07da) (w 0x7405c80a907da 0xd6a00ec01d06fe 0x1661d5898b08ae 0x97a00ec0390039)) (q (w 0x59449e800b0192 0xb4000800903f6 0x73c03585f280bf 0x18543f485be80d7) (w 0x444097407b80f6 0x4004819f00d6 0x3c355807b005a 0x2a400e805f07da))) (q (q (w 0x7402f800f1642 0x159c337406b87da 0x1ac1f6805f001e 0x2a405e801d0152) (w 0xfb400e805f001e 0xb202fc081003b 0x2035c01d0fc6 0x17c00e802d169e)) (q (w 0x80c33b877680bf 0x276c03682e30342 0x79c086883502da 0x2427b819f044e) (w 0x400e83ed003e 0x602f806b005a 0x141c02a400992ae 0x6c2016c241003b)))) (q (q (q (w 0x5ec3a2405f8012 0x22cc08e80fd1256 0x156c146828909fe 0x1b600084f880d7) (w 0x46c129407b88b6 0x40fe829d04aa 0x2060ee803e80fb 0x50a046c0011551)) (q (w 0xd7400a409d8182 0x2b60ab81be8153 0x7742a8816105b9 0xc540d88007019a) (w 0x6f431884230092 0x12600086bd067e 0x12cc024806b0d3d 0xac419f80330c96))) (q (q (w 0x403d867b0d76 0x189a024c51b099a 0x6d4076401b8036 0x90c153834f08de) (w 0x124141406b8846 0x406a83148093 0xc1418e86b88173 0x3e41ae8275016a)) (q (w 0x192c0a984ce8177 0x418a800d0cf6 0xd44182824a801b 0x341f287530792) (w 0x2ec00a82d901f2 0x1ae400086c30d7a 0x3603d80490d82 0x1a7c21180930095)))))) (q (q (q (q (q (w 0x1af405d8015001a 0x36024807b0d82 0xe5a025c0b906b9 0xa1c2d940938012) (w 0x2a2006c001001a 0x652054c0b5018a 0x8240ce40bb8f7e 0x9fc0988309086e)) (q (w 0x23c2ad87cd1072 0x4641ae81f5111e 0x23e00081c9032e 0x225205ec0b90d71) (w 0x223c1ce87cd05a6 0x40e486c1017a 0x3060008290817b 0xc5425888df0c61))) (q (q (w 0x1b0435c80010d7a 0x1ec04980bd002a 0x11ec17e40938092 0x223c1ce83df05a6) (w 0xc5402580b91312 0x12e37a80010392 0xc1437a8001040d 0x12c00a82d90b86)) (q (w 0x149c38d87b30b62 0x24c38487030282 0x12e006804900f6 0x1ae2049c0c10de5) (w 0x23c05a80bb0182 0x1c6c2b88093047a 0x23e0cb81c90282 0x1ae4353852b0175)))) (q (q (q (w 0x4fc38d85b11562 0x1ec0478015017e 0x23e024804b001a 0x20c2de857b0add) (w 0xbf41e783e307e2 0x7d41d086f50612 0x31405b80150c82 0x1ac411e80bb016a)) (q (w 0x12c04786c30e12 0x49a006c049001a 0x126418a817d11be 0x12e00084d10d82) (w 0xcd418880450005 0x12c00640038fe2 0x30c001404580f6 0x3426580448007))) (q (q (w 0x15a415d85d8808b 0x1a7c00686c10d72 0x3426580450372 0x1240e480c0801b) (w 0x1b3419f88e1002a 0x3600686c900f6 0x16f429686ed0285 0x11600085b10fd2)) (q (w 0x21a2024c6950791 0x40e4820b0572 0x3601c800c8097 0x28b2041c0010935) (w 0xe841cc839b06b2 0x5426686310722 0x405a80c5016e 0x42c01e8078811f))))) (q (q (q (q (w 0xf3c1eb83d3060a 0x235c19f83f30662 0x14a438d87970b62 0x1aec019864b0286) (w 0x428d808f099a 0x3140298014807b 0x88203cc03d016a 0xb12047c1c504ca)) (q (w 0x22ac52a82d1000a 0x1f408c808f02c2 0x6c400c845b03fa 0x1f455886b880fb) (w 0x1c6c284854d0b62 0x2340a185270a52 0xdd401ec079007a 0x6401e81830032))) (q (q (w 0x1260008048807b 0xc040a282650ed9 0x1f61f2899880f3 0xa2c046c0f90151) (w 0x25c377408f899a 0x99c134808d011e 0x1f4320408d899a 0xbf404184370742)) (q (w 0x286203ec1c907be 0x7d4447807d1312 0x6405481190392 0x5405a80b7007a) (w 0x132c2668001018a 0x26d4479807880fb 0x6c400c808d00fa 0xa2a03cc03d0012)))) (q (q (q (w 0x1a9c0cb8015017e 0x1e600c84cd00f2 0xb440a680370165 0xe841b08359145e) (w 0xcfc1c880c10aa2 0x1b0421186b90066 0x240d881630072 0x5405a803d0d7a)) (q (w 0x1a7c05b8631018a 0xce00080790032 0xcc19f818106c5 0x1ae405a80c5002a) (w 0x6c40b180390d82 0x1af400c869f0012 0xa2c000803d00f2 0xb24004c0790d72))) (q (q (w 0x2ac43cc81188067 0xdc4708014806f 0xde01c8672802b 0x19bc00c84230029) (w 0xdc004833f1326 0x244c9866f02c6 0x70a00ac0090cd6 0x183c32a81df02c6)) (q (w 0x255c00a81b0806f 0xf2200ac0010066 0x41e640338002 0xf600087708073) (w 0x222203cc0011135 0x4475407d8002 0x23e0008826811b 0xb9a04bc0011091))))))) (q (q (q (q (q (q (w 0x450940a98002 0x2ee00088388167 0x29ea05ec001126d 0x450c40bf8002) (w 0x336000886a8193 0x29ca069c001129d 0x41b340df8002 0x396000831481c7)) (q (w 0x1bea076c0010e1d 0x40f840f18002 0x3d60008af281e7 0xa9202bc00100ad) (w 0x415940ff8002 0x41e00082ea820b 0x262084c00106a9 0x410040998002))) (q (q (w 0x28e00080a28217 0x142014c0010051 0x413840518002 0x9e0008026821b) (w 0x1ba000c00101b5 0x6ec2f6406f8376 0x4560dd818481b7 0x2400c80150cc1)) (q (w 0x19cc0d5866a8013 0x2c0a00ac1350cde 0x87c41482d3016a 0x45e0b187a70e2a) (w 0x78a08cc2cf03d9 0x46e211876b0af6 0x198a08cc2d90231 0x256208ec009001a)))) (q (q (q (w 0x239c150412585a6 0x297c2bc844f0f22 0x113c3ee41279132 0x9fc0918347079e) (w 0x48e332866b024e 0x472093c1db0ddd 0x34332411d899a 0x108c4e241298012)) (q (w 0x4be337833f0ce6 0x77409781230e21 0x34331866b1326 0x2402f811d0252) (w 0x3600d87028013 0x2200dc25d0011 0x100400440a5814a 0x4a60d18008823b))) (q (q (w 0x22089c1130011 0x43c00441118222 0x4be13c8008821f 0x22098c27b0011) (w 0xa64004413784ee 0x4ee13e80088273 0x220a2c1fb0011 0x7e40044147852e)) (q (w 0x23e047800882a7 0x14d20aac01b0a61 0x6c26741658036 0x1c603880088037) (w 0x2204bc0970011 0x2a3400441698e76 0x5b64f6800882d7 0x22066c0cd0011))))) (q (q (q (q (w 0xd14004416f9556 0x37e06f800882e7 0x220bac4610011 0x10940044095812a) (w 0x38e071800882f7 0x220bec25f0011 0x3d400440dd81ba 0x6061bd800881eb)) (q (w 0x220c1c36d0011 0xe0400441858b72 0x5e00b80088313 0x220c7c2ff0011) (w 0x94004412b8256 0x6560ff8008804b 0x220ccc7d50011 0x7c004419b8726))) (q (q (w 0x67619e8008803f 0x220cfc2c70011 0x14400441a185aa 0x68e2be800880a3) (w 0x220d2c2f10011 0x864004407380e6 0x4360868008835b 0x22013c0270011)) (q (w 0x644004417782ee 0x4341f280ee8013 0x1342d840ef8272 0x2a026c04707ea) (w 0x39e0e480e70216 0x1bd2020c041001d 0x44c005400d801a 0x482086c1110217)))) (q (q (q (w 0x7cc071409d813a 0x1c06440e384e6 0x7c10280e1013e 0x4b431341218332) (w 0x52426486b10e06 0x3c4448419180ca 0x42407f80330596 0x8140058185005e)) (q (w 0x1f8c0f584410252 0x1b402f81210322 0x174076817881e3 0x1f8c07881ad001e) (w 0x48402f84410322 0x2bc02440ed80da 0x1941234049852a 0x110401c803306fa))) (q (q (w 0x95c0c887e30092 0x126076812100be 0x1c0c563823f0231 0x1b5c264838d0d62) (w 0x27c064800f0fc6 0x5a40c780070276 0x2af40ef8074815f 0x2bc2648627158e)) (q (w 0x38404f80c9001e 0x17c0c7813b000e 0x2ca003c04902d2 0xc842608867085e) (w 0x38412b8075812e 0x1c0c1818f0276 0x3cc00540078092 0x1ecc02040498212)))))) (q (q (q (q (q (w 0x22642f886a08083 0x8ac02085750a4e 0x2240b34041801e 0x1040d680490d0a) (w 0xcc1a883cf0f9a 0x4a403684410072 0xce02f819304fe 0x81406f843b0691)) (q (w 0xce0038033026e 0x3c52c80210cc9 0x2b1c11e80628043 0x1ac433a87030da6) (w 0x19436b81490992 0xcc003805f0083 0xe8409287fc8067 0x152c319800f10ba))) (q (q (w 0x71405a80b7018a 0x1b443508163146e 0x12602f86650d9a 0x8f409880e10125) (w 0x15c444c876b04fe 0x1aa049ca3f0e72 0xfc044881f0bca 0x19e435486ab0d5e)) (q (w 0x1ae0ee84d10126 0x19cc19681630579 0x774035866f0cc2 0x17c00380d10092) (w 0xcfc1b140498066 0xe844ac86c905a6 0x104c319800f016a 0x1a840b1879500c6)))) (q (q (q (w 0x4ea031c42300be 0x199436480c101c2 0x1bba035c033000e 0x1dac17b81630966) (w 0x60a049c05f047a 0x24c39187e704fe 0x1ac019805f03ba 0x11bc19f86a68067)) (q (w 0x1abc01f84230bca 0x56401986a90d56 0x17c03581dd0092 0xcb40b1811a8067) (w 0xcc33786610ce6 0xce02f800700d6 0x102024c27f025d 0xce003805f0066))) (q (q (w 0x9bc408803b05a1 0x314319800f1316 0x1a8403e80b5016e 0x11fc08080208083) (w 0x149c11985090442 0x58c02081430826 0x17c33286cd0d42 0x10603e8033000e)) (q (w 0x8cc08085f1001d 0x1ce428685710ed6 0x77403e875f0a9e 0x3f404e406b80be) (w 0x141411a828d01f6 0x22432a850d103e 0x1bdc51f80ef0a9e 0xcc0c9806b0d02))))) (q (q (q (q (w 0x1ae02f804103ba 0x77402f80490fcd 0x1a40c7409380be 0x2b5c4794069801e) (w 0x1a42f880978e36 0x24c0b1809b0c76 0x1040ee803300d6 0x30c081406980be)) (q (w 0xa34080815f001e 0x8cc10680fd0122 0x207c28280c70c92 0xcc0c980ef0112) (w 0x17c02081dd00fa 0x1ae03486a90cf2 0x17c0ee8049103d 0xccc09983348093))) (q (q (w 0x444ac858d05a6 0xafc2b880b50086 0x10e0ee876b0ffe 0x17c00781010466) (w 0x2094353409b8cf2 0xfc2cb80490136 0x1aa4355806100d6 0x1f401980690cf2)) (q (w 0x12602f804103ba 0x3c01c830512a9 0x8cc31581010076 0x2f43b5891f05a2) (w 0x1ce413f85950ae2 0x64c3af85e30a9e 0x1040ee807d0066 0x124330866f02c6)))) (q (q (q (w 0x19840b1809300be 0x17c02080490cde 0x1c0c06286068067 0x132435880b10cea) (w 0x17c01980650292 0x11fc1804007800e 0x2af40b180c50426 0xd41c540338d62)) (q (w 0x1c0c0198674806b 0x17c26480650292 0x682019c00701f2 0x11dc2b5403b829a) (w 0xee01d863b00ee 0x64c020c20502f5 0x10d41dc4049838a 0x7c1cf8183011a))) (q (q (w 0x64c0c14061828e 0x1c8c01d86dd0a0a 0x58c086806d00c2 0x14a4396854d0092) (w 0x51c03881410a4e 0x44407c829500be 0xf601e84648077 0x1b34034c2050255)) (q (w 0xcc01d811100be 0x11f4505406b800e 0x17c03581630602 0x23ec293885d018a) (w 0x112a03bc00701f2 0x60c1e1887d09ce 0xe7c229808d05a2 0xf2046c29500e2)))))))) (q (q (q (q (q (q (q (w 0x1b443fe806305a6 0x64c0ee800b011a 0x1ac0b181c3038a 0x149c294885d0a9a) (w 0x1c403b800f0282 0x17c08881130076 0xcc00380f9052a 0x754562846e8077)) (q (w 0x108c0f1823302d6 0x19cc030896c807b 0x1ce43e285db007a 0x44c038800b0092) (w 0x1c14a801f0222 0xec33781630066 0x2094335403d80be 0x124079800e8093))) (q (q (w 0x9ac315807105a2 0x4d411d827f0b2a 0x70c17b87e70a9e 0x17c33281dd02c6) (w 0xf408881130016 0x1c14a803b0cde 0x444020403b8066 0x1a9c0d586ae807b)) (q (w 0x7540b5823304ae 0x153401e81930382 0x17c07c81410a52 0x1a84034805e807b) (w 0x1aac3308111007a 0x1e00380330076 0xce0ac80ad0cf9 0xd7a003c07b000d)))) (q (q (q (w 0x192201dc30d0252 0xf6418283cf01ea 0x16f42cb85a31256 0x1061e7808e807b) (w 0x2a024c11d02d9 0x114083892b0082 0x67c051839f06b2 0xc4c00c86c9067e)) (q (w 0x2632020c00700f6 0x114c4ac810705d2 0x67c095839f002e 0x1c03d804100be) (w 0x5c41fd401780ca 0xb4407982250c66 0x39405c80c106b2 0x10600c86d10d92))) (q (q (w 0x1cc4014808b00dd 0x3e40ab804304de 0x62c15f82f70112 0xfac0a885970466) (w 0x5c446f81b3023e 0x64005806701aa 0x17c0ee80490626 0xec275812e8053)) (q (w 0xee094808f0226 0xec0cf80290081 0x19403d8007002e 0xa600c81f6802f) (w 0x6940d1812b00bd 0x5c01d8029000e 0x2092014c07b000e 0x1bd4375803f0b2e))))) (q (q (q (q (w 0x1a1c37e86d30162 0x17c26480290e06 0x5c03d80070032 0x1b2424186c68053) (w 0x1bca01fc6cd0da2 0xf742224041824e 0x104060828f04b2 0x4ac0a981a311be)) (q (w 0x6401f805f0076 0xa400b807b000e 0x1c0c24186f4807f 0xfc26486d70292) (w 0x5e03d80170052 0x2c06a81b301d1 0x6433281dd0626 0x28403a81368053))) (q (q (w 0x68c128811101ba 0xfe01d81a50016 0x19a401f84830ce5 0x17c003803b0052) (w 0x191400b807b0cde 0x1e00b866b002e 0x4a001c2d90005 0x4e02a81d7005a)) (q (w 0xa00bc5710b62 0x15c36440038122 0x110c09840298032 0x2964430818c805b) (w 0xd201dc3830d92 0x80c09d403585b2 0x6540058129019a 0xfe003820b014e)))) (q (q (q (w 0x1e2c119827f010d 0x48c10581a90ffe 0x42a020c00700be 0xfe003803f00fe) (w 0x10e401c82030261 0xe610584ef086e 0x19c11c82fb1365 0xc401c813905ae)) (q (w 0x14003807d0152 0x1ed4258862e8063 0x82c0438233114a 0x3c02e805f0246) (w 0xe600380ab03de 0x19c15087131365 0xbc0368ab30862 0xe409c82d70472))) (q (q (w 0x3c01d8041014e 0x1c1b2804b00ba 0x224a002c03f000a 0x141a8803101f2) (w 0x17401d8041007e 0xd94053804b001e 0x16003805f0246 0x12c0d280d902f9)) (q (w 0x14003807b004e 0x3dc071802c800b 0xd7406680d7124a 0xb600381c904ea) (w 0xc60fe817f00a5 0xc6a016c0050059 0x774003801b0022 0x1ce43c8803300be)))))) (q (q (q (q (q (w 0x8943b585710af2 0x134402f802d0046 0xb600380050d0a 0xc456a81c90191) (w 0x19ba016c02d000e 0x15140ae81170022 0x7240cb81550036 0x1ce4019800700be)) (q (w 0x8940ee876b0ae2 0x1344003802d0046 0x4602f80050d0a 0x264c48c82d30e41) (w 0x3c003845b03fa 0x89442c81788037 0x3c02e801b0d0a 0x46002805f0022))) (q (q (w 0x1994350879b0d99 0x8cc0ce401b8c66 0x19aa011c029044a 0x3e40c0402990b2) (w 0xa404482bf0326 0xa602f81dd000e 0x16c0be829b0011 0x17c0ee80290466)) (q (w 0x8e0038023000e 0x1c0a180b502f9 0x4403d80228053 0xf43584005800a) (w 0x15ec17b858311e6 0x1e4418d8b5f0ed6 0x1400d876b0af2 0x2008c05f00f6)))) (q (q (q (w 0x1c5c1e7832b021e 0x199436486a10c66 0x25c4034001800e 0x155a011c05f0286) (w 0x2d40e481f50182 0x17c0ee80070046 0x18ac11d86608047 0x440008023005b)) (q (w 0x72000c07b000a 0x1a6c51b85b1034e 0x8dc05b81630e36 0x1b4c366801b0efe) (w 0x1b2c36486a10c66 0x1c0a008c6650cfa 0x58c31d86f70026 0x15c43ff841311e6))) (q (q (w 0x6e0a1871b0b62 0x1a9c31780130d61 0x16c4027801b0d52 0x14a438d854d0ae2) (w 0x5a009c7ff0286 0x6e3d6821f0f4e 0x6a009c01300bd 0x1984337867502c6)) (q (w 0x1974336862b0cd6 0x18ea009c05f0026 0x142402f823b006a 0x18ba00dc85d0f66) (w 0x149c00d801d839a 0x174009802d0286 0x17c0088001001e 0x2c0a000c07b000a))))) (q (q (q (q (w 0x7240d7800b004a 0x12c436383130336 0x199431986cd000e 0x5a008c00100f6) (w 0x43c32886290ca6 0xaac157827f0312 0x13c38d8571114e 0x1c01485290a9a)) (q (w 0x64c039401380be 0x240b082a3038a 0x5e02f800702e6 0x153400b82330025) (w 0x1c0bb80290a52 0x19ac42c805e8027 0x1cc0c985e2802f 0x58413f82a303ba))) (q (q (w 0x5c11981730012 0x17c00380110026 0x21c2000c0050002 0x3043774005828e) (w 0x1e5433940098cde 0x5d421883388023 0x18fa009c01f014a 0x45c2f78aeb0022)) (q (w 0x7ac15b401182c6 0x4c24980110466 0x574002814f0012 0x1240e481650b02) (w 0x12c0a384d100be 0x1c052845b003e 0x7c00c81970002 0x3da002c0070002)))) (q (q (q (w 0x2fc56a8275087a 0x400c81f501d6 0x212008c0070392 0x70c06981d5005e) (w 0xfc42a680db0016 0x17fc09f85bd0a52 0x4e02f8163016e 0x12ec08b83f905c1)) (q (w 0x2ac42d881870466 0x2400c80950cd6 0x20c1f1805f00f6 0x40368011073e) (w 0x18e200bc0070392 0x5c009801b8182 0xc8c07c8111079e 0xe7c05980830652))) (q (q (w 0x33400480110746 0x1c036807b0392 0x1c0008019032e 0x103c43687248023) (w 0x58c05b85ff0ba2 0x39c1fc801b00be 0x640e480cd0012 0x1c000807b000a)) (q (w 0xd2c33540058022 0x14315866f0ce6 0x1c0cb801100f6 0x1bba002c0010032) (w 0x1ecc42e828b006a 0x17c4d785270a12 0x460008019001e 0x18e43ec83cf0209))))))) (q (q (q (q (q (w 0x6400780110c76 0x63433540118002 0x4400e40138bea 0x1402e800f0026) (w 0x603d80010032 0x1c02c800705ad 0x3340f040058002 0x41d381c903ea)) (q (w 0x7744034011800e 0x4e33586c911e6 0x19ac19f81dd154d 0x17c062836b0cca) (w 0x4c145813c802f 0x44007805f002e 0xd44060401780f6 0xf8c028401b8042))) (q (q (w 0x1ac4040803c803b 0x19e435486a10d4e 0x1402f80170cc2 0x66c01386de800b) (w 0x1c00081450296 0x7840fa4005800a 0x1c0e480cd0002 0x14b40a0822e802f)) (q (w 0xb4c41485d10af6 0x2c1fc80cf1606 0x1e405d80f901ce 0xe841d28309003a) (w 0x32c0668009002e 0x1400080070392 0x201a00ec07b00be 0x7743ff823d0e46)))) (q (q (q (w 0x17c06280130036 0x1ec00e8015001e 0x56c0074013800a 0x1abc35581dd067e) (w 0x4c35086a7032e 0x1403d800700be 0x1fa40018140800b 0xe2de85b10a5a)) (q (w 0x140cd80271611 0x20a002c001000e 0x72400b83a107c2 0x1400f8001000e) (w 0x143f180008027 0x16c42f58036802b 0x6e294871b0a9a 0x17c4308812d0cdd))) (q (q (w 0xc015401b8036 0x1aac32481b707b2 0x6c33086790c2a 0x34023800f022a) (w 0x64000816f0022 0x5403d8013000a 0x1744414400380be 0x2c0c07c82d305da)) (q (w 0xe841fc80cf00f2 0x5c073800b02c6 0x72406580cd0012 0x4c0008007032e) (w 0x1ec001805f002a 0x262000c0050032 0x6c026810f06a2 0x17c00a8115008e))))) (q (w 0xe03d80050032 0x3400185670d55 0x400781150026 0x1400c805f002a) (w 0xf6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h31 h39 h44 h55 h56 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569561 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1282 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3870⟩,⟨Z400,Z1501,Z2932,Z4005⟩,⟨Z630,(R u98 Z1840 98),Z3324,Z4156⟩,⟨(R u84 (R u82 Z999 82) 84),Z2166,Z3635,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1367 u31 31) u59 59),Z2647,Z3912⟩,⟨(R u65 Z447 65),(R (R Z1551 u86 86) u90 90),Z2992,Z4035⟩,⟨(R Z694 u16 16),(R u98 Z1938 98),Z3452,(R Z694 u16 16)⟩,⟨(R u117 Z1065 117),Z2253,Z3708,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z200 1),Z1406,(R u117 Z2742 117),Z3939⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u39 Z2020 39),Z3517,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u109 Z2317 109),Z3769,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z282,(R u61 Z1456 61),(R u56 Z2872 56),(R Z3964 u79 79)⟩,⟨Z594,Z1781,Z3196,(R Z4115 u112 112)⟩,⟨Z917,(R u109 Z2103 109),Z3579,Z917⟩,⟨Z1196,(R u109 Z2363 109),Z3830,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1293 18),Z2594,Z3875⟩,⟨Z404,Z1512,Z2958,Z4017⟩,⟨(R u109 Z651 109),(R u117 (R u109 Z1886 109) 117),Z3333,Z4167⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3661,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z139,(R Z1388 u95 95),(R Z2671 u20 20),Z3918⟩,⟨Z471,(R (R Z1628 u31 31) u64 64),(R (R Z3015 u90 90) u114 114),Z4042⟩,⟨Z702,(R u98 Z1949 98),Z3464,Z702⟩,⟨(R u18 Z1081 18),Z2265,Z3722,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1425 84),(R (R u117 Z2750 117) u125 125),Z3944⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3125 61) 63),(R Z4070 u112 112)⟩,⟨Z815,(R u56 Z2031 56),Z3538,Z815⟩,⟨(R Z1176 u95 95),(R (R u109 Z2326 109) u125 125),Z3784,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,(R u61 Z1467 61),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3970 u79 79)⟩,⟨Z606,(R (R Z1795 u97 97) u103 103),Z3222,Z4122⟩,⟨(R Z941 u20 20),Z2117,Z3591,(R Z941 u20 20)⟩,⟨(R u84 Z1214 84),Z2375,Z3848,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨(R u1 Z417 1),Z1516,(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R u109 Z663 109),(R u34 Z1906 34),Z3341,(R u109 Z663 109)⟩,⟨(R u84 Z1021 84),Z2200,Z3683,(R u84 Z1021 84)⟩⟩,⟨⟨Z174,(R (R Z1393 u95 95) u123 123),(R u117 Z2727 117),Z3924⟩,⟨(R (R Z509 u66 66) u90 90),Z1644,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4049⟩,⟨Z717,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3489,Z717⟩,⟨(R u18 Z1089 18),(R u109 Z2303 109),Z3758,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1429 84),(R u56 Z2767 56),(R Z3952 u112 112)⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3177,Z4077⟩,⟨(R (R Z826 u79 79) u112 112),Z2064,Z3543,(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1180 u95 95),Z2341,Z3792,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1481,Z2912,(R Z3978 u79 79)⟩,⟨Z614,(R u34 Z1815 34),(R (R Z3226 u125 125) u128 128),(R Z4138 u112 112)⟩,⟨(R u84 Z951 84),(R u98 Z2145 98),Z3614,(R u84 Z951 84)⟩,⟨Z1239,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3860,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1349,(R Z2642 u123 123),Z3903⟩,⟨(R u65 Z440 65),Z1536,Z2969,Z4031⟩,⟨Z679,(R u34 Z1922 34),Z3399,Z679⟩,⟨(R Z1046 u53 53),(R Z2219 u123 123),Z3697,(R Z1046 u53 53)⟩⟩,⟨⟨(R u84 Z186 84),Z1398,(R u117 Z2733 117),(R Z3931 u112 112)⟩,⟨Z519,(R (R Z1655 u95 95) u128 128),Z3111,(R Z4056 u112 112)⟩,⟨Z721,(R u39 Z2013 39),Z3496,Z721⟩,⟨Z1100,(R u109 Z2309 109),Z3762,Z1100⟩⟩,⟨⟨(R u65 Z239 65),Z1439,(R (R (R Z2805 u86 86) u114 114) u120 120),Z3959⟩,⟨(R Z560 u79 79),(R u39 Z1763 39),(R u61 Z3185 61),Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2091 109),Z3572,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u56 Z1186 56),Z2345,Z3823,(R u56 Z1186 56)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R (R Z1497 u95 95) u125 125),Z2922,Z3983⟩,⟨Z618,(R u98 Z1829 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4147⟩,⟨Z962,(R u98 Z2157 98),Z3618,Z962⟩,⟨Z1273,Z2488,Z3864,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨Z401,Z1502,(R Z2936 u59 59),Z4011⟩,⟨Z632,Z1850,Z3325,Z4157⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2170,Z3637,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1369,(R u56 Z2652 56),Z3915⟩,⟨(R u65 Z449 65),(R (R Z1552 u86 86) u90 90),Z2994,Z4036⟩,⟨(R Z695 u16 16),(R u98 Z1942 98),Z3458,(R Z695 u16 16)⟩,⟨(R u117 Z1069 117),Z2257,Z3716,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1407,(R u117 Z2745 117),(R Z3940 u79 79)⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u56 (R u39 Z2021 39) 56),Z3524,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u109 Z2320 109),Z3771,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z288,(R u61 Z1457 61),(R u56 Z2875 56),(R Z3965 u79 79)⟩,⟨Z595,Z1782,(R Z3203 u64 64),Z4116⟩,⟨Z935,Z2106,Z3582,Z935⟩,⟨(R u56 Z1197 56),(R u109 Z2364 109),Z3831,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1297 18),Z2604,Z3881⟩,⟨Z405,Z1513,(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨Z652,(R u109 Z1887 109),Z3335,Z652⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2196 u47 47) u59 59),Z3665,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1389 u95 95) u123 123),Z2681,(R Z3919 u79 79)⟩,⟨Z472,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3016 u90 90) u114 114),Z4044⟩,⟨Z703,(R u98 Z1950 98),Z3465,Z703⟩,⟨(R u18 Z1082 18),Z2269,Z3724,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1426,(R (R u117 Z2751 117) u125 125),Z3945⟩,⟨Z542,(R u98 Z1735 98),(R u63 (R u61 Z3128 61) 63),Z4071⟩,⟨Z817,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3539,Z817⟩,⟨(R Z1177 u95 95),(R (R u109 Z2327 109) u125 125),Z3787,(R Z1177 u95 95)⟩⟩,⟨⟨Z332,(R Z1468 u31 31),(R u56 (R Z2882 u55 55) 56),(R (R Z3972 u79 79) u112 112)⟩,⟨Z609,Z1799,Z3223,Z4123⟩,⟨(R u84 Z948 84),(R u34 Z2125 34),Z3596,(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),(R Z2381 u112 112),Z3849,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1308 18),(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨(R u1 Z421 1),Z1525,Z2965,(R Z4025 u112 112)⟩,⟨(R u109 Z664 109),(R u34 Z1911 34),Z3351,(R u109 Z664 109)⟩,⟨Z1023,Z2203,Z3684,Z1023⟩⟩,⟨⟨(R u84 Z175 84),Z1394,(R u117 Z2729 117),Z3925⟩,⟨(R (R Z510 u66 66) u90 90),Z1646,(R (R Z3093 u59 59) u64 64),Z4050⟩,⟨Z718,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3491,Z718⟩,⟨(R u18 Z1093 18),(R u109 Z2304 109),Z3759,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R u56 Z2768 56),Z3953⟩,⟨Z554,Z1746,(R u61 Z3182 61),Z4078⟩,⟨(R (R Z827 u79 79) u112 112),Z2067,Z3553,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1181 u95 95),Z2342,Z3800,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1490,(R u61 Z2917 61),(R Z3979 u79 79)⟩,⟨Z615,(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),(R Z4139 u112 112)⟩,⟨(R u84 Z952 84),(R u98 Z2148 98),Z3615,(R u84 Z952 84)⟩,⟨Z1247,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3861,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1363 u31 31) u59 59),Z2643,Z3907⟩,⟨(R u65 Z441 65),Z1542,Z2977,Z4032⟩,⟨Z680,(R u34 Z1924 34),Z3428,Z680⟩,⟨(R Z1048 u53 53),(R Z2221 u123 123),Z3703,(R Z1048 u53 53)⟩⟩,⟨⟨(R u84 Z187 84),Z1400,(R u117 Z2736 117),Z3934⟩,⟨Z522,(R (R Z1656 u95 95) u128 128),Z3113,Z4057⟩,⟨Z722,(R u56 (R u39 Z2014 39) 56),Z3498,Z722⟩,⟨Z1129,(R u109 Z2311 109),Z3763,Z1129⟩⟩,⟨⟨Z244,(R u84 Z1440 84),(R u127 (R u117 Z2843 117) 127),Z3960⟩,⟨(R Z564 u79 79),(R u39 Z1764 39),(R u61 Z3186 61),Z4097⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3575,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,(R Z2354 u45 45),Z3826,Z1190⟩⟩,⟨⟨Z380,(R Z1498 u125 125),(R u61 Z2929 61),Z3985⟩,⟨Z619,(R u98 Z1836 98),Z3317,Z4149⟩,⟨Z963,(R u98 Z2158 98),Z3619,Z963⟩,⟨Z1274,(R Z2513 u53 53),Z3866,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z402,Z1503,Z2947,Z4013⟩,⟨(R Z643 u45 45),Z1852,Z3327,Z4165⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3639,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1370,(R u56 Z2653 56),Z3916⟩,⟨(R u65 Z450 65),Z1606,Z2997,Z4039⟩,⟨Z700,(R u98 Z1943 98),Z3460,Z700⟩,⟨(R (R Z1070 u81 81) u86 86),Z2258,Z3719,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z1413,(R (R u117 Z2747 117) u125 125),Z3941⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),(R Z3121 u123 123),Z4065⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u56 Z2025 56),Z3527,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R u109 Z2323 109) u125 125),Z3773,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1465 61),(R u56 Z2878 56),(R Z3966 u79 79)⟩,⟨Z596,Z1792,Z3220,Z4118⟩,⟨(R Z938 u20 20),(R u109 Z2109 109),Z3585,(R Z938 u20 20)⟩,⟨(R u56 Z1202 56),(R u109 Z2365 109),Z3832,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z406,Z1514,(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨(R u109 Z653 109),(R u117 (R u109 Z1898 109) 117),Z3337,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2197,Z3670,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨Z172,(R (R Z1390 u95 95) u123 123),(R u84 Z2682 84),Z3922⟩,⟨Z486,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3017 u90 90) u114 114),Z4047⟩,⟨Z705,Z1955,Z3467,Z705⟩,⟨(R u18 Z1083 18),(R Z2271 u112 112),Z3745,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1427,(R (R u117 Z2752 117) u125 125),Z3946⟩,⟨Z546,(R u98 Z1736 98),(R u63 (R u61 Z3137 61) 63),Z4073⟩,⟨Z820,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3540,Z820⟩,⟨Z1178,(R (R u109 Z2328 109) u125 125),Z3789,Z1178⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1478,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3973 u79 79)⟩,⟨Z612,(R u34 Z1800 34),(R (R Z3224 u125 125) u128 128),(R Z4133 u112 112)⟩,⟨(R u84 Z949 84),(R u34 Z2134 34),Z3602,(R u84 Z949 84)⟩,⟨(R (R Z1232 u86 86) u120 120),(R u127 (R u109 Z2420 109) 127),Z3854,(R (R Z1232 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1341,Z2633,Z3901⟩,⟨(R u1 Z424 1),Z1529,Z2966,Z4026⟩,⟨(R Z665 u79 79),(R u34 Z1916 34),Z3395,(R Z665 u79 79)⟩,⟨Z1025,Z2205,Z3686,Z1025⟩⟩,⟨⟨(R u84 Z184 84),Z1395,(R u117 Z2730 117),Z3926⟩,⟨Z512,Z1649,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4051⟩,⟨Z719,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3493,Z719⟩,⟨(R u18 Z1094 18),(R u109 Z2306 109),Z3760,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1437 84),(R Z2778 u53 53),Z3955⟩,⟨Z558,(R u39 Z1751 39),(R u61 Z3183 61),Z4081⟩,⟨(R (R Z828 u79 79) u112 112),(R Z2089 u45 45),Z3559,(R (R Z828 u79 79) u112 112)⟩,⟨Z1182,Z2343,Z3813,Z1182⟩⟩,⟨⟨Z353,(R (R Z1495 u95 95) u125 125),(R u61 Z2918 61),(R Z3980 u79 79)⟩,⟨Z616,(R u98 Z1827 98),(R Z3228 u125 125),(R Z4140 u112 112)⟩,⟨Z960,(R u98 Z2151 98),Z3616,Z960⟩,⟨Z1248,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3862,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1364 u31 31) u59 59),(R Z2645 u123 123),(R Z3909 u112 112)⟩,⟨(R u65 Z443 65),(R (R Z1547 u86 86) u90 90),Z2978,Z4033⟩,⟨Z681,(R u98 Z1936 98),Z3434,Z681⟩,⟨Z1063,(R Z2222 u123 123),Z3704,Z1063⟩⟩,⟨⟨Z194,Z1401,(R u117 Z2738 117),Z3937⟩,⟨Z524,(R (R Z1657 u95 95) u128 128),Z3117,Z4059⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u39 Z2016 39),Z3500,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1130,(R u109 Z2313 109),Z3764,Z1130⟩⟩,⟨⟨Z247,Z1447,(R u127 (R u117 Z2847 117) 127),(R Z3961 u79 79)⟩,⟨Z565,(R u39 Z1765 39),(R u61 Z3187 61),Z4099⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2096 109),Z3577,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u56 Z1191 56),(R u109 Z2361 109),Z3828,(R u56 Z1191 56)⟩⟩,⟨⟨Z383,(R (R Z1499 u95 95) u125 125),(R u61 Z2930 61),Z3987⟩,⟨Z620,(R u98 Z1837 98),Z3318,Z4151⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2160 98),Z3620,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1277,(R u117 Z2525 117),Z3868,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z403,Z1504,Z2948,Z4015⟩,⟨Z650,(R (R Z1877 u45 45) u53 53),Z3328,Z4166⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3641,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1381,(R u56 Z2664 56),Z3917⟩,⟨(R u65 Z452 65),Z1617,Z3003,(R Z4041 u112 112)⟩,⟨Z701,(R u98 Z1948 98),Z3463,Z701⟩,⟨(R u18 Z1077 18),Z2259,Z3721,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1418 u20 20),(R (R u117 Z2748 117) u125 125),Z3943⟩,⟨Z534,(R u34 Z1723 34),(R (R Z3122 u123 123) u128 128),Z4068⟩,⟨Z814,(R u56 Z2028 56),Z3536,Z814⟩,⟨Z1167,(R (R u109 Z2325 109) u125 125),Z3774,Z1167⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1466 61),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3967 u79 79)⟩,⟨Z598,(R (R Z1794 u97 97) u103 103),Z3221,Z4121⟩,⟨(R Z940 u20 20),(R Z2114 u97 97),Z3589,(R Z940 u20 20)⟩,⟨(R u84 Z1213 84),Z2374,Z3833,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨(R u1 Z414 1),Z1515,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u109 Z654 109),Z1905,Z3339,(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2198,Z3680,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1392 u95 95) u123 123),(R u84 Z2693 84),Z3923⟩,⟨Z498,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3071,Z4048⟩,⟨Z713,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3488,Z713⟩,⟨(R u18 Z1087 18),(R Z2275 u112 112),Z3756,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1428 84),Z2753,Z3950⟩,⟨Z547,(R u98 Z1739 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4076⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3542,(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1179 u95 95),Z2329,Z3791,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1479,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3975 u79 79)⟩,⟨Z613,(R u34 Z1802 34),(R (R Z3225 u125 125) u128 128),(R Z4135 u112 112)⟩,⟨(R u84 Z950 84),(R Z2140 u44 44),Z3613,(R u84 Z950 84)⟩,⟨Z1235,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3858,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1344,(R Z2641 u123 123),Z3902⟩,⟨(R u1 Z426 1),Z1530,Z2968,Z4028⟩,⟨Z671,(R u34 Z1917 34),Z3397,Z671⟩,⟨Z1037,(R Z2217 u123 123),Z3688,Z1037⟩⟩,⟨⟨Z185,Z1397,(R u117 Z2732 117),Z3929⟩,⟨Z518,(R (R Z1654 u95 95) u128 128),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4054⟩,⟨Z720,Z2011,Z3495,Z720⟩,⟨(R u18 Z1095 18),(R u109 Z2307 109),Z3761,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1438 84),(R u117 Z2787 117),Z3958⟩,⟨(R Z559 u79 79),(R u39 Z1752 39),(R u61 Z3184 61),(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2090 u45 45),Z3560,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,Z2344,Z3817,Z1184⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z1496 u95 95) u125 125),(R u61 Z2919 61),Z3981⟩,⟨Z617,(R u98 Z1828 98),(R u127 Z3260 127),Z4141⟩,⟨Z961,(R u98 Z2154 98),Z3617,Z961⟩,⟨Z1260,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3863,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1366 u31 31) u59 59),(R Z2646 u123 123),Z3910⟩,⟨(R u65 Z446 65),(R (R Z1548 u86 86) u90 90),Z2990,Z4034⟩,⟨Z691,(R u98 Z1937 98),Z3445,Z691⟩,⟨(R u117 Z1064 117),Z2252,Z3706,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z199 1),Z1404,(R u117 Z2739 117),Z3938⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u56 (R u39 Z2019 39) 56),Z3505,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2315 109),Z3765,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z275,(R u61 Z1454 61),(R u127 Z2850 127),(R Z3963 u79 79)⟩,⟨(R (R Z588 u16 16) u44 44),Z1780,Z3194,Z4101⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u109 Z2102 109),Z3578,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u56 Z1192 56),(R u109 Z2362 109),Z3829,(R u56 Z1192 56)⟩⟩,⟨⟨Z393,Z1500,(R u61 Z2931 61),Z3995⟩,⟨Z621,(R u98 Z1839 98),Z3321,Z4155⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2163 98),Z3632,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1280,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3869,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
