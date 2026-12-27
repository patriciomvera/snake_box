import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2541071 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751783085) (lf 14564368595) (lf 3391773)) (node (lf 95667176464522) (lf 101167352135846) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 837755303000948874) (lf 581699) (lf 136904835670185) (lf 3187075)) (node (lf 3825541159) (lf 7315497035) (lf 112434528969722038816768052) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 1966147) (lf 13355786375) (lf 13355786375)) (lf 8855234388183685070992) (lf 118761685926086) (lf 3309863)) (node (lf 5570453523) (lf 66524816023593) (lf 193520221225040) (lf 3473755)) (node (lf 19193348110) (lf 6912811079) (lf 68726792478797) (lf 100065222246416)) (node (lf 1400875) (lf 5436399631) (lf 13872528070710125199448) (lf 15704809578))) (node (node (node (lf 5033385995) (lf 128657491050586) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 8120901657) (lf 3326259)) (node (lf 5838659603) (lf 172627285327898) (lf 958565) (lf 3424615)) (node (lf 827445) (lf 7047094345) (lf 1925351) (lf 12482723864)) (node (lf 129205167022219) (lf 1728595) (lf 1711438235534524524) (lf 15369355310))) (node (node (node (lf 112711552868493) (lf 16913309820) (lf 112711552868493) (lf 112711552868493)) (lf 1515701) (lf 120960977551514) (lf 3440961)) (node (lf 32437539397643) (lf 12953493661) (lf 15638257831) (lf 3309933)) (node (lf 30239724199943) (lf 7181393995) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 26941189349415) (lf 120410953375891) (lf 3187075) (lf 16107618358)))) (node (node (node (node (lf 1204363) (lf 15369502784) (lf 1204363) (lf 1204363)) (lf 97318524493969) (lf 16443449557) (lf 3440927)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 121510733389981) (lf 3162451)) (node (lf 1286173) (lf 696397) (lf 59930564976683) (lf 3416479)) (node (lf 7046897705) (lf 7315628109) (lf 136905641320661) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 63225878454323) (lf 118211594469526) (lf 3359023)) (node (lf 12013756563) (lf 136901614297269) (lf 1859683) (lf 3244381)) (node (lf 10805805200) (lf 6912794631) (lf 139104396091627) (lf 119856431841296)) (node (lf 32438747488267) (lf 183623811121166) (lf 136905641238745) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 138553095848026) (lf 13624254603) (lf 13624254603)) (lf 6863008549520194945170) (lf 136354006204616) (lf 3473719)) (node (lf 5838921751) (lf 12550758555) (lf 2007269) (lf 3178857)) (node (lf 1482915) (lf 15638012103) (lf 16175177961) (lf 14630469656)) (node (lf 1417261) (lf 63227623530515) (lf 16980549869) (lf 133052584837166))) (node (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 31339772796967) (lf 6241869909) (lf 3547567)) (node (lf 3959644171) (lf 16980123805) (lf 1044962122311188646) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 134156727894226) (lf 117658213859356)) (node (lf 1360113478899417102) (lf 981902380739747986) (lf 3293443) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 48934106488855) (lf 3178789)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 1135028616763703500) (lf 3359063)) (node (lf 121506840682651) (lf 1745097) (lf 1630362445917274154) (lf 3408255)) (node (lf 15637749927) (lf 15906480331) (lf 139104933028053) (lf 14362632278))) (node (node (node (lf 109960827576454) (lf 128657222615126) (lf 109960827576454) (lf 109960827576454)) (lf 63225610002451) (lf 8120901719) (lf 3506479)) (node (lf 46731190542357) (lf 136902151184565) (lf 133606435250403) (lf 3375457)) (node (lf 352291) (lf 127008023044231) (lf 139104396091597) (lf 133050571571216)) (node (lf 90067113590792198824411146) (lf 663625) (lf 136905574121688) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 1558296054712647706) (lf 3359035)) (node (lf 100065692762246) (lf 12953542829) (lf 1612345848116297798) (lf 3359083)) (node (lf 1482925) (lf 14027399305) (lf 1085497268139327664) (lf 15704342552)) (node (lf 7315267629) (lf 63228026183699) (lf 3129472) (lf 105565330604086))) (node (node (node (lf 3154239499) (lf 136355146301546) (lf 3154239499) (lf 3154239499)) (lf 1396146674501828646) (lf 68725718605909) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 1135009372759752860) (lf 13282128667113555558440) (lf 3539315)) (node (lf 100616656707719) (lf 129207314768011) (lf 133605831098546) (lf 126454307012636)) (node (lf 792729753094504590) (lf 5973385299) (lf 3482023) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 14630469699) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 1540278906820018198) (lf 3309861)) (node (lf 3422740499) (lf 66524279136281) (lf 1135028616360984732) (lf 3539287)) (node (lf 14832345229) (lf 1876181) (lf 15772442827) (lf 3539327)) (node (lf 12416524425) (lf 14832738445) (lf 9298276040562678857908) (lf 1335397))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (lf 92487031319405306755432466) (lf 8120901717) (lf 3244337)) (node (lf 3691192343) (lf 1531963) (lf 1876069) (lf 3514795)) (node (lf 1400995) (lf 5436416071) (lf 9298226494919463764140) (lf 286744)) (node (lf 96218878664843) (lf 132505178579089) (lf 1121530463204868280) (lf 11677491246))) (node (node (node (lf 95117487743115) (lf 16242221170) (lf 95117487743115) (lf 95117487743115)) (lf 7852204085) (lf 121510733439131) (lf 3522875)) (node (lf 1946378251) (lf 16980074677) (lf 15638257891) (lf 3506539)) (node (lf 1368103) (lf 8560262142083443769480) (lf 63228563054643) (lf 16912449560)) (node (lf 1417357) (lf 120410953392339) (lf 1056889) (lf 12214640694))) (node (node (node (lf 122887) (lf 16913399932) (lf 122887) (lf 122887)) (lf 101717107957911) (lf 6241820701) (lf 3244363)) (node (lf 120407060603019) (lf 175930450911288) (lf 136904835915945) (lf 3252619)) (node (lf 127005875298439) (lf 128657491845258) (lf 66528306159669) (lf 136349911810076)) (node (lf 35737416622121) (lf 7852466261) (lf 3162391) (lf 16107651130))))) (node (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (lf 97318524526737) (lf 14832804051) (lf 3490077)) (node (lf 95667176464518) (lf 101167352135830) (lf 139103053766869) (lf 3457359)) (node (lf 981870491076804746) (lf 614467) (lf 8855486620552901755048) (lf 3219847)) (node (lf 7046766631) (lf 6241787981) (lf 112434676543674628493180980) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 118761685926038) (lf 3162411)) (node (lf 10403111059) (lf 66524816023577) (lf 193522637176920) (lf 3490139)) (node (lf 19193315342) (lf 56630687899719) (lf 68726792478765) (lf 102264245534736)) (node (lf 32438747504683) (lf 5033746447) (lf 13872528070710125199416) (lf 1966115))) (node (node (node (lf 5033517067) (lf 16107913306) (lf 5033517067) (lf 5033517067)) (lf 133603213631667) (lf 136903762043093) (lf 3359031)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 1876195) (lf 3457383)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 1925295) (lf 12885426200)) (node (lf 6862972516324592599178) (lf 50033618231379) (lf 1711438235534524508) (lf 126455514972206))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 990912328639266970) (lf 3473729)) (node (lf 50031738724379) (lf 16980123829) (lf 15504007367) (lf 3342701)) (node (lf 56628540203047) (lf 6107521035) (lf 134706483716275) (lf 102265050841116)) (node (lf 26941189349391) (lf 133605092909203) (lf 3195139) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 126456722931776) (lf 1335435) (lf 1335435)) (lf 132503030849705) (lf 16443482325) (lf 3473695)) (node (lf 7674566190327676371080) (lf 1515577) (lf 139103053766813) (lf 3277139)) (node (lf 1279072873654468628) (lf 827477) (lf 58830516477995) (lf 3539325)) (node (lf 11879653543) (lf 7315496973) (lf 136905641320629) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 14362124374) (lf 13355901063) (lf 13355901063)) (lf 63225475784723) (lf 1777753) (lf 3408175)) (node (lf 14161240211) (lf 106115288719529) (lf 63229100089443) (lf 3293533)) (node (lf 12886220956) (lf 98531217821732469624815622) (lf 132507057873101) (lf 126453501706256)) (node (lf 58827831894059) (lf 183623408467982) (lf 136905641238713) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 8929061901273753084066) (lf 1794139) (lf 3506487)) (node (lf 84023517546404981246148614) (lf 102816351084699) (lf 1892455) (lf 3211625)) (node (lf 1417385) (lf 13490512009) (lf 16175177937) (lf 827416)) (node (lf 3288703019) (lf 63228026216531) (lf 16980549853) (lf 136351119769646))) (node (node (node (lf 3154255887) (lf 138553901154406) (lf 3154255887) (lf 3154255887)) (lf 31339772796951) (lf 6241869901) (lf 3178821)) (node (lf 6107127819) (lf 16980025501) (lf 1908841) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 134156727894194) (lf 119857237147676)) (node (lf 1360113478899384334) (lf 1089988771796639890) (lf 3326211) (lf 12482797626)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 1540279456911474758) (lf 3195173)) (node (lf 1204243) (lf 35737953558553) (lf 995415378645057692) (lf 3424599)) (node (lf 14832345243) (lf 1876169) (lf 1630361895557480490) (lf 3441023)) (node (lf 12416589993) (lf 14832771277) (lf 139104933028021) (lf 14630469667))) (node (node (node (lf 109962438189190) (lf 16107880534) (lf 109962438189190) (lf 109962438189190)) (lf 63225878437907) (lf 5973401625) (lf 3522863)) (node (lf 1237015) (lf 136902151184553) (lf 1053968771944571042) (lf 3408225)) (node (lf 417827) (lf 117661167575174) (lf 139104396091565) (lf 136349106503696)) (node (lf 90068884478223274941366282) (lf 663569) (lf 136905574121656) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 1966181) (lf 13624369291) (lf 13624369291)) (lf 3825639475) (lf 1558296054712582170) (lf 3391803)) (node (lf 117657878806662) (lf 12953542813) (lf 1612345848116297766) (lf 3391851)) (node (lf 1876141) (lf 15638143177) (lf 1990771) (lf 1966104)) (node (lf 7315234829) (lf 102157552558725185994768402) (lf 8658067577) (lf 12214362166))) (node (node (node (lf 122891) (lf 138554169589866) (lf 122891) (lf 122891)) (lf 1396146674501828630) (lf 68725718605901) (lf 3293509)) (node (lf 102814874558611) (lf 1135012671294636188) (lf 13282196222757233557544) (lf 3277173)) (node (lf 127005875314855) (lf 128657491853515) (lf 2007157) (lf 128653330300956)) (node (lf 1450033) (lf 6241820755) (lf 3514795) (lf 15369453626)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 132504104607889) (lf 119311441748119) (lf 3326245)) (node (lf 5570224147) (lf 35737953542169) (lf 6241853521) (lf 3359067)) (node (lf 1812127759) (lf 125358554317000) (lf 15772442795) (lf 9663873040)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 2039929) (lf 15435874339))) (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 5973385241) (lf 3162419)) (node (lf 5838675991) (lf 32439015923739) (lf 827491) (lf 3539297)) (node (lf 1466531) (lf 5973286983) (lf 1974507) (lf 1335320)) (node (lf 129204227498123) (lf 132505178546321) (lf 2072701) (lf 117659421818926))) (node (node (node (lf 112709673787531) (lf 16643981413) (lf 112709673787531) (lf 112709673787531)) (lf 12416622771) (lf 120960977617098) (lf 3350935)) (node (lf 3959660571) (lf 12550774941) (lf 128108608643271) (lf 3539307)) (node (lf 30239724216359) (lf 1663051) (lf 1666395641519816786) (lf 10469269532)) (node (lf 1941677) (lf 133605092925651) (lf 8658034753) (lf 15369420854))) (node (node (node (lf 3154239495) (lf 136355683172466) (lf 3154239495) (lf 3154239495)) (lf 101717107859607) (lf 8389369933) (lf 3342667)) (node (lf 120409073885339) (lf 175930450911280) (lf 136905372803273) (lf 3375481)) (node (lf 6715398561535624495238) (lf 1679437) (lf 68727329415253) (lf 138548935098396)) (node (lf 35737416622097) (lf 5973385237) (lf 3211543) (lf 133053390143546))))) (node (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 132503030849709) (lf 16443416787) (lf 3359007)) (node (lf 95667109314694) (lf 828762948696850582) (lf 121510733455517) (lf 3490127)) (node (lf 981886983818403986) (lf 680003) (lf 9150634525732254580904) (lf 3375485)) (node (lf 3825606697) (lf 7315529805) (lf 112434676557187076642734132) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 32439284441139) (lf 972895731106496662) (lf 3244331)) (node (lf 12013723795) (lf 94300641405253634983526424) (lf 193522637176912) (lf 3539291)) (node (lf 157231907782670) (lf 6912925767) (lf 13429720636300764741676) (lf 105562780467216)) (node (lf 58827026571307) (lf 183623811153990) (lf 13872528070710125068344) (lf 1966243))) (node (node (node (lf 10403029131) (lf 133055537627226) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 136903762043081) (lf 3408183)) (node (lf 3691175943) (lf 12550824107) (lf 1908965) (lf 3506535)) (node (lf 1384611) (lf 14027399367) (lf 1892527) (lf 548888)) (node (lf 8633859947400709554314) (lf 63227757764691) (lf 1711438235534458972) (lf 128654538260526))) (node (node (node (lf 1140973579) (lf 16108011622) (lf 1140973579) (lf 1140973579)) (lf 2007221) (lf 120410617757850) (lf 3506497)) (node (lf 3959644179) (lf 12953428125) (lf 15504007335) (lf 3285391)) (node (lf 56628003266567) (lf 7181262859) (lf 134706483585203) (lf 105563585773596)) (node (lf 26941189316623) (lf 133605361344659) (lf 3227907) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 106114751783057) (lf 1761367) (lf 3490079)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 139103053717661) (lf 3293523)) (node (lf 1279072873654468620) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3359103)) (node (lf 12416524455) (lf 14027432139) (lf 139104664576213) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 5973401685) (lf 3440943)) (node (lf 14161436819) (lf 136902151184567) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 1335331) (lf 127008023060679) (lf 139104127639757) (lf 128652524994576)) (node (lf 58827026554891) (lf 1712209) (lf 136905641107641) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 8929043885775664726162) (lf 51133398278171) (lf 3522871)) (node (lf 118209782145171) (lf 102816283967642) (lf 57731273482311) (lf 3309929)) (node (lf 1482921) (lf 14564335817) (lf 16175145169) (lf 1875992)) (node (lf 7315234859) (lf 50033618214931) (lf 16980484317) (lf 138550143057966))) (node (node (node (lf 139279) (lf 16108044394) (lf 139279) (lf 139279)) (lf 31339772698647) (lf 8389369947) (lf 3195205)) (node (lf 6107389979) (lf 16979959965) (lf 66527500755017) (lf 3473779)) (node (lf 88859811120682653817520134) (lf 120410282221707) (lf 134156727763122) (lf 10469810204)) (node (lf 1360112928808026126) (lf 1089990970819895442) (lf 3350935) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 106114751733905) (lf 1540279456911474710) (lf 3227941)) (node (lf 1543675923) (lf 66524816023607) (lf 1135028616763703452) (lf 3473751)) (node (lf 10805813389) (lf 1745101) (lf 15906726115) (lf 3473791)) (node (lf 11879653513) (lf 15906513101) (lf 9150688575524852891828) (lf 14631067738))) (node (node (node (lf 1138699) (lf 133055269191766) (lf 1138699) (lf 1138699)) (lf 92484965266054652776169490) (lf 48934106505241) (lf 3178801)) (node (lf 1677910035) (lf 864792845495992488) (lf 1089997568963535010) (lf 3440993)) (node (lf 811043) (lf 126457260597382) (lf 132507057627309) (lf 138548129792016)) (node (lf 90068884532266470469812234) (lf 5436448785) (lf 136905573990584) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 1966309) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 1558295504352788506) (lf 3473723)) (node (lf 1269787) (lf 16980123835) (lf 1612345848116068390) (lf 3441003)) (node (lf 1876149) (lf 14564270217) (lf 64329148555347) (lf 16241279000)) (node (lf 1417387) (lf 102158438002440724053245970) (lf 1056893) (lf 117659958689846))) (node (node (node (lf 3154239499) (lf 16242311282) (lf 3154239499) (lf 3154239499)) (lf 1396146674501730326) (lf 68725718605853) (lf 3342661)) (node (lf 120407060603027) (lf 1581121) (lf 136905372803303) (lf 3309941)) (node (lf 100617059360903) (lf 119860459298954) (lf 68727597867123) (lf 16107405340)) (node (lf 35737416622125) (lf 7852433491) (lf 3547567) (lf 126456320278586)))) (node (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 7084346957107568115856) (lf 119311441649815) (lf 3162407)) (node (lf 3422773267) (lf 66524816023605) (lf 8657805393) (lf 3391835)) (node (lf 157231907782670) (lf 1630279) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 15637749897) (lf 5436432455) (lf 66528306077753) (lf 15436374118))) (node (node (node (lf 5033287691) (lf 15369715802) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 8120901705) (lf 3277107)) (node (lf 47832447000599) (lf 172627285393450) (lf 860261) (lf 3309923)) (node (lf 1859747) (lf 7047028807) (lf 1974503) (lf 11677319192)) (node (lf 102816082649227) (lf 131955422757064) (lf 68727329366109) (lf 119858445107246))) (node (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 1482931) (lf 990912328639266970) (lf 3375425)) (node (lf 6107144219) (lf 16980074669) (lf 128108608643239) (lf 3178861)) (node (lf 56628003282983) (lf 6107537483) (lf 1666395641519816754) (lf 10940022812)) (node (lf 15906218125) (lf 133605361361107) (lf 1056833) (lf 126456051843126))) (node (node (node (lf 385039) (lf 138554706460786) (lf 385039) (lf 385039)) (lf 100617327796375) (lf 6241755165) (lf 3359055)) (node (lf 120409073868947) (lf 1441222253865271344) (lf 136905372803241) (lf 3424633)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 68727329415221) (lf 11677319203)) (node (lf 11215841098488869093392) (lf 7852499029) (lf 3244315) (lf 136351925076026))))) (node (node (node (node (node (lf 1335431) (lf 12885729344) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 14832836821) (lf 3408159)) (node (lf 1187857) (lf 101167352037526) (lf 139103053766861) (lf 3539279)) (node (lf 981886983818403978) (lf 811075) (lf 1925227) (lf 3391869)) (node (lf 7046832169) (lf 5436448781) (lf 139104933028083) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 63225610018867) (lf 118761685827734) (lf 3309867)) (node (lf 14161207443) (lf 106115288719541) (lf 193522637144144) (lf 3178845)) (node (lf 106113677893777) (lf 5839052807) (lf 13429788191944442740780) (lf 117657408552976)) (node (lf 58827831877675) (lf 183623811153934) (lf 13872528070709319761976) (lf 16241279011))) (node (node (node (lf 11476770955) (lf 136354072559706) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 119311374647496) (lf 3424567)) (node (lf 5838659591) (lf 12550824091) (lf 1941733) (lf 3539303)) (node (lf 1417379) (lf 14564270279) (lf 131957100691630) (lf 14362001432)) (node (lf 8633913990596238000266) (lf 63228026200147) (lf 139104664527069) (lf 16107552814))) (node (node (node (lf 1140973575) (lf 133056342933606) (lf 1140973575) (lf 1140973575)) (lf 1499191) (lf 1810525) (lf 3522881)) (node (lf 6107127827) (lf 16980123821) (lf 15503777959) (lf 3482023)) (node (lf 56628540137479) (lf 58829979607051) (lf 133605898215603) (lf 10469531676)) (node (lf 1360113478899417126) (lf 1089990970954121427) (lf 3260675) (lf 138550679928886)))) (node (node (node (node (lf 89070240874630) (lf 16107700288) (lf 89070240874630) (lf 89070240874630)) (lf 106114751766673) (lf 48934106587159) (lf 3522847)) (node (lf 7674638256168252850316) (lf 66524279136309) (lf 139103053652125) (lf 3342675)) (node (lf 10805813403) (lf 1679561) (lf 1630362445917470762) (lf 3383707)) (node (lf 11342766217) (lf 14832738507) (lf 139104664576181) (lf 14362001443))) (node (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 63225878470707) (lf 5973401673) (lf 3457327)) (node (lf 15944596496403) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 319523) (lf 118210990497927) (lf 139104127639725) (lf 16107307024)) (node (lf 58827831861259) (lf 663629) (lf 136904835801273) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3211577)) (node (lf 118209782145159) (lf 12953542837) (lf 57731273482279) (lf 3342697)) (node (lf 1876137) (lf 15638077641) (lf 16175145137) (lf 15435874328)) (node (lf 3288702989) (lf 63227757748243) (lf 139104597410012) (lf 102266795671606))) (node (node (node (lf 3154255887) (lf 133056611369066) (lf 3154255887) (lf 3154255887)) (lf 30239992635415) (lf 6241869853) (lf 3227973)) (node (lf 50031738707987) (lf 864793395117523100) (lf 66527500754985) (lf 3506547)) (node (lf 100617059377319) (lf 129206375243915) (lf 1099011914909499570) (lf 15369207836)) (node (lf 11745452199) (lf 1744981) (lf 3449251) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (lf 132504104607913) (lf 1540279456911376406) (lf 3260709)) (node (lf 1812127763) (lf 66524279136297) (lf 1135028616763637916) (lf 3490135)) (node (lf 14832378013) (lf 1876173) (lf 15906726091) (lf 3506559)) (node (lf 15637815465) (lf 15906611405) (lf 9298262528114529304756) (lf 1876003))) (node (node (node (lf 1006739467) (lf 136353804124246) (lf 1006739467) (lf 1006739467)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3211569)) (node (lf 1677910023) (lf 1116998273120764072) (lf 1089999767986790562) (lf 3490145)) (node (lf 1368227) (lf 1646665) (lf 8855504637150434525356) (lf 10469212184)) (node (lf 102816082665643) (lf 5436416017) (lf 136904768684216) (lf 105564793733166))) (node (node (node (lf 7453250302387237781643) (lf 16241279077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825639445) (lf 121510733439179) (lf 3506491)) (node (lf 1946378259) (lf 12550840477) (lf 1612345298024710182) (lf 3457387)) (node (lf 1026919682631073954) (lf 15638012041) (lf 64329148424243) (lf 16643981336)) (node (lf 1450157) (lf 102158438020455122562727954) (lf 8658067521) (lf 119858981978166))) (node (node (node (lf 3154239495) (lf 16644964472) (lf 3154239495) (lf 3154239495)) (lf 1396146124410372118) (lf 8389369941) (lf 3211591)) (node (lf 102814874558603) (lf 1441222253865271344) (lf 136904835915977) (lf 3342709)) (node (lf 127005875364007) (lf 128656552321162) (lf 66528306159701) (lf 133051376877596)) (node (lf 26941189365777) (lf 6241853525) (lf 3383707) (lf 128655343566906)))) (node (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320616) (lf 118211661586583) (lf 3211559)) (node (lf 5570256915) (lf 35737953443865) (lf 1585337443753328720) (lf 3440987)) (node (lf 19193348118) (lf 5839069255) (lf 1941613) (lf 95667175669776)) (node (lf 8560118009301034123400) (lf 5436432399) (lf 66528305946681) (lf 15704342563))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 5973286937) (lf 3309875)) (node (lf 3691175955) (lf 172627285393434) (lf 893029) (lf 3342691)) (node (lf 434221) (lf 5973352521) (lf 1974447) (lf 12214255640)) (node (lf 129205167055019) (lf 114912656949392) (lf 14020102025498824900700) (lf 11677769774))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 120960977617050) (lf 3408193)) (node (lf 50029725442067) (lf 16980074653) (lf 15638257863) (lf 3244397)) (node (lf 56628540153895) (lf 7181279307) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 1433647) (lf 133605361377491) (lf 3162371) (lf 128655075131446))) (node (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 828762948696850582) (lf 8389369885) (lf 3408207)) (node (lf 120409073868939) (lf 106115221553312) (lf 132506789159081) (lf 3449251)) (node (lf 1384489) (lf 6241755211) (lf 66528305913909) (lf 11678277678)) (node (lf 11215908654132547092496) (lf 7852433429) (lf 3375389) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a440c3df0841 0xc6a441c12f026a 0x1c3c3024885869a 0x47c443c65d0c0b) (w 0x222e37f862c9113 0x1972446c4410e9d 0x11043a9488f8e1e 0x3b408f489190ee)) (q (w 0x225642387fd1127 0x21a2333c5f50ccd 0x1bfc37e488d911a 0x112244cc661112f) (w 0x1c3c314489b869a 0x1bf437f86b4913b 0x1bf630286b08d6b 0x1c342e8489f8246))) (q (q (w 0x1c3c38645f78bee 0x228e2e886b11143 0x1c3c32848a5894e 0x1b0e2f886c28ca3) (w 0x228437d48a789ae 0x18a2454c5d11143 0x11043a34629911e 0x22b614582829157)) (q (w 0x183a457c38d1109 0x22c6090860f8bea 0x22ce2e8871901da 0x1dd245ac16303cd) (w 0x174245bc84308de 0x18342f988b98e2e 0x18bc373860a9177 0x22fe05d8748917b)))) (q (q (q (w 0xa22460c0b30505 0x231626b88c382b2 0x7a2463c0ed0241 0x10c445248c98356) (w 0x4ec123800e9197 0x18ee380863a919b 0x233e0a182370c22 0x1662468c29504e1)) (q (w 0x7c01948d384c6 0xb4196817c91ab 0x236645e812091af 0x92246dc0b90245) (w 0x194432e48dd84b6 0x175417c82bd11bf 0x238e2c3856c91c3 0x239617d88870245))) (q (q (w 0x3a473c4fb0b61 0x1ae435b48e98f22 0x1a0a475c6650d6f 0xea438a88ed8dce) (w 0x85c17f48ef8ba2 0x23ce2ee874291e3 0x18c4342c6b90d09 0x17be2f7864691eb)) (q (w 0x197a47bc6fd0949 0x1a6a32fc7070e12 0x23e6358869b8e1e 0x194a47dc5f30cad) (w 0x23fe30388fd8e12 0x1fa247dc8fb0d45 0x177440249018bba 0x1e563ca800e9207))))) (q (q (q (q (w 0x3a482c7b1001d 0x1e1c007478b8f16 0xc342f686748f0f 0x1c4c2e849078c36) (w 0x23ae47582fa9213 0x7ac485c5f10c5d 0x2408246638cc6 0x1c3c3214105820e)) (q (w 0xafa321c65d020f 0x17cc325490d8446 0x173a487c60d04ea 0x1a4a488c4c70992) (w 0x105c30489138dfe 0x1a463878690922b 0x3a48bc5ef0c11 0x1b9c38a47838f06))) (q (q (w 0x7ac48cc5d10c5e 0x18ce2fa86329237 0x20da48ec9130d01 0x247e40187d5052a) (w 0x1c1a490c4870635 0x17cc30649238e12 0x24960c881568be7 0x50c32787030c25)) (q (w 0x20b43c881568c9f 0x249e335830c8f23 0x1ec643087b102ad 0x17b60a185ed0c35) (w 0x95e18682570cea 0x249230dc5870b69 0x16d42db84c90b16 0x13242b54925826e)))) (q (q (q (w 0x108a495c4c31253 0x4ec144492d87c2 0x12ac3a7492f826e 0x24ce2c3856a9263) (w 0x19f2331c66305f5 0x24d6358867d8e1e 0x1c2434e49378752 0x175c2e988129273)) (q (w 0x24f62c385b09277 0xea449fc8ed0c15 0x17742ec88129283 0x25162ec87e49287) (w 0x48a323c88b0c8d 0x182c091488b9282 0x48a2f8c62f0be2 0x41402b462f922a))) (q (q (w 0x1a0637f86809283 0x251e43383cb107d 0x174417d888f0e19 0x216c32782a4911f) (w 0x193e3bf800e854b 0x21a23bfc92f001d 0x13242b4492f8bb2 0x17c40f549498986)) (q (w 0x5f609b817c8be3 0x252e3fa80db0ee1 0x183438bc6b90e2d 0x253645d81228c1b) (w 0x16ca4a7c5d910ed 0x1f2a4a8c4c50992 0x1b424a9c7bb0862 0x6ac16046d18e1e)))))) (q (q (q (q (q (w 0x255e37f86ea92ab 0x11e023804d0111 0x117c232838f06ed 0x8760c9821c92b3) (w 0x197e2e1865f05f1 0xafa29cc4c70a71 0x71246fc2f911be 0x177a4adc2cd03aa)) (q (w 0x4308895d8e02 0x6940d6895f8286 0x258e2bb85a492c3 0x1ba24b2c4410b49) (w 0x6ac0f649678e12 0x21c414a880c92d3 0x7a431482fa92d7 0x24b6c1fb0c53))) (q (q (w 0x17022efc5e10bbe 0x15d42af45e18ae6 0x25c6384862a92df 0xa543ab49738ca6) (w 0x6ac3e549758526 0x58c0f649778ffa 0x17d62fa865892f3 0x259232cc5750b85)) (q (w 0x58c26b49658532 0x4f426184b492f7 0x25f623f85be896b 0x173a4bfc5730b9d) (w 0xa643a349818a52 0x248624189209307 0x190c139498588b6 0x1ba64b886e88c87)))) (q (q (q (w 0x25fe2ad851f12fd 0x1b5a4c3c0fd08bd 0x9942e749898dce 0x263611782be9317) (w 0x19144c7c7090da5 0x264e25585129323 0x1bae37586ff0da9 0xaf24cac55b0a1a)) (q (w 0x25c436949978bea 0x25c60b182708da7 0x19ac344c7010d11 0x256e09c895a9333) (w 0x7ec397499b859a 0x267e14c8812933b 0x108c4d0c3470669 0xf7c23249a38852))) (q (q (w 0x269e37f86c0934b 0x26a6014802d0851 0x117a4d5c4070635 0xd5418d49ad871e) (w 0x75c17749af8812 0x26ce11182889363 0x12d24dac14b056d 0x165a4dbc51d0a82)) (q (w 0x98e2d885b704c6 0x20324dcc4370b49 0x19fa4ddc80b0956 0x14324dec6530e12) (w 0x15cc2d8497f92fe 0x13ac2db49bf89d6 0x270e12d82b49383 0x16c42da819b0a05))))) (q (q (q (q (w 0x271e48581e8938b 0x2726141818d02f9 0x1cec00749cb8512 0x44ae866a8e77) (w 0x150c259466b861a 0x8b44af495d8a8a 0x9942cc4225844a 0x51400749cd8b96)) (q (w 0x16c42648262828b 0x2746254856a939f 0x134c14584eb0b65 0x90c16649d384ea) (w 0x241e483814293ab 0x15424ebc1d705fd 0x10242e749d983e6 0x27762c385ce93b7))) (q (q (w 0x1da24efc5f5057d 0x16c24f0c82901c6 0x130c25949e38a02 0x53c017831a8967) (w 0x17542ee8814805f 0xcce1a3833293cb 0x125a4f3c8eb0945 0xa2224ac495062a)) (q (w 0xdac23044978486 0x102c2b449e9890e 0x27b61ee845f13d7 0x27be28084450b61) (w 0x66e2d8819b0b69 0x27c621483470845 0x27ce3d9806b0e41 0x27d61c983990119)))) (q (q (q (w 0xffc1c581d3120d 0x170c2e2829d0542 0x1c1417c810b021a 0x128a0e9c65d0bfe) (w 0x119c1c5c11f0dfa 0x11924fbc45b01aa 0x2ec08f49ad935a 0x27ee121857093f3)) (q (w 0x4824fec7090c0d 0x22842d249ff91fe 0x28062ba88a18ba2 0x1c42501c8a30945) (w 0x17442278a059272 0x28262ea846d140f 0xd761ae83630cd5 0x74e2ed80dd03a5))) (q (q (w 0xdda1b1c8ff0581 0x282e22f845b00a6 0x283613989170245 0x1652507c5d705f1) (w 0x1582508c25f0aca 0xca509c5130576 0x1a721a5c0210696 0x114c449869d93fa)) (q (w 0xf0c33549fd81da 0x1c542e84a15879a 0x114a50bc6e70e2b 0x1a8250cc36101ba) (w 0x129a36bc6d70dce 0xecc0908a1b8dfa 0x36c08f4a1d80da 0x2ec2198914943f))))))) (q (q (q (q (q (q (w 0x740194a2193f2 0x114a00ec091011e 0x23e42514a2388da 0x482513c451144b) (w 0x183603e85d10c1a 0x9ca514c2430ad5 0x28ae08f8917922e 0x47a50dca1b023d)) (q (w 0x11bc5014a2d9176 0x32448a811e945f 0x7060e089d4922b 0x128a518c3b1094d) (w 0x119c5014a338882 0x28de0c5817c946b 0x1c24388c7110ba1 0x28b251dc7071473))) (q (q (w 0x18c4a64a3d81da 0x174438b8696947f 0xc94520c4170e2f 0x1c2435984a29487) (w 0x11fc50146b38e0e 0x291619a84248e0f 0x1f34523c2df0ebd 0x1cf2524c46d08de)) (q (w 0x110439e4a4b8176 0x293e51d85be949b 0x105a33ac6750619 0x1c4c37f86931496) (w 0x10cc39e46938ba2 0x1a5e35c86968dff 0x1c62389c0c91481 0x292e2e882c30bea)))) (q (q (q (w 0x1c64326c6690c99 0x108a334c5d104e6 0x1f32528c4210056 0xcd42104a538baa) (w 0x295e2158a5594a2 0x1a4a52cc2af0b6d 0xa40be4693864a 0x292a52dc2810506)) (q (w 0x32408f4a5d81da 0x22a645485a694bf 0x1bd2530c2a30e79 0xc342c186730d5e) (w 0x2996155828094c7 0xa0a533c7170825 0x8f42b54a69814e 0x19bc1864a6b8b16))) (q (q (w 0x29b635884a28cdf 0x194a537ca25089d 0x28e616086539472 0xa0a538c2ad050d) (w 0x3b41614a738b5a 0x1c3c35884a494eb 0x109618e84248e1f 0x1c362e8870f0e19)) (q (w 0x10ac501470f88da 0x140a53cc46714ef 0x15cc2e14a7b8322 0x29fe076845294fb) (w 0x1662339c6730619 0x2a062b4857104be 0x13ca541c9a9050d 0x2a1626884d70306))))) (q (q (q (q (w 0x280a543c53b0f8d 0x1292544c46d0baa 0x1ed2545c3a7126a 0x291e07680dd148e) (w 0x1a0c373860b0241 0x2a3603683a90dcf 0x129a4ccc9990619 0x110c52a4937926e)) (q (w 0x2a4617d87b6951f 0x116a351c6b90d45 0x3fc2324a93880e 0x2a5e0648272952b) (w 0xafa530ca610f6d 0x1a0436046538ca6 0x11b42e787cc8d03 0x3243d946c188ce))) (q (q (w 0x1a0e50b86829533 0x28162e88a0508a1 0x253250bc3250749 0x1b40904a9b80da) (w 0x230e05988c2953b 0x235254fc2ad0b69 0x4f425948d5831e 0x93e09d824e8967)) (q (w 0x16520bdc13702f5 0x13242cb45958992 0x12de09e84b68b2f 0x70a126c13b0499) (w 0x4e40e341c38272 0x71609c81c4838f 0x922125c13b0495 0x132446942498276)))) (q (q (q (w 0x1666264859891a7 0x140a29bc4c70a6d 0x13142824503898a 0x237609d88dc8a0b) (w 0x25724d7c4c9135d 0x1324508495d827a 0x273620589cc9423 0x235a0d9c1310365)) (q (w 0x12f427848d7826e 0x160e260858289e3 0xcaa550c5dd094d 0xc0c1b4432b8602) (w 0x6d609881b486d3 0x1612279c4bd09e5 0x13042c045858982 0x8e609982388b03))) (q (q (w 0x8d211bc133046d 0x4bc0b442358266 0x149e25f852682d3 0xf5a292c4bf0a49) (w 0xc141e943d7860a 0xf5618283d487a7 0x5b20d8c1310361 0x4bc0b5416d825e)) (q (w 0x12b609a84ac82d7 0x2592257c135095d 0x4cc46749658bb2 0xa963d582a4919f) (w 0xd724b0c13112c1 0x17744f3435d8606 0x28561828a1493cf 0x22f4c5e90001)))))) (q (q (q (q (q (w 0x178c00045eb8bd6 0x17962f280008bc7 0x50a000c5e70001 0x184c0a145e78c22) (w 0x184e30a81428c23 0x50a30ac6170285 0x19b418641438c32 0xc36338830c8c2f)) (q (w 0x18022e8c7190ba1 0x1ae430146018e12 0x17e638085f88c07 0x188a30cc7010c39) (w 0x1c0c2f1461d8e02 0x184638186108bc7 0x179230bc7030c2d 0x1be430945e58df2))) (q (q (w 0x188e37c866e8c27 0x1852000c6e50001 0x1b9418646158dca 0x19b6357868c861b) (w 0x17a2337c6af0d55 0x1abc33945e98d5e 0x190632d86408ce3 0x3a2f5c65b0bd5)) (q (w 0x5240074137826e 0x4f609e800e8293 0x3a096c12d001d 0x4ec00741398272) (w 0x51e0a3800e8277 0x3a32dc78d001d 0x1e7400746738f32 0x1aae3d4800e8d1b)))) (q (q (q (w 0x3a357c7a5001d 0x1eb400746b98eba 0x3e3d0800e8dcb 0x55a003c00702ad) (w 0x340ab400b8016 0x55e18384ac801b 0x55a256c307095d 0x12ec25641578976)) (q (w 0x12be26184b6895b 0x284225bc4c312b9 0x13244e646f9880a 0xbde2eb82f68e03) (w 0xeaa381c5d50e1d 0x23b422a84190236 0x242438a89391226 0xd8450b47098e22))) (q (q (w 0x1d7607182be8e33 0x15aa3c6c27911b9 0x1c09d4799815a 0x1e641f4479d8016) (w 0xd8422a47998ad2 0x281a3d2c0ed0f43 0x13bc48347a986c2 0x29c4e547ad89da)) (q (w 0x2ac4cd495d800a 0x17dc32e49cd8012 0x17dc38285c2940f 0x285e33382fa9423) (w 0x18fa551c69d0241 0x1b40914aa58bd2 0x27ae20189ea954f 0x2aa62b584050ae1))))) (q (q (q (q (w 0x2862555c6e70755 0x14da556c8b90d46 0x3042f5453783b6 0x2862557c123018e) (w 0x281c17e4ab188ea 0x2ad605383e89567 0xb0255bc4a90ae1 0x17ac34749ff93fe)) (q (w 0x34003864e9573 0xf042b64abb8016 0xe9a55fc223157b 0x2b0603686e78dce) (w 0x2ade11183c1156d 0x22b24e8c22313a1 0x62c1404ac38446 0x1cf406a89f8958b))) (q (q (w 0x3541e0845e958f 0x1a5c05d89f9082a 0x2752564c8b90be6 0x10a24adc24312b6) (w 0xca41d44acb8662 0xf441ae406980d2 0x2b3e5038a0e959b 0x1f0415882b31575)) (q (w 0x281e50382f895a3 0x1142569c8ed0755 0x1d762e1875d0aae 0x28aa2abc5570b85) (w 0x2cc5164ad5845e 0x2b66059842695af 0x1b3256dc2231181 0x17ac3674add8ce2)))) (q (q (q (w 0x2b864b3855a95bf 0x104c28689890d29 0xf2c1b083250956 0x2944051864e8d2b) (w 0x117c0298ae38846 0x2b9e1ec8ae588b6 0x88617f81d70441 0x47a477c32511dd)) (q (w 0x14dc2e74ae981aa 0x173a575c5910a6f 0xd6c22d4aed8b22 0x35452f4aef8782) (w 0x2bce1e0842295e3 0x170c14585730b69 0x11d4071875c95eb 0x37423a84508ebb))) (q (q (w 0x2576056895c95ef 0x1a7a2cac2650b29 0x9c214469f92ae 0x16562ca85ce95f3) (w 0x114a195c6770655 0x7342934677948e 0xba45304a478a1a 0x2aee3e08aba94c3)) (q (w 0x19aa57dc99907a9 0x6242784afd80f2 0x1eda57fc8a10b42 0x123c18d4b0185f2) (w 0xc54224448d891a 0x2c162f686e29607 0x2aea4edc40713b5 0x276c2ca4b078426)))))))) (q (q (q (q (q (q (q (w 0x2c2e50984549613 0x2c3618e83c10841 0x109c21080a707d9 0x149636f8524961f) (w 0x1f2a588c0790bd5 0x1eda589ca03149a 0x2c560f9821b05fa 0xc9c20b80130755)) (q (w 0x169c12c8582962f 0x16341ed85688b07 0x160e2c185a09633 0x199c3e682e91601) (w 0x11bc3af8a610ba2 0x2c4c3e5846d0f9a 0x163e2c7856a94c3 0x2c4e1c1837f0749))) (q (q (w 0xc5458dc53b1415 0x4c2f54b1d8b2a 0x2c7e1d483a5007a 0x1a4e4a986930f75) (w 0x254e0f9821b1521 0xf5a548c53d0f85 0x2c8620984170136 0x1a3a349c6931521)) (q (w 0x105c04d83d7163e 0x225c57f4b238826 0x10142ca4b259212 0x2c9258ecb1d0b9e) (w 0x2c82592c6170d96 0x9ac11a49999332 0x188c3548480964f 0x2ca61e085688d53)))) (q (q (q (w 0xf4a349c6930f8d 0x2cae2ae855b0142 0x50c2e081d105f5 0x86c17f4b2d853a) (w 0x2cb43db8b2f824e 0x1df43df83b30e3e 0x2cb6145847f0ebe 0xea41d2803d06d1)) (q (w 0x2cb459584cd0956 0x19c449386790d12 0x168427784ed0c46 0x1ee43df8a010aea) (w 0x225c4ab85d10cce 0x1a1438889231212 0x2cb623b847b1172 0x1cc2f580b50e79))) (q (q (w 0xec433a8121023e 0x11ec3be87b90f7e 0x193c253801108ee 0x117c06a805301ea) (w 0x1d7c23383df08b6 0x2cb43e3464f88fe 0x1ee43df83b1164a 0x129c2ba847708f6)) (q (w 0x1ef43e5864f0f92 0x183c349840d14c2 0x2c9645c86b70ba2 0x129c596c39f0241) (w 0x14341ad846101aa 0x1f1429e87c30956 0x119c58e851f0a52 0x1c444c785d10c1e))))) (q (q (q (q (w 0x2c943e688b90d6e 0x1f1c2a98a610f7a 0x14c44a98550963b 0x160c275853b1416) (w 0x1ee43df86710dea 0x254e3e687bd08ce 0x14ec505830f0891 0x1f1c38f895307de)) (q (w 0xeb41d883af0766 0x116c0298ae30f96 0x1f241ef846708be 0x2c9458e84a70f7a) (w 0x22e433388970d6e 0x298434985d11212 0x254e0678aca8d27 0x1024530c3470891))) (q (q (w 0x2b2e066856d0852 0x1432571c31d084d 0x1a4a58ec38906fe 0x2b92349c7cb149a) (w 0x1a4c5014ae587be 0x2c9635985c28d27 0x1a4e3e58a4d0d25 0x293607f837108c1)) (q (w 0x2cc616682dd0389 0x19aa599c47f0945 0xcc42134b3580e6 0xb3412e824c966f) (w 0x2c0e1878b029673 0x9ca59dc8f7023d 0xfaa59ec64d0446 0x115259fc4610156)))) (q (q (q (w 0xc942094b4181da 0x2d161e084129687 0x74a5a3c59f0b85 0x2b44e641d388ea) (w 0x2d260598af2939b 0x2bda5a5c35b08c1 0x14c42ca4af79272 0x2d3e1bb8460969b)) (q (w 0x282c1f580090156 0x2d4e121828096a3 0xbe25aac6ff094d 0x121418d4b578516) (w 0x18940d94b598912 0xcbc21341b38c26 0x16f62de850c8c4b 0x25fa5adc5310b9d))) (q (q (w 0x117c23083c106b6 0xa1c12d824e92ff 0x10ac2da4b5d8512 0x2d7e17c8a030516) (w 0x171c1458b150aa1 0x1c7c27d85b10b6e 0xeb41d9842b0f8e 0x1a4c23384a51406)) (q (w 0x174433388b90d6e 0xf3c0608418962b 0xec41d78b3496c3 0x104c1d283ab078a) (w 0x2cd61928b1716c2 0x2d8e22284430635 0x2cda5b2c0510385 0x10b424f4b37819e)))))) (q (q (q (q (q (w 0x1cc57e4b6788ee 0x2d8459a83ab085a 0x2bf61d783b1064a 0x221620383931109) (w 0x2cd618884fb04c5 0x116a5b4c5970b69 0x98455d4b3f967e 0x2c5658a892096d7)) (q (w 0x1f1a5b6c0f508bd 0x101458d4b6f8a7a 0x1f0413185b1062a 0x27403985de9637) (w 0x249c5b8c94d145a 0x156c2b0837b0af6 0x109c1e0831b0166 0xc843dd842115ce))) (q (q (w 0x134418e83250652 0x1f0459a8b1b09d6 0x1a4c3be87b90f7e 0x255c4d384ab0f9a) (w 0x1f245b787c31212 0x16f45954ae78f8a 0x16f65428325073a 0x19c449386cd0d12)) (q (w 0x280c1d883af08ee 0x17dc35884ab094e 0x263c4848957134e 0x1f1c573842b0e22) (w 0x1efc3e68b6f0f86 0x1f24349859b0f72 0x2b9e54387c50f7a 0x1a5c3428afd0749)))) (q (q (q (w 0x2b1c2314afd864a 0x156c1e08afd06b6 0x134427585b10ae6 0x1df43dc87bf064a) (w 0x26fc26844638be6 0x109c1e0831d0ab6 0x35451680b30846 0x1a4c23187bb12fe)) (q (w 0x24244ab89a71172 0x1f0c2558711131e 0x9ec0bd44638a7a 0x109c2748029031a) (w 0x2b9c23187c682f7 0x1f243de8a870f8a 0x164c15485b284f7 0x5a42f4862088c7))) (q (q (w 0x105c1b281830032 0x134426b8b610e26 0x1ee43df832515fa 0x5a634b84ab0efa) (w 0xec42f583f30ce9 0x2dc05a80730ab6 0x4842b984a71406 0x1ee43df85cf145a)) (q (w 0x17cc2fb86b10efa 0x60e48489571172 0x3540c185310f8d 0x2d8c4bf837b0e7a) (w 0x255c4c781690f76 0x22e44848711134e 0x10ac5b787c30956 0x1a4c3e08ae704f6))))) (q (q (q (q (w 0x2a1c3e287bd0f92 0x9ee3668a848307 0xd7c217842d0ce2 0x1efc1928afd02d2) (w 0x5a6255877d0f72 0xca421380b316e1 0xec42688927063a 0x12942bd84eb06f6)) (q (w 0x156c2b082630636 0x2cd452a83c10806 0x269c4ab81690f76 0x17dc45c89090d62) (w 0x2dbc3e184ab0f8e 0x1df43dc87bf0f82 0x1f143e486930b36 0x119c53b87cd08ce))) (q (q (w 0xcb40bd85b682d3 0x60c58a816882f7 0x5a63de87c1150e 0x27a429682c90a39) (w 0x255c2ad418386d6 0xaa42da457b9212 0x1cf613285968e27 0x2a624dfc4f914b1)) (q (w 0x14843354a99855e 0x14341948321007e 0x1f0c25584d10a26 0x263c51187c709ea) (w 0xf1c1e886a3134e 0x1ea445c89090e22 0x1a4c3be87b90f7e 0x11b43e283610f92)))) (q (q (q (w 0x2952563c4eb02d2 0x98c18887c70a7a 0x1ea41e083cb0f76 0x1f143e486930f82) (w 0x1f34563816908da 0x13d43e34263950e 0x17aa573c693158f 0x1ed458581af07a2)) (q (w 0x11ac2348a490cea 0x144c3be87b90f7e 0x189c07681b095fb 0x114c1e8803f0bd2) (w 0xc840e68afd0f52 0x1344289850d0652 0x263c57387c30956 0x1c4435189a712ae))) (q (q (w 0x1df43dc88b91212 0x2a1c3e283610f92 0x2c02585c4eb02d2 0x157411787b3055a) (w 0x16c42db85730516 0x1f0c2558a490f6a 0x242432e895716de 0x2a1c3e287c90bee)) (q (w 0x2926585869302d2 0xd8445c86a30ced 0x29240b48a870f8a 0xf1c566426384c6) (w 0x29262158a888cef 0x2d0a566c0b3023d 0x29dc1314b018796 0xca41908afc84c7))))))) (q (q (q (q (q (q (w 0x2bf2585c4ab06c2 0xeac26b83b1002a 0x12ac1318b0b074a 0x263c54387c506c2) (w 0x1a1435189a712ae 0x1f0c45c89090e22 0x5a63e4816916de 0x2422131c7171601)) (q (w 0x29cc2b5471792ae 0x1c4e2c5871294e7 0xa2c156865f0f6d 0x2bf61f285708cbf) (w 0x1542585c92113b9 0x14d629a8b158426 0x1b0636085310a8d 0x16c42db85730cbd))) (q (q (w 0x47a32fc46d0d26 0xe4422d4b1b8172 0x121c4ee4b71872e 0xf7c5b88b6296e7) (w 0xd245638a5496e3 0xe4c18d4b758842 0x17cc3278a0296ef 0x10ac2fb88b90d62)) (q (w 0x193e0b48a490f7a 0x12cc1928b450ad1 0x8fc2b64b458f86 0x2d9c5914b798b16) (w 0x280c23b89989647 0xc9459183b1075e 0x1a1434b87c71522 0x1eec2fb88b90d62)))) (q (q (q (w 0x1efc3e68a490c9e 0x5a42a9877d0f72 0x1b043d4464f8856 0x2dbc25985690782) (w 0x1a4c2c387c116c6 0x2a1c3e281690c9e 0x1eec5b78b448d83 0x10ac45c86970d82)) (q (w 0x5a432786930b0e 0x2dc45b946c1950e 0x2afc20a499996c6 0x1974083869104e6) (w 0x2a6415787b305f2 0x9845688abb0f6e 0x76c56385b30516 0x10ac53b846713ba))) (q (q (w 0x1ef44cc87bb0b0e 0x1a4c0b4864f0d82 0xf0453346918f82 0x1f0c25983250ad2) (w 0x1ef44cc87bb0d22 0x193c2c38a870d82 0x1a4c0b487c10856 0x12cc59487a88c9f)) (q (w 0x19a43d946918f8a 0x14ec34846c184f2 0x2dbc23681690f8e 0xec43874a498f9a) (w 0x288c1f8809f15f6 0x14ec3e283610f52 0x1f1c27d831b06f6 0x1efc3e08a490b12))))) (q (q (q (q (w 0x1a4c0b485530f72 0x2a2445c86a308da 0xcec57d470f8f9a 0x292624f83a507e2) (w 0x154438f8193160d 0x27c52483ad0766 0xd843d485211446 0x147c3e3853b0f8a)) (q (w 0x16dc2b9858b0b7e 0x1a14351870f0b62 0x17dc45c86b10e0a 0x5a42a987b90f7e) (w 0x1f34236864f0d26 0xe400a866a8e1f 0xf0c1e683b1075e 0x1ea438c8a230756))) (q (q (w 0x1a8c342846d06c2 0x1f121e1c3251172 0xc9426a83c3150e 0x2b9c48487c3134e) (w 0x1df43dc87bf09d6 0x15c411182708e33 0x14f43e184b30786 0x16dc32f828b0f66)) (q (w 0x1f143d483c10f8e 0x1efc48485ef150e 0x1a4c0b4877d0f72 0x1c3c38c846d0c9e) (w 0xf7c5ba43c38f9a 0x15c411186c08cbf 0x2a1c3e3853d0966 0x2cc32f85b70516)))) (q (q (q (w 0x193c34983df0846 0x197e0b483c30f7a 0x17dc35886ff0945 0x2d5232fc65f0f76) (w 0x2b943dd85f70d62 0x193c3de865f08ce 0x2a42360c1690786 0xc343458b21064a)) (q (w 0x1f1c36083b10936 0x11dc23d8ae50f76 0x22e432f869708ce 0x1f342a987b90f7e) (w 0x5a432783c30f7a 0x1f1c27a86908787 0x5a432785870b62 0x277232fc6930786))) (q (q (w 0x2484348c31b0a62 0x197c3de46c187ba 0x14ec25985690d82 0x1f043e384f509f6) (w 0x193c1e185870b62 0x2daa32fc69302d2 0x197c23389dd03b6 0xf0c2c3819b0b6a)) (q (w 0x5a634981690c9e 0x11421e1c24314b5 0xc068464f8236 0x1a4e0cb85028cbf) (w 0x18da37fc0d50241 0x271231bc1fd0c22 0x5f2387c3110b22 0x161238cc4fd09ea)))))) (q (q (q (q (q (w 0x1c7e2ad856104aa 0xc6a3becaeb0635 0x2aba3dfc92115da 0x1182524c12101b2) (w 0x4a417f4a6796b2 0x1ad635a84a2950f 0x2a4617382e31575 0x134a54cc3110925)) (q (w 0x48a0afc4ef02be 0x94c4674ac78192 0x19c437a858095cb 0x2bae1c789aa95cf) (w 0x2bb61f180cd0845 0x2c1e1ed85890ad1 0x922591c0c91125 0x91c1664b2984ba))) (q (q (w 0x2d5631e8234968b 0x2db25b3c1af0a25 0x10041f64b6b87ca 0x2d3618a8b4c96db) (w 0x104a5b7c3cb0829 0x23ec1604b718796 0x8d4320867491f7 0x16d25bac25516e7)) (q (w 0x13f45484b7b8b26 0x2aec2c985b296fb 0x2dfe108821715a2 0x14cc56885c90b65) (w 0x173c44285b095a3 0x114c47c84a09703 0x1d7c3da80e308de 0x1edc21582e905aa)))) (q (q (q (w 0xeb42ea87cd0bba 0x16dc1598a908ebf 0x2b442a8875f11f3 0x1f141b08b7d16fe) (w 0x1f2c3e387cd0a76 0x17742ec85d50f6e 0x2e4506475f8f7a 0x2e0e2e385b09523)) (q (w 0x28625c2c6850db1 0x5a2551c0dd1546 0x2b442a8475f8ebe 0x17743db8b7d16fe) (w 0x1f343e385d90f96 0x10045054ad18baa 0x14c4294831b16ff 0x1bc411789de970f))) (q (q (w 0x93c141855b0f66 0xf041f0841b0956 0x1f0c3e287b501aa 0x16b459f846108b6) (w 0x1f2417182d50ae6 0x173c1c6853d0a76 0x2e1c3df89db13ba 0x1f34568834d110a)) (q (w 0x17543db87cb0f8e 0x5a43e085dd0bb2 0xc94445475f8ebe 0x294c0b447b58176) (w 0x1f1615985b68f87 0x16c23e6cb7d11f1 0x1f343db488b8b96 0x1f1c3e1875f0bba))))) (q (q (q (q (w 0x17643e547b782d2 0x1ed20b4c1690f6e 0x10242cb47b580da 0x11423e1c5b30f6f) (w 0x29c09b47cd81c6 0xfec12b48f98052 0x42c0c281cf070e 0xa8c3f241cf821a)) (q (w 0x6fe0df82cc84af 0x17aa1fdc4411405 0xbe24efc0e501d2 0x9642e14a53853a) (w 0x7e42f34ad185f2 0x3ac2f44b3f83ea 0xe142934b7d81ce 0x2e2614d82f8970f))) (q (q (w 0x2e2e0fa81f90285 0x1e0a5c6c25d0599 0x2e3e3ed800d0016 0x2e3a5c8c3b30e41) (w 0x10042b44b8f800e 0x2ec39f4b938812 0x2e5e20083e8972b 0x2ad2317c0bb0c5d)) (q (w 0x1f6c5c74ab58802 0x2e6617282e1171f 0x2440ce83570039 0x1e0c4668afc9737) (w 0x8fc2c5856a973b 0x2e7e0718954847f 0x117a5d0c0dd0241 0x23e42134ba39242)))) (q (q (q (w 0x101c22f4ba58842 0x2ea61c683be974f 0x2e9e4d68ba70635 0x2eae2148423068e) (w 0x4ea5d6c27d0599 0x100c5bb4baf814a 0x9225bbc46508c2 0x2ec62b8856904be)) (q (w 0x268a5d9c5230b81 0xf7c2b84bb587c2 0x15a412f8570976f 0x9242b84bb987be) (w 0x2ce25ddc3df1772 0x5dc1434bbd837a 0x25ce4b982bc977f 0x58c4bc864704ed))) (q (q (w 0x25e6196831a8c8f 0x5340c6824f0505 0x257a5e0cb5d02fa 0x156a5e1c16502ba) (w 0x254442e4bc58956 0x2f264b3855e978f 0x9c25e5c63303cd 0xd242134bcd845e)) (q (w 0x172c39e4bcf86a6 0x108c01389a097a3 0x25cc0f649a18852 0x108c1968ba692e7) (w 0x100c2304bd38852 0xfaa5eaca9507d6 0xf745d14bd78806 0x12ac2874bd98636))))))))) (q (q (q (q (q (q (q (q (w 0x5644d94bdb8356 0x2f7625588409367 0x2be06f80af0215 0x28a206fc4ab0ab9) (w 0xb141244bdf8b0e 0x173c1c7825d0a3a 0xb1428e4be18a5a 0x11825f1c5cf08ae)) (q (w 0x145c2e68be5858e 0x1e642d988dd17c6 0x2f8418d8b6306a6 0x161c2b58569015a) (w 0xb5415a45179726 0x5540a78bc70492 0x15a4056859b0a2e 0x1e7228bc5870ad6))) (q (q (w 0x237412d84c505ba 0x145c2da819b0b62 0x161c2b58569015a 0x2f8619283a88a2f) (w 0x253248cc91903d9 0x2f9e05c8be380fa 0x18ba48dc1631235 0x10525f4c833064a)) (q (w 0x25c43af4beb8192 0x1fe406d87748ebf 0x2fb60c985b292e3 0x2fbe43283250755) (w 0x17425f8c1db0a39 0x17a43134997932e 0x1c3554bf38362 0x1a5fac8590016)))) (q (q (q (w 0x1e725fbc2070402 0x71a5fcc2070402 0x1c3c341c783aa 0x2fee00687f30016) (w 0x1c005800d0f15 0x2aa44694bfd9012 0x1ad42d24bff8ad6 0x202c19288028d6b)) (q (w 0x300e20183e89803 0x1164602c1db0b9d 0x6340f844598df2 0x11bc3bd46f98326) (w 0x12dc2b5477b88da 0x1de42208736980f 0x211c22087489813 0x14165e785049817))) (q (q (w 0xe92606c67d074d 0xd841d34c0f86c2 0x304e1f189a29823 0x1a8260ac31d0755) (w 0x2b4e227831d15a6 0x305e15882b3000d 0x1dec3b5847f1091 0x30662af87548ef7)) (q (w 0x306e29d853d0965 0x2af260ec4ab0fb9 0xacc17f4abd8ae6 0x108c52880d0983f) (w 0x16d41a98a7a9843 0x29ec2db4c238b66 0x308c2cb84090622 0x309e18a83be984b))))) (q (q (q (q (w 0x2c9a614c3251509 0x2602593c2530132 0x14c0804c2b84ca 0x30be2ee8a02985b) (w 0x16ca618c1930aa1 0xd842294c338566 0x30de1dd831a986b 0x134261cc0fb08bd)) (q (w 0x1419a46818d02 0x2e5a61dc3ed161e 0x6ac2874c3d96c6 0x23d647a81ea987f) (w 0x31062ea85d910fd 0x2aca621c2ad0501 0x1c52622c5dd0526 0x1d02453c4ab114e))) (q (q (w 0x31263fe8c47886e 0x2f1a625c2ad0b6d 0x10cc3ab4c4d8862 0xaac17f4c4f8862) (w 0x2b41274c51840e 0x315612f856518a7 0x315e1a7853f0a05 0x22ae62788ab106d)) (q (w 0x2952627c25f0501 0x1d5262cc4210692 0x2941274c5b8866 0x3a62ec2870502) (w 0x214460b800b001a 0x16da60bc2b30562 0x22aa62fc4210692 0x2e3a630c42b0b6e)))) (q (q (q (w 0x2e3a631c2170422 0x1f52632c20f042a 0x1c42f54b95972a 0x17c1774c678cea) (w 0x2ad620d8ab498d3 0x29ea5e8c40b17a1 0x175c17d4a7b898a 0x14d61dc853498d7)) (q (w 0x19623cec00d0f39 0xc4c59a4c6d8ba6 0x294e2e98a52966b 0x317a637c5dd05f1) (w 0x25245404c5f888a 0x2bee1828afa9503 0x2b9a387c3190e1d 0x4c45f94ae78982))) (q (q (w 0x308e4a88c2297e7 0x2b42500c5d31401 0x4bc5e14ad18bae 0x1eb625e87ac9787) (w 0x20a030c06118d1 0x2ef2040c0810006 0x175c44740838012 0x31a62eb8996977b)) (q (w 0xc941d9806f0751 0x2fee3f98bfa98e3 0x31ce55485990ad5 0x2d7257cc02315f1) (w 0x140804c7582ea 0x2e43a04c778006 0x7c263dc7cf18f3 0x119c22f41c7838e)))))) (q (q (q (q (q (w 0x31fe25584d298fb 0x1352640c3b30e69 0xa9c55d44d5864a 0x140be4c838556) (w 0xc944354c85849e 0x322612e8282990f 0xa1a645c335084d 0x5dc6114c8d8046)) (q (w 0x15aa648c287191f 0xc8c50a4c9389ca 0x16cc12f8282992b 0x2c00686e4992f) (w 0x20e264cc85d000e 0x144a64dc8350aea 0xd5c0194c9d86c2 0x327e1218bfe86af))) (q (q (w 0x12ca36bc6d70a25 0x2d4c650cc7302e6 0xf2c2ad4ca38486 0xf0c0c58b52994b) (w 0x21642ba8860994f 0x3409e486190ba 0x32a626180070016 0x4da655c23b0f39)) (q (w 0x165a656c00b001a 0x15d443a4caf880a 0x15d43f24cb190f2 0x32d61ef85689967) (w 0x17aa65bc3df14a1 0x17aa06bc0d901ae 0x3ec2304cb9816e 0x32f61b88a949977)))) (q (q (q (w 0x32fe16682db1955 0xa0a660c0a30599 0x330e1218b530052 0xa40b88cab0505) (w 0x10a41a389aa998b 0x9464649ab8846 0xd3c1a685b6991b 0x90c11d8596869f)) (q (w 0x33261ad8464998f 0x31f2665c0cd0505 0x5cc6554c7d8782 0x27ea666c283050e) (w 0x28ec6364ccf8836 0x2af42e14a3b8ba6 0x1a8c3828abd88a2 0x312a636c8b90bee))) (q (q (w 0x334e27e8cd18f86 0x16da66ac4311405 0x9ca66bc5b30f6e 0xac46544cd9845e) (w 0x32a2619c5b31866 0x28a266dc2a9055e 0x1a141d54cdd84ca 0x1544d24cdf9172)) (q (w 0xad42da405180a2 0x2c006873a99c3 0x338e3a680070e9a 0x340058007001d) (w 0x1c09c4ce590a2 0x32a46394ce7801a 0x1542674c2ad0556 0x36c3b5438d871a))))) (q (q (q (q (w 0x1572675c121118e 0x1bae2558c3f0dd6 0x1ba40f34ced845e 0xe8c28946e98aba) (w 0x1b0c4c481ed09ae 0x6ac15e86551216 0x1a3467284ab02c6 0x14fc29e853b1576)) (q (w 0x2fd416a8bfb045e 0x1c654879d1266 0x166c5e3800d0016 0x2e3a677c2e305ce) (w 0x1c09b8cef0502 0x2f1c005879d001a 0x33be17182e70b36 0xafc0d580db0ee5))) (q (q (w 0x33ac30388fd057a 0x33ce2c385b299e3 0x85c60f82e90251 0x24d42504cf599de) (w 0xd3c1dc831a99ef 0x53c2e485910aa2 0x16cc67784fd042e 0x33be67784fd19ea)) (q (w 0x58c61f899104e1 0x33d61b089fc9323 0x14cc55dc53f1575 0x33e667782b30562) (w 0x264611784ab1321 0x1a344c882d517f5 0x24cc3558cf90a7a 0x1e74006800719ca)))) (q (q (q (w 0x14cc5c78ca90016 0xa2c263851f0a52 0x33bc15982ad0562 0xe041fa8adc99f3) (w 0x157419e818709e6 0x134c26b85130ac2 0x12ac0d5899103ce 0x19244c486c31216)) (q (w 0x8bc138864512ce 0x14ec60b464582c6 0xb545fd86498c8a 0x196c346893317ea) (w 0xa2c2cd813b0ce6 0xacc65482ad171e 0x2fd24c8ccef0562 0x192646e89330c92))) (q (q (w 0x2e3c145859b0572 0xac41598ca9055a 0xb543f94add99de 0x12e440d884d15ba) (w 0xacc1588991000e 0x19245fd499199de 0x12e440d884d05aa 0xa2c2cd89910016)) (q (w 0xacc65482ad171e 0x2162324ccef0562 0x173c3228493196a 0x166c174853b19ca) (w 0x32a41568b8f0516 0x213440d84b9062e 0x13142d88319088e 0x132416a8bfb0626))))))) (q (q (q (q (q (q (w 0xacc67c8649001a 0x2aec29e8cef0562 0x192667782b30562 0x1d1a4c8c53f02d1) (w 0x1f7a55dc0c90172 0x192256ec7cf0356 0x17641fd464985ce 0x1d5260bc74107f7)) (q (w 0x11bc3ca4cef87f6 0x3400386b98d72 0x17644524cf98016 0x33f606e876299f7) (w 0x33fe3a080bb0fd9 0x1d3a55dcabb1729 0x30443ef4b958172 0x34003868c9a03))) (q (q (w 0x2fd2681c84d0016 0x58c2f84bf5801a 0x2f2e5e585d09a0b 0x341e3f2816310d1) (w 0x22025d5c3df1755 0x2202684c34906a6 0x3162685c345069a 0x2bac4f5888109b6)) (q (w 0x26b44d28d090636 0x227a686c3df08be 0x1f41d54d0f80fa 0x9d2689c3251a23) (w 0x36c58d4d158192 0x134c2b989d09a2f 0x17bc4d385a311a2 0xa4c17c49d1912e)))) (q (q (q (w 0x346e11682769a33 0x13040c082590285 0x347e27c87c49a3b 0x34864f285931285) (w 0x48a2f8c07d0be1 0x34960598d2380fa 0x1bda693c0710bd1 0x95411b85810c82)) (q (w 0x132426285b08b03 0x26764ce880e9a53 0x23243ef816310c5 0x64c10f4d2b83d6) (w 0x34be2ed88769a5b 0x23c0458195043d 0x34c614a8ab2832b 0x14740c1854316c9))) (q (q (w 0x2d96121856c8a3b 0x34ce25b851b0389 0x114a4dac1511369 0x1ac09048fb91f6) (w 0x199c6374d3581da 0x34e623b86709a6f 0x1d1c69dc2a318dd 0x19d269ec5d10cce)) (q (w 0x28c269fc47b08ee 0x11ec69c4a31887a 0x35062a98c5c9a73 0x261a6a1c9ed0635) (w 0x29a42b84d4587ca 0x25943a34a69848a 0x351e4c4850e92cb 0x280a6a4c34b0119))))) (q (q (q (q (w 0x34fc2fb8705168e 0x294c17c8a310bda 0x17dc32e85f70d62 0x35361f883d49a97) (w 0x16ca6a7c0e90bbd 0x175c5034d5189ea 0x149630985249aa7 0x1da26aac0b31299)) (q (w 0x1eb42694d5781b6 0x356e1ce84d09ab3 0x35762b88aa907d1 0x114a6afc3b30e19) (w 0x2af2284c5c50a12 0x20ca55ec9231272 0x5640f84d618a7e 0xb0447f81249ac7))) (q (q (w 0x162c15885b491ff 0x359e23f870c9acb 0x19aa6b4c0c50bbd 0xffc04a8013067e) (w 0x12942e18387006e 0x42c090811f0946 0x17cc35b8705021a 0xafc32b86510c06)) (q (w 0xde2ea80db08fe 0x1754076846d1675 0x43634e8a18812b 0xe1e32e86051635) (w 0x200c1ffc5dd140d 0x1f5440187470526 0x16161fa85848c07 0x2aca6b5c22f0ca5)))) (q (q (q (w 0x19244194d6d83e6 0x35c617387909adf 0x281a6b9c0c50245 0x147c2f04d758516) (w 0x17443338b5e8bc3 0x135c19e84f296bf 0x2e6c2a84d7789a6 0x1f446d87469af3)) (q (w 0x22e42f987bb0faa 0x9c23a3c8390baa 0x1d1a6bdc29702b6 0x3946a747479ac2) (w 0x35a26bec5e71a9f 0x56c1124d69817e 0x8960d181a902c2 0x9d224fc43d093d))) (q (q (w 0x11b42e14d7f9306 0x265e0d589969b03 0x15826c1c53b1065 0x145a2c2c55d0b0a) (w 0x46c6bf4d858962 0x20c26bfc2c103da 0x6ac6bf4d879b06 0x18cc3268d871aff)) (q (w 0x58c38885d111fa 0x35c61718d709b13 0x88c2b5857312c9 0x20c42588909112e) (w 0x1c4447e86331afe 0x362441785d10c9a 0x260c13844b18bb2 0x17642e8864d0962)))))) (q (q (q (q (q (w 0xb041748d568963 0x1e3c4158817044a 0x265c2a08830844b 0x362441784b1044a) (w 0x8962ec871111fa 0x1572258c9831799 0x1af40a181570af2 0x1af407285e88d7b)) (q (w 0x6a40d184b102c2 0x26344cb82bd1af6 0x19341128835045e 0x1c442e888fd12ce) (w 0x1e3c41588171b12 0x35843dd87d50fda 0x20dc2ec86030e8e 0x12c627c8c32844b))) (q (q (w 0x180c3a38d6f0449 0x1af603b8d26844b 0x9223a3c1a303cd 0x1c5c2ae4965815a) (w 0x260e03e81ec8e2f 0x20c2092c8bb0249 0x22f40f44d27932e 0x11b40768abc9aaf)) (q (w 0x20dc2ee8d3c957b 0x35be69c8b8a9a7b 0x2af6076890d1579 0x79a6bdc36114fd) (w 0x3944678bc303f2 0xaf4160825301d2 0x35fe0d5889d0ca2 0x170c1fa80a10b01)))) (q (q (q (w 0x24e449182bf08a2 0x3b4463860711fa 0xee461b4d8988da 0x48c46181ec986f) (w 0x19741118605113a 0x230e2ee82f911c2 0x17862d985e10aa1 0x26b462a84470b69)) (q (w 0x13f427d8a5b0636 0x30dc112882d0bc2 0x27fc41680d513da 0x230c1458d7f0e0a) (w 0x1c9c29e8c1b105e 0x18a44b681f303ea 0x205c29d88310356 0x1f46c488291056))) (q (q (w 0x166c2a98d610f76 0x99c2ee88391a7a 0x178641987ed044a 0x2b92461c1ab0579) (w 0x25b616082bd013a 0x27fe2ee8a7d16bd 0xda419083b10749 0x1b321d2c67b0cea)) (q (w 0x134c6bb833d1a72 0x35d253ec4ab114e 0x17744474ae58bba 0x17dc38289fe96bf) (w 0x1045e149ff8bba 0x269c160851314fa 0x17d40fc81f5131e 0x1c4448482330452))))) (q (q (q (q (w 0x6ac4cb85d1177a 0x20bc41884ab13fe 0x205c419853d0a76 0x20d42cd85dd1056) (w 0x20e43f68d610f76 0x178640185e11a7a 0x27fe611825f1849 0x158253ecadb057d)) (q (w 0xd4c3494d3d8956 0x16d2349c61b19e6 0x118c2c9850306a6 0x35fe03783a69aeb) (w 0xbe22c7c23d0b1d 0x2c142934d8992da 0xe043718526960b 0x1c444c785128dc7))) (q (q (w 0x1eea6c6c4ab1b17 0x1b8c61f47bb9ac2 0x8a42558d8d0bda 0x197447e898f1b12) (w 0x17dc38881f903ea 0x20ac4178997111e 0x177411282670f1e 0x20ca371c7ed0356)) (q (w 0x16ec3dd86e30a7a 0x17844018d831062 0x1b8e3678d768bc3 0x9841404d618bda) (w 0x1f44634d8384ba 0x363e35e8b8a9b13 0x31726c8c8bb1b11 0x2cc1434d9382de)))) (q (q (q (w 0x7b46cac12302b2 0x36663078d889b2f 0x211a11ccaa50471 0x2292552c87f08da) (w 0x227c2534d9b8766 0x17942fe80f09b3b 0x48c45e81ec81e3 0x1f8245ec1a10bfb)) (q (w 0x8e26cfcb8f09fa 0x29b211cc133013a 0x245c52f4a6d8856 0xc944bd49178192) (w 0x1cc03c80f09b43 0xc6c28085b69b47 0x369e5f181689b4b 0xea26d4c3b30e5d))) (q (q (w 0x22944a686850822 0x3741c54dab9172 0x36b61d984a68717 0x16cc2038353088d) (w 0x11b45084daf8b6a 0x25d412b873e9b63 0x25d44cf874284af 0x36ce1498758933f)) (q (w 0x17cc6dac0bb1a45 0x2c6734db79172 0x36e62c3879899cf 0x36ee351840f08a1) (w 0x36f6006800b0205 0xfc41be807718cd 0x11442298ba107a2 0x280c49c833f0c1e)))))))) (q (q (q (q (q (q (q (w 0x11bc388870d0ba2 0x1ac3994c6781ba 0x84c10c879c9b7f 0x1de4633887a9b83) (w 0x370e412885b0f56 0x213c40f879f18cd 0x28b26e2c86f0ee6 0x36ee50188b91b76)) (q (w 0x10521c5c46f0715 0x280c5168697089a 0x252442c444d9172 0x2fd642c8bf49b8f) (w 0x18a26e4c42b0335 0xa026e5c1fb00de 0x1c0058dcd826e 0x374603787249b9f))) (q (q (w 0x1ca2511c3611445 0x210a6e9c73508da 0x1b726eac77501ba 0x19c45c54dd78bbe) (w 0x484237810c9bb3 0x3754421886d00fa 0x11bc551410d8eea 0x11f423c86749bb7)) (q (w 0x20643d4881e9bbb 0x17744014ddf860a 0x378e3078ba09bc3 0x2f826f2c0ed1b75) (w 0x377247ac16311ea 0x292455084a30762 0x287a6f3c5f30d6e 0x194a460c2231182)))) (q (q (q (w 0x5cc62e4de98446 0x37b619c8b209bd7 0x231a6f7c1ab1471 0x2ef451c85f303c6) (w 0x16826f8c0ed1172 0xa1a6f9c4c1097a 0x7ac17e81590516 0x37de27a85b69beb)) (q (w 0x114a6fcc0e70cd5 0x1c346fdc93906fa 0x296a6fec46b0e22 0x319c41a4dff9956) (w 0x20ac3c788290ed2 0xb640054e01902e 0x381607687ce9c07 0x37326e7c79d1b9d))) (q (q (w 0x25dc4384dcd8276 0x381e2fd80ca92ef 0x2aaa704cd69167d 0x28b2705c3010606) (w 0x1dc35e8b7d0182 0x37c62eb8df09c1b 0x1dca707ccc70b69 0xec424f4e1186c2)) (q (w 0x114c33b8450893f 0x13560b184d48cef 0x17a2709c32509ad 0x1b7c2934e158076) (w 0x10bc1d888a49c2f 0x1c00686ae9c33 0x20844834e1b8016 0x210270ec7a310a6))))) (q (q (q (q (w 0x237270fc87308da 0x38862b4856b015a 0x16ca387c70f1b49 0xf143354da58b16) (w 0xd7c1d881651c47 0x2d84453841306ca 0xc942188d1317c2 0x2424489871511da)) (q (w 0x29760d58a5c86bf 0x389611182430fd2 0x105a713c5630b65 0x160a64ac415192a) (w 0x11a437a867509da 0x2a245018e0d0bd6 0x1dc0388c950182 0x244c2fb86fb0862))) (q (q (w 0x11ac50145839212 0x29d22c1c4310b06 0x11bc3b246f58356 0x32562378a1894eb) (w 0x1b5e0d586d714fd 0xd9e075836708a9 0x482706c16318fd 0x19244384e2981b6)) (q (w 0x1cb2715c87310da 0x38a269ac7f71a6a 0x38b63fb877300fa 0x38be3f7807d19d5) (w 0x38c617382e31951 0x38ce23788f71741 0x326271ac4f91c61 0x15aa71bc2e705c6)))) (q (q (q (w 0x2e7c4234e3984ca 0x2e7e3fe88710ef2 0x21e271dcba11c5d 0x6ac4364e3d8baa) (w 0x231c3ff4e3f8ff2 0x373e0068dce9c83 0x1d8a4b9c1ab12e5 0x390e6758e3b9c76)) (q (w 0x1c7638e8e330e51 0x2102719c3710289 0x36243a04d359a6a 0x2ec2264e458e92) (w 0x1c3ca444d8866 0x386a3cac00d0016 0xc944324e1b90aa 0x1ac445b84a29c8f))) (q (q (w 0x36244214e498c0a 0x3b43fe4e4b8ff2 0x20f43ca4e4d908e 0x393e22087fc8f2b) (w 0x39466058e451b12 0x1c6a6cacd9503d5 0x12941d987330882 0xb743f44e538946)) (q (w 0x1fb44f082be9cab 0x395e6d488a493c3 0x39663ac844110fd 0x1d0271dc07d1c75) (w 0x11fc3bc4e4f9c9e 0x128c2368c809cb7 0x11fc3ba4e5d894e 0x366435d4e5f90f2)))))) (q (q (q (q (q (w 0x394c2368e589cc3 0x1a94307811e9cc7 0x396e72d887e9ccb 0x20ca72ece631cb9) (w 0x307a731c7530866 0xbfa733c215024e 0x39ae10a8e69824e 0x3342736c3b319f5)) (q (w 0x5340c5819716a6 0x27fc1434e6f8556 0x39ce44884a29ce3 0xaac4784e759146) (w 0x39de5008bf491e3 0x20e441b8c9b0b85 0x48434e8c349cf3 0x296c535879c9cf7))) (q (q (w 0x34a73ec53d1836 0x296c140828302f2 0x3a065e3879c9cff 0x2b2650184671591) (w 0x3a0e17282e10f29 0x367603e8da91b39 0x38c4742c79d1265 0x3a1e2c38c0505c6)) (q (w 0x111a3cccb930f31 0x33cc30d8b930a02 0x1394535800c9d13 0x2d4c1e182d11cfe) (w 0x29ae15689510486 0x2d144fd851b12b5 0x34c004895d0146 0x2d4c661828302e6)))) (q (q (q (w 0x38c45c9495b8486 0x33cc30d8353088e 0x2b262198ac89cff 0x15c40b883e501a5) (w 0x3a2e1558a650506 0x1fb401b82e50ed1 0x20e43c788171056 0x16a429a4e8d8f22)) (q (w 0x317c5838a550636 0xc545054e8f8992 0x4a474785990e02 0x13243ce89d705ca) (w 0x8f47468cb507be 0x14f42598a5b0446 0x317c7394e918a76 0x181404686b10066))) (q (q (w 0x2cc59d811f075a 0x83c02c804b1346 0x444094810118ee 0x119422d80d508ce) (w 0x51c0678a828203 0x1e744eb810106e2 0x268a080c3df1292 0x4461438429005a)) (q (w 0x119c08f86fd1ce5 0x15c237ec45b01aa 0x3a4e6218a8389ca 0x2202713c4d91c4d) (w 0x10a274acc4b09be 0x13a274bc28709ce 0x16a413e8e99883a 0x3a4c7138cb51d2a))))) (q (q (q (q (w 0x2a0c1404e9587be 0x1bf637e84649507 0x367409384070931 0x138c6a14e9b8856) (w 0x282c74d8881065a 0x275c37e836d00a6 0x2a0c11e879d175e 0x252474b80b31d2a)) (q (w 0x151c41983df12a6 0x2e4c5404d4383be 0xc442048a549d37 0x234c205845a9d3b) (w 0x3a7e5ff856d0a32 0x2d645c9851908b5 0x268c63b832f0892 0x9e45d584290846))) (q (q (w 0xf7c4a485411d3e 0x138c5c984489d3f 0x9e42148423065a 0x3a7674e88d29d43) (w 0x234c18a840b1415 0x914080883291a7 0x350c2a08a5b047a 0x4060ef8db71d22)) (q (w 0x32d2693cd270fd9 0x88c69383df1d3a 0x14f429d84b318e6 0x3a7a6a1c2ad054e) (w 0x2a4c2244e91855a 0x108c3bf832d00a6 0x9e44a98bab0852 0x15a42b684b3048a)))) (q (q (q (w 0xf7c4a48e9111a6 0x4041568d431066 0x26f41d341019b6e 0x6ac11183b3057a) (w 0x1fb44188e8b0e4e 0x118422f835b07be 0x2cbc087811700fa 0x14ec17f84b305e2)) (q (w 0x52c0a682170a7a 0x40441989bd8556 0x29b44404a939b6e 0x317c08f83350c0a) (w 0x116c37e80d508ce 0x33c0668e33134a 0xf7c2a081110166 0x39ca6a1c2ab14db))) (q (q (w 0x14c22f84671a1e 0x2cc74a86fd175e 0x151c4a98e971506 0x350c1ef82ab03be) (w 0x36dc08089bd1526 0x52c0a682f08203 0x24e461a8d86937b 0x3b42368d890c0e)) (q (w 0x2a4e41488390fda 0x2a7c2d984450a05 0x224c7174d87855a 0x3a2e35d860f1c76) (w 0x3674093877b0946 0x140c0598c4b0856 0x361c62a8c5f0222 0x296c11e879d13ae))))))) (q (q (q (q (q (q (w 0x14ec0ef82ad12a2 0x6ec5f84d878a82 0x77c52d813b1c36 0x83c0ec808c8377) (w 0x3a7e172812897e3 0xc4c3ce89d717e2 0x7c21384491136 0x33c6468287005a)) (q (w 0x2fec23689fc9d47 0x39ca4fec7950f62 0xb94745c77b1d16 0xd6c05989fd1d4b) (w 0x3a8c0be81bb050e 0x77c52d823d0ace 0xf8c6c385410a76 0x193c71741bb87b6))) (q (q (w 0x1ac4307869b1c86 0x1dec7458e730d76 0x193c1728e1a8c9f 0x14ec1e081bb054e) (w 0x4046db8a931b0e 0x396404a8c0a8377 0x49c6d48d9d1c9e 0x1e7405989d71d16)) (q (w 0x77c52d8111047a 0x1f46d48936812b 0x38ec7308e2e8c9f 0x1dec73986bb0c1e) (w 0x193c107808d00ba 0x10ac2248315077a 0x108c18e832f0696 0x9e44d189a10852)))) (q (q (q (w 0x3a742b4856d1952 0x6ec4a48095054e 0x2a4c29d85411b0e 0xde202ecdb70202) (w 0xa1c1cd817d0006 0x106c61e854d092a 0x16cc17281d903b6 0x39f452d8c55153e)) (q (w 0xf8c15689510a7a 0x2ad42708c4a812b 0x6ee15682831886 0x16cc20d84e1050d) (w 0x151c0dd8c55153e 0x4a204ac2ad012a 0x15a44eb82e51d1e 0x254429e8c1b1cfa))) (q (q (w 0x137c210432f855a 0x16a474c43799896 0x9f4713856906f2 0xcbc2a38e971506) (w 0x27f204ac2ad012a 0xcbe3ca8ce506c2 0x1ffc3b18af70fdd 0x1f47218cf10c0e)) (q (w 0xa1c059832f05ca 0x88c11e8ea302fa 0xf6c1e081df14b6 0x1ec423687a8865f) (w 0x36b21bcc79519ca 0x394c72e8dd31816 0x1ac45198b9e89bf 0x1dec303860511fa))))) (q (q (q (q (w 0x38bc0768a268a9b 0x1dec2a68e511c76 0x139471c8c728a9b 0x1104513464f8502) (w 0x3a0449bc46d01da 0xb943ca87b117f6 0xf042a6864f047a 0x77c6db8a93012a)) (q (w 0x3262327c10100ba 0x1e543d88bfb126e 0x26867208848926f 0x193c15382e5126d) (w 0x2a4c04a83c10a9a 0x40402e81df1b6e 0xa9c17283788c9f 0xf042a6864f065e))) (q (q (w 0x36dc549805d012a 0x1e72197c1df0202 0x2a0c059823d1d4a 0x2a4c02e80951d2e) (w 0x25240ef81011b6e 0x10821bcc53d065e 0x15b427185990812 0xde41538ea117fe)) (q (w 0x36dc549805d012a 0xde619781df0202 0x2a041888b9314a9 0x25419783790966) (w 0x40454981df00ba 0x227c26f405d9b6e 0x399c6ce409580fa 0xcbe68f89bd0856)))) (q (q (q (w 0xcbc04a8e6b1d15 0x5cc14380b30a7a 0x39ac04a432f8556 0x306c2b84379937a) (w 0x10ac20d8d9d0a9b 0xaac0a58a65124a 0x2ad454f45998166 0x13f40cf464f98aa)) (q (w 0x10842158d9d042e 0x193c62f83350062 0x2cc067859904fa 0x31542d945998556) (w 0xa1c08881910c9f 0x26f473385990506 0x26f2197c32f0556 0xde210ac2151cd2))) (q (q (w 0xde619782ab0166 0x14ec1b983910719 0xe346d483a6871b 0x7b40d0805706b6) (w 0x1aec35886330cfa 0x43c03e808109be 0x26f417f8215022a 0x5c40c5877f03be)) (q (w 0xa1c12281590322 0xcbc15583790506 0x4046db8a9300ba 0x1ffc076884880bb) (w 0x393c50f8c088203 0x5346508a64822b 0xde61538ce8865f 0x146c3078ae913a9)))))) (q (q (q (q (q (w 0x106c25189fb0d76 0x2ba21c6c0b30856 0x4dc35d81c10c1e 0x1dec1c68c4b1ce6) (w 0x350c0c880cd05a6 0x14ec2a083c312b6 0xa0c0598cc316a6 0xde612182d106f2)) (q (w 0x296c74a81bb1d25 0x6ee12182ad14d6 0x6ec63982d11951 0x12ca0ddc243059e) (w 0x125c1568c9f09ca 0xde40dd82430506 0x334067813c8377 0x256c1ef8ab4871b))) (q (q (w 0xa0c2598c4b13f6 0x29940b981911946 0xde416781bb0556 0x1760ef805d0486) (w 0x6ee4d6836d13ed 0x302c604875d10f5 0x128c7278e590882 0x23f449c89230d62)) (q (w 0x1dec09186070c0a 0x25604a8b2f00fa 0x137e3d88e771931 0x334228dc0b317c5) (w 0x1cc22ccc2ad192e 0x974127475d8766 0x77c38c889f800a 0x24dc27089fe926f)))) (q (q (q (w 0x254414182870b32 0x3a5c0be4599855a 0x93c7468005015a 0xa0c143822304ba) (w 0x36dc02e851b03be 0x22ac5008834926f 0x268a4ebc839106e 0xa2400280ad0a7a)) (q (w 0x110426f49f796ba 0x287439944df9932 0x1d742308a0101aa 0x394c25384671902) (w 0xddc0ee808d1146 0x112444d830f0aa2 0x109c215840107da 0xb401289a90422))) (q (q (w 0x137c0018005003e 0x27dc29e817d0a0a 0xa2c153853b13ae 0x146c2cc81df126e) (w 0x2fc200fcdb700ba 0xc6418a879d077a 0x108c1a588d70892 0x2405680850852)) (q (w 0x21d2012c283049e 0x7aa042c8791402 0xa9c64441dd80fa 0x128c0428e5a8697) (w 0x7c4488e56877b 0x141602e851b0b32 0xa1c0bc834b0049 0x166400f81df1066))))) (q (q (q (q (w 0xd2e6db805d0a36 0x39cc1de84411cb5 0xa9c26f82e51146 0x16641a583bd8516) (w 0x141400f805d0a36 0x1ffc0d588728697 0xa1c44f817c8a0b 0xd2c1de81df0506)) (q (w 0x17428d8599003e 0x177c1d88926803f 0x20843d1885308ee 0x4821a5c38310f2) (w 0x17cc31981ed007e 0xef603888b90ba2 0x1ffc3fd828b1401 0x4840ac80e9050e))) (q (q (w 0x17cc1a58071077a 0x229450180b5016e 0xef643b8be31172 0x25745ae802d1781) (w 0x1d760a68dea8b33 0x14ec29c839108c1 0x1ac425383ad0aa2 0x25609180950c0a)) (q (w 0x25740888d9b0e4d 0x1f404a80b31782 0x1d740a58db703be 0xbfc08b810f042a) (w 0x33440b889bd042e 0x5341558c5d0322 0xef204ac05d003e 0x2540a78c250a36)))) (q (q (q (w 0x1740a68c5d0eba 0x108a04ac01f0556 0x25340598bc112ba 0x3184625873300d6) (w 0x77c62e81710322 0x10ac155875d029a 0x25422082ab042a 0x37fa00fc05d003e)) (q (w 0x256156895105a2 0xc01684491749 0x1e440be83130632 0xb44143823b1956) (w 0x137a087c09514b6 0x85614582a705a2 0x2546db851b021e 0x1740ef801f0a7a))) (q (q (w 0xe461688caa821f 0xab416784e119a1 0xab44a883911886 0x137e1698128877b) (w 0xa0c1c8c8550721 0x7c1de851b042a 0x21da10ac10f00ba 0x39c452d4085810a)) (q (w 0x296a1dec2ad12a2 0x2121c8c1df0722 0x1741de83910516 0x77c0878215003e) (w 0xd4c5b443918a36 0x8ec66885030622 0x334a1dec2ad14b6 0x14e2393c2ab029a)))))))))) (q (q (q (q (w 0x9040a2855106da 0xa0c23081710322 0x2cc29d80d5050e 0x17cc03e8be30242) (w 0x22e41d684670ef6 0xb4c0a588a51406 0xd2a44dc2ab042e 0x229450180b5016e)) (q (w 0x9043bf803517c6 0x146c143828302e2 0x7c1c8889b0556 0x1ac41d98c0c8697) (w 0xdf4020866a8723 0x109c18e83ab0752 0x2cc05a80b70242 0x10ec2158be300fa))) (q (q (w 0x1eac41288ab087e 0x17cc342844110b6 0x8541de889b9172 0x7c02e81df021e) (w 0x1c9c44d401f8696 0x43e00f834b00ba 0x8562158d1f10ed 0x10142158c591065)) (q (w 0x10ac62585b50b2e 0x85444d82ab029a 0xd2c220801f021e 0x38da00fcdb700ba) (w 0x1f44b9405d8c92 0x1e7400389ca821f 0x306c2c782e7042b 0xba4249434b8a7a)))) (q (q (q (w 0x132418b8911196a 0x146c6b88b190696 0x38b21a5cc1b03be 0x17d471d8e2f0dea) (w 0xf7c45c85d10be6 0xa0c1118d270222 0x10161ef8110877b 0xaac174851b0779)) (q (w 0xb5429e853b0696 0x165e171824e8697 0xba422f811113c1 0xb8c127895d0152) (w 0x85244dc2830446 0xa9c15582e71222 0x119c2fa851b1136 0x77c29e8a030ba2))) (q (w 0xb546db801f0696 0x2cc47f4215803e 0xba460483bd01b6 0x14ec0ef89771c9e) (w 0xd2e324807d0a7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(14,62871522110316105037914252),(15,9298028308491600781337),(18,1520416684362755748487938721624607791077735582477185065094),(23,954875282531164297),(27,37782621509041917975085085),(35,6494024117452704669832),(40,1094495120404078731),(46,1139543209829269624),(48,7564029863616033464461),(52,1504258905759424519),(64,11678122127),(65,8929066404873044705419),(66,9298276038914215706680),(74,75264118642582117221253288),(87,10478165015062468829203),(107,15089733908563463725062),(111,13651113095330943262770),(120,1825580289944514897476308764278790),(128,1135026965348057115),(130,119859250954395),(131,3383607),(134,1080992568060379183),(135,481917599077490726),(136,8486470663287348846742),(138,10552654605134502502422),(146,70370489188366),(150,80273610948643),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(164,99515601338502),(171,194620672491619),(175,13208413748962376736809),(180,1425454),(181,10847144907794660253702),(182,10847144912192706764806),(189,616564265785070719723181252782),(190,1035923583082487942),(193,9335110971468977643707),(202,4868293345967603203088656224075916),(205,136905573990569),(216,10994520702001000833034),(217,2150183021712667094620374800023562),(218,10994736881380184383498),(221,66196437179726253586579478),(223,1058448728716075162),(224,8966176068551893532811),(225,837765199746654346),(226,1053937981860438154),(227,70729023428980979499384970),(231,3166841946426044148032764345832170247262806042),(233,68457777383735339923533166142359355421),(238,166029477404710),(266,72844901899222966121914393),(270,7084382987553988771984),(272,72542670448848202592682128),(274,117660227911766),(282,11289668611578937106450),(283,11289920813158069854226),(284,282270278373146871828672757766),(287,1121529913046163637),(292,837769598330101906),(293,1089973376620331187),(294,1089971177462849682),(295,1089973376486105234),(299,136351656190009),(305,4722884453457749278807),(317,1000363755031125274863698772038),(338,614054529363309102598229131288),(379,1441220604597829680),(390,14794739153262386675778),(405,14462706768234112671750),(407,623996742166819333808791634089),(409,119311374540934),(421,2821375062121679318234162159176043830832709679),(423,136903225057464),(427,128104380047494),(430,247615514018863101733507317766),(431,174244678769698794867704234960512153305102),(433,157783878352922),(435,1558304301049856011),(436,12175328519691929477130),(444,623995230714212259459713319040),(451,176475307458585),(453,576510785988304918),(454,1022435325195247754),(456,194068768497678),(466,67797402372312751034125638329052971018),(481,73450729886136926427529384),(489,12470404365078758055954),(490,12470512451469814947858),(491,12470512453668838203410),(509,8120926233),(511,532536),(514,73450730030269157000798358),(530,972895731106103367),(550,70374851797017),(556,76473708662090184122540187),(561,1139547610493149365),(582,1139536064882999453),(586,138553297944732),(587,1094477526070509718),(591,1585337445699518537),(598,194621209395299),(599,16242262243),(600,75264635322574957832405161),(601,15705358563),(602,16242229475),(603,1859759),(618,13208337187767973240879),(623,106115422757008),(632,1621353597059530792),(633,1621361843598065704),(641,1080992019110232232),(642,9298212957725321977899),(644,7708172342585058639872490431930394),(651,9335174031210683580598),(653,10134487087),(654,5132034008455146133830219586699419),(658,269902968788123804504984715298),(659,1639378441399271468),(666,1085495067303846033),(667,9335151511563212128460),(668,1135037413930401964),(678,133606837731506),(683,114852675792885822756905011),(701,576524531696156754),(704,36272091640008663909163026),(705,174244678749406480836711875390067056066575),(706,921139219441970303187357696050),(711,1139544311555612853),(714,9335169527061367455956),(715,9335142478522212573330),(716,599232500034174211926862971030),(734,152227352245898735853438927594917568786319055415146388936003821640),(744,3539072),(751,14351864145614343323654),(752,117660630597718),(753,14499438098204019736582),(754,14647012050793696149510),(755,14315123789751604543522),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3449143),(760,26391433494550),(761,3514655),(762,3547451),(763,3383424),(764,3186967),(766,211692274780913678),(768,3416349),(769,117660630564950),(770,3383583),(774,8590319642),(775,3547423),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,14499591248083033849922),(780,3186983),(781,1139547611231617208),(782,3186987),(785,14647165200672710262850),(786,972895730502123655),(788,4722659243236857823246),(791,396364600662237198),(793,3547439),(795,247603725700719154157431570448),(797,3186995),(800,3350835),(801,1445686270402904086),(802,19940752678828459972228400124432670767),(803,31131869222130632009891854),(804,139104932995265),(806,3547447),(807,9187523499831867146419),(808,3383611),(809,70372704010266),(812,14020102025499160502364),(813,80273610948675),(815,100065692762251),(817,4722659243236857790478),(819,3547457),(820,576491542320398358),(821,2028448957264014187361744988487686),(822,3318099),(823,3318109),(824,14942313105852063088706),(825,80273610948709),(826,15052993570294320398402),(827,7017998479299053705291418459914246),(830,3383631),(832,1508763056686776390),(833,2744448),(834,3514703),(836,3187027),(838,1035908187906162790),(840,626472924476876542457211945160),(841,76473745663680668939780273),(842,34760602292582301121052759),(843,3514711),(845,3383643),(846,2842911),(847,3039579),(849,3514715),(852,2515266406971510306941989988876316),(853,1089951383434608754),(855,131951194357894),(857,209465555779672),(858,4722911482202406191160),(859,3514721),(860,8043483057952845250653),(862,14942159963120948363279),(864,626472924476876542457144828104),(865,3481959),(872,3383659),(873,2973999),(875,32342381650910975959195695),(881,123323642009937538569273382),(882,1116972981198831736),(883,43985431379982),(884,287236849347309189185243791398),(885,287236849716500806075570077743),(890,11585037213481465954351),(892,833262149740863630),(894,74962256239666170088652822),(895,19194404878),(896,16645005533),(897,8389353552),(899,70377133506589),(900,4722776358269995270214),(902,8590688336),(903,5132066196407472442726687203328169),(904,3408000),(905,1121529912375042229),(906,3473536),(907,576524531696156722),(908,9187564044322335940742),(910,65892213201737007855960078),(911,921139219441970303187357958226),(915,76171514204273959291510953),(925,80273610948632),(926,138554908754132),(931,11142099159290017587238),(942,8929264565456276480169),(943,93699757690744714754973746),(957,138553096110173),(958,626472924366164552817562976456),(959,824241204979908742),(961,819735405792378934),(963,837749804301860922),(965,864771402066083904),(966,837771247530205330),(968,963869287847886934),(970,981883686357368922),(972,9003105606939157668054),(974,1026919683100868776),(976,1558304301049856026),(978,1558304301049856059),(980,576519582350270546),(982,2454431560583041301546289728946210),(984,1135006073687965820),(986,463918595743883281),(987,1135041812513890484),(989,14362001454),(991,76473745632148873740386504),(993,76171514204269013099806900),(994,1121523865061171369),(998,12765561280206010277917),(1072,1135043461781430389),(1088,1094495120471548102),(1089,196819561537571),(1090,125359158403281),(1091,2629919),(1092,21542158358),(1093,1139547610493460696),(1094,136354877718617),(1095,8590467120),(1096,16644964441),(1097,157236270161942),(1098,10552654622728702066710),(1099,3449209),(1100,3088705),(1102,3383599),(1104,576527280542253112),(1106,8590655568),(1107,4722884455657577693222),(1108,576527279736946744),(1109,16644751449),(1110,100617260548153),(1111,1026940026280878283),(1112,29058351118),(1113,70374851567630),(1114,11142297321521979711530),(1115,131956026343517),(1116,3506304),(1117,2351232),(1118,770141377353924622),(1119,119852807938071),(1120,10552366373102573477917),(1121,1414189110826254383),(1122,108205613165563492789141574),(1123,157236270161934),(1124,11142315338119512449038),(1125,70376865062992),(1126,1094477525801844870),(1127,282280554095039643588122443794),(1128,11437526296992653131814),(1129,76171477324292764208873657),(1130,13423141001),(1132,20334198798),(1133,157233853964302),(1134,837771247731761298),(1135,4722659249284775821338),(1136,4611978784842518511658),(1137,1139547611231568050),(1138,576496489652731918),(1139,1121530463808848073),(1140,963850593868234838),(1141,194072392769584),(1142,3481935),(1143,576517382991380494),(1144,1085473625350676640),(1145,12885958680),(1146,31133049948863736691679246),(1147,157788509274192),(1148,116009685147786),(1149,3394610777814538207258),(1150,3416379),(1152,105565599572026),(1153,119859653386330),(1154,1134987379708313724),(1155,2028448957264014187371642338213922),(1156,3440768),(1157,3481903),(1158,172635338530842),(1159,1292563883072208918),(1160,16980418780),(1161,3449175),(1162,396364600662482970),(1163,391843957598208026),(1164,576486593645559822),(1165,4722830383871055749134),(1166,2810191),(1167,9150548936445525671993),(1168,1139536064883155144),(1169,3416445),(1170,9187573042176412975271),(1171,14315123807345938333762),(1172,133606032556210),(1173,16309330098),(1174,986407080079573139),(1175,136354877939814),(1176,1035891143395270680),(1177,1139547611231699122),(1178,2892111),(1180,3416411),(1181,136352327803005),(1182,1139547611231748312),(1183,2744607),(1184,539802914745270831757384581259),(1185,16644571265),(1186,136351656714294),(1187,8929260079443331440723),(1188,16309330130),(1189,1035930179346415643),(1190,8590114830),(1191,16644964481),(1192,16711983288),(1193,1040449725516931207),(1194,1414189110826229786),(1195,3449203),(1196,1053962723422060682),(1197,73450139590326567721877673),(1198,1035943925054292115),(1199,2028404384168011861222355525255174),(1200,2170465435547780508135207559380998),(1201,113643749955256794804297784),(1202,950361788171845811),(1203,3416435),(1204,11142315338119445266446),(1205,9150639008432972570679),(1206,6368958896100904042723409526079528),(1207,13651153631026661179442),(1208,131953878859803),(1209,3947868971642804027406),(1210,136343804387383),(1211,9150639005139001606187),(1212,8523422700980582056135),(1213,13208332681418425950255),(1214,14020102025498824900637),(1215,7505387898412236316570225952514146),(1216,1139544862318485724),(1217,166029410254886),(1218,9335079442422691348680),(1219,990912328639144083),(1220,3481963),(1221,139104060407989),(1222,1414193508872806426),(1223,3416427),(1224,1974318),(1225,13355960682153647882282),(1226,35063092006408789468790858),(1227,576519580135342127),(1228,76473745663674071132086487),(1229,8633918497494601515146),(1230,1080969473349263407),(1231,136352327213111),(1232,10552672637127211581454),(1233,1035946125889290374),(1234,1094495120404332698),(1235,3449191),(1236,118211594215559),(1237,8412710711340798935190),(1238,120410617782426),(1239,134704738697353),(1240,864793395117564060),(1241,100615380688935),(1242,136352328261805),(1243,1090000867967975594),(1244,113643749955257344492765209),(1245,8634112159971199967296),(1247,1121523315305275561),(1248,136903694680169),(1249,864792845495984296),(1250,75264635363109006095352008),(1251,1914056233065988110),(1252,69519986937908557633470598),(1253,8486326530506415587462),(1254,1053958323832209555),(1255,9298280542513307254996),(1256,69955552220664109067963232467118645286),(1257,7261870236196289693586831184281622),(1258,1094477526070542490),(1260,1085497268139327537),(1261,139104060383445),(1262,1139547611231781084),(1263,15089733922307694616582),(1265,1121530462131003561),(1266,16913006721),(1267,50583440990256),(1268,1139539913039519898),(1269,133605831188693),(1270,1094498968963555482),(1271,1121530462063894697),(1272,118211594494102),(1273,819750799357165583),(1274,8154384215269987958920),(1276,157236001456153),(1277,1094498968359362743),(1279,5111783787408652626005323712716967),(1280,563016481593032760),(1281,8590688344),(1282,576511335945879578),(1283,8590467128),(1284,68725584314442),(1285,1053963273782313164),(1286,252231819058135054),(1287,175930249584696),(1288,70377133736028),(1289,7505387856700126030729720984199195),(1290,2028466291749516060052333485178886),(1291,238052857880624),(1292,1558304301117038621),(1293,576509136183967766),(1295,157234122432534),(1296,47833453641753),(1297,1558314197728321562),(1298,190773858107480),(1299,4722780864069048614938),(1300,1099011914909311159),(1301,252231819058167830),(1302,8590147606),(1303,70374851805213),(1304,193522637414473),(1305,1585337445699518489),(1306,14832107608),(1307,1035925232752582790),(1308,70372703944730),(1309,68727597850716),(1310,70374851567638),(1311,9597616150),(1312,576509136654090262),(1313,576517383058546710),(1314,69521204589670402100478086),(1315,901329760961706433388141428779),(1316,123623216985055448724119566),(1317,576493191252230170),(1318,1058466873409495179),(1319,576529479565672540),(1320,118761685926023),(1321,1441220608355999797),(1322,1035946675981140168),(1323,1035946125889699929),(1324,1121523865061089449),(1325,8486331036855090659496),(1326,4722848418061512753199),(1327,157236001693722),(1328,136354006204615),(1329,2515308503280075497729613917339700),(1330,869295345343209638),(1331,8412701696994047139994),(1332,1094498966614499475),(1334,4929219815938685440189969676443776),(1335,4722780864069048614986),(1336,1121502422369616022),(1337,75264598406563314047271062),(1338,864776896603971648),(1339,14563672156),(1340,14832836736),(1341,1080992019110232231),(1342,11585384041230308163607),(1343,1558296054712582203),(1344,9298276039463033012434),(1345,8966158066797835116722),(1346,891425031574011810672575840326),(1347,869295894964699280),(1348,8389353560),(1349,576511335207616526),(1350,43985162944529),(1351,9187514494833447813320),(1352,252231819058159630),(1354,986403780672577675),(1355,1396163716999209010),(1356,995415378108162204),(1357,8590114833),(1358,19193348113),(1359,1121530462130938039),(1360,193519952724033),(1361,481935743770664974),(1362,1135043460169924701),(1363,19193315345),(1364,133605831123122),(1365,40686628061198),(1366,576519582350270493),(1367,123623216985055448723996682),(1368,1558314197728321565),(1369,70373106712624),(1370,119861331779735),(1371,133597307232307),(1372,12507189738243388162054),(1373,14362787863),(1374,126042102344548467646095419),(1375,134156726722611),(1376,43985431379985),(1377,100615380738099),(1378,828762948696940713),(1379,157236001693710),(1380,120405113888793),(1381,614091709735945522443162370195),(1382,19194372122),(1383,70377133318200),(1384,14020966716625669070901),(1385,7342218522535402225678),(1386,4243016880121228509206),(1387,10134487066),(1388,118761685827607),(1389,101167351095319),(1390,8633913996085943459883),(1391,13318846477486608433158),(1392,1878064824006230098),(1393,118761685434439),(1394,1515585),(1395,297140974714950986839901093940),(1397,1026942225639629000),(1398,1094493471136735379),(1399,120960976576587),(1400,157240565358647),(1401,118761685434451),(1402,114857140314786375599358009),(1404,118211594018951),(1405,282280555275775397087943393298),(1406,1094498968963268755),(1407,931039717589282765552942252104),(1408,12618090917005437370455),(1409,16644776141),(1410,307042076661049923723839471650),(1411,1121529913046393045),(1412,9335169527061367455961),(1413,76473745663678469782593736),(1414,118761684885575),(1415,8929206035155875692742),(1416,15089733908562725429258),(1417,183624683593798),(1418,8892393620597372199057),(1419,12619077197077225750535),(1420,1139544311555875029),(1421,157233853972505),(1422,1630361895557636173),(1423,1012735900393173226457181380626),(1424,846853145309220565352855535686),(1425,1288079527045980215),(1426,576529479565541464),(1427,1378133375638200343),(1428,102266796662930),(1429,916177787583101432530488442964),(1430,157235599204378),(1431,1085473625417687185),(1432,76473192009122789901680778),(1433,1585337445967921181),(1434,9298280542513911234761),(1435,1040450275608289415),(1436,8929066404872709161106),(1437,576511335207223318),(1438,1950157048700657686),(1439,117269494144196338226946082),(1440,1558295504352788539),(1441,1540287703315832914),(1442,1094477525197996179),(1443,114852675792889121291837497),(1444,118761684885527),(1445,120960977158219),(1446,9335169527061703000269),(1447,8634067138824306376842),(1448,73148646153823890047664332),(1449,1094477526137757862),(1450,14757656497436332810258),(1451,175934276632641),(1452,1026942225773822109),(1453,1139544862318362829),(1454,8929061901822569136274),(1455,532528),(1456,1540294300318351379),(1457,1121521666105204940),(1458,1099011913835569335),(1459,13355924648406880313355),(1461,1094495670428213395),(1462,1089990971155439762),(1463,12618090910408166268950),(1464,12618090910408166268998),(1465,16617053857906804222975521130776256530),(1466,19441987887311658655405553198144315410),(1467,8412701700842472407194),(1468,1121529911972421813),(1469,1139547609419415733),(1470,14942272563556993163270),(1471,8634067138825179275468),(1472,76473745668182069678473425),(1473,9335174027911947329752),(1474,2974031),(1475,1639378441399312428),(1476,1441222253865246745),(1477,122105197422654854925770786),(1478,102816485294234),(1479,819754099772031030),(1480,100065222467638),(1481,133605831155925),(1482,126450682748951),(1483,981904030141407378),(1484,869294794916208694),(1485,8597119583838905966732),(1486,601707171482019217629267410998),(1488,157236269916174),(1489,9335079442422691332250),(1490,972895730300936330),(1491,8412701705241055789210),(1492,114912589840528),(1493,8966144560948835467414),(1494,6899906535768877908119),(1495,98416425255046),(1496,8966135548799832473746),(1497,14020102025498824892461),(1498,8486488680432355401862),(1499,1094498968963571890),(1500,1094498968963571893),(1501,73450582456316567458594962),(1502,8389140528),(1503,1040432681274695830),(1504,599232499111764944048062873734),(1505,2089335797133173826439968242941962),(1506,13651113095330943262802),(1507,15369437304),(1508,1878064824006098994),(1509,576487143736950822),(1510,11437499272096421175334),(1511,128107534688406),(1512,16443654365),(1513,69823878784448976383066262),(1514,599229175598864247485581377675),(1515,1089992620221554834),(1516,76473524235186243397812378),(1517,109412029912708484048576559),(1518,8634058074443668545626),(1519,9335174031210079281335),(1520,1504258906229702670),(1521,8590319638),(1522,990912328102273203),(1523,70372435550233),(1524,8855400982331596677134),(1525,1540279456911474743),(1526,1121530463204548777),(1527,12323506031598225670158),(1529,163425616307353245215308726278),(1530,1089970077414260850),(1531,8412584591307564245127),(1532,68915892971992665942253714),(1533,837768498281513018),(1534,864790096045736000),(1536,1035945574924869696),(1537,995415378779332754),(1538,139104597278893),(1539,134156727500975),(1540,136349911556124),(1541,136354072313945),(1543,1504261105521393734),(1544,1504261105521393678),(1545,8966153565944704819334),(1546,183631797108750),(1547,102262702309434),(1548,13651680549432069603352),(1549,1974499),(1550,8486321992267675230262),(1551,1121502421899878560),(1552,972895731106365586),(1553,9187577558973266985127),(1554,5111783787408652626005323712725159),(1555,117112015749264),(1556,891425031574011810672575963208),(1557,1139543212648267957),(1558,914332989407846546),(1559,6174736449),(1560,8892393620597372297385),(1561,9187577554575019221164),(1562,1558304301117038618),(1563,1085492868750647441),(1564,990912328639144093),(1565,599232500292505206097327055048),(1567,13355929156955920621615),(1568,16913465473),(1569,1121502422369714342),(1570,35737819283481),(1571,837736057117794362),(1572,1116994968142667834),(1573,1121523865061171383),(1574,125906430140503),(1575,1103483076057931942),(1576,869295345141883040),(1577,1089987120784113843),(1579,1049465171041706152),(1580,1049465171511795922),(1581,133048558100567),(1582,8929061902373466046630),(1583,1121514518809747640),(1585,8892199938323725557814),(1586,7121262966551994310710),(1587,316947410364129949557987754013),(1588,562985691509047338),(1589,175930249584688),(1590,73448811159008440918695962),(1591,21475369016),(1592,1504258906229432337),(1593,9298276039463032750258),(1594,73146875099735434166681735),(1595,102265051635847),(1596,102258474147863),(1597,102266795671575),(1598,120406858768467),(1599,13208386729564038815782),(1600,138548129792081),(1601,7121276478999942758446),(1602,599232499111751435999570624679),(1603,1135033558256771143),(1605,8486475169636828758150),(1606,101167351849095),(1607,75264635363083714307678375),(1608,75264635363083714307678358),(1609,1099011915244781735),(1610,190222692999197),(1611,9187523484988258820246),(1612,1116991675178483832),(1613,9298249001915302977622),(1614,1630361895557619754),(1615,76171477315281164759933111),(1618,13651113095330339184727),(1619,73450729886136926427553966),(1620,124806650757288),(1621,8412557571359201657000),(1622,8412526040113757872262),(1623,1135041812513841332),(1624,1135040163111444597),(1625,9150404784419448447030),(1626,1099011914909573335),(1627,1094495120471548039),(1628,123615100178949695544115210),(1629,990912328102273181),(1630,1058466323049701515),(1631,68915671624569631903293594),(1632,842270998262898835),(1633,1094477526137757831),(1634,68915671629080378624761991),(1635,9298262511619103187123),(1636,120410617364555),(1637,968375087236792467),(1638,69823878640316744065187990),(1639,73450582447309368270971031),(1642,70376865103959),(1643,9298280542513306992820),(1644,11437499272096421175318),(1645,1121521114201645228),(1646,1094498966815826101),(1647,70373710807054),(1648,75264635255001721230229672),(1649,98967590600728),(1651,1026919682631098536),(1653,1288149350664855566),(1654,287236849716500806075570118703),(1655,133049028067420),(1656,70730203930465924903460878),(1657,1139547611231748280),(1658,481935743770910742),(1659,184174372388944),(1660,68916815309192502525001821),(1661,8120893520),(1662,837755298705260571),(1663,117660226895895),(1664,100953939833753197487767566),(1665,1035926881885814886),(1666,3800277003555106373646),(1667,9150620988537844391975),(1668,1094502817254269129),(1669,1094495120404390089),(1670,8966167083895043580058),(1671,23689814038),(1672,183623408468015),(1673,1504258906229653551),(1674,1396163716999208998),(1675,1288061932712206361),(1676,1441222253865263129),(1677,11437247068317056942099),(1678,14905496164052754554914),(1679,1121523315305357481),(1680,134703060787329),(1681,19193520150),(1682,19194372143),(1684,16711983320),(1685,747786514375139103323181146126),(1686,8855301948225745174700),(1687,136355549028417),(1688,576527277119430704),(1689,124806113878154),(1690,86446830160559465074343983),(1691,29058670648),(1692,14942425704639981224002),(1693,175929981149209),(1694,13651108587333000773682),(1695,15053106169082238533698),(1696,6863017558368784269427),(1698,1094495670428459155),(1699,1914089222441812010),(1700,62871485216827956612153484),(1701,2596457950850930848764559878324258),(1702,12470512453119216607250),(1703,14351864159359312551942),(1704,1121530463808970936),(1705,8389140536),(1706,10134487054),(1707,1292559484488859662),(1708,487304456093550977346198510397108112375842),(1709,13208337187768711651403),(1710,8966135553199758000274),(1711,8590688273),(1712,59485386955573298366970991795922845730),(1713,792729753094307879),(1714,1121529912375124149),(1715,70377133441053),(1716,14351864157160289263626),(1717,576523978181894170),(1718,97315369525304),(1719,20771215905378286088261154794421739554),(1721,157233853874183),(1722,626472924366146514227314466984),(1723,108816532174561988472799270),(1724,72846488431829688939323532),(1725,1558304301117038651),(1726,2028404386283927211470834052063238),(1727,1504246260973297681),(1728,1711438235534524507),(1729,12282405030),(1730,9335174031210683621558),(1732,157236270161967),(1733,576519582752784426),(1734,4722884455657577725994),(1735,2028404388097315963414624241598479),(1736,70374851567663),(1737,73146875104243433854066857),(1738,91284451747277604525563918),(1739,91284451747277604458414094),(1740,238050374803503),(1742,8855085744101576269846),(1743,9187527987488173162550),(1744,13208332681419566800943),(1745,222849156487367541195838472207),(1746,1121529913448792245),(1747,11677990934),(1748,16107307089),(1749,70374583304206),(1751,1121530462466654392),(1752,70377133736027),(1753,1134975280180830263),(1754,157236001628185),(1755,70374583033881),(1756,76473745663672971553325268),(1757,576511335945920538),(1758,68916815309192502525001883),(1759,1116971880478531599),(1760,8892357563211104788625),(1761,74962329742870602922549295),(1762,73148645865543478868140079),(1763,15369650290),(1764,136905573605465),(1765,576496489585786897),(1766,828762946549137542),(1767,8412544060560386654376),(1768,864770297587687439),(1770,131956026343451),(1771,13466420430076284846086),(1772,16617053857906804223007045228454862882),(1773,58829979230222),(1774,15052993575241854238749),(1775,1053962168162811971),(1776,117660630130774),(1777,238050374557710),(1778,576511335945920571),(1779,71282447670009988533419237814644744206),(1780,98414881103898),(1782,6937420966373134871370592548429897),(1783,576519580135317530),(1784,562999985562935343),(1785,1693423836756484184),(1786,6491118844266153752437046743785486),(1787,1121528813870317752),(1788,16617195854582279560451134473835200518),(1789,15384998938672699645978),(1790,70374851715098),(1792,73148055830957293189120047),(1793,9335079424827954888843),(1794,837769592356388891),(1795,118477903405421912725274630),(1796,16616688747294119177346791548467208202),(1797,4496506894),(1798,108203104088588605979025455),(1799,623997043402050974995499638963),(1800,1053928080819183644),(1801,1612345298024849446),(1802,122406174399872410482499590),(1803,1783493629475127340),(1804,8590647369),(1805,131953476337832),(1806,72538648572195291275821096),(1807,1135035763588415581),(1808,9003105606937009922230),(1809,156546505898354161178027518096747805097990),(1810,4929100957977402257311998371430447),(1812,157234122432526),(1813,1053948423999258730),(1815,10552519497145681395759),(1816,139103456207016),(1817,8670956114573656211590),(1818,9335174025712857014465),(1822,16913399937),(1823,1080992565912002603),(1826,1288149352678023192),(1827,131956831084615),(1828,10589512082077089005656),(1829,1288161449454551087),(1830,1117012566838542363),(1831,136351924822074),(1834,1139516270451359802),(1836,138555109113945),(1839,138554572505181),(1841,16107880537),(1842,23286988822),(1843,1121502421430018193),(1846,8120893457),(1847,76171513983567890065268905),(1849,1585403424383434844),(1850,136355549020252),(1852,940910601334199779887437021270),(1853,481935743770640398),(1855,76473745663666372805591208),(1856,6789212565475876470904),(1857,981890832914423898),(1858,626472924476817994559859818664),(1859,76473745663674071198998696),(1860,76473745663672971284644009),(1864,5111768930011786186292092336545975),(1866,5050921699991905355405621273747607),(1867,8523364151434767949974),(1869,9298276039463033053394),(1871,106114483232912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541071,get4 s2541071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1761a582ab00b9 0x1bcc5428b0d0e3d 0xe0430b830d0d96 0x259c4d385130a1e) (w 0x12ac3888909131e 0x17443d853d111a 0x10ac2dd81df12ee 0x21c442d88251156)) (q (w 0x110416a86490a76 0x36dc10a843b087e 0x3a5455a405d803e 0x136473f82870ad2) (w 0x33cc30d84f909c2 0x14c5d742158b0e 0x2a0c1a5c6fd08be 0x22dc06780b307be))) (q (q (w 0x181435884a308ce 0x2cc41982e91a46 0xb9c3ce43bd842a 0x109c58c84490626) (w 0x5cc27384e51066 0xef41418287047a 0x342c0464215842a 0x14c0278bd9135e)) (q (w 0x10842b6820f00b2 0xe3465486fd0376 0x2edc1ef84c309c6 0xb9c67c41bb8166) (w 0x128c233891105d2 0x83e69186050d62 0x9e44198d9d0376 0xaac15682a70166)))) (q (q (q (w 0x2c6422441bb842a 0x108c214834709c6 0xe3606a88b0868f 0xd1c1ef82e90219) (w 0x85415681bb1066 0x7c02e8db70a82 0xf7c1a58a5a821b 0x151c0598a6d1d0e)) (q (w 0x119c45b8911019e 0x348c30286b10946 0x2cc0ef883305d2 0x186c55a85688377) (w 0x146437e42158b0e 0x20cc10783df176e 0x9e405981df0a8e 0x6ec15382ad0556))) (q (q (w 0x43400f805d1b6e 0x83e20288328377 0x25c445b8a271085 0x20cc08883c105d2) (w 0x7c02e8db7041e 0x10a2086c1bb021a 0x308a0ddc42314c2 0xb9c70d420f8b0e)) (q (w 0x7c1a3c2ab054e 0x2242086c05d021a 0x22421a5c42b0c36 0x7c086834b055a) (w 0xba4724410d80ba 0x1384327434b9a46 0x1746db88331d2e 0xef628d82870506))))) (q (q (q (q (w 0x1e740128e9f0441 0x1d740dd831905c6 0x9614381790506 0xef401280ad0b2d) (w 0x146c08681df0506 0x36dc02e801f1066 0x9600f805d068e 0x118402580450119)) (q (w 0x63c0c581371c66 0xeb42cb828114b6 0x1ac425184a708ce 0x36741a58d230c0a) (w 0x77c05980cf019a 0x4444ae85968443 0x151c0ef82210506 0x886419834703be))) (q (q (w 0x5f452d8005049d 0x16d42c98c5d0322 0x10ac44882ad1896 0x7c6db81df0442) (w 0xb54012810d00ba 0x3b415f401f803e 0x1763938094804b 0x436015841d0665)) (q (w 0x365a110c4f51895 0x23f44aa424f80d6 0x14f43a943338c0e 0x14ec3a94347803e) (w 0x309462e434b803e 0xb40be43bd92a2 0x1cdc4608036880b 0x10763a287390e96)))) (q (q (q (w 0x136652d8c8518b9 0x1cdc20e80db0665 0x93c597871a8667 0x17442f986330ea6) (w 0x1d440d583331172 0xd2c00f87410eb2 0x1c8c4cb872c849f 0x21b465880de8667)) (q (w 0xb94671434b90ea 0x7c12782ab054e 0x22ac7488748883b 0x28ec3aa8a0318da) (w 0x36c1118def0ea2 0x107439b847f006e 0x1d143a087590eae 0x93c156874b0e72))) (q (q (w 0x183201bc2e9003e 0x1d0401b873701b6 0x224c3b54037803e 0x12ac4bf424f943e) (w 0x138e1698036883b 0x256c2598ccf1249 0xf0c1bc82d10506 0x139e156824316a6)) (q (w 0xd1c273805d0ea5 0xdc00f81df0eae 0xb441978ce280bb 0x1d52197c243059e) (w 0xde419743479476 0x138c39b847f068e 0x1d642cd803703be 0x1d4200fc05d003e)))))) (q (q (q (q (q (w 0x23640f4405d8956 0x7a1a3c07d065f 0x1fb200fc03705aa 0x1ff201bc7410866) (w 0xd440194379982e 0xd5a044c089011e 0x1314686408f833a 0xd460978d1c833b)) (q (w 0x25f21abc2a9192d 0x176424f44e38baa 0x139e3248726893f 0x2c1228cc4bf0a49) (w 0x17546d84525897e 0x185e4a88c248b2f 0x28c2327c95113fd 0x17546c046fd8bb2))) (q (q (w 0x1c7e2ed8d308e37 0x2af228ec52d0a39 0xecc1d347278baa 0x227e1888c269137) (w 0xd2e43b834b10c9 0xfac2018315169d 0x2dc440b48a392b2 0x241a460c3011046)) (q (w 0x56413f48d78aee 0x1c8c037889a84ff 0xa0c62981109137 0x236627585508223) (w 0x117c22d82451859 0xdd44db48ff8ae2 0x241e1e08c3886eb 0x310a492cdb50ea5)))) (q (q (q (w 0x1c005800d026e 0x166c1678e6f1d02 0x24de0eb82ad12a2 0x20fa4aac1df0a8d) (w 0x4ea4adc77101c6 0x311c3f6497d8482 0x25fe0008b548fdb 0x20cc3a9897113f1)) (q (w 0x275e2a18168937b 0x5a24f0c01f1321 0x15140b449f7803e 0x1ffc383876293fb) (w 0x2a24564884293ff 0x287643c88330ea6 0x2872518c4311071 0x386a50ec9e11156))) (q (q (w 0xb441678207840e 0x29ae51f81f094c3 0xa0414382c50166 0x29b40b78e1a94db) (w 0x27dc1688a61059e 0x29b618e8ad894c3 0xa9c541c2d11c35 0x1362530ca610556)) (q (w 0x81a0c5cc5d0316 0x2a6c39742018402 0xfcc0ac8d58840f 0x88c114857b0502) (w 0x170429085230956 0x21b41a587f91476 0x21d43d188211962 0x1c144b389a710ca))))) (q (q (q (q (w 0x21dc2fb87111212 0x287a549ca6110f2 0x22440424a9b8166 0x224a042ca930516) (w 0x29f450f4a938166 0xa0c549884294fb 0x12cc100823d1772 0x174430789f70ff2)) (q (w 0x1dd44b88a7c8403 0x1fe42e885f50c1e 0x2244736872e94fb 0x80417f8a7d024e) (w 0x8060428a61143a 0x234a53ec06d0e69 0x28e2469ccb507be 0x210c23a80e30a12))) (q (q (w 0x1c14436887911a6 0x11d638889390bee 0x386c23a82e50ee9 0x80415382ab0ff2) (w 0x21453084b3143a 0x7c4eb408590ee 0xb961ad8c148403 0x1a6c15f8abf0f99)) (q (w 0xf6c52a44758ca2 0x234e0a68d928a13 0x1d72042c2010109 0xf7c22d475d8556) (w 0x29862a289f6943b 0x10ac5794085810a 0x23fc4f58a809527 0x27840424abd87be)))) (q (q (q (w 0x2b6615588d2810b 0x296a574c2d50109 0x88c37a4ac5958a 0x2bce1718e1a8deb) (w 0x2bde3c884311931 0x2c1643b84311065 0x36a42f981271379 0x1ff24dec8a51172)) (q (w 0x22ac4de47ed8fda 0x314470d49bd95d2 0xb8c4fb8b0d85ce 0x2bca4dec085137a) (w 0x27dc5748ad905ce 0xf7c47f4af3810a 0x119c6d48127116e 0x2ba45798a03114a))) (q (q (w 0x27dc4de85430966 0x23fc1718b0c91ff 0x135a042c08513ee 0xf0418e85611366) (w 0x21247fc423084e 0x348c0b440859122 0x26f645c80b30be6 0x2984042c9e10109)) (q (w 0x29861208cca93c3 0x1d4a564cac90ead 0x9145654ae98176 0x24b2565c3e315da) (w 0xa8c39d492d819a 0x63c0be4af38f16 0x12cc66e8c7282fb 0x125a0c7c2430382))))))) (q (q (q (q (q (q (w 0x272a4e4c2431392 0x2cbe1208b0d819a 0x2d3e69c8b8b111d 0x327c6e64b559406) (w 0xa2c1424b69827a 0x11b4359871a973f 0x2f662cf82f88d67 0x2fc614480ad16b9)) (q (w 0x11825ffc4410e85 0x1545148d5d0b96 0x7060e082cd0966 0x2d4a606c2dd1c05) (w 0x12c6de816f0df2 0xb3416c82dd01fe 0x70260ac243037a 0x1d520e0c0090486))) (q (q (w 0x1d1439b874918ce 0x219a39cc74b0e72 0x212c3b8883f18ce 0x18a260bc79b103a) (w 0xffa612c2cd0342 0x278440787530546 0xd7e03e835e984f 0x10ac21884230bc1)) (q (w 0x28dc0be808c9873 0x456059811482fb 0x2cc72788931815 0x1d542558a12946f) (w 0xdc41e083df0ea2 0x28b4230845f06b6 0x2cc08a8e4f0916 0x259c4c788b90be6)))) (q (q (q (w 0xf6c2b64c3d8e22 0x5140a482b687b7 0x29d440241459b9a 0x17e406541499406) (w 0x2e8451689270026 0x20a441587691bfa 0x117a15bc8b90be6 0x1e8440245f98916)) (q (w 0x18c6aa4a75901a 0xa2c0f981f1050e 0x30340b783ff111e 0x386433a4c47837a) (w 0x314600980c10bd6 0x314e2fb865d1a75 0x31560a180131c29 0x1de2564cac9106d))) (q (q (w 0x11343ab4c618916 0x319e423844d906e 0x114257ec24515f9 0x22e43518a031526) (w 0x309e61388769527 0x2a4a636c1c1031d 0x20da549ca2d0166 0x2a44e54c859b76)) (q (w 0x10046454c898146 0x1dda1f6c3ed0622 0x23046f9875b06be 0x280c34b889708de) (w 0x242460b8dc50862 0x10060b48e011172 0x200c3b28431145d 0x1dec3b78c46945f))))) (q (q (q (q (w 0x311c5184c8b88de 0x20b4415876903a6 0x10c421e878f102e 0x28bc2fb8c8b1406) (w 0x31b44f0853b0802 0x4cc09a856083a7 0xc8c33a85eb0803 0x2dbc5b880c70182)) (q (w 0xb7c43e482d8796 0x255c34b882d145f 0x242444b8df31512 0x1adc251846b08d2) (w 0xce43354c979172 0x2dbc5b880c70182 0x1a5c64b879b10ce 0x242444b8df319f6))) (q (q (w 0x1adc251846b08d2 0xb7c41c4b6f9172 0x1a5c54488c116de 0x1c1473c4b6f9172) (w 0x28c42368c978bee 0x2dbc21882df1943 0x309c0e98c6d006a 0x20ec40c835e83a7)) (q (w 0x20a4420883f0f26 0x13b40508b7286bf 0x15d42d0855d0ab6 0x311c4248a5308ee) (w 0x263c58e835f0f7a 0x280c32e86fb12ae 0x17dc25589090e22 0x206415c82671082)))) (q (q (q (w 0x10c441f883d1076 0x2014422853b1052 0x309c4f08c6d03a6 0x147c58488fe83a7) (w 0xd845f1850d0166 0x11bc3bd87770956 0x110439c435f88ce 0x255c4c7835f1406)) (q (w 0x1c4460b8dc5134e 0x1d921afc1691212 0x1cda39cc46f1916 0x280c549844101ba) (w 0x278429d835f0e72 0x385a1afc1d3184e 0x14342898623034a 0xb7c41383610dfa))) (q (q (w 0x263c45c86b70956 0xb7c70f47378e22 0x1cdc16f886a8e73 0x11a42358739145e) (w 0x225c5018a891be6 0x23fa39bc1691212 0x255c4d384ab0a36 0x21ca39cc42b1212)) (q (w 0x1c1439c8e1f0cb2 0x1d5444682df0bee 0x74c0b487370882 0x14fc61341d386be) (w 0x309c29d81d306bf 0x196628d89c883a7 0x90c16681bd02d2 0xa8c3a441d383a6)))))) (q (q (q (q (q (w 0x201439cc3ff0e6f 0x74e4f081d3145f 0x1dec5018431192d 0x1ae466a88e89527) (w 0x9045988a928d73 0x2cbc0a246b98d72 0xce42bc8b7291d3 0x104c049857b0ac2)) (q (w 0x21ac48284ab0796 0x11ac70f883910fa 0x2a244608df308d2 0x22e434b8a0319f6) (w 0x2a4e4848957112e 0x99c54984311941 0x23a415c86b905be 0x309c29d81d313c2))) (q (q (w 0x71235ccc270a7e 0xb340ea853f0a76 0x74c61386b90486 0x16842768b54838b) (w 0x242444b857514a6 0x28ba0e9c5f70cba 0x231a0e2c9e1038a 0x26f45e045838b06)) (q (w 0x28be0e286b98012 0x309a1f6c3ed1345 0xd7c5174a938a76 0x4cc5258784945f) (w 0xd846884b6f8262 0x20325b9c7f7064a 0x207c2c14c179c4a 0x88c5b98a5d0f3e)))) (q (q (q (w 0x12cc2a980091aba 0x242444b8df30be6 0x178421888b90d0a 0x3bc335458382d2) (w 0x292c70c8361162e 0x218c0d58d5d0446 0x160c3cd881d0fea 0x1a1425980350012)) (q (w 0x225c6f988b90d2e 0x280c23584691212 0x27840b485e10862 0x223c14e8b8a8b07) (w 0x1e1437e8671140e 0x1adc0b487e90fd6 0x242444b8df31172 0x2784501846b08d2))) (q (q (w 0x2034629875094bb 0x26f44e58223132e 0x27840e2816914ba 0x1ea424d8c0e937b) (w 0x297645c86850fee 0xc7452e89970ea1 0x272c21383c10446 0x10ac2208a371872)) (q (w 0x22e42f98a2f0b06 0x26f44f081c502d2 0xbf22c1cc270a7e 0x170c338859f1716) (w 0x294c504870d06fa 0x17dc382865d08da 0x160a4dec43d0872 0xce45ba45839526))))) (q (q (q (q (w 0xf2c5b885610af6 0x24244ab88b90d2e 0x29764ae89a2945f 0x11ac51785e1019a) (w 0x99c25184a708d2 0x1fc44f085f70d62 0x1fdc25580930fd6 0x28dc47f4a2f8fea)) (q (w 0x17cc517842b0fda 0x24244ab89a71172 0x1fd43fb84ab0f0e 0x17cc6c448ff8ff6) (w 0x23fc6c88168945f 0x15c247fc1c50b06 0x12cc3c3824512ba 0x23fc0b488b9145e))) (q (q (w 0xd7c54981c50b06 0x28ec21e8d6e838b 0x19740e98bbd14a6 0x19b46f645838bee) (w 0x11dc5298b8b16aa 0x10c44528a03177a 0x22e434b85f70cba 0x201439b8a0691ff)) (q (w 0x34e42e1473793c2 0x294c17c8b8b0b3e 0x17dc382865d177a 0x71439b4a2f887a) (w 0x28de29d880c838b 0x15ec3b28467120d 0x203425587071406 0x14ec4f088111016)))) (q (q (q (w 0x20442ba81c5184e 0x278440a8bff13c2 0x208c3d38d4a920f 0x2d525b9c575162f) (w 0x157c1a088230f4e 0x255c4528b730b42 0x7d437d8df31212 0xbe414e888f03f2)) (q (w 0x104a5aac5f70cba 0x88c5aa8839190e 0x22e434b8055059a 0x1aac0e9890496e7) (w 0x2dcc346812d0cb6 0x11846f983c1139a 0x17dc23386fb08be 0x7141af81691406))) (q (q (w 0x74c3554b73920e 0x19cc346812d0cb6 0x309c29d8b72825b 0x21f469e88728d1b) (w 0xb341118b5510d6 0x117c23083c100aa 0x280c484846712ae 0x7144f088e902d2)) (q (w 0x309c29f868d120e 0x170a346cc270a76 0x20ac64d8a53169e 0x10c4518878f102e) (w 0x17dc382865d087a 0x88c2af8b168d57 0x11841e08055059a 0x170423384bf08be)))))))) (q (q (q (q (q (q (q (w 0x24244ab87050b86 0x7e42cf8e590bee 0x23a444782f903ea 0x5a42fb865d0d56) (w 0x1a3448381c513c2 0x2032346cc270a7e 0x119c4ab898f083a 0x280c48487110a76)) (q (w 0xe92355c80b1022 0x4d418384ab0bda 0x344c41a49078ac2 0x1f46f34907920e) (w 0x1e6c40e882f0ee2 0x1541668223120e 0xd6c342844b006a 0x28c609d8b30920f))) (q (q (w 0xf041f583ef120d 0xc1c46b43eb85be 0x1d542b0855f026a 0xfac1ec831b066e) (w 0xb34111888f03ea 0xa841518a3100aa 0x37cc1e089cd053a 0x11845a68911140e)) (q (w 0xe0c37d895708be 0x17dc45c890908ce 0x5a43558a03114a 0x278461381c50d1a) (w 0x20c21f5cc270a76 0x1a2459584ab0a76 0xbe42cf829d167e 0x17dc484865d12ae)))) (q (q (q (w 0x1e3c41a882b111e 0x10e4218844b105e 0x167c02e857a8f1f 0x1762fb865d05f2) (w 0x223246bc46719dd 0x11841e088d700ba 0x17629d844108ca 0x235e22f83c11831)) (q (w 0x3164483c3ad0aa1 0x119c22b85cd0e1a 0xbe40f9859f11ae 0x1541668223111e) (w 0x242432e895700ba 0x1d0c3c788e90bee 0xfac215844102d2 0x309c34681c513c2))) (q (q (w 0x2bca02ecc270a7e 0x104c1b885e107c2 0x15ec25584cd101a 0x119c22f84610782) (w 0x15d45008a030b42 0x22e434b85f70df6 0x202c408881517fe 0x115e0598bc087d7)) (q (w 0x74a266c05d0d71 0x21ca0e9c96f0266 0x74e0e985051b1a 0x21ac6358a531add) (w 0x1e9c47f468d8f36 0xce434681d310fa 0x280c2f084130602 0x22e434b865d114a))))) (q (q (q (q (w 0x1bec6f9890912ae 0x4b448241d38bee 0x13340e983e1025b 0x117c23083c106b6) (w 0x5a42258a0308ce 0x7144f0805d07d6 0xce4192868c83a7 0x117c1e084130602)) (q (w 0x1bec34b84671be6 0x22e450188a50cba 0x13360b485e10bee 0x11841f083710259) (w 0x74c2668a3508be 0x71402e83eb02d2 0x2f642e1412d93c2 0x1184233875903a7))) (q (q (w 0x13362fb87050cba 0x4cc18384bb0b05 0x28ba2c1c96f0ab6 0x1ae642b88230f4e) (w 0x160c18384bb0d19 0x2f640e986b90ab6 0x17dc382865d087a 0x21ca0e9c90912ae)) (q (w 0x21ac43e85051326 0x117c2338a3a8b07 0x160c35c81d30782 0x1c444c784cd06b6) (w 0xdc439d41d38882 0x1784496844108ca 0x74a266c42b0862 0xfac0b4812d0a76)))) (q (q (q (w 0x278461381c500ba 0x1d42096cc270a7e 0x74e3a78755083a 0x74a1f5c95d1781) (w 0x280c2338a070546 0x24244ab81c50d56 0x4b429d8711131e 0x22320e9c9e1184e)) (q (w 0x27840a28bc1187a 0x45220ec42b125a 0x160e22f8c390916 0x10c4220841d0bc1) (w 0x4b402e89e103a6 0x176613853f038a 0x3002096c18f16d1 0xc042f083250d1a))) (q (q (w 0x1a5c6f984130672 0x280c452865d0df6 0x178421885f71172 0xf7c096835f02d2) (w 0x278422f83c107ca 0x2d920c7c1c500ba 0x74e09683e50e02 0x45425984851501)) (q (w 0x17841ef8423099a 0x22e421584310be6 0x71402e81d31406 0x4564f0818f08ce) (w 0x14ec59880510381 0xcca0c7c24313aa 0x88c03e81eb03f6 0xa1c141815902fa)))))) (q (q (q (q (q (w 0xa2c2e8863302d2 0x13c0248c01140e 0x1054059841308c2 0xf7c45c86970bc2) (w 0x117c1e089e1031e 0x4ec5cf8a068093 0x2cc024878b026e 0x229420a853b075a)) (q (w 0x178445c84310d2e 0x117c1e083e507be 0x71402e8115031e 0x160a024c9e1184e) (w 0x17cc21885e107be 0x12423388b91406 0x17408a8c27031e 0x309c29f89e1038a))) (q (q (w 0x13fc01783588093 0x4b40e98d44805f 0x14143838772809f 0x26444ff8a390356) (w 0x233a02ec0d501f2 0x20b43b841158396 0x11bc46087770ed2 0x11e4628412d88d2)) (q (w 0x1dac4148a2d0242 0x17cc09688190f26 0x24244ab88b90d2e 0x4b650188a50706) (w 0x4b40becad707d9 0x3dc2fb86fb1be6 0x27840a280d5006a 0x22b4503412d8092)))) (q (q (q (w 0x28c07989e10292 0x4b6024812d0152 0x28b4351809b08a1 0x1da445c82b708de) (w 0x5f40a4c829102e 0x2784133814501ee 0x1104218804901aa 0x5f6096843d0872)) (q (w 0x2ac07984230291 0x354133817d0146 0x1104218842b0092 0x4b6096843d0872) (w 0x3f40a4c0ff0289 0x4b602489e1025a 0x1e1a0bec53f1395 0x2042007c00f1bde))) (q (q (w 0x203440587e917b6 0x35456b8bc08383 0x4b40248c890a7e 0x329a096cc270a7e) (w 0x13fc0178551043a 0x1ea2017c39b0636 0x302c604875108de 0xbc1d688a50882)) (q (w 0x5f46de8ab5083e 0x31cc60a82dd0b92 0x11407b82650e02 0x13241f4814500a6) (w 0x28a455483c10156 0x309c4f0824313f6 0xbe259812d0092 0x305c50382a31c89))))) (q (q (q (q (w 0x17443078ad71396 0xbc39b816901aa 0x14fc09689e10092 0x2ac2b8402f984e) (w 0x27840a441c58152 0x23fa0a4c02f0092 0x24143c586730cb6 0x112c06a805d16de)) (q (w 0x1164177405d8862 0xf0420a80b302fa 0x3c02980f908b6 0x2424501891308ce) (w 0x1742c7843101aa 0x309c0248553005e 0x1784259812d13c2 0x3e4f0814902d2))) (q (q (w 0x280c2208b5f0e85 0x3424685855103e6 0x2af423389210b8e 0x4ec02980f908b6) (w 0x2edc65a89fb1292 0x309c4f0800f07be 0x4b4259802f038a 0x2a4c613853f0092)) (q (w 0x20342558c9c801f 0x9fa017c811100a 0x68417c81ed0516 0x13a024c241059a) (w 0xf3c711404f831e 0x113469283ec80a7 0x3c45c85f3108e 0x4b66c487fc80bb)))) (q (q (q (w 0x176007805d0f95 0x20dc5ea835b1a25 0x12ac29d88708293 0x272c1e082230ac2) (w 0x52469180b31346 0x1a142f9887b0dca 0x1f2c48489571172 0xf142af414990d2)) (q (w 0xdf433a82590452 0x36ac70c8aaf054a 0x20943d580bb1a26 0x24244ab868510b6) (w 0x22e42f98d2300fa 0x52422b8d2282fb 0x1f2c61388b90be6 0x1f2a02ec05d001e))) (q (q (w 0x22e42f9812d0cb2 0x3c423805d0f96 0x63e47e87268293 0x7d44b6853b12ed) (w 0x17d41ff888f030a 0x154c3e5885b0ba2 0x1740a4804f0ffa 0x27844098c2704ce)) (q (w 0x13e613853f001e 0x3214059811b0091 0xb7c43f846d17c6 0x19746e1804f165e) (w 0x1f2c2e886330bee 0x4b44f0800f1026 0x1f2c42388b90be6 0x2cbc5644049801e))))))) (q (q (q (q (q (q (w 0x1760078049009e 0x7d40be8bb50bc1 0x223c05980e9030a 0x1f45f1812107fe) (w 0x22e42f9805d0ffa 0x13c4f0881304ce 0x3c43d88690f96 0x2c3463340498092)) (q (w 0x3c0278049048a 0x22e43428d1280bb 0x2eaa096c869106e 0xd6c0968149819a) (w 0x12402e83e508ca 0x13c007885d0f96 0xbe456182be8093 0x122027c6650cae))) (q (q (w 0xf6a024cc270a7e 0x3fc5ea405d8b1a 0xdb422d412d8012 0x74e0668bb482fb) (w 0x8761b680ff08c1 0x282a13fc3490669 0x58c468417d82fa 0xc541ee8a0a856f)) (q (w 0xd264bc88808667 0x16d40cd89c30ad5 0x53c15a895086b3 0x215418d435f82aa) (w 0xf6e14c8752878b 0x21e21eec99f0fa1 0x30d442443e98ba6 0xe3c1b9441d90e6)))) (q (q (q (w 0x202c68287d0883f 0x8c213444d80fa 0x2e43ac4457804e 0x13362e9887688b3) (w 0x28f44a6806d0e51 0x1f6c05c874c89ff 0x163607684508b07 0x1ea232cca7d074d)) (q (w 0x1a742c6465b8782 0x357c39446739126 0x218c03e891a8d1b 0x38c47d46ab8fbe) (w 0x1c9e6bd88428d73 0xd84463869d14fd 0xe1e1c38d188d3b 0x1cde18783110921))) (q (q (w 0x230c2898ab7089d 0x1a6c32883610356 0xe4425246518da2 0x28221c8c3b300de) (w 0xd8447d473b8782 0x1dae10b8c1e8ed3 0x1cd232dc65b14a9 0x2d1a3bbcc811afe)) (q (w 0x1c4450183ff1246 0x1e3e0b189188f0f 0xebc1d88ad115cd 0x1c34333892307f2) (w 0x174438885971512 0xecc47b8a9c9053 0x21761cf8a7e905b 0x183c49c888d918e))))) (q (q (q (q (w 0x119c2e887110e06 0x2bd2460c9e5115b 0x235e38883ff1246 0x23044028787108e) (w 0x1632460c9e508ce 0x175445648e995f6 0x140528a44915b 0x86c0938d7891ef)) (q (w 0x86e1cc83970726 0x12cc4f584910d1a 0x14ec24a84670a7a 0x1a3646088ad0baa) (w 0x183c49c885d1341 0xae42e887110e1a 0x13f452c485d9092 0x119c4f2885c9183))) (q (q (w 0x23dc46e48fb8d1a 0x119c620885c91ef 0x320432c48ff8d1a 0x23b44f584910436) (w 0x14f41b086a10966 0x12542338873083a 0x28415f46599092 0x163425083f106ba)) (q (w 0x23f449c86b114fe 0xca419086070c0a 0x320439a8a8d153a 0x1636076885f0f5e) (w 0x15b454f88f70b69 0x1632350c4030816 0x1a84248858d8436 0x23fc32c854110d6)))) (q (q (q (w 0x1a3442480ed11f6 0xae423384950e6e 0x1a361f182488cb3 0xae44368e3f0ed1) (w 0x1cd6052878c8d43 0x2712040c08100ad 0x175c40747699a52 0x63e0c7860691ef)) (q (w 0x23ee1c983991735 0x136e2d884db0ad1 0x12a42fa86f50ad5 0xd8461a86d70d4a) (w 0xac434646d781da 0x2a7c2da85690ad6 0x136e26d84208deb 0x22b632c88ad1085))) (q (q (w 0x21e21f4c3e910fd 0x25b232cc659115a 0x175453c48ad8526 0x279450148ff8cb2) (w 0x1c9e393886c920b 0x241621584671209 0x10ac2338c2f1029 0x29fa48cc65911fe)) (q (w 0x21cc1b08467144a 0x33dc3bb492d9092 0x86c29f8c8102d2 0xd84233892d1c7a) (w 0x1dde215884910e6 0x21ac42e858d1c79 0x124448c87770a82 0x101c47f8849092a)))))) (q (q (q (q (q (w 0x15422c6c4670cb2 0x34bc40746599362 0x21c451987508eef 0x217645c87a90d6e) (w 0x302c61748ff88ce 0x119c47f8919900a 0x119c73a48ff9286 0x12941cf8cea925b)) (q (w 0x24e42f986b708a6 0x257607687111172 0x179a4bcc30f1531 0x33c3124993853a) (w 0x17cc351888c8c4b 0x119c4a188b90e1a 0x1dd2446c4671232 0x267e45c86a30f9a))) (q (q (w 0x51a4d0c2610569 0x2cdc2a288fb0102 0x7541cc812b056a 0x124c13082ef03ae) (w 0x66c26d83e30806 0x161c2d8861b083e 0xae42c6888d020a 0x5a403e8cf08103)) (q (w 0x1da42b582230a7e 0x25e42c380810966 0x1e32040c58d111a 0x12cc62c856b07c6) (w 0x20424684f7179e 0x16c4694861b0572 0x2062c6888d0b0e 0x25e4082c53b0ed1)))) (q (q (q (w 0x203a0a3c5410b0e 0x2cc33942b58bba 0x123427d8bcf1086 0x150462c83c1028e) (w 0x16c469484670102 0x2062c6888d0b0e 0x211c71785d91175 0x38aa0a3c95d0572)) (q (w 0x176442385d90dae 0x16ec171824913c2 0x12cc2b483e30ad6 0xae429f81690a7a) (w 0x136e233858d0102 0x17d469a81ab0585 0x3b422886a50c1e 0x119c0a346738572))) (q (q (w 0x29543468c06828f 0x27840a381690a8a 0x136c17182b9129e 0x15a20a3c58d0102) (w 0x15142598c070d1a 0x51e4bc814689b7 0x51c2c682e90101 0x1a362ec8c98828f)) (q (w 0xae436bc5d912ed 0x22362ec88468f1b 0x51a47dc2110aa1 0x253c4cf41478e02) (w 0x150452a83c11086 0x51c233853b12f2 0x51e2c6808105d2 0x39d24aec94f1ce5))))) (q (q (q (q (w 0x176400f499f929e 0x66c71886f49387 0xae404081470b0e 0x25e422440818b1a) (w 0x29e20a3c081080e 0xbf2224c0811286 0x14cc47d46f584ae 0x1634174844891f7)) (q (w 0x2443394147828e 0x5a414388d50256 0x9242d781d70a7e 0x2ad41f1865905de) (w 0x15a4111825d0782 0x119c29e84b31266 0x16342c384450572 0x124c1cc83970726))) (q (q (w 0x9260408147080e 0x128a224c6510d61 0x112443645af856a 0x9455f84508893) (w 0x1a6c35d85f501da 0x384422740258d62 0x12cc2b483c10f9a 0x1a6c22481690a8a)) (q (w 0x10ac12485af0d62 0x163404081470b0e 0x38c23a424988ce 0x1dd407186a08893) (w 0x12cc10a8c9088eb 0xb8c26d8545055a 0x12ca26dc5870c92 0x136c0b446518962)))) (q (q (q (w 0x119c124864908ea 0x9260a3858d0572 0xae429f8e2f02d1 0x240c25186bb0c1e) (w 0x210c04084670856 0x210a26dc24908eb 0x92426d86598c92 0x1a92124c58d028e)) (q (w 0xba422788091a6e 0x21441e0828b06c2 0x123441e894912a2 0x11142c684670492) (w 0x16ba124c081028e 0x161c215853b004a 0x11262248774804b 0x181c058893911d1))) (q (q (w 0x392c1d8810b015e 0x128442987750ea6 0x11242ff86b101da 0x19244eb82b90aa6) (w 0x161c215840d004a 0x124c1bd8475004b 0x119c2c68249080e 0x9432c8081028e)) (q (w 0x101c233849306f6 0x92404081470b1a 0x123c29d83c4804b 0x51c2228249004a) (w 0x962c68081080e 0x24ec43f85db1029 0x203455687648103 0x2c626683e8815f))))))))) (q (q (q (q (q (q (q (q (w 0x21ca085c0dd1635 0x399422841478cb6 0x21242eb88048493 0x312c27e8094878b) (w 0x1d4c14987e087d3 0x11d603e878e8893 0x128639581630e41 0x203439283610721)) (q (w 0xde623383788723 0x23344cd44cd804a 0xeac1e0842489b7 0x2bea212c3610f52) (w 0x21c44de858d8872 0x39c212879f109e 0x23b42f980b30242 0x377c215833f075e))) (q (q (w 0x1c3438a88b917c6 0x1f42a9840d1406 0x109c1e08ad2884b 0x33c24b45ff8846) (w 0xf0447f465982f2 0x14f425989eb1502 0x175c3f588288cb7 0x154c3f484670ffe)) (q (w 0x175e32d859b004a 0x1f7c35580411c11 0x11445f1879f109e 0x2b441e087a91412) (w 0x1974215814714aa 0x280c6ef89391246 0x17fa0a3c7110bee 0x1f46d383610166)))) (q (q (q (w 0x280c0a3842b101a 0x1cdc233816913ca 0x29ca0a3c53f0a7a 0x2c4cd4451956a) (w 0x1144460811305b6 0xc5c0a3824313f6 0x14fc2eb823f0922 0x12cc4f584950cb6)) (q (w 0x119c48c41478a7a 0x10ec5688dd88baf 0x1d246228c2f087e 0x20143c9883b1032) (w 0x1c442fb89230cba 0x230416d87948cb7 0x1f5c12189fb08a2 0xdec29f87bd0cb6))) (q (q (w 0xf142eb823f0922 0x27ac0a388490fde 0x94233853d0966 0x1a0c44d4147892a) (w 0xd8424885d50436 0xb4c3fb87ff02d2 0x14fc29e84b313d6 0x86e0a38495004a)) (q (w 0x9410d82d30fdd 0x21e20a3c495028e 0x5a4040880f084a 0x2060a3854508ce) (w 0xeac10dc36110d9 0xd1e4ce8346878b 0x109603e8c250721 0x90c66d81730501))))) (q (q (q (q (w 0x11c4ce842488a3 0x34b40cc899b059a 0x27940cd85b70ac6 0x943fc816909f2) (w 0x2c94439404788ce 0x15b40d08573193a 0x128c35886d1059a 0x18c18e83c4884b)) (q (w 0xb1406880570852 0x19f42128247119a 0x29ba1e2c4a30d62 0x12a41e283c10436) (w 0x279420f80470856 0x114408b81190226 0x1fe416d82d71952 0x119c0128147092a))) (q (q (w 0xe42023c5450102 0x2cc4ce807d11ca 0x2be42148885032a 0xcc44cd856714a2) (w 0x45c0b480470006 0x1fe4089811905b6 0x51c01284670986 0x11e2a2849513ca)) (q (w 0x466610856506b1 0x86e25288eb0721 0x1346e581950e5d 0x464166404d8342) (w 0x13440741198012 0x5a44f284db0232 0x26fc005404d85b6 0xb6c11f804d09b6)))) (q (q (q (w 0x2e9427c84e8809b 0x1340018331000e 0xc5c08982db022e 0x1fe411f83990726) (w 0x44e16d800a809b 0x1d4c08bc0b91a45 0x241402641198fc2 0x151402389eb0922)) (q (w 0x51c24a80250102 0x1fe2023c1471086 0x1254012804705a6 0x2c442e4047828e) (w 0x2a041e0814708ce 0x210c02384b313d6 0x23dc43c4047828e 0x29dc46b880e809b))) (q (q (w 0x51c023804d10f2 0x943fc82d308ce 0x1d4a023c147092a 0xa544e8404d8172) (w 0x100c2038a548103 0x24b429d8046828f 0x102c5b241959882 0x284443c43318806)) (q (w 0xd664f287690ae6 0xe4643281630fc1 0x27942338a7706b1 0x1cdc2a081950a76) (w 0x11d43f04195808e 0x14ec3fc435990ca 0xb4c02383c5804a 0x3382023c495032a)))))) (q (q (q (q (q (w 0x100c2058b790336 0x100e2ea801e832b 0x34da205c07d1bb5 0x128c3a086bb0526) (w 0x268220fc4670856 0x1f3c20f861b0336 0xde42c389010fd2 0x32521bcc025008e)) (q (w 0x1fbc3b188b90d46 0x943fe85d90fee 0x1096023837905d2 0x1094228c6490ff1) (w 0xde6012804706f2 0x161c4bc841f0209 0x186a082c9010fd2 0x2d8c4f78ca904c2))) (q (q (w 0x414247848d05da 0x145c2c387cf0fe6 0xde426684511b0a 0x348a082c047004a) (w 0x2bc4024379921e 0x1d94551880c883f 0x1de45568870884b 0x11d414a8a0688eb)) (q (w 0x119c4a180af08ce 0x1adc60584a2815f 0x201414a82f90cca 0x250c23380af108e) (w 0x24e450c8774815f 0x210c4a1886d0e22 0x136e29e87e08923 0x236404040af815e)))) (q (q (q (w 0x280c1e08a568ac7 0x10e433545658f52 0x128c03d80750132 0x7ac468827509da) (w 0x227408380810d6e 0xbf432e86610cca 0x1f7a083c29502c6 0x18222b3c7d70aca)) (q (w 0x41c5d081f30ac6 0x1dcc431807d02c6 0x11d42b2879f109e 0x198417c44759bbe) (w 0x154427580810ac7 0xa540b1810703e6 0x20ec3c98847107e 0x377c2b3841f08ea))) (q (q (w 0x25e44a1853f02d2 0xe5c1c9837b08ce 0x2bc2598b190926 0x2062338491008e) (w 0xcd4010845713e9 0x9d40598a77084e 0x7cc4ce85630bde 0x219414a8163020e)) (q (w 0x21dc42987a31042 0x25e44a1837b08ce 0x124c0b4853b0fc2 0x2042a081470a86) (w 0x14ec40740af92f2 0xb7c04080af020f 0x41416a8047020a 0x64c3494081808e))))) (q (q (q (q (w 0x107e2128804815f 0x18c38e8dd51059 0x109615a820f03e2 0x1be417c8063083d) (w 0x1aec33384250516 0x2bc15a8da90b5e 0x2e6c0cc8cf2883f 0x4ac057841f0122)) (q (w 0xe4c1cc842b0f3a 0x1da416e82c5062e 0x301c58c823f0926 0x119c29f85450966) (w 0x2044bc8587020a 0x101c0ca441f808e 0x279c10d8804832b 0x10964ce82b51b52))) (q (q (w 0x1e7427e8c3119e5 0x115e29e84b31266 0x34b40cc80910849 0x13e40cd8cf30856) (w 0x11d609581690b0e 0x124616e82d91c35 0x115c24884750a8d 0xb6416e83930732)) (q (w 0xd7c0ca84930b9a 0x11c040810508ce 0x32a47424195883e 0x26744f3880e86bf) (w 0x1d9220fcb9b0856 0x279c35d88051bc6 0x2444ce807d0b5e 0x2bc20f8cf30332)))) (q (q (q (w 0x66c215812b0a76 0xb741c983991952 0x25e40a3849305b2 0x414233854302d2) (w 0x65428b85410b0e 0x41416a80470102 0x11c08282df008e 0x2be3808a288103)) (q (w 0x86c60541059836 0x2446d4899d084a 0x64c0cc89430256 0xb74649800b16a6) (w 0x5140b485cb05b2 0x11c23385450cb2 0xe641c983170486 0x133408283310926))) (q (q (w 0x12cc05740918102 0x2b2c04084cd0122 0x11c26682df0102 0x14ec3bb8c268123) (w 0x1332048c0810122 0x246023809105aa 0x1fbc2a2840b02d1 0x186a057c0250ec6)) (q (w 0x1a94215866716ae 0x15a41e0844f14de 0x161c23380af0966 0x1fbc3fb83610fd2) (w 0x9402380911202 0x12cc13c8932815f 0x186c2d884f7179e 0x2bc247848d16c6))))))) (q (q (q (q (q (q (w 0x11c04885870102 0x2be1e280250fe6 0x186c082cab50505 0x90c5b282dd19b6) (w 0x2ba0a2c58717be 0x204048814508a2 0x237a023c025008e 0x2efc144828b0446)) (q (w 0x984141408182ee 0x2be16b81128123 0x175443a864910f9 0x1f0c27e87c48227) (w 0x19240a684fd0566 0x64e4888690828b 0x15ba0cacdb50e9d 0x239c0c94105820a))) (q (q (w 0x1a041d541998b0e 0x24e4558421b864a 0x47c4498cfc8663 0x34c167800c878b) (w 0x32ac1418c43198a 0xab416884e712a2 0x102e5708606801b 0x19d220fca6d0751)) (q (w 0x16d2212c43b087e 0x2fd222bc2a9189e 0x11ac25244758392 0x2eb40f84493875e) (w 0x140a266c1bd01fe 0x2d42f54563979e 0x159e07d8cbe8acb 0x19aa2b7cd570245)))) (q (q (q (w 0x17aa2d7c3f3013e 0x7a404b8019007e 0x2274691812103d6 0x29722ebc07d0c0a) (w 0x18cc6fa4659800a 0xd54019465b8cce 0x176e2ed8a068067 0x21ea330c0b90ea9)) (q (w 0x3302089c5d90226 0x2ec3a146738482 0x3f405389588cfb 0x158434f84548d03) (w 0x1a4e00788128d23 0x1a6e5f0891d1601 0x85610a89990c35 0x263234fc6a31869))) (q (q (w 0xee43df46a181b6 0x12ac43846a58776 0x1b466eb85268d57 0x1f4237cc5dd17f9) (w 0x202c40688110c8a 0x19162ee88071002 0x5540a781530df1 0xb6416e86f88e3b)) (q (w 0x1d8e27e873793ca 0x339a3b4c5dd1015 0xa4c3a9477784c2 0x177435c87648f2b) (w 0x1ef62ee880c8d73 0x1f420e0c5dd0381 0x2aec09147c38bba 0x20262ee88108f8b))))) (q (q (q (q (w 0x191415782a90df1 0x38c34f86d88c8b 0x123c2ee8765005e 0x250c4f28b63004a) (w 0x6ac23389030e3a 0x8cc34840258f7a 0x1b74293402f87a2 0x6bc0d386d08d23)) (q (w 0x1b462ee88068d3f 0x1d92017c0ef005d 0xf3c56f40ef8bba 0x1d400a812f060a) (w 0x23240f38413150a 0x1b543198913134e 0x166c0d581c10db6 0x12ac15c86d11286))) (q (q (w 0x1da419287bd1012 0x20242c387988383 0x10ac4f289030d2a 0x2d421e7cde11286) (w 0x23722e3c5870b8e 0x96c05686f9055e 0x250c4f289330ad2 0x16cc145864504b7)) (q (w 0x14ec29e89430b36 0xad429f81691836 0x17345a846459202 0x17364f282b50a76) (w 0x1a64326875f0f85 0x28a411183c10826 0xa2c2e689330ad2 0x14cc2e385b30c8a)))) (q (q (q (w 0x14ec4a1842b13ca 0x3784192853f1836 0x171e15a853d0ed2 0x17364a18bed0e6d) (w 0x17342c385cb16a1 0xad429d894313ca 0x1a660eb86448d2b 0x1a5448081c10b0e)) (q (w 0xf3c2e3855103e6 0xcdc1a984451bc2 0x10ac4f2830f0622 0x14f43b48c1b1286) (w 0x14fc0b4853b0f7a 0x152432241c1856a 0x279449085cf180a 0x2d6a2a4c71d056a))) (q (q (w 0x15241e78b63004a 0x306c38e894313ca 0x14ec3de853d0ed2 0x240415a853f02d2) (w 0x88c56287c2804b 0x14c467686eb0aa2 0x16a42d6831b1012 0x942b985910b0e)) (q (w 0x1c744a189e51202 0x14ec3de853d0ed2 0x70415a853f02d2 0x1ec190866a804b) (w 0x79c0f584d7035a 0x1b541e38633134e 0xd8428689950db6 0x444b045498956)))))) (q (q (q (q (q (w 0x1f43c5817f065e 0x75c06a80fd0df2 0x2014490821d1336 0x1b4438e88010a92) (w 0x14ec3de853d0ed2 0xad41bd853f02d2 0x89c2ee81f313ca 0x1da40b181330462)) (q (w 0xad429f81690a7a 0x135c1d1850c865f 0x18cc361898903d6 0xcbc2ae86f10dda) (w 0x5a456287c302c6 0x14f43b484ab0a7e 0x7cc15a853b0f7a 0x240c4908be4865f))) (q (q (w 0x2624286835b06c2 0xcbc111855d0dda 0x202429884ab0aa2 0x161c2d485ad0636) (w 0x27942b985930b22 0x14f43b4871d1286 0x70415a853b0f7a 0x153c2e6432f804a)) (q (w 0x1d8c2a84549856a 0x2dfa2e3c2b51286 0x2d8c18d83cf080e 0xcbc2a485c70a62) (w 0x250c4f281c1004a 0x14f43b48c1b0e3a 0x9615a853b0f7a 0x240c0d583610d71)))) (q (q (q (w 0x119c24784871202 0xd4c2e785c70636 0x1c744a185510b52 0x14fc0b4853b0f7a) (w 0x9428f89db056a 0x152434c41c193ca 0x1ba2197c2b50a9e 0x1f0a1e7c163045e)) (q (w 0x24040d583cf0316 0x202425581f302d2 0x17746e8418b8ed2 0x1bc431981e9079f) (w 0xad41118dc10aba 0x26120f4c1f30e3a 0x240c1e08de1088a 0x32742ad8da106b6))) (q (q (w 0x263c4b389a70a26 0x58c0f3862b0c5a 0x1c740f48ac50f86 0x15cc0f9853f02d2) (w 0x202425585ad0b26 0x27940e0832f0b0e 0x1ef429e87691286 0x37820f3c2b50a76)) (q (w 0xe1403d8b6311ea 0x89c292896106f6 0x156c2ae83050142 0x7cc368871d0b76) (w 0x4c43b488090956 0x5fc3e18169034a 0x62c0f382dd0df2 0x1ef42b985870b5a))))) (q (q (q (q (w 0xad429e853f0a76 0x940e0832f0b26 0x7aa012c9e51286 0x943788633079e) (w 0xb740b186f90432 0x7cc0b487690f86 0x164c2c385ad0316 0xcbc2b989e51286)) (q (w 0x14fc29d87bd0382 0x3652012c2b50a7a 0x1bc4319860f079e 0x2b141118dc10aba) (w 0x16b440484ab004a 0xcbc2b985930b0e 0x1ef40b481c103e6 0x14f429d853f0ed2))) (q (q (w 0x1c7415a894313ca 0x202434d8902804b 0x14f44ee86a50ed2 0x1c7415a894313ca) (w 0x110c6f0854b075a 0x1c744428943186e 0x62e01282b50856 0x12ac2ad88b10de1)) (q (w 0x1ef41e080d50ae6 0x14ec22d8b770b9e 0xefc1ca8ba90e3a 0xad444f81931012) (w 0x144a0e0c94313ca 0xd840d583a7170a 0x240429d87bd0956 0x1bfc16641e7856a)))) (q (q (q (w 0x144c2ae81a10446 0x19fc307898f12ce 0x12ac1b083a70d0e 0x173c2b9853b0f7a) (w 0x1da40e0890303ce 0x64c1ca88090a7a 0x27940c5889f077e 0x22141d682b51286)) (q (w 0x62e012834d0e3a 0x276c15a854b0049 0x279438e8025186e 0x26440c583cf056a) (w 0x7341604025856a 0x79e12b83dc8317 0x275a0f4c0b90ead 0x8bc13b425780fa))) (q (q (w 0xe5662c85b0865f 0xefe29885291415 0x14fc0b483cf0381 0x14f40eb87690aa2) (w 0x279418784870a6a 0xf3e61d83e68383 0x186a1eec5cf0b22 0x250c01289e504b6)) (q (w 0xf9e2ee872484b7 0xad4203c07d1321 0x14a65c18550891f 0x120c18d84fb1115) (w 0xad44a1871d090e 0x2a9a241c9e5004a 0x108405983c10816 0x23cc3da8de1084e)))))))) (q (q (q (q (q (q (w 0x14f43de87690956 0x279449e88090a76 0xf9c2d88573068a 0xad427d83ad0776) (w 0x2d421a2c0251286 0xc3c18881990a76 0x944a1848313ca 0x70418d4199856a)) (q (w 0x16c437c85910a66 0x2794241891108c6 0xad401289431182 0x106457783aa8383) (w 0x1824305891311da 0x2aaa1f3cac70192 0x116c5d1835b01aa 0x1b1c1c684608817))) (q (q (w 0x12ac10d84d106b6 0x1b04404853b0f7a 0x6640e084eb0816 0x1da419283e70f86) (w 0x250c15a840d0a7a 0x27942418911091e 0x1be416e84d88333 0x14c45ad898b0b56)) (q (w 0x31641ec86c10636 0x120c48881c109ea 0xad429f80251182 0x15420e0c9e51286) (w 0x1be429981d7068a 0x23040e084fb08c6 0x27944a182b5004a 0x11820e0c1991bc2)))) (q (q (q (w 0x2cc06a842705ca 0x183c47681230242 0x1be2172c6f10dda 0x944f28c050336) (w 0xd1601285b504c2 0x1da429d84ab0f79 0x157a1c6c2b50a7a 0x30821f3ca0d1692)) (q (w 0xe342ad83c1130e 0xa2c1f3822f1202 0x123c17281c10f86 0x161c4048573004a) (w 0x120c0cc8de1068a 0x1ef20e0c94313ca 0x1da429d83c1178a 0xad42db8df718b2))) (q (q (w 0x15cc012848f05ca 0x37841a285871012 0x250c4f284830332 0x123c3e241998382) (w 0x250c15a80251182 0x240c1b087bc8383 0x182c47683ab0a76 0x66424783250382)) (q (w 0x14f46f08769056a 0x24fc1d541c1856a 0x1ef405c83610246 0x23cc18e89030f86) (w 0x14ec0cd8591161e 0x23040cc848f0382 0x9415a84fd127a 0x1be20e0c9e51286))))) (q (q (q (q (w 0xbac4f242e585da 0xb960e089e505ca 0x144c58e88830d3d 0x269c194802f0a1a) (w 0x39ec55584ab131e 0x202430386091c16 0xd8412d8ceb01da 0xb643de84b31202)) (q (w 0x16ec0a88d211856 0x664481848f13ca 0x13d43b484eb05ca 0x2952017c943056a) (w 0x12ac10d8de107ba 0x202429d87bd06c2 0xbc37c853313ba 0x13ac27d84f50ed2))) (q (q (w 0x250c15a802513ca 0x66448181c1091e 0x240c06e80ee805f 0xf2c5878de081bb) (w 0x240c555831d08aa 0x94017893d1012 0x181c49c89e51286 0x66417280dd0242)) (q (w 0x14ec3de40ef891e 0x1644077836102a3 0xad44f285330b9e 0x3be0cc89031286) (w 0x2404145822f1521 0xb642dc88f30f86 0x3bc37c8d2108c6 0x2794017893d1012)))) (q (q (q (w 0x7042478943004a 0x250c01285b0805f 0x37473d8150804b 0x279401284fb091a) (w 0x1c742478943056a 0xbc23381991206 0x9601789e50b96 0x34ac3fa891b0f9d)) (q (w 0x376012894c805f 0x1fba077c3cb0831 0x12920a8c24f078a 0x5640ee419988ce) (w 0x7762f9811e8383 0x22e210dc6970831 0x2f24388424f804a 0x11541b38df884b7))) (q (q (w 0xc7c49c847308e2 0x1c2438887a9064e 0x12ec2bd42b586c2 0x4d428942e58982) (w 0xc0415a431f8262 0xc7c1e5870905ca 0xad61b08711131e 0x115408e83a30831)) (q (w 0xb9623684a2823b 0x89218fc2b11b49 0x2b4126422585aa 0x1f5455d8378849b) (w 0x247c2ed8802864f 0x180a112c59b044a 0x89441b88330c92 0xd161348d76844b)))))) (q (q (q (q (w 0xde66a887b71bed 0x281a1c6c53d105d 0x30dc2a843c5804a 0x1f5455d827687bb) (w 0x20e42ea85d087cf 0x9ac6914225844a 0x1f540b183e7064e 0xe34112860f0c9a)) (q (w 0x1e82112c7bb1066 0xc9e3eb87df0796 0x26c1f8803d0cd5 0x1a8c6fe87cd14fe) (w 0x22e42f981210026 0x280c19f80db145a 0x69c4af438d8e1a 0x484160803b0026))) (q (q (w 0x23f445c85f3145a 0x10bc33a43e78e22 0x19243f3440b885a 0x11ce2ea8d668843) (w 0x249a241c575149d 0x117a1dac3b5076e 0x2b021dbc45b185a 0x1cbc4368da906c2)) (q (w 0x123e0b78490891b 0x215465580911c35 0xa2c567409182de 0x123c43c82c70506) (w 0x244168880f004a 0x88c327834a89eb 0x199c17c828b0506 0x150c48485d112ae)))) (w 0x9440784f513aa 0x5dc04882d103aa 0x91891e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,75264561580627512442446007),(7,9150620989088540393593),(14,62871522110316105037914252),(15,106115154051119),(18,1572993),(23,6125867125761287662362824324538382),(25,119308287025286),(27,117660227149882),(35,133605495619799),(36,9150620989089882620032),(38,16106577943),(39,129361814882706616601763866),(40,1094495120404078731),(41,19109680895795185690677187267669344262),(46,1139544310817661106),(48,7564029863616033464461),(52,1504258905759424519),(64,571983612963129092403693576218),(65,8929066404873044705419),(66,1117019164378587264),(68,53198934889708114599313542),(71,15637487750),(72,8855279429127962419350),(74,75264118642582117221253288),(87,1026923530653245579),(88,138555110064257),(107,15089733908563463725062),(110,12885082126),(111,13651113095330943262770),(119,12618090910408099020822),(120,1825580289944514897476308764278790),(128,1135026965348057115),(130,604188189753717388217981264050),(131,15772155968),(133,1288079524898250777),(134,14564253847),(135,481917599077490726),(136,599232500181689616621871988886),(137,133053860028530),(138,2312442299146564760276648040136722),(139,157233854144537),(140,157246270390319),(142,856757880895007686586844528662),(146,70370489188366),(150,8929210537655118815371),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(161,14905419600110310195234),(162,1121529364297031849),(163,1035949424760234184),(164,73450656243292862095245459),(168,1288149352678916118),(171,194620672491619),(175,13208413748962376736809),(180,1425454),(181,10847144907794660253702),(182,10847144912192706764806),(189,616564265785070719723181252782),(190,1053963273782313099),(193,9335110971468977643707),(197,1414190210337841178),(199,1292666692107460667),(201,76473745663681218024734920),(202,1288155944110972975),(204,193528878596176),(205,136905573990569),(206,1094502817254269082),(216,10994520702001000833034),(217,2150183021712667094620374800023562),(218,10994736881380184383498),(221,1117010919316668566),(223,1058448728716075162),(224,166037463367727),(225,837765199746654346),(226,133605830647955),(227,70729023428980979499384970),(231,3166841946426044148032764345832170247262806042),(233,8486488680434569994374),(238,28789915670),(243,136352328237113),(244,136347495358487),(256,129205569773696),(259,131951060058134),(263,76473745663680668939780263),(266,626472924476817994562208727191),(269,1932092074401251350),(270,990912328303599755),(272,9187564043225643098295),(274,14362787926),(282,11289668611578937106450),(283,11289920813158069854226),(284,282270278373146871828672757766),(287,1121529913046163637),(292,414381199000289302),(293,1089973376620331187),(294,1089987120515678387),(295,3506368),(299,1925135),(301,576524531696025650),(305,4722884453457749278807),(317,1000363755031125274863698772038),(319,128108541304966),(338,614054529363309102598229131288),(346,4722929496052166516823),(347,93696215596106098189680687),(370,1585337445967945816),(379,1441220604597829680),(390,14794739153262386675778),(399,1121529913448865973),(403,856725237389530740534217719834),(405,14462706768234112671750),(407,11437499272096353927190),(408,1878069771271626781),(409,1094503367077224661),(418,7302553858654304744000000899833896),(419,8855301925677031571482),(420,601708682971479263127449272524),(421,916151800548492188690220367922),(423,136903225057464),(424,1819518574713471015),(427,1121523862846480534),(428,8855473083359028437034),(430,247615514018863101733507317766),(431,76473745663674068514472104),(433,157783878352922),(435,1558304301049856011),(436,12175328519691929477130),(442,73148720008353628869181578),(444,76171514204273961841655988),(451,576496490122526745),(453,576510785988304918),(454,316942876597158489520035086365),(456,1080990366620311591),(458,9187577553474769576146),(466,67797402372312751034125638329052971018),(474,14315123807346273828881),(475,8117553796211801292946),(478,5111783787408652625982233968566452),(479,9335137999114123043026),(481,73450729886136926427529384),(482,12885434424),(487,73148498570862451714842824),(489,12470404365078758055954),(490,12470512451469814947858),(491,12470512453668838203410),(493,131949515972663),(494,72846488539944670788452497),(499,21269818397994202005245981552445440018),(500,616566985831226315848868618414),(501,599232500034115663481835536518),(502,73148498570861897797746822),(509,8120926233),(511,532536),(512,203417369329699),(513,106115154026543),(514,1035937327380496551),(515,1974287),(517,15052993573043837698114),(526,104581381609640741120475162),(527,12323397936960361390094),(528,9187564022332639903798),(530,15052993573043099418649),(548,131953609678905),(550,69520318997255801788555286),(552,1139547607875928122),(555,1121515066753458342),(556,138546787049495),(561,1139547610493149365),(569,8389263389),(570,1089970077145382957),(577,4722929499351238410332),(582,1080992563093790746),(584,139104328573096),(585,193522637168717),(586,138553297944732),(587,1094477526070509718),(591,193522167414857),(592,8486322008206566809616),(598,194621209395299),(599,16242262243),(600,75264635322574957832405161),(601,15705358563),(602,16242229475),(603,1859759),(614,542274261241364605049249054859),(618,13208337187767973240879),(620,599232499111769452597506064552),(621,15503638582),(623,106115422757008),(625,1711436585663037469),(627,9187568552321285021865),(632,1621353597059530792),(633,1621361843598065704),(639,981863892194385942),(641,1080992019110232232),(642,9298212957725321977899),(644,8966153566498823250120),(651,9335174031210683580598),(652,32947139636544433371283490),(653,10134487087),(654,626468692609219500911581560987),(658,37480722140563735033741346),(659,1639378441399271468),(660,626472924403049029917168238768),(667,9335151511563212128460),(668,1135037413930401964),(678,133606837731506),(683,114852675792885822756905011),(689,8855486620552029077654),(690,123615100178949695544049670),(691,68916852234211894783967389),(695,216198623455789070),(701,576524531696156754),(704,36272091640008663909163026),(705,15369420823),(706,921139219441970303187357696050),(710,2454453842597238586166346861051922),(711,1139544311555612853),(714,9335169527061367455956),(715,8389558363),(716,599232500034174211926862971030),(727,16617236416925606785221221818539524102),(734,152227352245898735853438927594917568786319055415146388936003821640),(744,3539072),(747,15238852613418789494818),(749,8120705080),(751,14351864145614343323654),(752,117660630597718),(753,14499438098204019736582),(754,14647012050793696149510),(755,14315123789751604543522),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3449143),(760,26391433494550),(761,3514655),(762,3547451),(763,3383424),(764,1139531116342124698),(766,211692274780913678),(767,65289927034732198289293326),(768,3416349),(770,3383583),(774,8590319642),(775,3547423),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,623997044361407791257462669479),(780,3186983),(781,1139547611231617208),(782,3186987),(785,14647165200672710262850),(786,972895730502393991),(788,4722659243236857823246),(791,396364600662237198),(793,3547439),(795,247603725700719154157431570448),(797,3186995),(800,3350835),(801,1445686270402904086),(803,31131869222130632009891854),(804,139104932995265),(806,3547447),(807,623997044361407791257462661287),(808,75264635336085756714516649),(809,70372704010266),(812,8486470648443270512787),(813,1072111387911986405949902807054),(815,100065692762251),(816,133048557821975),(817,4722659243236857790478),(819,3547457),(820,576491542320398358),(821,2028448957264014187361744988487686),(822,3318099),(823,3318109),(824,14942313105852063088706),(825,842273747041968275),(826,15052993570294320398402),(827,7017998479299053705291418459914246),(830,105558955261975),(832,8634062617628936134794),(833,2744448),(834,3514703),(836,3187027),(838,1116991675178483841),(840,1747464832456163372),(841,74961887183172657988239424),(843,3514711),(846,481935743770910734),(847,20605244982255134494965230216925036550),(848,1414193508872806429),(849,3514715),(852,2515266406971510306941989988876316),(853,9150638968851158327395),(855,131951194357894),(857,576529479565533272),(858,4722911482202406191160),(859,3514721),(862,14942159963120948363279),(865,3481959),(873,2973999),(875,9150639005139001679915),(881,123323642009937538569273382),(882,1116972981198831736),(883,43985431379982),(890,11807033199945849511984),(894,23623311433),(896,16645005533),(897,8389353552),(899,70377133506589),(900,4722776358269995270214),(902,8590688336),(903,5132066196407472442726687203328169),(904,3408000),(905,1121529912375042229),(906,3473536),(907,576524531696156722),(908,9187564044322335940742),(909,208915598835803),(911,66524816007216),(915,12766227891575069573179),(922,102266997989527),(924,119854888337473),(925,116006866083914),(926,138554908754132),(931,11142099159290017587238),(942,8929264569304701395113),(949,1121528811319795872),(955,1026922431410167976),(957,138553096110173),(958,626472924366164552817562976456),(959,824241204979908742),(961,819735405792378934),(963,576529479901085761),(965,864771402066083904),(966,9150638998538911440939),(967,4722830383870988599310),(968,963869287847886934),(970,131945757876279),(974,1026919683100868776),(978,1558304301049856059),(980,576519582350270546),(982,2454431560583041301546289728946210),(984,1135006073687965820),(991,76473745632148873740386504),(1014,1117010367815032890),(1072,1135043461781430389),(1088,1094495120471548102),(1090,125359158403281),(1091,2629919),(1092,21542158358),(1094,136354072633434),(1095,8590467120),(1096,16644964441),(1097,157236270161942),(1098,10552654622728702066710),(1099,3449209),(1100,3088705),(1102,3383599),(1104,576527280542253112),(1105,73148646149317537614151818),(1106,8590655568),(1107,4722884455657577693222),(1108,576527279736946744),(1109,16644751449),(1110,52174511276860419380520079875125870617),(1111,1026940026280878283),(1113,70374851567630),(1114,11142297321521979711530),(1115,131956026343517),(1116,3506304),(1117,2351232),(1118,770141377353924622),(1119,119852807938071),(1120,1121528812863414441),(1121,1414189110826254383),(1122,108205613165563492789141574),(1123,157236270161934),(1125,70376865062992),(1127,282280554095039643588122443794),(1128,11437526296992653131814),(1129,8929061902373466005673),(1133,157233853964302),(1136,4611978784842518511658),(1137,1139547611231568050),(1142,3481935),(1143,576517382991380494),(1144,1085473625350676640),(1146,31133049948863736691679246),(1148,116009685147786),(1149,9335137996364538454189),(1150,3416379),(1155,1085497268139065425),(1156,3440768),(1157,3481903),(1158,172635338530842),(1160,16980418780),(1161,3449175),(1162,396364600662482970),(1163,391843957598208026),(1165,4722830383871055749134),(1168,1139536064883155144),(1169,3416445),(1170,157246269612079),(1171,14315123807345938333762),(1172,133606032556210),(1173,16309330098),(1175,136354877939814),(1176,1035891143395270680),(1177,1139547611231699122),(1178,2892111),(1179,9298280515572252205233),(1182,1139547611231748312),(1183,2744607),(1184,539802914745270831757384581259),(1186,136351656714294),(1187,8929260079443331440723),(1189,1035930179346415643),(1190,8590114830),(1191,16644964481),(1192,16711983288),(1193,1040449725516931207),(1194,131957100691503),(1195,3449203),(1196,1053962723422060682),(1197,8486484144393913065499),(1198,193530691453020),(1200,2170465435547780508135207559380998),(1201,113643749955256794804297784),(1202,950361788171845811),(1203,3416435),(1204,11142315338119445266446),(1205,9150639008432972570679),(1206,6368958896100904042723409526079528),(1207,13651153631026661179442),(1208,131953878859803),(1209,3947868971642804027406),(1210,136343804387383),(1211,9150639005139001606187),(1213,13208332681418425950255),(1214,842273747645841542),(1215,1338782651207984607975840436797446),(1216,1139544862318485724),(1217,166029410254886),(1218,9335079442422691348680),(1219,990912328639144083),(1220,3481963),(1222,1414193508872806426),(1223,3416427),(1224,1974318),(1225,960678044181140015910979174434),(1227,576519580135342127),(1228,76473745663674071132086487),(1229,8633918497494601515146),(1231,16644964444),(1233,1035946125889290374),(1234,1094495120404332698),(1235,3449191),(1236,118211594215559),(1237,8412710711340798935190),(1238,120410617782426),(1239,134704738697353),(1240,864793395117564060),(1241,100615380688935),(1242,136352328261805),(1243,1090000867967975594),(1244,113643749955257344492765209),(1245,8634112159971199967296),(1247,1121523315305275561),(1248,136903694680169),(1249,106115153993775),(1251,1914056233065988110),(1252,73450729886136376067539078),(1253,8486326530506415587462),(1254,1053958323832209555),(1255,9298280542513307254996),(1257,7261870236196289693586831184281622),(1258,1094477526070542490),(1259,1925166),(1260,1085497268139327537),(1262,1139547611231781084),(1263,15089733922307694616582),(1264,136352395354240),(1265,1121530462131003561),(1268,1139539913039519898),(1269,133605831188693),(1270,1094498968963555482),(1272,118211594494102),(1273,819750799357165583),(1275,106115154428032),(1276,157236001456153),(1277,1094498968359362743),(1278,1892398),(1280,563016481593032760),(1281,8590688344),(1282,576511335945879578),(1283,8590467128),(1284,68725584314442),(1285,1053963273782313164),(1287,175930249584696),(1289,7505387856700126030729720984199195),(1290,2028466291749516060052333485178886),(1291,238052857880624),(1293,576509136183967766),(1294,1094495670428688586),(1295,157234122432534),(1296,47833453641753),(1297,1558314197728321562),(1299,4722780864069048614938),(1300,1099011914909311159),(1301,252231819058167830),(1302,8590147606),(1307,132504036917312),(1308,70372703944730),(1309,68727597850716),(1310,70374851567638),(1311,9597616150),(1312,576509136654090262),(1313,576517383058546710),(1315,901329760961706433388141428779),(1316,123623216985055448724119566),(1317,576493191252230170),(1318,1058466873409495179),(1320,118761685926023),(1321,1441220608355999797),(1322,1035946675981140168),(1324,1121523865061089449),(1325,8486331036855090659496),(1327,157236001693722),(1328,968376736571383955),(1329,2515308503280075497729613917339700),(1330,869295345343209638),(1331,8412701696994047139994),(1332,1094498966614499475),(1333,6494042137350181486614),(1336,1121502422369616022),(1338,104580717454782197068726298),(1341,1080992019110232231),(1344,9298276039463033012434),(1345,1080970025991831720),(1347,869295894964699280),(1348,8389353560),(1349,576511335207616526),(1351,9187514494833447813320),(1354,986403780672577675),(1355,1396163716999209010),(1357,157240296693789),(1358,19193348113),(1360,193519952724033),(1362,1135043460169924701),(1363,19193315345),(1364,133605831123122),(1365,40686628061198),(1367,123623216985055448723996682),(1368,1558314197728321565),(1369,70373106712624),(1372,12507189738243388162054),(1373,14362787863),(1378,8486331036855090684078),(1379,157236001693710),(1382,19194372122),(1384,14020966716625669070901),(1386,4243016880121228509206),(1388,8929093428670369226921),(1389,101167351095319),(1390,8633913996085943459883),(1391,13318846477486608433158),(1393,118761685434439),(1394,1515585),(1395,297140974714950986839901093940),(1396,16106840087),(1397,1026942225639629000),(1398,1094493471136735379),(1400,157240565358647),(1402,114857140314786375599358009),(1403,9150548929847785488473),(1405,282280555275775397087943393298),(1406,1094498968963309715),(1407,931039717589282765552942252104),(1409,16644776141),(1410,136355549724761),(1411,1121529913046393045),(1412,9335169527061367455961),(1413,76473745663678469782593736),(1416,15089733908562725429258),(1417,183624683593798),(1418,8892393620597372199057),(1421,157233853972505),(1422,1630361895557636173),(1423,1012735900393173226457181380626),(1424,846853145309220565352855535686),(1425,1288079527045980215),(1427,1378133375638200343),(1428,102266796662930),(1429,916177787583101432530488442964),(1430,157235599204378),(1432,76473192009122789901680778),(1433,1585337445967921181),(1434,9298280542513911234761),(1436,8929066404872709161106),(1437,576511335207223318),(1438,1950157048700657686),(1439,117269494144196338226946082),(1440,1558295504352788539),(1441,1540287703315832914),(1442,1094477525197996179),(1444,118761684885527),(1445,120960977158219),(1446,9335169527061703000269),(1449,1094477526137757862),(1452,1026942225773822109),(1453,1139544862318362829),(1454,8929061901822569136274),(1455,532528),(1456,1540294300318351379),(1457,1121521666105204940),(1459,13355924648406880313355),(1461,1094495670428213395),(1462,1089990971155439762),(1464,12618090910408166268998),(1469,1139547609419415733),(1470,14942272563556993163270),(1472,76473745668182069678473425),(1475,1639378441399312428),(1476,1441222253865246745),(1477,122105197422654854925770786),(1478,102816485294234),(1479,819754099772031030),(1480,100065222467638),(1481,133605831155925),(1482,126450682748951),(1483,981904030141407378),(1484,869294794916208694),(1485,8597119583838905966732),(1486,601707171482019217629267410998),(1489,9335079442422691332250),(1491,8412701705241055789210),(1493,8966144560948835467414),(1495,98416425255046),(1496,8966135548799832473746),(1497,14020102025498824892461),(1499,1094498968963571890),(1500,1094498968963571893),(1501,73450582456316567458594962),(1502,8389140528),(1504,599232499111764944048062873734),(1505,2089335797133173826439968242941962),(1507,15369437304),(1509,576487143736950822),(1510,11437499272096421175334),(1511,128107534688406),(1512,16443654365),(1513,69823878784448976383066262),(1515,1089992620221554834),(1518,8634058074443668545626),(1519,9335174031210079281335),(1520,1504258906229702670),(1521,8590319638),(1523,70372435550233),(1524,8855400982331596677134),(1525,1540279456911474743),(1527,12323506031598225670158),(1528,8929174493463661822102),(1529,163425616307353245215308726278),(1530,1089970077414260850),(1531,8412584591307564245127),(1532,68915892971992665942253714),(1533,837768498281513018),(1534,864790096045736000),(1536,1035945574924869696),(1537,995415378779332754),(1538,139104597278893),(1542,1139536062601035915),(1543,1504261105521393734),(1544,1504261105521393678),(1545,8966153565944704819334),(1549,1974499),(1550,8486321992267675230262),(1551,1121502421899878560),(1552,972895731106365586),(1553,9187577558973266985127),(1555,136355549470848),(1556,891425031574011810672575963208),(1559,6174736449),(1561,9187577554575019221164),(1562,1558304301117038618),(1563,1085492868750647441),(1564,7748497304351115518041),(1567,13355929156955920621615),(1568,16913465473),(1569,1121502422369714342),(1570,35737819283481),(1572,1116994968142667834),(1573,1121523865061171383),(1574,125906430140503),(1578,16616688715104353277841031299877453839),(1579,1049465171041706152),(1581,133048558100567),(1582,8929061902373466046630),(1583,1121514518809747640),(1584,9335169515515353694236),(1585,8892199938323725557814),(1586,7121262966551994310710),(1588,562985691509047338),(1589,175930249584688),(1591,21475369016),(1592,1504258906229432337),(1594,73146875099735434166681735),(1595,102265051635847),(1596,102258474147863),(1597,102266795671575),(1598,120406858768467),(1599,13208386729564038815782),(1601,7121276478999942758446),(1603,1135033558256771143),(1606,101167351849095),(1607,75264635363083714307678375),(1612,1116991675178483832),(1614,1630361895557619754),(1615,76171477315281164759933111),(1618,13651113095330339184727),(1620,124806650757288),(1621,8412557571359201657000),(1622,8412526040113757872262),(1623,1135041812513841332),(1624,1135040163111444597),(1625,9150404784419448447030),(1626,1099011914909573335),(1627,1094495120471548039),(1628,123615100178949695544115210),(1629,990912328102273181),(1630,1058466323049701515),(1633,1094477526137757831),(1634,68915671629080378624761991),(1635,9298262511619103187123),(1636,120410617364555),(1637,968375087236792467),(1638,69823878640316744065187990),(1643,9298280542513306992820),(1644,11437499272096421175318),(1645,1121521114201645228),(1647,70373710807054),(1651,1026919682631098536),(1656,70730203930465924903460878),(1657,1139547611231748280),(1658,481935743770910742),(1661,8120893520),(1663,117660226895895),(1664,100953939833753197487767566),(1665,1035926881885814886),(1667,9150620988537844391975),(1668,1094502817254269129),(1669,1094495120404390089),(1671,23689814038),(1672,183623408468015),(1673,1504258906229653551),(1674,1396163716999208998),(1675,1288061932712206361),(1677,11437247068317056942099),(1679,1121523315305357481),(1681,19193520150),(1684,16711983320),(1689,124806113878154),(1691,29058670648),(1692,14942425704639981224002),(1693,175929981149209),(1695,15053106169082238533698),(1696,6863017558368784269427),(1699,1914089222441812010),(1700,62871485216827956612153484),(1702,12470512453119216607250),(1703,14351864159359312551942),(1705,8389140536),(1709,13208337187768711651403),(1711,8590688273),(1712,59485386955573298366970991795922845730),(1713,792729753094307879),(1714,1121529912375124149),(1716,14351864157160289263626),(1717,576523978181894170),(1718,97315369525304),(1721,157233853874183),(1722,626472924366146514227314466984),(1723,108816532174561988472799270),(1726,2028404386283927211470834052063238),(1729,12282405030),(1730,9335174031210683621558),(1732,157236270161967),(1733,576519582752784426),(1734,4722884455657577725994),(1735,2028404388097315963414624241598479),(1740,238050374803503),(1743,9187527987488173162550),(1745,222849156487367541195838472207),(1748,16107307089),(1751,1121530462466654392),(1753,1134975280180830263),(1754,157236001628185),(1756,76473745663672971553325268),(1759,1116971880478531599),(1763,15369650290),(1764,136905573605465),(1766,828762946549137542),(1767,8412544060560386654376),(1770,131956026343451),(1774,15052993575241854238749),(1778,576511335945920571),(1780,98414881103898),(1783,576519580135317530),(1784,562999985562935343),(1785,1693423836756484184),(1789,15384998938672699645978),(1790,70374851715098),(1794,837769592356388891),(1795,118477903405421912725274630),(1798,108203104088588605979025455),(1799,623997043402050974995499638963),(1801,1612345298024849446),(1805,131953476337832),(1806,72538648572195291275821096),(1808,9003105606937009922230),(1812,157234122432526),(1813,1053948423999258730),(1818,9335174025712857014465),(1822,16913399937),(1823,1080992565912002603),(1827,131956831084615),(1830,1117012566838542363),(1834,1139516270451359802),(1839,138554572505181),(1841,16107880537),(1843,1121502421430018193),(1857,981890832914423898),(1860,76473745663672971284644009),(1869,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541071 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123e07980f70d5d 0x278227ac091050d 0x2460488a71129e 0x24429ac3c5101d) (w 0x14d2048c4f50516 0x98470d82ab0516 0x35444482f889eb 0x9e414580b3059a)) (q (w 0x9427a81b70122 0x26d22a4c2ad101e 0x13d627a854905a2 0x9451645498502) (w 0x152c1678a828a97 0xb3406a854902de 0x2c22a4c0910166 0x1332042c08505aa))) (q (q (w 0x25344ac81f300c6 0xb7c2a58dd5111e 0x255c2b0834b0782 0x12ac04880b31212) (w 0x21d42a1886d10ca 0x1514042880f004a 0x152412182c70446 0x2c615a8842810b)) (q (w 0x2140f782c50501 0x2704268408589ea 0x242452189a70856 0x15c215ac3250956) (w 0x21d41218b5311f2 0x151425b8865056a 0x21427a80910166 0x33c35742b590da)))) (q (q (q (w 0xad44194549819a 0x150c01280910a92 0x323c1328e1a856b 0x2ebc140816f0a97) (w 0x13d404282d10122 0x2fe416281f08a9f 0x8c140823b0b27 0x21542a780050052)) (q (w 0x8e15a84f50122 0x210a014c0250e21 0x32bc3ba817d1562 0xa416a82d310f2) (w 0x157437789670d46 0x21942a1886d0956 0x8ec11188750046 0x2d4c5e885730502))) (q (q (w 0x4a460f42b589ea 0x18c03f80dd05a6 0xad42d9819703e2 0x6f404880b30a8a) (w 0x65e27a80850046 0xb440eb802514d5 0x2cc42a81971956 0xa0401181bd0122)) (q (w 0x1fc103419789ea 0x9404880230166 0x21e41988606840f 0x1dd470d82dd023e) (w 0x35407b884304ca 0xb342668c8f10da 0x21427a80b30a86 0x24413e8023037a))))) (q (q (q (q (w 0x8e103819702de 0x13d401181d70a95 0x8e0cb816f010a 0x5bc01182d10a95) (w 0x8e27a8085032e 0x2163fe82950fd1 0x24642180ed0ff1 0xbfa0cbc22f1495)) (q (w 0x140a103c2ad126e 0x27344ac42b586a6 0x232198c00901fa 0x383a047c08f18ae) (w 0x335c281831106a6 0x1c5a266c23b0486 0x139c04a44f58956 0x139e012851a812b))) (q (q (w 0x945f1450382d2 0x153e71e8be28a97 0x10522d8c2d51c79 0x24244898a0318fa) (w 0x5a429f80228b73 0x38f400f44e789ce 0x340b485c785aa 0x25442c980cf0486)) (q (w 0x9f44be8c8d09ce 0x36120823b04f2 0x3032077c32501dd 0x1caa273c9510296) (w 0x1ac396873109ea 0x1924012821901ba 0x14c41dc855080d7 0x67c1aa89af0062)))) (q (q (q (w 0x82c03581688063 0x23042d985730062 0x88c273879d09fa 0x9f4059823b0486) (w 0x9e44a8800d0006 0x34a018c53b0a7a 0x254281406b96c6 0x90c018853f06f2)) (q (w 0x2102018c23b04f2 0xf2c422809581be 0xc401140d38abe 0x106c54a40dd82d2) (w 0x374059854e81bf 0xbec407419f8062 0x125406f812c8417 0x151c27c8c0d015e))) (q (q (w 0x1ac1c78397136e 0xc5e885b50b66 0x303465740af92a2 0x151c03589bf0b6a) (w 0xc10e8a4d08be 0x28fc02b40df92a2 0x151c4df879d03b2 0x38f44a880b306e6)) (q (w 0xb1c16280af01be 0x3401880dd03be 0xc5412182410476 0x15e13c85b5198e) (w 0x13340a585c705e5 0xc406e80570a82 0x26da02bc2790476 0x151c18d812d86de)))))) (q (q (q (q (q (w 0x16442e489bf0a02 0x341218057181a 0x3740ef89510062 0x9e42db85b5058a) (w 0x1dd41c5884280af 0x10ac0cf82d5004a 0x2bc06f80b300ae 0x3740ef82c7058a)) (q (w 0x8ec13c800d0062 0x152a006c2430482 0x374059800d05a6 0x348c49f8d10801b) (w 0xc02c80888063 0xabc27e8cd680af 0x376666864e815f 0xa1a06fc9251065))) (q (q (w 0x1e7415780af01ba 0x2be006823b0486 0x320a06ec07d0bf9 0xaac1538c991386) (w 0x7662ec86b4833f 0x166c1568bc71b9d 0x8ee1738e3c843b 0x9e60598de90505)) (q (w 0x1dda13ec46d1bc9 0x41438942a7831a 0x416154823d0b16 0x105a155c20d05fd) (w 0x81a162c433017a 0x5bc655420785aa 0xc56143828305a2 0xc7c621835314f5)))) (q (q (q (w 0x278211ec23d1aca 0x1764399431f9882 0xb9c171868c86ab 0xdce32488f106df) (w 0x32b213cc2791459 0xa040b78175059e 0x25441688315001a 0x341434315855a)) (q (w 0xde61568c43001b 0xae016802b092d 0x24a2016c1d50ce5 0x27540ea82a71952) (w 0x636130818d0486 0x29c0168d3313f5 0xa22016c0090ce6 0x6361218283031a))) (q (q (w 0x71425b84e51391 0x140168289031a 0x13d4408402d8486 0x756012880d1016) (w 0x104a153c4310945 0x1cc03c83a100a6 0xa021c7cddd1492 0xf74396400d801a)) (q (w 0x2e8a1cbc1fb10da 0x18921dcc31107b2 0x321eec31b16c6 0x9224ac171055e) (w 0x161c2b441138226 0x13962ea8b32899b 0x74a273c4871699 0x175417241d3800a))))) (q (q (q (q (w 0x67e156819e85cb 0x3a1b9c3730049 0x1754359400f8bb2 0x140e004868089eb) (w 0xee202bc14b00ad 0xdac28e43b98632 0x88611083e88a3b 0x1a4a0a3c311028d)) (q (w 0x4c40d943e9804a 0x153e2ea87068367 0x14a2b4c3050b5d 0x941054053860a) (w 0x162e098869e8417 0x1e1a1cbc1f3072d 0x9417d45938bba 0x171e32e85af85ea))) (q (q (w 0xa1c274810d14b1 0x43627c8173055e 0x120a007c59b001d 0xaa46ba44838ba6) (w 0x13a606686588553 0x7b21cbc851072d 0x2782288c5110da6 0x366434345cd8bb2)) (q (w 0xe9c24e869c8bbb 0x12762ee807d06c2 0x230c0ac822314c9 0x177631985f503da) (w 0x20dc50e85cb1969 0x1a1c1d38c7106b6 0x1e344348c990bba 0x1274423853d0966)))) (q (q (q (w 0x27843fe853b10e2 0xecc29f87cb1b7e 0x177618f82e30e66 0x2b7a301c2e7063d) (w 0xb046bb806901c2 0x18c447e89a70d0a 0x7b4119862b0c5a 0x12ac0ac877912e6)) (q (w 0x5fc43d8c5d05d2 0x180c0cf8c990bba 0x21a43d5882505c6 0x27843fe878d0a7a) (w 0x36fc18f853b10e2 0x1ccc1d9853f0f96 0x1f41b18e2880d3 0x1a4093877901b6))) (q (q (w 0xdcc3fe853b0f1a 0x14fc3e5831f13c2 0x173443b831f05aa 0x13e4679875c80d3) (w 0x1a2070c069055a 0x854143419f843a 0x12cc7448ad8843b 0x87403482ad01c2)) (q (w 0x67c2598ad902de 0x150c171821d8a8a 0xb54173807d02d2 0x1a4156859b178e) (w 0xb9c2a1821c863f 0x1a4156859b178e 0x85610a8e88843b 0x277458580471b5d))))))) (q (q (q (q (q (q (w 0xd4c2a382150a2a 0x31742c3861b19e6 0xab42cd8bc7050e 0x4b210ac0e100d2) (w 0x2f1c5b18549117a 0x2cc03482ad0b36 0xdd2096c42b17d2 0x2a422f830f0386)) (q (w 0x2f041f584470012 0x151c09682830222 0x16442e485cb14b2 0x308c10781710322) (w 0xab43a9821502b2 0x219410e8169063e 0xb9c034819f01c2 0x38f4070c2d505c6))) (q (q (w 0xb44167819e825b 0x85609689f68387 0xad42d9421d8a86 0xef456c825f08ae) (w 0x8542a280e1055a 0x97e03483791886 0x323410e8bf7038d 0xde4156859b178e)) (q (w 0x8542a2825f047a 0xa1c0528dcd00d2 0x71e03482ad1886 0x1abc03482ad14d1) (w 0x151425981c702ea 0x994611421d842a 0x8542a2821d0c2e 0x1a415680e1038e)))) (q (q (q (w 0xd5a0e3c2150a86 0x5344a680b30ac6 0x4b403482ad077a 0x1224543421d81c2) (w 0x317c0be8bf90636 0x8f41ef8bb7160e 0x1a4156859b178e 0x8f625981c70012)) (q (w 0x210c04882010919 0x23bc419425f825a 0x80411e42b590ca 0x1b412f82b5043a) (w 0x4b400f81691b52 0xb5c094401f8e5e 0x854168816f033e 0xab400f800d040e))) (q (q (w 0x5bc0e1401f80d2 0x1a4156800d042a 0x111c50e89408253 0x2341a68885115e) (w 0x1640478c4b0066 0xef40cf858903de 0x2f1c611816f04ca 0x4a400180e10b36)) (q (w 0xbfc09381c700fe 0x7c03482ad041a 0x7c40dc82f08067 0xbfc09380331b06) (w 0x1a4156820d00fe 0x4a400f81c701c2 0x85200fc12d13ee 0x154200fc01f0a8a))))) (q (q (q (q (w 0xd3c29e8539158a 0x7c32482ad061e 0x153439e403380d2 0x102401984470836) (w 0x77c11087190b66 0xa0c006853b198a 0x7c32482d1015e 0x1a4156859b178e)) (q (w 0x16618a80688067 0xce02c803302d1 0x17f202cc53b003d 0x21cc282897315b6) (w 0x19243ff807d00b2 0x1a41568033003e 0x348a03fc1590806 0x21cc46186570be6))) (q (q (w 0x192420187ff00b2 0x310c1118033003e 0xab403f82870166 0x7e00f899100d2) (w 0x96c4b380d3128d 0x1662f9824e8067 0x1f5a034c18f118d 0x107203fc7490172)) (q (w 0xa8c3fe408f8202 0xa541ff40af8e82 0x3865b18a5881a7 0x2bea094c7a500fd) (w 0x76c3ce412d87e2 0x1f3a0c7c93313ba 0xa5443b4085810a 0xe320cfc7e1101e)))) (q (q (q (w 0x2241a341b988de 0x70e0ed89dc8113 0x164a0e3c295141d 0x79c29a41db88da) (w 0x80614983fe83df 0x1d22103c1e707fd 0x1f5c402820d8402 0x87614f82fc842b)) (q (w 0x8862308bd708c9 0x8f63ee80bd0e9d 0x97e2f0801f0449 0x8f65a1823d0829) (w 0x34fa132c0c9143d 0xa0e25184a70762 0x171456881d10bcd 0xab617d82f9030a))) (q (q (w 0xaf401f81cb0365 0xcfc0e741b3857e 0xad666189c8839f 0x10ac2188cb704bd) (w 0xc562c3819a85e3 0xc7e30388fd1319 0x128a1a3ce050fad 0xbec17c84a5039e)) (q (w 0x1814300865d0d62 0x10bc6ee41cf8c0e 0x304a17cc4a51542 0x154c59a434d800a) (w 0x2cfc3a385e6869f 0x1e3a1a9c28d0522 0x346a03ac1a900ea 0xe1428640c38186)))))) (q (q (q (q (q (w 0x60426941a986fa 0x9841af43578312 0x98630d83151a52 0x2f2c32e826905ed) (w 0xd8e0d585f7132e 0xbba1b9ce210b69 0xbbe2c781c317be 0xdd63fb84ab0fe9)) (q (w 0x13ca1bccc1d0fbd 0x189c0da43858d9e 0x9860e18260871b 0x327401f83290cd5) (w 0x6a419c83d1078e 0x1ea42558c350756 0x262447683611822 0xef645c86a30e2a))) (q (q (w 0x2d021e3c1e71401 0x7ec50b43d18796 0x215c652882a87d7 0x100e26084bb1076) (w 0x1742019c0330e21 0x1463a43eb87d6 0x12366f8883e883b 0x942ec85d51c55)) (q (w 0x280c2cf859689e7 0x3a6c52844f9940e 0x14e671a8c328a2b 0xf7c22f87011969) (w 0xc4422185088a8f 0x15ac1f18b288623 0x224a221c587099a 0x32743cf45098172)))) (q (q (q (w 0x353a2a6c131026a 0x19e091811f00ce 0x242c16189b303d9 0x484303860b11fa) (w 0x17b414d8a068587 0x15ae42b85638f4e 0x2f8a2c4cb891af9 0x44c00f87e30cc2)) (q (w 0x174c38341138f92 0x167e5f387e28b1f 0x44c40882a30789 0x8742f645cd8eaa) (w 0x171456885231716 0x943e488570f4e 0x11d210ec1131022 0x16dc5bd85ed09fa))) (q (q (w 0x1e9c145829f0536 0x87443e8a0710ae 0x14ec212867110de 0x10fc491865d075e) (w 0x17dc386842b0876 0x215c4118a030e22 0x44c4088755004a 0x8762e6887510f6)) (q (w 0xea418e851b084d 0x9445c86850f92 0x20d43e4807d0226 0x8742158c5b0936) (w 0x22b41e288108753 0x204442b81f503f2 0x44c01285d10bea 0xbec3e4886f0356))))) (q (q (q (q (w 0x942e886671022 0x15ac14142fb8226 0x204401288571046 0x7d401288b90d6e) (w 0x44c40887c903f2 0x20d4070859e878b 0xefc29883c11686 0xb745fa84fd0aa2)) (q (w 0x219c1e2887d05b2 0x21ec42c81f30a7a 0xbec3fd88b90d2e 0x44c01288a5075a) (w 0x32070c4670f92 0xbf43f1828b0382 0xbec3fd80e1188a 0x1d54408821d0752))) (q (q (w 0x18cc33385cd10f6 0x1f2408980250ba2 0x31ba070c8750a76 0xec433a41c18516) (w 0x109450188a508d2 0x87645c86b70926 0x20443e481f5111d 0x31ba17dc113004a)) (q (w 0x158c10e42fd8536 0x9417d882310ae 0x20443aa80e1108a 0xa7c55940e18226) (w 0x1f2407082fb83f2 0x44c4088755004a 0x28b404d845481c3 0x44e45c86a301ce)))) (q (q (q (w 0x117c1ad84671515 0x66422d43a988ca 0x1b9c302835b0d62 0x6661d480d50242) (w 0x4761e680c10239 0x3821d4c5650849 0x3a070c8750a7e 0x281a0bac17502ee)) (q (w 0x5de17a80250b3a 0x284a1dfc0e30ec9 0xf242b043c586b6 0x1b7c2ef86230456) (w 0x61c29385250dba 0xcf401e801703a2 0x18cc63f81ed1796 0x259c38a86c30ba2))) (q (q (w 0x12ac6c583810e22 0x8ae0f38a0e802f 0x283a1e4c683181d 0x1cd42db43cd95ea) (w 0x1b420f8aa688b7 0x11a42358926883f 0x146e28b80e088eb 0x8bc5e681e10579)) (q (w 0x12145b183488ac7 0x2edc07045658912 0x1d5c32487528ad7 0x16762ea87590bb2) (w 0x1f82036c06d0e41 0x211a05ec753017a 0x38fa2cfc749086e 0x17160b486d70c92)))))))) (q (q (q (q (q (q (q (w 0x942e285d50a09 0x89c4b045c583be 0x9cc0ad81610462 0x17543d8416184ea) (w 0x19243b582cf04e7 0x31022e6c02505a2 0x16c401285cd05aa 0x922e6c0250b8a)) (q (w 0x17122d8c5c50b62 0x1734043802509be 0x17362ea886a89bf 0x9432485d5104d) (w 0xc041818d108ba7 0x17862ea885e8bbb 0x35dc36582530c21 0x383425582770312))) (q (q (w 0x58429e886b02c6 0x13cc0d2813101c2 0x16c432485e10b36 0x16740124161804a) (w 0x167616a80248313 0x16c40b1853d0b99 0x8fc2ea81608c03 0x269c2f785b10ba6)) (q (w 0x18e40ff85f082c3 0x584139817f0c26 0x9dc129853d0966 0xbd4168860104ea) (w 0x13cc0d28131004a 0x137c2ce85e11882 0x5862f785b10b8a 0x5860b086091a45)))) (q (q (q (w 0x7c4a285d50841 0x17543ac4273804a 0x9cc0b080b905aa 0x2e43a080250b62) (w 0x6ac2d8827302c2 0x1b246bb416189e6 0x7c2ea87e684e7 0x2e40c44421804a)) (q (w 0x1ff226fc5cd0c8e 0x2b1c112459d8bb2 0x9400f8cf11756 0x58415e86570be6) (w 0x2a40a7859d0446 0x92c3468945014a 0xba417386491652 0x974012801f05aa))) (q (q (w 0x14f426f45b180fa 0x16c4210822302c2 0x12c465444df80fa 0x2b42c384cd0966) (w 0xb541738b290496 0x9400f894f1c7a 0x12c626f824b84ba 0x14f42e6816301b9)) (q (w 0x10840c480b902c2 0x10862b880e081bb 0x22321b7c36f0049 0x354112835b134a) (w 0xb045f083a71822 0x18ac31888fd0d0a 0x30dc1aa806f03da 0x7c4a28163075a))))) (q (q (q (q (w 0x12744464355804a 0x135406a8225033a 0x18b447e89a70582 0x9400f89450c56) (w 0xd542a8898309d6 0x85c0a784b11552 0x14f449781630966 0xb542ce801f128a)) (q (w 0x374324816109e6 0x8bc0874217804a 0x9400f894502c6 0x43c10b80e0821f) (w 0xb542ce853d125e 0x9406e864909e6 0xf044558b42821f 0x22345db82250ae2))) (q (q (w 0x144431683611226 0x12c40b0807d03da 0x58c087851f09e6 0x7c06e8649128a) (w 0x85e26584b3004a 0x85c1aac53d125d 0x85e01280dd0c92 0x262428784ab06a9)) (q (w 0x167411782bd0caa 0x7c324894505aa 0x147c10b80e1004a 0x3742798161021e) (w 0x9406e864906de 0x43e00f8c7a81bb 0x85e076831f0a11 0x9400f80dd0fc1)))) (q (q (q (w 0x161c328835e863f 0x345c0c443559266 0xaf41afc6570be6 0x53c1aa80e1045e) (w 0x5843fc8e1b0eea 0xb8c17380dd0962 0xc7c01282e905aa 0x58406e894e82c3)) (q (w 0xafa06ec0dd1c7a 0xac470d41618452 0xc7e47180e08563 0x8ec1b7c53b01b9) (w 0xacc158423b804a 0x85c3fc42b1804a 0x1f8471e884305aa 0x85e012801f06de))) (q (q (w 0x62224ec04713b9 0x38f424e80e1042e 0x17242da418986de 0x14bc29682b116c6) (w 0x38f406e8189098e 0x14744f4418986de 0x25445b1870e842f 0x85c58584b4893b)) (q (w 0x254424e830f0a5a 0xb9c17182b11c36 0x15041b78e3d004a 0x9920c4c18901ba) (w 0xba436387750c1e 0x12a4275816309a6 0x361428b8cf310ca 0x7c11287e101ba)))))) (q (q (q (q (q (w 0x38f40c482d50ff2 0xdbc11d82b1004a 0x287c17487748477 0x32471e82d50ff2) (w 0x624112836f0fc2 0x192c2f98025003e 0x8bc11280c904ee 0xb543fc823b01c2)) (q (w 0xdbc3f08e3d0312 0x21940b18025003e 0x941b7801f0fc2 0x253a06ec0dd0a82) (w 0x275c06ec0dd06de 0xb040ee86568313 0x5a429f894e83bb 0xd7c4c6423b81ba))) (q (q (w 0xd5407082e90eea 0x92c1738e1b029e 0x624171823b0c92 0x19243ba80db004a) (w 0x62601282e90476 0x251411dc6490fc1 0x6260c48025003e 0x167401282d508a2)) (q (w 0x9601282d50312 0x9471e80dd1321 0x3761b980e0804b 0x17420c4c0251175) (w 0x14fc43b424b804a 0xac65a280e084cb 0x1f92160c34d01c1 0x944a641e983d2)))) (q (q (q (w 0x94447880e85c7 0x28143828556869b 0xd5601285f70ca6 0x2f8a1afc0250c19) (w 0xdce0b4836f804a 0x21e2228c0251171 0x2c6012886d0162 0x47224ec1d10a31)) (q (w 0xa340d9411d81ce 0x382258c185045e 0x15b407043df87be 0x12be2a984ae89bf) (w 0x128a253c025094d 0x161c07044a3804a 0x142601285a489e7 0x1682288c0250b4d))) (q (q (w 0x942d14517804a 0xf961f280e08a3b 0x16fa1f1c3e301c1 0x942e0452f804a) (w 0x129601284a48aaf 0x3822b6c0250b85 0x91c07042438486 0x91612280e0848f)) (q (w 0x12d22b8c9a501c1 0x944b144b58aa6 0x16762a989ce8b0f 0x3822d0c0251405) (w 0x2a0407045a393da 0x169e01286688b4b 0x3822d8c9dd01c1 0x9450d4497892e))))) (q (q (q (q (w 0x16fe0128a268b6b 0x1c222cac5530b29 0x942fb45c1804a 0x171601288a08b87) (w 0x24222e4c02515fd 0x9438845cd804a 0x174e01287148ba3 0x3822eac0250f51)) (q (w 0x9451645d993d6 0x17c644080e08bc3 0x3822fbc99901c1 0x1c4c070460195da) (w 0xf0e1e180e08c07 0x2c22131c02504c5 0x2e4c070460d8aa6 0x185e5b580e08c27))) (q (q (w 0x38230dc0250c51 0x154c5e046239776 0x189e5dc80e08c4b 0x2292314c55316b9) (w 0x8fc070462b804a 0x20e2a98082847f 0x2f42316cb9d01c1 0x9445346318aa6)) (q (w 0x15ee012857a8c73 0x382322c93301c1 0x32dc0704647993e 0x192e65a80e08c93) (w 0x2cea327c0250e19 0x154c4304651804a 0x195e2a98cb08cab 0x38232cccc301c1)))) (q (q (q (w 0x2d4c07046619452 0x19ae01289b88cd3 0x382339ccf301c1 0x144070467f9762) (w 0x194e012865280a3 0x3820cec19d01c1 0x2eac07046819a16 0x1a1e0128cde8d07)) (q (w 0x265a346cd0901c1 0x946c64693804a 0x1a660128bca8d2b 0x37ca34dc0251bc9) (w 0x941c5469d804a 0x1a7e012891a8717 0x28e2352c0251bf9 0x9433146b3804a))) (q (q (w 0x1ad60128d6a8cc7 0x44226cc55309b1 0x154c2cc41118aa6 0xd2e2a9834a8b33) (w 0x22a2107c20f01c1 0x154c46946b9804a 0x1b1e0128c268d83 0x382368cafd01c1)) (q (w 0x94027405d80ba 0x1b4e0128a3c809f 0x2fc2273c55309cd 0x154c1f646d58aa6) (w 0x126012804887db 0x3820a4c14901c1 0x941c341c5838a 0x2060128080870f))))))) (q (q (q (q (q (q (w 0x1e3a023c04701c1 0x9437a46d7804a 0xcce19980e08db3 0x38236dca1d01c1) (w 0x9450243498692 0x13fe01284fe8dbf 0x5121acc02506b1 0x9424941458aa6)) (q (w 0x1b9e0128a168927 0x228a374c9d501c1 0x9455946eb8aa6 0x196e012865a8ddb) (w 0xf3a017c025005d 0x36e407043cf8aa6 0x133626680e08ddf 0x382378c93d01c1))) (q (q (w 0x359407041938326 0x65e01281968deb 0x290a1f3c02507cd 0x946c546f9804a) (w 0x6e601281b88dff 0x16e2153c025054d 0x9409245b9804a 0x1c1e0128a40824b)) (q (w 0x9e213ec02504f9 0x154c0ea4279804a 0x6360c680e083ab 0x2db2384c5531671) (w 0xb4070470d8aa6 0x96e012825a805b 0x2eca387c92b01c1 0x4140704711804a)))) (q (q (q (w 0xae01580e0820b 0x382110c5530441 0x63c07041c38386 0x1c4e01288b2831f) (w 0xa0a18ac31501c1 0xbc40704283804a 0xbe601282f885e3 0x73a15ac2b501c1)) (q (w 0x9415641cf804a 0x1a603480e0855b 0x35b203ac02500e9 0x110c0704715804a) (w 0xbee01282fa8887 0x37ba1f5c02507d5 0x941de4717804a 0x1c660128d5e877b))) (q (q (w 0xca27cc02509f1 0x100a019c553004a 0x9410e44038aa6 0x10762a9841c843b) (w 0x1622130c26101c1 0x154c1264589804a 0x145628a80e0849b 0x3821b1c02506c5)) (q (w 0xc4407042ef85de 0x151e2a380e08623 0x44a0ccc0250331 0x944654113804a) (w 0x5e01280168aa7 0xf321e4c0250791 0x15940704025804a 0x15b42e1870481c3))))) (q (q (q (q (w 0xf7c4ac43cd8ae6 0x824101800a8acb 0x82614987408407 0x351a38ec22f0b4d) (w 0x1e92395c5d30956 0x8a446147318782 0xaa239bc24b0bea 0x38343e742a9829a)) (q (w 0x168239ec7f70fea 0x8bc0ea474788ce 0x38343e847558fa2 0x1c723aec80b101a) (w 0x203c3a987e10526 0x1d7e2a787e68e3b 0x1f823a3c42b0e8d 0x27643f047638a62))) (q (q (w 0x16a43158b5f075a 0xb543e887630b9e 0x1d1c3ed8b630856 0x16a63b0842b0ebe) (w 0x163a3a3c42b0b41 0x163e3f287610856 0x163e2c782d50fcd 0x1f443f281e70bb5)) (q (w 0x14922c7c5a90b1e 0xbec395829b03ea 0x14f43ee83ff16be 0x2b743ef837b0f02) (w 0x163c39f87e102d2 0x1d7e29d87e08b53 0x14fc3f045a98b52 0x81a2d4c5a90ec7)))) (q (q (q (w 0x1da617a87db16c6 0x16a43b0842b0a9d 0x1eb46ad45a98ed2 0x2cac28681a70af2) (w 0x1e043ee83790e56 0x26242e68957134e 0x1f64186868b0ba6 0x103426d85070fa6)) (q (w 0xcde19b842b0c56 0xcde19b875f0fbd 0x14dc286853d06f1 0x26141ad875f0fbe) (w 0xcdc18d840907b2 0x1f5c306851f1606 0x119c237847d08f2 0x153c2d089890fce))) (q (q (w 0x10ac3ed87e50ba6 0xcde3b0858f0f9e 0x10ac2a7823b0fcd 0xcdc3b085a90fa2) (w 0xcde55d85e08477 0x1e043ec86fd071d 0x1a5c253847d0fa6 0x1f9412584510c1e)) (q (w 0x10ac3b0823b044a 0x1f741bc8c28871f 0x1f642e689a70a7a 0x166c3f0823b044a) (w 0x1f641d886710d9a 0x14ec23c847d0fa6 0x10ac25387e1071e 0x2aec37c423b8ec2)))))) (q (q (q (q (q (w 0x170c358438f8fba 0x1f9211dc7470476 0xbfa1e3c42b078e 0xa2c17087e118c6) (w 0x1f4417487e71402 0xb863f2823b0856 0x1bec3f281e70a21 0xbfe2e1842b05ea)) (q (w 0x132c2bd853b06f1 0x1b2c33a85c907e6 0x1e043ec86110bda 0x170c37d842b0fa6) (w 0x16bc0fa89908813 0xa7415087e10812 0xbfc1a081770b8a 0xb8455085a10706))) (q (q (w 0x1f942e1865d0d62 0xe7428941778856 0x13ac0b484d115ba 0x1f7429f87df06f2) (w 0x1f8429e853b0aa2 0x174c4c485cd134e 0xb86215862b075a 0x168217fcabb06dd)) (q (w 0xfac409439d8862 0x8140b4839d0e66 0x81623382130422 0x36fc1d981fb11e9) (w 0xb143ab41fb8e66 0x13ac26a86c50d2e 0x204c0fd83bb0aa2 0x1f2c43482e7064a)))) (q (q (q (w 0x14f429f8267044a 0x894102839d0a66 0x54c490846704ce 0x25d432186d883f7) (w 0x88c0b481f3089a 0x2cc47d85510a7e 0x1a34340856b0a7a 0x306c0fd83df1356)) (q (w 0x14cc0a982671242 0x71422f41fb890e 0x300420942058cfe 0x99c11285c5052a) (w 0x89421885cd1226 0x1ec2ef421184ce 0x1d40618c6f06a6 0x341c40987fd12d2))) (q (q (w 0x216c3d5887110d2 0x18cc3338267104a 0x894108824b0c9a 0xf7c133853f02d2) (w 0x14ec60d82050782 0xb74602857305ce 0x1d629e81fb04ce 0x1efc27d8b810aa1)) (q (w 0x70c279848703ae 0x1d6299815300ea 0x84c2db81c10e49 0x193c1d683b30aa2) (w 0x2484125866709f6 0xb9c299815308ce 0x1ec21584a280f7 0x1ee2e186b108ce))))) (q (q (q (q (w 0x2e8a061c3bb1629 0x1ad42af80d50782 0x14fc0b4873d045e 0x54c13384eb09f6) (w 0x17344ab89a70ae6 0xb74602853d0a76 0xe5a0e0c07500f6 0x8bc3aa85af0d26)) (q (w 0xfac39141fb84ce 0x14fc0b481fb0fd2 0x199c0e08551186e 0x15cc2c8853b0496) (w 0xb74602853d03ae 0xb9c299815300f6 0x2141ff407b80ea 0xadc43141c18fd2))) (q (q (w 0xaf43498977101a 0x19342fa81c1045e 0x14fc29d81690496 0x1ec16e82e704ce) (w 0x36c35a407580ea 0x1d629e807480f7 0x96a061c4fb0185 0x1b0c2e941fb8796)) (q (w 0x1b3c1a28584840b 0xa4430a85ed0de6 0x1e141ff8211851a 0x269c0e485bb0fe2) (w 0x84e16e85cd12ae 0x166c10982dd06e9 0x84e1738e550a76 0x1fd20e0c2dd0381)))) (q (q (q (w 0x99c0e0821305ba 0x256c35a421385ce 0x14ec5ee8210856f 0xa5407181311076) (w 0x16ec637898d057a 0x17d4333822f0392 0x17344ab89a70496 0x1d41768213056e)) (q (w 0x201407186b4858b 0x84c03a82e7058a 0x8442558772858b 0x1db41ff853b052a) (w 0xadc162875b0eca 0x84c2e689a712ae 0xb9c17681c90b76 0xefc402421380ea))) (q (q (w 0x38e0718846856f 0xb1628e889918dd 0xb12109c53d0425 0x38c3bc42c5852a) (w 0x168421580dc81c7 0x119c27980dd9836 0x34c07143458386 0x1d413382b7068a)) (q (w 0xae410982e705da 0x28dc4b583fe80eb 0x14fc0b4853b0e2e 0x37203ac07505ce) (w 0x70c23384f30572 0x1d6109826700ea 0x1d417382670381 0x1d416e834480eb))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a03ac21304ce 0x188c2b581c5014a 0x192c5b1870081bb 0x117c4d684b30fb6) (w 0x91c1ef8c2107be 0x1f6c25980dd0ad6 0x117c163856a81c7 0x7061ef87db01ba)) (q (w 0xd243c18cbd01c5 0xf7c4d68b630c92 0x1f6c06e856b048e 0x234632812a81c7) (w 0x10a4010806d0116 0x47c09080b300c6 0x10ac25186b10c0a 0x18b41c983990c92))) (q (q (w 0x35407d80ff0932 0x189c1ef85a501c6 0x176423387db01ba 0x26ac3078acc8043) (w 0x8425184870d76 0x3fc31686490856 0x119c3ed80dd07be 0x176407185468043)) (q (w 0x1b406a802080db 0x306c3f040218382 0x1c142b640218042 0x22e0108aba80db) (w 0x14f4215838f0449 0x2363f087db16c6 0x8ea071c1271721 0x1f5c54487e705d2)))) (q (q (q (w 0x34ec39f41c18856 0x19743f281c10fa2 0x1aa20e0c5c3011a 0x79c2c386b90682) (w 0x4243e987d9078e 0xe0c2e688970476 0x1f9421585a10c56 0x112c11d817701c6)) (q (w 0x10ac315808d0382 0x38e26d8378811b 0x12a407182ed042d 0x1aa41fe83f30ab6) (w 0xdec08487d30fb2 0x1f9c225808d0476 0x17344ab842b0b42 0x5de215862b0762))) (q (q (w 0x34020e0cb030119 0xecc03784a7126a 0xb82037c75f0f66 0x14c41758b8f0432) (w 0x23411d87e105da 0x1f5c215806f0e42 0x8ec16f87e702ee 0x14ec071406f8fce)) (q (w 0x16f43ee40e38fc2 0x7042cd87df09b6 0x263c2e68957134e 0x34e436680e30ba2) (w 0x2a241d8830d0d16 0x168423b87d90c56 0x2341bd806f0856 0x14ac1cd40e38fa6))))) (q (q (q (q (w 0x1c8402f80e306d6 0x119c1d687e10766 0x2a242d0862b0fae 0x1bc046823b0856) (w 0x255c2e6406f8ec6 0x38e059865a811b 0x11420bbc29518dd 0x1ec3b741c18436)) (q (w 0xa2c376407b85d2 0x84e2c18274838b 0x1c3a10bc28b04f1 0xa2c62642198446) (w 0x244c0b18b4304e2 0x17340b48d030bde 0x1f6c3c8853f0a7a 0x198432582230782))) (q (q (w 0x130c0aa870f1b8e 0x86e0a984c9029e 0x68428983a30dad 0x18e417980fb0e12) (w 0x54c0aa826702c6 0x263c42884ab02d2 0x2b9452d423b8ba2 0x54c0aa814f17fa)) (q (w 0x119c2158c2e84f3 0xf0432a8a0b0b3a 0x9e411185610aba 0x17344ab823b0fb6) (w 0x214468183310956 0xc5c29d853f0a7a 0x86c5fe84c50632 0x86e0aa8153029e)))) (q (q (q (w 0x1e5c25c807d0779 0x86c41e846d1036 0x5540a9814f0f62 0x214210dc53f02d2) (w 0x213210dc21b0a76 0x2f1a10dc21b0a7a 0x17bc13888d10516 0x14f468181630b9a)) (q (w 0x53c5fe853f02d2 0x88c3ed815302aa 0x130c10d870f0cc2 0x25946e3421b8992) (w 0x136211dc1550e1e 0x53c0a98bfd038a 0x88c63441c582aa 0x1f6c0e282798e1e))) (q (q (w 0x5540a78bfd06c6 0x5a43f981ab02a6 0x53c13c8bfc838b 0x1fcc0d5815302aa) (w 0x17a403c896884f3 0x8a40208b8b1786 0x1c5c37f8633013a 0x9e4255824b0d26)) (q (w 0x340c0d581c503ea 0x5a429d853d10a2 0x1ec410d87f30a7e 0x2ff440d87970972) (w 0x7160a98155029e 0x2d7c32781f3120d 0x244423384c7098a 0x5540a78bfd038a)))))) (q (q (q (q (q (w 0x33c20e41c582a6 0x7160e288548437 0x1fcc3ed807b0475 0x1ee0e2801f05aa) (w 0x295425583c10af5 0x15d4500842b15ee 0x214403d87b10626 0x215429e8d030a76)) (q (w 0x166c0aa814f02a6 0x1ec10c827080f7 0x340c0b1824b0c9a 0x5540a781530a7a) (w 0x5a40e2801f0fb6 0x84a03dc8550a7e 0x92c32681630516 0x53c0a9853d1a06))) (q (q (w 0x215429f87c102aa 0x53e0e2801f0fb6 0x53c5e3829900f5 0x71400f87db0e9a) (w 0x53e145828080f7 0x30820a9c07d0249 0xc6a0aac07b16c6 0x1ec49041c580f6)) (q (w 0x2e03d800a8427 0x2d8a003c07b000d 0x1ec3be421980f6 0x9e603d85f68477) (w 0x1e72140c07b16b1 0x1ec5d342b780f6 0xb8603d8bd285bb 0x2baa173c07b17f1)))) (q (q (q (w 0x1ec341430d80f6 0xc5e03d8ce68627 0x303218cc07b14cd 0x1ec0a4431b80f6) (w 0xd1603d8c368293 0x1aa1a4c07b0acd 0x1ec1ee406b80f6 0x63e03d818e86c7)) (q (w 0x80a070c07b01c1 0x1ec06e420380f6 0x27c55c83d680f7 0xc9437c81c107e2) (w 0xb8c2f0803900f2 0xdae1e0831e81bb 0xe3e22886850bb9 0xc0c0b481ab0dfd))) (q (q (w 0x1d121c9c7eb060e 0x12c463543978866 0x14ec40f4399941e 0x58c10284d68737) (w 0xc1c180853f0f72 0x15821cec53d103a 0xe74410408d811a 0x244c1cb8412873b)) (q (w 0x14fc3dc43978b9a 0x354555807d0747 0xeee41083030602 0xc4c05980310745) (w 0x208418183010776 0xc1418083968747 0x28221cbc3a3102e 0x191a1d1c3050606))))) (q (q (q (q (w 0xe4c1cd43bb896e 0x11bc3b382df0a7e 0xc0c12786a3089e 0xe5c40c801f060a) (w 0x8621c9c39d0fa6 0xe6e279826116b6 0x209a1dec42b0049 0xe5c40c83930746)) (q (w 0xc1c04643939042 0x2312046c393060a 0x2342e68223134e 0x7c5af8800811b) (w 0x207a182c39d0fa6 0x7c42a181a10dfe 0xc140f981e50f72 0x269c03184d702b2))) (q (q (w 0xc0c18085cd05c6 0x234059881d060e 0x1f4c1838301103a 0xe3c3dc8545073a) (w 0x1cc0758120811b 0x23405a8cb88603 0xb8c0738b108607 0x8741808303023e)) (q (w 0x183c3c488070e86 0x1bfa182c08d0496 0xe6a183c5071376 0x75c10f438f808e) (w 0x1254003401d803a 0x125c059815283af 0x1c1dd817102d2 0x31ba003c65903ae)))) (q (q (q (w 0x75e08f8153910e 0x4dc3bf814f0166 0x3dc07980d50f16 0xb6c0038243003e) (w 0x1e06a82df05ae 0x3ce0fa81f90bd9 0x13a41f080cd05c1 0xf640a3845e81ef)) (q (w 0x53e1ec81c4828f 0x1f1a10fc89103b1 0x1bba1c9c7531b6a 0xa4c6a943978c26) (w 0x11ac2348a628737 0x7e4292439d811a 0x11bc42143a383a2 0xfc6b443bb8b42))) (q (q (w 0x274a1dfc08d06be 0x145a1e3c0c502ce 0xf5e27684d10676 0xf7625e84bb09a1) (w 0x4bc09a8e130f35 0x85e10b83fe87d7 0xec41808d6908e9 0x114431585a10be6)) (q (w 0xcec1e44409811a 0xcee046849b08ea 0xeac2f183b10655 0xb8c34280c5074e) (w 0x1d4a195c08d08a2 0xf2640787e10402 0x3fe07e80ff0d5d 0x28c00281df1395))))))) (q (q (q (q (q (q (w 0x1b4425b81690152 0x61462a8e288147 0xd342f982290396 0x178432986b30a6a) (w 0x1fe442987a308a2 0x28c054c08d0eea 0x3f406a8093003e 0x2c6c3a940a381ea)) (q (w 0x1f8406a84510be6 0x27f2051c0a3089b 0x11442f98e2900fa 0x3d43ba80fd0ff2) (w 0x6144b640a38146 0x199c2fa85af18de 0x3f6011899a81eb 0x111443b829903b1))) (q (q (w 0x21da0ecc4670856 0x21dc14c8467043e 0x1b443c421f8ea6 0x15cc10f831f0b86) (w 0x119c18980a509be 0x1b61f280a308be 0x28c05e8e630b71 0x1b63f0806d1066)) (q (w 0xf9412283cd09bd 0x2c142d0421f90f2 0x117c233821f063e 0x1b412280a30292) (w 0xe84315406d87ca 0xb8c731821f8e0e 0xf3641987530176 0x119c1f2ce630945)))) (q (q (q (w 0x170c358846b88be 0x268a237c0ad0146 0x11bc051800505c2 0x2b40028009175e) (w 0xd440b385e8815b 0x2340648a9704ee 0x2a64b880a886a3 0x11442f9807d158d)) (q (w 0x2412080fc88df 0x25a46c7869881fb 0x90604685d31216 0x3dc16681a106b1) (w 0x37c0ef80a305c2 0x11442f9836f0166 0x5a40df895881bf 0x37e051800901be))) (q (q (w 0xf8441981bf0725 0x28c22885f301be 0x391c23789fc81ef 0x3f43f080c90832) (w 0xf8441983c101ee 0x28c228869701be 0x12ac43640df815a 0x1ac41e0846a81ef)) (q (w 0x9ea07ec5c304b6 0x1e42ac81bf8bd2 0x10d421b86c301d2 0x174c2f082e30382) (w 0x1e8c4328e470df2 0x9ee04680bb10a6 0x3a403c8555037d 0x3f421a84370d86))))) (q (q (q (q (w 0x174c2f082e30382 0x2194723827b0df2 0x28c42987a30126 0x2ec03680df0ff2) (w 0x151404687531066 0x1d4c05d836f02d2 0x2c4c32740bb9066 0x102c0b583af064a)) (q (w 0x87c2f485eb0c42 0x178417180e900f2 0x234228868506de 0x21e41458a0e81fb) (w 0x203c05485f91996 0x2b40518093003e 0x170c32e80bb07c2 0x5a2051c0df00da))) (q (q (w 0xa2c09381190556 0x169c38e87750e5e 0x1d4c05c8d17154e 0x1f8411784510be6) (w 0x1b406f87f90146 0x1fe40488ad480db 0xd845238c9c8147 0x191426e8672815b)) (q (w 0x160415f40bb841e 0x16fc35d83f50bea 0x21e423682e509ea 0x166c01687f9063e) (w 0x99c03688430126 0x180421583e3048a 0x1740ed8878805b 0x33401688770376)))) (q (q (q (w 0x914036884307c6 0xe72016c01f101e 0x19ac5108511067a 0x225c42988770546) (w 0x1ac417284a30c12 0x17641989f90c0a 0x29c66d80bb0509 0x17418f81c30c8a)) (q (w 0xb94233887905fa 0x181432e86b10946 0xb44198e6313f2 0x7c122880f0ea6) (w 0xdaa016c06d1086 0x1fe415f8beb0446 0x21e413082df0856 0x210c23388b708da))) (q (q (w 0x1824489860711fa 0x297c30286b107ca 0xb43f0806d1066 0xb9412a839c80bb) (w 0x225c35885090946 0x245c30486050672 0x32452f89150b6a 0x21dc58287530532)) (q (w 0x210c429883300ba 0x17601687e100da 0xb9412a83410739 0x1ac428485110946) (w 0x28ac3048605112e 0x134053c11f0b6a 0x214c036884310ee 0x1f841ed802d0fc2)))))) (q (q (q (q (q (w 0x466448802d10ee 0x19443038dfb15f5 0x10fc236811f0492 0xc7c3a988790876) (w 0x10ac21180b3014a 0x103442188530126 0x464036805d07c6 0xba41c3880e80bb)) (q (w 0x1dd435882e510f2 0x2e408f838b0c0a 0xb43f0805d0ea6 0x2582016c06d1086) (w 0x2342f2405d811a 0x604680008233 0x17aa093c08d0bd1 0x23455741bb811a))) (q (q (w 0x76e04686a8837f 0x249a107c08d0ce1 0x23433a4245811a 0x9ee04685de8493) (w 0x2c7a142c08d0bc5 0x23457342ab811a 0xc7e0468b7c85c3 0x2fca1a0c08d13bd)) (q (w 0x2345e1436b811a 0xe4e04687ac8717 0xe9206bc08d01ad 0x23435e439d811a) (w 0xf6e0468d68874b 0x37721f1c08d1a9d 0x23407843e5811a 0x8e6046823881e3)))) (q (q (q (w 0x109220cc08d1b45 0x2342c54425811a 0x10de04685d6886b 0x102a1f3c08d07cd) (w 0x2341da440b811a 0x6e604681b8876b 0xbe2141c08d0505 0x2340e742f9811a)) (q (w 0x876046821c839f 0x25fa21dc08d0b11 0x234033443f811a 0x5e046801680cf) (w 0xea2235c08d08e9 0x23406e43a9811a 0x6443348448811b 0x199c637828b0b66))) (q (q (w 0x22dc40784a30d76 0x13cc16f849105aa 0x376544844b10f2 0xc542b9859710f1) (w 0x1bd41688e1b0336 0x64421580dc8323 0x80610087e08323 0x42e08582d30ee9)) (q (w 0x11442f987e11086 0x3082100c201101e 0x80610083df00da 0xbcc0d080070dd1) (w 0x5340a580b30bfa 0xad443b81590176 0xa2c15186690786 0x203c01181690486))))) (q (q (q (q (w 0x54c6914007803e 0x5c420240bb8166 0x2ec14484271396 0x203c0b4807d000e) (w 0x80400f80230486 0x2ee1698dd4800f 0xb6357806d005a 0xb400f800901a1)) (q (w 0xb607f83128013 0x210c3f0810b0ea5 0x2401684510be6 0xb5443c4009803e) (w 0x24324842b09ca 0x1d4c58d86050d62 0x1dd4081801f0fc2 0x35400480050006))) (q (q (w 0x224414c80a68207 0x1f84429819110ee 0x2e4053c753003e 0x40c07d88430ea6) (w 0x40e06a801f0fc2 0x210c05c80bb014d 0x29e00f87e10ea6 0x15cc35d8b3d09bd)) (q (w 0x21dc14c81d90946 0x119c18681550ea6 0x117c4d6842b0166 0xf7c32484650626) (w 0x240028103014e 0x1aea004c01f0fc2 0x1f8425189751a6e 0x26b4067846702aa)))) (q (q (q (w 0x1b41ef831308be 0xa22053c6490856 0x1d4a05dc243019e 0x203c05380d5070e) (w 0x26a405d87e10012 0x1ba406840a787be 0x3fc01686af00a2 0x802016c06d014e)) (q (w 0xb7c43c402b8056 0xd842ea8a09116e 0x210c19a854110da 0x108c21383c1005a) (w 0xcb4003875280a3 0x1d4a003c42700a2 0x1e21380070056 0x9ec0738b2d0225))) (q (q (w 0xec42f9846b0602 0x4467d84510b42 0x37443b87a310a6 0xb442180070856) (w 0x123c0c683c88057 0x2401683bb0eea 0x1e01580070856 0x203c3ca80090a69)) (q (w 0xdca004c7e10012 0x1c05980090046 0x2600f8b98800f 0x30e2015c01f05dd) (w 0x5e4314402d803e 0x29e06d86b280a3 0x2ee3f486b50fa1 0x76a068c23104ed)))))))) (q (q (q (q (q (q (q (w 0x2a84589842f085a 0x1ac42e988ed0c9e 0xf7c22f40dd8b86 0x14340e6836a81ff) (w 0x31fa081c361193a 0x3541af410b840a 0x53610f82e28297 0x10620a9c0ed06bd)) (q (w 0x556077832516c2 0x149a0b8c36516cd 0x133c1fb8c3f0ada 0xa742bf851d0b8a) (w 0x9ec1c586dd048a 0x1c143498717013a 0x6462e989890b86 0x76615e803f057d))) (q (q (w 0x806329826b0bc1 0x1d4c14980b90145 0x81613d85e68147 0x18ba00bc0170e55) (w 0x6ea10fc3250866 0x10b41ae424381d6 0xf2c08e85c1085e 0x1a5c2f9832504c6)) (q (w 0x32a131c4510d46 0xc9434340cb843a 0x1bf41ed846a8533 0x217c2f986b70602) (w 0x6ea15ac46d0f5e 0xb8c2f0807901ce 0x1e043ec821d0606 0xaf622885f30602)))) (q (q (q (w 0xebc1d3837f0c9d 0x19da177c4510d0a 0x8d2179c12100f2 0x2d4093430d85fa) (w 0x11b41de8a88862b 0x201407687e8865b 0xdfe13d846a86d7 0x1e41c3c2851c0d)) (q (w 0xe9e18088c71126 0xeee12284390b41 0xf6c20484390489 0xef622885f30602) (w 0xdba1e1c35f02d1 0xdb418c43c98172 0xfde25985a48633 0x101617682eb0015))) (q (q (w 0xb8220cc5ed0491 0x13e456883b107f2 0x1c0c544871b06aa 0x174449186a508da) (w 0x16c2170c5c30cba 0x2d2436f43558a5a 0x19e41b443f98bc2 0x124c1de41198232)) (q (w 0x10ce2e186b10da6 0x21b2224c1bb0815 0x1e41a0446f8a7e 0x7c1e487de88eb) (w 0x11be23781690ea2 0x1bfa23ec0e70bc1 0xaaa247c03f0082 0x13a155c0c10822))))) (q (q (q (q (w 0x5a2027c6a30166 0x13dc10941b7836e 0x20fa208c2610de2 0x21a224ac793011a) (w 0x2a243ac4497811a 0x12c614585da894f 0xec459086890489 0x244c4768b1308ee)) (q (w 0x17342e985a10c56 0xd9e1b3827a896f 0x1cc09080410531 0x2c4c1d88b4300a6) (w 0x31c307891311da 0x17342e985a10c56 0x12e619286f90496 0xa1403980e90249))) (q (q (w 0x9dc14b816b0c3e 0x92c326822f19b2 0x5ae064832e824b 0x12e2197c06d0d5d) (w 0xfac582886510a6 0x12e2261c5cd134e 0x97c3f887850fda 0x131e06381ba898b)) (q (w 0x1f6406487810971 0xfac25c44c98192 0xd9a268c5cd134e 0x1a6c23580c1018e) (w 0x225443887ab0796 0x10bc21887ed0b3e 0x13240a6436784be 0x135613d86c88993)))) (q (q (q (w 0x23f42e1865d0731 0x2c8c3ff43998ba2 0x7b226cc8490fce 0xc9a26ec131025e) (w 0x324045432794be 0x10c43d584968117 0x7d407a4497829a 0x12b40dd86be89bf)) (q (w 0x13a634e885a895b 0x1f3c3b081b90fad 0x114a0dcc7d90f02 0xef2229c64f073e) (w 0x1fc43fe87cf0dfa 0xef622886b70926 0xcee20483db0675 0xc0442d87e510e2))) (q (q (w 0x108a275c4510be6 0x13b603787df0e62 0x1b7425d80ad109d 0x11b415a87e689eb) (w 0x4842f08453154a 0x107a15ac4510be6 0xb140b6441f8856 0x92430f84f10aee)) (q (w 0x640dd82850d9e 0x1a443f42c583f2 0x13e651187f680d3 0x9141b0811304f5) (w 0x17cc18087d90fbe 0xf6c27a450988a2 0x11a437e85090866 0x1adc249845309d6)))))) (q (q (q (q (q (w 0x1e42f083010a9a 0x114e22885f30242 0xa9c24f858d0ba9 0xb943f887fd0fee) (w 0x39c080849308da 0x2bc1ff410181da 0xb964c687e4815f 0x27f224fc15302d1)) (q (w 0xf6c2f344eb86be 0x10cc21e840889eb 0x28e05187e08813 0x10ce29e809109d5) (w 0x10f61d7847b0949 0x17b4252c4250505 0x198a284c43d0536 0xa7c14d816d1716))) (q (q (w 0x14461d48282853f 0x283c33286b7087a 0xa14093861f053e 0xa9214fc0b70606) (w 0x14ae11485138a12 0x14b65de871f0fcd 0x107a298c3db00cd 0x1144315860f0d0a)) (q (w 0xf8c4c9441f8496 0x18cc27484dd07fe 0x31c0fc81f50df6 0xd7c5af85c30496) (w 0x14ce218807d029a 0x1ac41a0843d0815 0x5342e185e100f2 0x1f44b4453585c6)))) (q (q (q (w 0x153e06485348a8f 0x3e422f8319029d 0x1ac42848a0e829f 0x102c14143198cba) (w 0x1de22aac1bf0aa3 0x15663fe87e50d42 0x1f9a20fc3b3083d 0xa8431b455f82ee)) (q (w 0x21b416289688acf 0xbbc07480e510a6 0xdbc37e8b5f09ba 0x18cc265807d09d6) (w 0x1fe42e186b10496 0x15042a2816910ee 0x5dc3f042c58a7a 0x16062e1865d0aff))) (q (q (w 0x11fc04081cf1535 0x10e4141408181b6 0x11fe21e86fd0492 0xb142c1c53d101d) (w 0x161e29e8876858b 0x16922c4c53d0ff1 0xccc30b817d027a 0x38a423381ce8b17)) (q (w 0x1b43ba8971076e 0xede03e87a310a6 0x5f409d813d0ad5 0xedc1ef848b0c2e) (w 0x97a09ec3df12a6 0x15140b4813d0a66 0x257209ec5410866 0xa044f880b31a1e))))) (q (q (q (q (w 0x254c1db858b08ce 0x5a4299825f07be 0x10cc2a0813d0a8a 0x14f42c48587058a) (w 0xb16189825e827b 0x14f409e85810b0d 0x178406a85b8827b 0x4f609e85828a67)) (q (w 0x11d617184750bc1 0x11d406280bf0375 0x10c4064814c8b07 0x13741f18b3e8b0f) (w 0x2ef22c5c1210b5e 0x214c43c8e3f09be 0x264226fc24b0ff2 0x9ec36e458d86be))) (q (q (w 0x3c05681130022 0xdd424983610602 0x1e143fe87f70f9e 0x17cc2e186b10fde) (w 0x86c007458f88a2 0x348c42381690b23 0x2ac1f645979126 0x10742cc40498092)) (q (w 0x2ae21384230092 0x18a2024c0491345 0x124002870d1352 0x17cc2cb80b30156) (w 0x224c2cf404988a2 0x2ae22885f3029a 0x1c419c840106fd 0x1a5c3898b710796)))) (q (q (q (w 0x16842e6895708a2 0x12e441f40718c56 0x14fc0b480710f26 0x114435185f306ce) (w 0x31c2e689570806 0x14ec12f80ab0182 0x12609e8049027a 0x1243eb834708a5)) (q (w 0xa4351898f0b1e 0x16ec09e853b08a2 0xe1c23383fa8093 0x354247809708c2) (w 0x14fc0b4836f06be 0xc008840d06ee 0x1fd41ba800f098a 0x1e143fe87f70f9e))) (q (q (w 0x1bf40b2819080e3 0x1de43b681f512d2 0xbbc26e8b5f0ee6 0x1f44a580db01d2) (w 0x1bec358813d06be 0x2ae12586330b86 0x139c29d80711322 0x2cfa0c8c13d0092)) (q (w 0x9ec42d88710e6e 0x3444001801b001e 0x2d7c230835b06ee 0xd7c06a80e901ca) (w 0x1004228868506de 0x282c1e085cd12ae 0x644245853f02d2 0x124273853b00e2))))))) (q (q (q (q (w 0x2a742b34191827a 0x31bc0b080a70396 0x1d840558b5f01b6 0x11442f985c30cba) (w 0x1f943ec824b0bea 0xaec1f340a78f02 0x147c1ff872b0542 0x8cc11485730b9e)) (q (w 0x282c1e085610ab6 0x1f7c1bc80a70916 0x1f743ec87e50f02 0x17344ab80710322) (w 0x4f402484e70a76 0x1c606987fc8093 0x114435180ed08a5 0x29c0bb8846814f))) (q (q (w 0x1c42e1865d04ce 0x1562055c029131e 0x170c32e826702ee 0x21a20b0c24b0bea) (w 0xffc0bb896b0956 0x197450583c10ac2 0x6462e689570b86 0x8bc0c8848b02c1)) (q (w 0x14ec05584e700e2 0x1262dd813d0092 0x35406d8c6108c1 0x2ae1e083c480e3) (w 0x1fe20b0cd6302d1 0x20ec2f341918092 0x48215dc0ed07c6 0x130c12f436780e6)))) (q (q (q (w 0x39417e838686ef 0x1f41af858b01d2 0x442c8816906de 0x170c32e8267001e) (w 0x92c31984510be6 0x15fc20688530f46 0x4f42e1865d06ee 0x19740bb87dc85fb)) (q (w 0xbf443b43778b86 0x1260c8804905fb 0xad20c8c4d104bd 0xad622886a301da) (w 0x1fe21bfc49d0aad 0x11fa17ec53b05fa 0x5dc11a43c58c82 0x294c2ae80a1078a))) (w 0x173433386b712ae 0x92c2ba84510af6 0x1fc43fe87ff06ea 0x143))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,131955825270898),(4,106114147655734),(5,98967590600843),(6,1121499123901980838),(7,126456119214201),(11,20605366676720917908702815054700265506),(14,4868293348386118934116166425256076),(15,1581239),(16,986406528108871734),(17,131953946189999),(18,114859759901112008570536001),(20,3408064),(21,76473745587108477003858034),(22,7748470281104083853401),(23,747786514375157185341655736334),(24,40686628233238),(25,70730646931578211273465906),(27,117660227149882),(35,121510666362994),(36,9335169499570220458049),(38,16106577943),(39,12802864581624325160983),(40,69822329095781459772366963),(41,2332724718724998253256490438705158),(43,6494033124651959435403),(44,2351296),(46,264949393471234821048244518918),(48,7564029863616033464461),(51,14352854951277334020113),(52,76171476761276831498723342),(53,9187455941986816770182),(54,16107921555),(55,119309226369078),(56,76473708662085232359858203),(58,139104395567159),(61,8338914727845095194738),(63,119858981978135),(64,4685689757393031061666582732488733),(65,6899902034917157068915),(66,9150449853955188408377),(68,326702977286119849363955487370745309642778),(69,986388381603389463),(70,4206321569051258929174),(71,104581381609640745281486940),(72,131956026589211),(74,916146359274931756155043266610),(80,623996741834759922230655197242),(81,8855419042366147682369),(83,109416937314126876933578811),(84,8855301948774091218962),(85,7505387885717887552917912582316059),(86,110025605586145804857073740),(87,136351924625466),(88,9298240005717674057815),(93,7084387493898434904090),(94,131953609859095),(97,9187564045973415370897),(101,8275911443178227389529723255275526),(104,11437499269896189689875),(105,8120705079),(107,1841990941238583302),(110,307039356209070464324814250012),(111,131956093706387),(112,75264155662188648540119154),(113,130872971774374953070288910),(119,12618090917005437362198),(120,222846737750257574251306500102),(121,123616354697173141394153506),(122,1072090532096639916151027367978),(123,1080992561147732067),(126,247614304170548639289955237906),(127,990912328974418034),(128,7140032177227222695108467512533019),(129,7342497225312351914061631659786246),(130,9187496482082192269426),(131,15772155968),(133,517972787999858726),(134,1121523315976364201),(135,106115354804247),(136,569517404697096771140521738355),(137,6107512851),(138,2312442299146564760276648040136722),(139,157233854144537),(140,262470491963684835303855570950),(142,12766687287315840819219),(146,20106906165908874219174759964470296582),(147,1823976541990764550),(148,104580126996795522533515287),(150,282280555386464868729455443986),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,136354945564858),(161,14905419600110310195234),(162,1121528811319795827),(163,1035948325248606362),(164,8080642278820318175346),(165,1269807),(166,5906292758),(167,8117553798961519894667),(168,1288149352678916118),(169,6107389999),(170,56826829551951517878076910907265564687),(171,194620672491619),(175,13208413748962376736809),(176,792727002435403815),(180,1425454),(181,11437499287489785290790),(182,10847144912192706764806),(184,1630361895557357579),(186,100617059360889),(187,175929981149239),(189,616564265785070719723181252782),(190,1053963273782313099),(193,9335110971468977643707),(196,287),(197,1414190210337841178),(198,842273745968218226),(199,76473745587108476802629746),(200,69521130672037484756238424),(201,76473745654662473360932978),(202,1288155944110972975),(203,517946396431958042),(204,120410616758286),(205,136905573990569),(206,1049459124130234482),(207,1117024661869609017),(212,1630361895557537869),(216,10994520702001000833034),(217,6368939089060275454118814315561000),(218,10994736881380184383498),(219,102815948431406),(220,981886985563242550),(221,1841990940500246534),(223,15090724729618878808074),(224,47834259308566),(225,1139547609687761010),(226,14228750536),(227,1441220608355999799),(231,86744117320531287323418650),(233,1035948325248360595),(234,70730646814484620961644594),(235,35737886212118),(236,172627285393419),(237,307039356319764441765379637276),(238,32438411804694),(243,136352328237113),(244,136351656640535),(247,136355549544630),(253,522480784801194034),(256,32439418675226),(257,810745251450986635),(258,247603725516224686323537100806),(259,136352328237121),(260,837705268711596087),(261,175937968144432),(262,119852807757879),(263,1824012830304206920),(264,33801217365467661710456948560858443338369357676578),(265,139103053766856),(266,119859653820506),(267,100609676501018),(268,136903762043084),(269,7932937721842857205875),(270,224307083698201),(271,56630687506446),(272,8080637785666051260531),(274,14362787926),(277,11807033205447032021057),(282,11289668611578937106450),(283,11289920813158069854226),(284,34456525915544701768908806),(285,76473745650166570851860680),(286,12618608874393092939858),(287,1121520564580032626),(288,17780452845533653648742641614165655570),(289,15089846498554013696006),(290,1747451636638908488),(291,102816350888050),(292,1837523629186318408),(293,432),(294,950359589014364275),(295,3506368),(299,1925135),(301,63779392602162),(303,14362820694),(304,1139547609688113266),(305,34760417793609769295298566),(306,16644431992),(313,117279012911864392695742502),(316,9335174018015335997554),(317,1751918947952836614),(318,68725584355387),(319,128108541304966),(320,121510733349021),(321,1837662170403078232),(322,1769933346462318598),(332,56630687907854),(335,1393935426730536126886491594448240810825728010),(338,614054529363309102598229131288),(339,193522167414871),(340,9335174029561080242357),(341,123624987881505272054956055),(342,960756330244797695202607767586),(344,842266599142613106),(346,9298276025716183883835),(347,98968060395688),(349,539759690702924679678257225734),(350,100061665476633),(352,1035946121862733938),(353,55313890536329616965189646),(354,8080511658487937122390),(366,986407629500252314),(368,562999985562935322),(369,180238),(370,94909827244530060749135898),(371,7121253958802984001682),(375,630798),(376,8080511648040630501465),(377,7018421859326256281319520256409626),(379,1441220604597829680),(380,123323420558927864206467101),(381,35737282355225),(382,9150643512037969125441),(383,14362787887),(384,19193880587),(385,1841990940970115082),(386,12885647424),(387,69520318695538267999698986),(390,792374110366181863118170431506),(392,1121522765482598514),(393,986406526230118514),(394,14942015835837506338822),(395,98967590625448),(396,1020100374992657876588217778201),(397,139100771647627),(399,1824007879146037254),(403,856740954015643707494298738714),(405,252565762649705130188102287370),(406,14020966784797604798529),(407,131956093304966),(408,1053962721878720659),(409,1053963273782337650),(411,14362787866),(413,264949394984066000072699207690),(416,1842004685469474822),(418,132505379938449),(419,981886985562406939),(420,8080516178031825715357),(421,916151800548483178192161366066),(422,16107700272),(423,9298280541962477576307),(424,51509958133631061579194132508990128138),(425,64473683330876377718920003313610309666),(426,9335174026811630264434),(427,1612345298024603689),(428,1080990366620311594),(430,247615514018863101733507317766),(431,385050),(433,9187446939189165613191),(435,19193348107),(436,12175328519691929477130),(437,981890284365807643),(439,385046),(441,1425430),(442,8634112156672665083962),(443,1035927977974349889),(444,8634112154473641828406),(447,7707625169460215927038715032305698),(450,1837534625711849512),(451,212942008510136900825406062598),(453,255045873156951779398740230154),(454,14905446625006609326090),(455,9335174030110031011954),(456,1080990366620311591),(457,299613227610234533879222730786),(458,9187577553474769576146),(459,76473745587107379774406770),(460,309519770349819128640803627054),(461,68723839262745),(462,8276050094276458866470414835089418),(465,307042075775556668590215520290),(466,1823983689890152463),(467,708129208706739472801177206802),(468,247614909260620715815583432710),(474,1747451636638949393),(475,594277415294076699153866907695),(476,1139531116678127770),(477,14315218391735279910984),(478,74960263824607592638070807),(479,14351814613166945746967),(481,1425434),(483,886458769066929894236673728519),(484,3691372569),(486,1966294),(487,69521278381151396816289907),(488,12765664862997775466555),(489,12470404365078758055954),(490,12470512451469814947858),(491,113652235457531251960594505),(493,1751930493898776586),(494,196819494412358),(495,120410953375858),(497,1751932692922064902),(498,1837523629790265373),(499,264949393729511754428645064722),(500,9150620994039631102016),(501,196828017123363),(502,69521278376613707965841523),(507,76171477274750968814780530),(508,972895723186774042),(509,8120926233),(511,532536),(512,203417369329699),(513,1666451723256750181),(514,139099496489099),(515,1974287),(516,36573695802017279820185623),(517,1837523629521952844),(520,9335174024612539990130),(524,247613398103517349159771635746),(526,6863013050369096867955),(527,1761297),(528,124258908258418),(530,1837523629521862681),(537,15503933626),(538,307042076919304344603996602374),(539,1860211499453505570),(541,53171148233307038469627069818600628230),(542,23623344205),(543,143617366974359995321851920390),(545,76473745587105728426328178),(548,247614909666638241569009909766),(550,16107618459),(552,428),(555,1121515066753458342),(556,138546787049495),(557,9187523502580646174871),(561,1139547610493149365),(565,1747451637243011144),(567,15705055338),(569,8389263389),(570,224854087581718),(574,6107086867),(575,1837662170403250276),(577,563016481593196636),(582,69521277971263347786997807),(583,58830448975883),(584,139104328573096),(585,23623065677),(586,8486484121303363805206),(587,9150620951152436109334),(591,11677687867),(592,8486322008206566809616),(593,23623073880),(594,15054128499942016778265),(595,138544572727320),(598,34458297014635613919461382),(599,15705333875),(600,12416131137),(601,15705358563),(602,15436898419),(603,37783138171015414153928774),(604,4243215062696303714338),(611,15089828484155235778570),(612,819718361012961367),(614,1139547610090717298),(618,1625818158386462726),(620,86447494243346121168486487),(621,15503638582),(622,166029410197518),(623,623994323982922495002927349807),(625,1711436585663037469),(626,193522435817501),(628,206724829847640),(629,1892378),(630,7018293143788341619386722283905078),(632,1621353597059530792),(633,139104933027954),(634,247604632505755320172889169930),(636,104580717310630175957270554),(639,119856431587350),(641,1053962721878532243),(642,9298212957725321977899),(644,7139717695720753158122839543660569),(648,67797767502726430676977059297520336902),(649,3925268735820996814765445802986383003089174562),(650,76171477238713925323776114),(651,1693419988130267224),(652,32947139636544433371283490),(653,9335174026812032729202),(654,1693419988130267192),(658,37480722140563735033741346),(659,1639378441399271468),(660,626472924403049029917168238768),(661,263420325755663206079539890533381011318784853583134754),(662,1135007169776197680),(663,1711436585663037532),(664,117578587760875465970163722),(665,120402429534230),(666,4612136426222840463382),(667,9335151511563212128460),(668,76473745668179320563572908),(675,1360145915297783846),(676,1080982120351064202),(677,12885286934),(678,199027308847139),(679,4612136426222840635426),(680,15054128499942016868428),(681,8120885328),(682,7140116319970480830373529676529674),(683,208915598835820),(687,11807051214344091017281),(689,777520040665255826518918438959),(690,8634062633022300176498),(692,2028471242300489109506482273075206),(693,1017933926738837618),(694,208915598835804),(695,216198623455789070),(696,986406529451376754),(701,63779392733266),(704,131953610137665),(705,1842004686878818314),(706,921139219441970303187357696050),(707,8120885303),(708,15503671354),(709,53175245827228865735690668003481993222),(710,1974298),(712,69521167565563020402696307),(713,68727597662273),(714,9335169523761758765171),(718,9298280537014675341427),(720,753752),(721,1017933926604423282),(722,9298276030116244635762),(732,986372986695770134),(737,413),(738,66528238829624),(739,27649384496),(742,420),(744,416),(745,424),(746,58830046847058),(749,8120705080),(752,213014),(755,14315123789751604543522),(758,15089887040847405711394),(759,3449143),(760,986407080079966322),(761,3514655),(762,3547451),(764,1139531116342124698),(767,65289927034732198289293326),(769,1121515066753458290),(770,3383583),(775,3547423),(780,3186983),(781,292760367212609550),(782,3186987),(786,569508639874179046496250413171),(788,6863013045421294633075),(789,720976),(792,16443482227),(793,3547439),(795,247603725700719154157431570448),(796,517972787932479526),(797,3186995),(802,1139547610090455154),(804,986407080079450226),(805,1099002568590942322),(806,3547447),(807,753744),(809,3959832602),(811,1135039055613829235),(815,100065692762251),(819,3547457),(822,3318099),(823,3318109),(825,1139547610493157490),(830,105558955261975),(834,3514703),(836,3187027),(840,1747464832456163372),(841,58827831918639),(842,517972787932512298),(843,3514711),(845,50583642497083),(847,463901001410535438),(849,3514715),(850,6107537434),(853,9150638968851158327395),(855,131951194357894),(857,3959767066),(858,63225878470682),(859,3514721),(864,6863017558368448749683),(865,3481959),(867,16644964535),(873,6107389974),(874,7785363769252576936051),(875,463901001343385614),(877,990912328974811250),(881,123323642009937538569273382),(882,1116972981198831736),(883,29058670640),(885,70730241085215083955568755),(892,56630755123222),(894,23623311433),(895,58830449360938),(897,8389353552),(900,6899902032168378056819),(904,1711436585663029293),(905,6107389966),(906,11878801464),(907,58827831894042),(908,753681),(909,208915598835803),(911,66524816007216),(915,12766227891575069573179),(917,517973337956999210),(922,102266997989527),(924,119854888337473),(925,116006866083914),(938,579425458704555253046377447483),(942,7261682063566002567025611843829807),(957,138553096110173),(970,131945757876279),(978,1558304301049856059),(1097,157236270161942),(1102,3383599),(1109,16644751449),(1114,11142297321521979711530),(1119,119852807938071),(1120,1121528812863414441),(1121,1414189110826254383),(1127,282280554095039643588122443794),(1128,11437526296992653131814),(1133,157233853964302),(1136,4611978784842518511658),(1142,3481935),(1150,3416379),(1157,3481903),(1158,172635338530842),(1169,3416445),(1176,1035891143395270680),(1189,1035930179346415643),(1193,1040449725516931207),(1194,131957100691503),(1195,3449203),(1196,1053962723422060682),(1202,950361788171845811),(1203,3416435),(1204,11142315338119445266446),(1207,13651153631026661179442),(1208,131953878859803),(1211,9150639005139001606187),(1213,13208332681418425950255),(1216,1139544862318485724),(1219,990912328639144083),(1220,3481963),(1222,1414193508872806426),(1223,3416427),(1224,1974318),(1231,16644964444),(1233,1035946125889290374),(1235,3449191),(1236,118211594215559),(1238,120410617782426),(1240,864793395117564060),(1245,8634112159971199967296),(1251,1914056233065988110),(1259,1925166),(1265,1121530462131003561),(1272,118211594494102),(1273,819750799357165583),(1276,157236001456153),(1278,1892398),(1280,563016481593032760),(1284,68725584314442),(1287,175930249584696),(1290,2028466291749516060052333485178886),(1309,68727597850716),(1321,1441220608355999797),(1322,1035946675981140168),(1324,1121523865061089449),(1327,157236001693722),(1328,968376736571383955),(1338,104580717454782197068726298),(1348,8389353560),(1351,9187514494833447813320),(1355,1396163716999209010),(1365,40686628061198),(1373,14362787863),(1379,157236001693710),(1384,14020966716625669070901),(1393,118761685434439),(1394,1515585),(1396,16106840087),(1400,157240565358647),(1417,183624683593798),(1422,1630361895557636173),(1427,1378133375638200343),(1430,157235599204378),(1432,76473192009122789901680778),(1439,117269494144196338226946082),(1441,1540287703315832914),(1445,120960977158219),(1455,532528),(1456,1540294300318351379),(1464,12618090910408166268998),(1475,1639378441399312428),(1477,122105197422654854925770786),(1478,102816485294234),(1479,819754099772031030),(1482,126450682748951),(1483,981904030141407378),(1485,8597119583838905966732),(1502,8389140528),(1510,11437499272096421175334),(1511,128107534688406),(1520,1504258906229702670),(1527,12323506031598225670158),(1533,837768498281513018),(1534,864790096045736000),(1537,995415378779332754),(1538,139104597278893),(1559,6174736449),(1562,1558304301117038618),(1567,13355929156955920621615),(1570,35737819283481),(1572,1116994968142667834),(1583,1121514518809747640),(1588,562985691509047338),(1589,175930249584688),(1591,21475369016),(1595,102265051635847),(1596,102258474147863),(1597,102266795671575),(1599,13208386729564038815782),(1603,1135033558256771143),(1625,9150404784419448447030),(1629,990912328102273181),(1636,120410617364555),(1644,11437499272096421175318),(1658,481935743770910742),(1663,117660226895895),(1665,1035926881885814886),(1667,9150620988537844391975),(1672,183623408468015),(1673,1504258906229653551),(1674,1396163716999208998),(1679,1121523315305357481),(1681,19193520150),(1691,29058670648),(1696,6863017558368784269427),(1700,62871485216827956612153484),(1702,12470512453119216607250),(1712,59485386955573298366970991795922845730),(1721,157233853874183),(1723,108816532174561988472799270),(1732,157236270161967),(1743,9187527987488173162550),(1748,16107307089),(1753,1134975280180830263),(1764,136905573605465),(1766,828762946549137542),(1784,562999985562935343),(1798,108203104088588605979025455),(1805,131953476337832),(1806,72538648572195291275821096),(1823,1080992565912002603),(1827,131956831084615),(1830,1117012566838542363),(1839,138554572505181),(1843,1121502421430018193),(1857,981890832914423898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541071 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7c36e81f50a4d 0xe041e2c35f07c6 0x5a42828c3f0dfe 0x1ebc00780110a7e) (w 0x263c43588730956 0x92c333855f0052 0x12417e80a110fe 0x14ac2ae4453827a)) (q (w 0x12763d5885b0e22 0x130e0d385230a1d 0x1274284857d0549 0x902152c7ab10b6) (w 0x3a407282290716 0x5a44bb87170d26 0x127643887ab10b6 0x17344ab82670549))) (q (q (w 0xa965de83ff030a 0x3a42f385310c6d 0xa943f282e5051a 0x614261849d03be) (w 0x1adc38285f5131e 0xa45de83ff0be6 0x11442e184ab0496 0x216c3d5886910e2)) (q (w 0x12417e80a108a6 0xa841bf42a5827a 0xffc382847b053a 0xb962e18bbd0b26) (w 0x4cc102437f8f3e 0x1c5c34980e901ca 0x7441bf853f02d2 0xa741508557097e)))) (q (q (q (w 0x170c5de83ff0e0a 0x106224ec00f0022 0x1f743ec878107ae 0xa74150871106f2) (w 0x269c23d8477052a 0xffc1bf86fb0e0a 0x15d42e185cd0b26 0x114c1528575093a)) (q (w 0x4f402482fd0142 0x387425583d68143 0x11dc0e8886d10ca 0x294c2c9855708f6) (w 0x283c0c288770aea 0x1c144d38879177a 0x170c2e6865d0df6 0xbf4024813d0142))) (q (q (w 0x69c0e8850e8093 0x49c03281208143 0x19c05b80b50876 0xa6c0a185e70c6e) (w 0x16440c84065830a 0xdaa033c80b100e 0x64618380d51696 0x19c0b481ab0e2e)) (q (w 0x79c22083fb08ce 0x204c3f4813d0e86 0xdaa033c049101a 0x62a0d3c0d508c2) (w 0x6463f481cd0322 0xc52033c53b00cd 0x8a41f341d1816e 0x79e2f086530132))))) (q (q (q (q (w 0x2e1c21c820f0dc1 0x193c2d081a9067e 0x1f441ed8cd8854b 0x10e412f82450b22) (w 0x168415381a9067e 0x1ac440387890c9e 0x5a42e685ef0b86 0x143402187e9187e)) (q (w 0x202c3958029131e 0x3c059841c8087 0x119c0d380bb0bc2 0x14340b4835b0086) (w 0xa44c787e9187e 0x1d92021c80d1376 0x6441b580db0916 0x165205dc7e90316))) (q (q (w 0x3b406d848107de 0x62e23388150fd2 0x48400982330869 0x62c2f086b30ca6) (w 0x2c7429386e10cde 0x10c28f80bb054a 0x17cc40987e9100e 0x263c12585f508a2)) (q (w 0x4f44dd80670052 0x12440a853b101a 0x69a021c049101e 0x1d9424585f90156) (w 0x1fa406a836b01b6 0xa44c785cd12ae 0x1c142ba855680cf 0x12408340ab8b86)))) (q (q (q (w 0x3a42b48a3a8177 0x145c23b8392820f 0x1784059802d0946 0x3c2908011020e) (w 0x202c40387890156 0x15d438886fb0d62 0x1fa411485c30e0a 0xf5c40687550782)) (q (w 0x202c2e689a70df6 0x2ec0ea89bb0af6 0x204c02185c30aea 0xb609e80490fd2) (w 0x32a021c53b0121 0x6ec6918d130bf6 0x14fc0088169050a 0x1a142f98267001e))) (q (q (w 0x348c4c8404988a2 0x1fc41b08049077a 0x3ac3fa87fd0f0a 0x11442f987ef01ce) (w 0x10c04887f7027a 0x162c09f80f48087 0x440b481ab00fa 0x18cc133800f0a7e)) (q (w 0x2ae06983468093 0x1974125883b0092 0x210422885f30b86 0x3b442380ed0a76) (w 0x4f402180ed1086 0x344c12f4043805a 0x119c23080ff06b6 0x14fc17881690946)))))) (q (q (q (q (q (w 0x170c35887f5001e 0x176a024c4510d0a 0x1ff40168049010a 0x21a2024c7f9027a) (w 0x264422886851a26 0x122c07f825f10ee 0x21fc038877906b6 0x97a038c0db01aa)) (q (w 0x3fc08d83c1082a 0xa74233858b08be 0xbc42ed84a309d2 0x14fc00781690022) (w 0x1bec358865d01aa 0x114434b85f30b86 0x8205dc24b0c66 0xf045a140cb82ee))) (q (q (w 0x10c4153846708be 0x2ec1bb80cb04be 0x170c358865d01aa 0xb409e84510d2e) (w 0x10c06a804900e2 0x1dd205dc13d005a 0xa1a083c3df0bf2 0x5a40cf817582ea)) (q (w 0x1714145829d0b16 0x104c19c81db07fa 0x46c063845f0782 0x16e423383830166) (w 0x10c42a982a709d2 0x36c225810704be 0x170c37d86b10cba 0x18cc22886970be6)))) (q (q (q (w 0x35402480710496 0x2ec09e802d0086 0xa6408d808c8087 0x2ec02188788093) (w 0xc4c067800e8087 0x2cc06482c480e3 0x10c2c688768177 0x62412b8120820f)) (q (w 0x5a425881748313 0x41c2f080b306be 0x10243f0418b8086 0x17843d188531086) (w 0x2bc083858d0316 0x6ec34740af8086 0x5f409d410787aa 0x32c55d413b8842))) (q (q (w 0x197401680af03d2 0x10c0c585e10b86 0x16ec20380688087 0x1ff40218877108e) (w 0x440dd4069805a 0x1ac4057c00f08fe 0x1fbc2e180eb01ce 0x1ce2065c7f10f0a)) (q (w 0x1a40c480cb01da 0xe1a065c13d0086 0xa8c3c080990076 0x283c0e386530d66) (w 0x1784090801318f6 0x114432e85f30156 0x10c20680cb0b86 0x59c11c403b80d2))))) (q (q (q (q (w 0x297c68a8a9701d6 0x1fd43f787cf010a 0x452042c02d027a 0x178432986b30182) (w 0x71c15083470fb2 0x32c042852d141e 0x19742f985ef14a6 0x97c2e184510b9a)) (q (w 0x16ec01680690076 0x1ac4080403b8086 0x1a63f785bb0b86 0x44c22a8471020d) (w 0x1a8c0398361186a 0x11442f981210026 0x1fbc3fb80690bc2 0xb401d80430f0a))) (q (q (w 0x1ce44234069881a 0x1a4042c21701da 0x46c62486f880d3 0x2ae3f783610532) (w 0x1fdc05589f90e81 0x11442f9825f0fea 0xec09e8069010a 0x2a2421583f88077)) (q (w 0x1974115406988da 0xee01d80430b86 0xab2042c0710ff9 0x31c230827b08ce) (w 0x2341ad8041012e 0x1c1432e844b0092 0x21412f80d50b86 0xb401d804301aa)))) (q (q (q (w 0x4f43fa87850fe2 0x2162a184b28093 0xcd403e851502d2 0x2ae1ef89f10852) (w 0x294c1d28b8b16bd 0x33fa065c5c30cba 0x178409080b30156 0x16ec22885f30092)) (q (w 0x4f401d802d0086 0xdf402081188093 0xfda020cbe10756 0x1de4372848506e2) (w 0x15c407f80cf00e2 0x3541ef81490626 0x46c063804080e3 0x11443428497064a))) (q (q (w 0x112c28388690f56 0x6fc20540ab81ca 0x125c21e8b430236 0x1a5c2f985c30d62) (w 0x21a43d5885b08a2 0x12cc2d185a50782 0x3a406a844b0156 0x16ec06d807104be)) (q (w 0x50c26082e48157 0x18f411b8c690396 0x125c0638001024e 0x269c5de818507d6) (w 0x99c1ff829d0b9a 0x1a4c0ba81688203 0x31c000863d046e 0x99c1f584970166))))))) (q (q (q (q (q (q (w 0xa7414585cd134e 0x3a4225810107fe 0x1c4055825f01ca 0x155a038c5bb01b6) (w 0x1c2055c4c1097e 0x12401d802d027a 0x72c28940718086 0xafc6358253030a)) (q (w 0x181447e865d0d62 0x47c0eb81dd0c0e 0x2aaa080c7ab10b6 0x150c1ad816900fa) (w 0xa0418e84b30db6 0x27c4214851518ee 0x40405983131346 0x4061ef82670b76))) (q (q (w 0x41e0e580ab119d 0x614382829d0132 0xffc2f086530d66 0x99c0808bbd0b86) (w 0x30412981068203 0x194c35981850e0a 0x2ef42e183ff0bc2 0x124038810104be)) (q (w 0x10c016813d04ce 0x48201dc2070076 0xdac0c44043839e 0x19f41ea40498076) (w 0x26c1f981bb0d1e 0x1e2453a8c3500e6 0x1c4c009880d06d6 0x1a8c3f488050da6)))) (q (q (q (w 0xec016804908a2 0x2bc2c187d08093 0x2d0a038c81508fe 0x3fc1e0825f0862) (w 0x1d94038848b0bf2 0x35406d80e901ca 0x202c3f488070f12 0x114434b85c30d62)) (q (w 0x5a429f880e80e3 0x124409807106be 0xb609e803b005a 0xee07682e110f1) (w 0x1b4a024c0791ae5 0xca4688407188b2 0x1b7430e827b0362 0xc0428680ad039a))) (q (q (w 0x1a1437f898f0926 0xa408986b10be6 0x1fdc2e1845106c2 0x2b63c287f506ea) (w 0x2b4057c0ed042d 0x295207fc5bb0a76 0xb8c12f839f0e76 0x114434b870301de)) (q (w 0xd72080ca890856 0xf3c19a83ef0022 0x41e52a84270bfe 0x41c12f80c704c5) (w 0x39c08080b30236 0xec421582f3069e 0x1c0c54485f30d46 0x1fd43ff846d08a2))))) (q (q (q (q (w 0x1632080c7f10f0a 0xb407f810101da 0xd8429d87f681ff 0x41e3fa807d0532) (w 0x9844c084b3072d 0x97c083869b08ce 0x13cc29f8169071e 0x23043018bfa820f)) (q (w 0x5a4689812c822b 0x14fc1b085d501ce 0xec429d87f709f2 0x2a2434286a3075e) (w 0x1ffc23684510e06 0x2bc08387f10fea 0x2be016843301fe 0x1fbc0ef80650e91))) (q (q (w 0x1492032c83b0f26 0x230c61f822905de 0x3fe12585f500fa 0x28407f806502d1) (w 0x12ac1ff835716be 0x1e4c3f7853b1082 0x11442f985c30cba 0x19641f85cd134e)) (q (w 0xe2a07fc5090e91 0x1f446189690452 0x79c0b4817101ca 0x210429f84ab0986) (w 0x2ef450781850a76 0x18cc2fa898f00ca 0x170c12580290cba 0x1e4c219883f0fde)))) (q (q (q (w 0x1252032c0af1076 0x41e1c7825f117e 0x46607480e50715 0x3fa066c0cd0581) (w 0x144207fc83b0f26 0x3a40b283870682 0x348c09089690132 0x238432e8605113a)) (q (w 0x1aec21e80ff141e 0x186c0fc81f501ea 0x14fc0b4807d0356 0x1e4c41f8267081a) (w 0x1fbc08388491076 0x10cc032853b1082 0xaaa07ac0af005a 0x10f401282490936))) (q (q (w 0x1a14215842f085a 0x12dc32e86b10e0a 0x125419285c308a2 0x41c42480f504be) (w 0x20fc3c9883b00ca 0x1960168433015e 0x2be3fc815313ad 0x6ec3d2884f0439)) (q (w 0x268c04983c1074e 0x4c039854d07da 0x17cc351898f0166 0x114401486d30e26) (w 0x86c3fc8267081a 0x10cc05787f9093e 0xc8c5b8409380ca 0x6ec124840b10ca)))))) (q (q (q (q (q (w 0x11a401e80130182 0xf4436987130d4a 0x10043fc80ed0d36 0x1a5c35189570806) (w 0x97c1e584510b9a 0x210c03284330126 0x864130403d80ca 0x9f443c409386aa)) (q (w 0x2be03280ae81eb 0xabc0b7841b050d 0x3fe130818f099a 0x21b4393804f19e9) (w 0x3fc43c846d01da 0x11c3fc84b3020a 0x13e3fc80ed0786 0x3d407fc39704c1))) (q (q (w 0x13c12f869b08ce 0x10cc05784b30ff2 0x210c01e8065005a 0x4043f7403d80ca) (w 0xf429d80a2809f 0x11c049803a80cb 0x97c05e86d28147 0x14ec42187f90146)) (q (w 0x19601e802d00ca 0x1fbc05685bb009d 0x2634276404f805a 0x1b4c19380b304be) (w 0x114435185f301da 0x13c051c24b0bea 0x28c421404f842a 0xf4219804f0ff2)))) (q (q (q (w 0x3534504404f80ca 0x10341c787ff1512 0x32420584168147 0x1a2c051825f064a) (w 0xc0402480010376 0x17cc34b81130926 0x170c22883610d62 0x1e143fa87cf0fee)) (q (w 0xc0419d40a38fe2 0x1f9c42f87af011e 0x1a42f986a310e6 0x12cc22184510da6) (w 0x1362047c0a301da 0x114423385f301fe 0x2b612f827d0d36 0x23e25980a3011e))) (q (q (w 0x23e047820d0fad 0x1fe425984430075 0x1fe425980ad011e 0x13c0478843011e) (w 0xf4219802d00ca 0x7cc0958b9a8077 0x15242b7814f00b6 0x38fc27086290166)) (q (w 0x1f41d68da900da 0x84c11d854502d2 0x22201ec02d09ee 0x25c4095804b008a) (w 0x1abc1b6814f08c2 0x301470d40459c7e 0x106c22b8d410b56 0x6641f084e10c52))))) (q (q (q (q (w 0x1f427b8213007a 0x43401d854502d2 0xb429e8541095e 0x25c40218774807b) (w 0x214c3d184670916 0xbb4095801c8097 0x5ea00ec23b00c2 0x7470d404f888a)) (q (w 0xb0a00ec3ad1b52 0x26c44b88045019e 0x5a471f8e1b05da 0x84c11d8463021a) (w 0xf840168545009e 0x13c109801d0332 0x12bc086803d08c6 0x15140b4807d0a82))) (q (q (w 0x14f42c4802d0076 0xcbc2a48050803b 0x2d414f403d80da 0x348c3028318808b) (w 0x186c02281f903ea 0x21e401e8753006a 0x99c3d188531c7e 0x15140b4807d0996)) (q (w 0x14f401d801d0a82 0x31c1a08550803b 0x214c43c8535087a 0x741e6403d8f46) (w 0x9e4208401d8a7a 0x21e40408168808b 0x1dd41db87a310a6 0xb402283df01c2)))) (q (q (q (w 0x13c0be832e809f 0x15041ef89530a7a 0x84c1998446809f 0x14601684110a82) (w 0x144187804b0a6d 0x13cc2a2816900fa 0x5a2028c02d0a82 0x1504133854509be)) (q (w 0x74027853d00a2 0x14a200ec03b0b12 0x13e109844509f6 0x158428682550a49) (w 0x11841e0835b0ab6 0x1fdc1ba804f08be 0x1e140a383450a76 0x1462dd85cd12ae))) (q (q (w 0x1d040ac83030dc5 0x1fdc1ba848f0c52 0x1b9c05981f90a76 0x14fc0b4835f06de) (w 0x92c3c2859b03a6 0x16e3fa85cd134e 0x16c12f80370971 0xb43f887850fea)) (q (w 0x1dc44a58042806f 0x16da021c84b0f36 0x84c22284fb15ca 0xc2c240405b805a) (w 0x10ac356843b185e 0x6c21381bb070e 0x11841ad8d11063a 0x2cc0fc81f509ba)))))))) (q (q (q (q (q (q (q (w 0x35406d80e901ca 0xbbc32e86850c66 0x92c1af836f16be 0x103402d85c308a2) (w 0x16ec01b82670896 0x16e29f816900fa 0x122c2d0876d0815 0x5b44b4406188ce)) (q (w 0x11841ad829910c6 0x6fc142861f00c2 0x39406381f907d6 0x18cc06a80db01d2) (w 0x2d7c17785f3134e 0x1734125835f06de 0x14ec02d825f08a2 0x99c29f816900fa))) (q (q (w 0xf64547405b806e 0x1b6222834e80cb 0xe1c4b4884f0875 0x1894314801102b2) (w 0x2cc0fc81f509ba 0x197431980e901ca 0x92c1af836f16be 0x14ec0b4807d0b86)) (q (w 0x99c20681d30a7e 0x20601d801d006e 0x10ac205802510bd 0x170c382865d0b42) (w 0x212c2a8886a804b 0x56436a845c8113 0xa64020863906b6 0x942338089064a)))) (q (q (q (w 0x30406380d50682 0xbbc17181210166 0x17cc2e186b10896 0x269c1f584510d0a) (w 0x2d840dd408f8b9a 0x193c1d783a1004a 0x1cc03c84510d2e 0x14d408d82168147)) (q (w 0x269c1f5884b10d6 0x102c25c40ad8b9a 0x2d840dd83dd015f 0x28c05683251626) (w 0x1a14047807900e6 0x269c1f584510d2e 0x2d2c14c408f8b9a 0x9404484670147))) (q (q (w 0x204047825e804b 0xb401d803700b6 0x122c0214037803a 0x5bc0f8404388ce) (w 0x3e42308055080a 0x16e15786c080ab 0x15602b80550255 0xb8c0598ae50221)) (q (w 0x386c0f980568103 0xd34095872f065e 0x80c02a40578916 0x15cc2bd84ab0e5a) (w 0x2c0be8c050782 0x1c540f8400b8a86 0x373409c81370516 0x20403180570016))))) (q (q (q (q (w 0x219420f81d30552 0x86c01d801d006e 0x18e2005c02d00b6 0x1684436842b15c6) (w 0x61c12c8e1c80ab 0x11dc261855b0642 0x18e40858bbd141e 0x197443688790956)) (q (w 0x1542e689570b86 0x18a42a183c102b2 0xbbc17180b31346 0x18d202ac21b03a6) (w 0x85c0c281fd07c6 0x12ac5de8a0f0986 0x19743d1886d10f2 0x1e42a1841f0b86))) (q (q (w 0x263c0ef800b00aa 0xdc3fc88650052 0x10ea005c03b003a 0x7d44298753016e) (w 0xdbc26e8b5f03f2 0x2c0b4807d06be 0x170c125865d0c66 0x2ba005c0370ff2)) (q (w 0x484063834110a6 0x11442f982ef05c6 0x4241d780dc80ab 0x2d8442980a9015e) (w 0x15e2288697064a 0x15c21e80ab015d 0x15403c80730376 0x1c14358832516c2)))) (q (q (q (w 0x219422886970b86 0x97c2e689a707d6 0x112c01b87f90016 0x1332005c01d0076) (w 0x1cd462f4037810a 0xa042a184b30ad6 0x117c18989ad0932 0xde1ef80370622)) (q (w 0x1fe401b80d5042d 0xec005853f003a 0x12c2304037805a 0x2fbc06a803d06b6) (w 0x17cc2e186b10242 0x23202ac4510d0a 0x269c1f5886515d2 0x112c01b825f0b9a))) (q (q (w 0xec005853f003a 0x33c035845a806f 0xf7c189819d135a 0x4540618a5480af) (w 0x128c297842b0a3e 0x26a42d6828680b7 0x119c09d8649019e 0x181449186b100b6)) (q (w 0x15c06a81210c0e 0x133421085730ffe 0x1c8c29d84b30c96 0x3340cc87f90766) (w 0x33fc046405787be 0x1e143fa805704be 0x17c202bc07d0896 0x33c0358031063a)))))) (q (q (q (q (q (w 0xc4c4d6835b0166 0x1082018c3df08ca 0xf7c29d84b3121a 0x1b6c1ad8d1080b7) (w 0xd8c2148489063a 0xedc07c832f0a92 0x182c47e88ed00b6 0xc406a81210c0e)) (q (w 0x1f41ef80cd0622 0xabc339403180ae 0x64c17584fb031e 0x10c25983330056) (w 0x184051402b8a76 0x9402a82ef0056 0x36c06383eb0682 0xbbc35889a701aa))) (q (q (w 0x170c2e6835f06de 0x1f402b803104be 0x74016803702d2 0xe52005c03b0016) (w 0x761ef84f304f2 0x142012cc450e81 0x7e40fa82ef01aa 0x7cc0b4807d06be)) (q (w 0x107c39180250a7e 0x28410840258f9e 0x1cb2015c4ab07fe 0x1d42018c4a112d2) (w 0x1bc11781171186 0xd6c688831d084e 0xc41a2804f08c2 0x7cc06a80b3028e)))) (q (q (q (w 0x2d7c1af836f00fa 0x114434285f3083e 0x14ec12585f50c66 0x96012853f02d2) (w 0x6ec02983af05f1 0x2d840e0807302aa 0x2b1c52f8049085e 0x1f3c26483250192)) (q (w 0x1ac43f887850fea 0x114434b85f30b86 0x3f425d8584806f 0x3940c0828d0dee) (w 0x297c0b58a9708ea 0x11442f9822f0192 0x10e2e689570bde 0xbbc61f80c70789))) (q (q (w 0x1f43ef837906de 0x14fc02181690a76 0x9412f803707d6 0x17344d3859b0b76) (w 0x2c29e8029131e 0x9ca012c02d0076 0x2d7c1b781f9077e 0x5a403e81630dae)) (q (w 0x1f3c29d83750a7e 0x269c2cd87850fea 0x9c6a4404f8b9a 0x109c02f84fd04fe) (w 0x9e03787610b3a 0x21cc1ce84770559 0x21aa028c863109e 0x1440d586d718d2))))) (q (q (q (q (w 0x9c117858307b6 0x2cc26e8031068a 0x1f40f980db01d2 0x5a45af835f06de) (w 0x1974225841f0a7e 0x114434285c30e0a 0xdec027824b0c66 0x1b403281c50a76)) (q (w 0x10c0558534804f 0xc62e187050192 0x31c1a083670375 0x10f429a840b16c2) (w 0x1f643f384c9064a 0x1ac41f580310fba 0x114434b85f30b86 0x97c01b85cd134e))) (q (q (w 0x166c29e8025004e 0x96005803b005a 0x2d2c19540278ff2 0x3a4072804b09ba) (w 0x5a41af807d01aa 0x18cc20684cb0a8a 0x2c01387e10496 0xc201bc03b004a)) (q (w 0x1f843fc816b025e 0xdc12f85cd0bde 0x94005802d0b36 0xde3ca8bcc8063) (w 0x10e2e685ef025e 0x214c1c883531799 0x17342f7835f07c6 0x17cc024824b0c66)))) (q (q (q (w 0xac5af404b88a2 0x150c432885310da 0x16ec2cd804b02d2 0x263c2e68957134e) (w 0x9c021802d0052 0xc400580250fc2 0x2c01287e08057 0x72c07282048063)) (q (w 0x1ad40ec8291051a 0x21e45af8a0f18d2 0x170c32e87a310a6 0x17cc024824b0bea) (w 0xc4013822f08a2 0x1d4a012c0250056 0x11443c80278736 0x2c01d80210a7a))) (q (q (w 0x1fe2015c02d004a 0x1ac406485e1007a 0x14cc21584110b86 0x97c29e87e10192) (w 0x94005803b0056 0x22c046402b805a 0x1f743c0802104be 0x348c4fe40318896)) (q (w 0x3a0a021c4510be6 0x224c0a887291cce 0x110c0e18538808b 0x112025c01f09e6) (w 0x11442f984ff010e 0x108c1e08128808b 0x2cc22886a3003e 0x10ac253807e809f))))))) (q (q (q (q (q (q (w 0x150405c846f009e 0x11c0258589008a 0x124c224404b803e 0x1fbc0a6804908fa) (w 0x1ac42f987f10f0a 0x170c22880450072 0x97c06482e30bc2 0x362403f404b8096)) (q (w 0x17cc00f854502d2 0x1fba027c04308a2 0x10c0278785077a 0x1cfa025c04b003e) (w 0x7c02587d7057a 0x1fc07686b48097 0x12c022801f009f 0x6ec10e8740808b))) (q (q (w 0xc043c287f108fa 0x12463c84510be6 0x11442f980450fde 0x1e4c00a8124808b) (w 0x348c13b8e4d01ca 0x17cc17185e10da6 0x8bc2e685ef08a2 0x12c265801f009e)) (q (w 0x11ac1dd4015808a 0xc041de847d04f6 0x1fbc37e84930092 0x543f887850ffa) (w 0x114435885f3008a 0xad200ac01f0b86 0x1f3c3eb81b905d2 0x240dc4045803e)))) (q (q (q (w 0x7c26d4009803e 0x11468f8008809f 0x7c025801500de 0xcac34983688013) (w 0xbbc1a080e90cf6 0x27f403e84dd06be 0x132c117824b0c66 0x31405f80c90896)) (q (w 0x10c00480b90e82 0xc4c06a84ea802b 0x32412f80150012 0x2602780430166) (w 0xcda00ac22f0d25 0x7c3f0404381aa 0x12e1748970808b 0x13e43c80691085))) (q (q (w 0x15842ae83f507a5 0x1a2c1e3800080a3 0xd442b983f507a6 0x12ac26185610aba) (w 0x21943d188790696 0x255c4d385ef045e 0x242e8898f0b9a 0x14e07280e901da)) (q (w 0x14c03d803d04bd 0x1ac423784b3003e 0x24400480450b86 0x1a2c4988050807b) (w 0x65c09881af0002 0x7c225807b045e 0x14e12f85cd12ae 0x2fc06280b9009e))))) (q (q (q (q (w 0xf452f85e104be 0x11442f9846f0966 0x210a01ec009008a 0x14c35a8443014e) (w 0x97c05f80c50172 0x16ec0258a5f0bc2 0x17442f9898f007a 0x12cc00f804508a2)) (q (w 0x1a5201ec46f0012 0x150c01e404b86b6 0x5a4026836e807b 0x2ec1b7403d807a) (w 0x12b2027c35f01aa 0xf40224053826a 0x20fa022c53f007b 0x35408d80bb0dae))) (q (q (w 0x6ac00a80ed06de 0x1560b4835f0012 0xe1a02bc54702d1 0xdbc14180af0752) (w 0xd043b082e90fce 0x1f6406d80e901ca 0xe042e186b10f02 0x7c0d587dd0e56)) (q (w 0x15c0b2835f0012 0xde412586ff0c66 0x1543ee81690356 0x18aa02bc01f0012) (w 0x11dc23d83b50816 0xf8c34982550ada 0x6fc0fb80c70232 0x27cc01782e312d2)))) (q (q (q (w 0x1f643ee81690e42 0x170c38280e90f02 0x92c31984510be6 0x4fc11b869280b7) (w 0x57431a863f03fe 0xbc4b483e3024e 0x1f7417a811b018e 0x97c07280e90f02)) (q (w 0x2412586330042 0x21c691801f068e 0x17cc17487e700b6 0x1d84010825f08a2) (w 0x2400f80db068e 0x1c5c02b805502d2 0x14ec237804502d2 0xfcc2d04009807a))) (q (q (w 0x96412d83d307e2 0x2f340d181850286 0x55c0b186d70d3e 0x1afc34780510976) (w 0x46c26e8341024e 0x3a4076822f018a 0x17344ab85ef01ca 0xdcc064824b0c66)) (q (w 0x43a017c1690a0e 0x89c02e403d8012 0xb8c13b80770462 0x1fe2022c5cd0bde) (w 0x101c17140098012 0xe32004c009007a 0x1a7c01f81cb024e 0x2fc062811b0dae)))))) (q (q (q (q (q (w 0x19144b284cc807b 0xf0466486fe80ab 0x15e2e689570ac2 0x5a202dce4712f5) (w 0x20c0b4405f837a 0x1960ef8b3080c3 0x5a2035c2e702d1 0x77c19840238046)) (q (w 0x1ce132816880db 0xb2017c1df005d 0x74023402d8012 0x24407401d8126) (w 0x130425d855c808f 0x1fe41c8803680f3 0x92c3268267008e 0x89402d8864806f))) (q (q (w 0xdc28d84a9003a 0x275c2e689a704ce 0x943f4401d805a 0x36cc1ff40378012) (w 0x1e4023839900b7 0x7428385cd12ae 0xd7a040c037045e 0xbe04087f9005e)) (q (w 0x1c600e80711091 0x12423a80530dc5 0x183c10080e910ca 0x9a409985cd134e) (w 0xa340d9822d04d6 0x2ef40c2824b0bea 0x1c14055865d141e 0x166c28388790b86)))) (q (q (q (w 0x11c017802d003a 0x37c4421401d8ff2 0x1fe4023804f00e2 0x1a200ec02f003a) (w 0xcb2017c80506d6 0x13e2e187050cba 0x205200ec53b0039 0x72029c7890a9e)) (q (w 0x158c17b401d8a82 0x1c6333864d0bea 0x20344dd80670d69 0x24012801d0012) (w 0x240124037806e 0x2192033c009101e 0x54406408181ee 0x191412e80548107))) (q (q (w 0x216033826700ab 0x2440780090055 0xb4042801d0966 0x2403d802e810b) (w 0x21402d8046805f 0x2644013c047004e 0x6940fa88b4810b 0xa4c00a8750810f)) (q (w 0x12cc01b80548113 0x14f4016801d04ce 0x8241ff4037804e 0x358202ac0090fd2) (w 0xffc146808b8522 0xdd43fa8163010e 0x1e143f887f70fd2 0x269c12586330012))))) (q (q (q (q (w 0x1c2046c01d0b9a 0x20c00a88730112 0xb42cd8085011a 0x7401b80090496) (w 0xbc0298224802b 0x99c0048807102a 0x7401b80150966 0xdc02d402f80aa)) (q (w 0x1e7c2a74037805e 0x8b4134824080a7 0x14c0d586930266 0x214259807b044a) (w 0x1c14055801504ce 0x197401b8a0f051a 0xbc02a801d0b86 0x80403b82ba802b))) (q (q (w 0x58c420879312d2 0x18cc00a848d009e 0x7e40fa802d0496 0x283c1468085177a) (w 0x742e1865d006e 0x9c29e802f00aa 0x2e5c6018260802b 0x9e2918e1c803b)) (q (w 0x1f4401d802b0061 0x11a015c0150012 0x24033802b0016 0xc2016c53d0057) (w 0x24005803b004a 0x2644015400b802a 0x14ec4dd855a802b 0x12041d8856907fa)))) (q (q (q (w 0x1a9c31585a10506 0xd044b383a90626 0x3a406d836b07c6 0x1adc05980b701aa) (w 0xd7c182802905de 0x1fa4015824f0a96 0x1d0c03e88070f12 0x9600a800b0012)) (q (w 0x202c012821f04bd 0x24005807d0e86 0xe8a004c02d002a 0x83c5c5400b853a) (w 0x21cc6438638802b 0xae4004402590d6 0xae16a80088053 0x21da016c2df0011))) (q (q (w 0xac0f7402f82ee 0xde16980088063 0x89c2718439004d 0x10f437e84e502be) (w 0x21e4040834b0cae 0x1c1435887e110ca 0x255c2e986c30b86 0xdc3ba88770b9a)) (q (w 0x9e4eb803108de 0x9c3f0802f101d 0x1d4a013c5c30cba 0x1bfc239839f11b6) (w 0x1f8443c80810eea 0x183c0d0802b006e 0xbe4eb846f0496 0xb34030824d12b1))))))))) (q (q (q (q (q (q (q (q (w 0xc62268009171a 0x882017c9d7005e 0x2406f88650096 0x11e16780088077) (w 0x22025c2d90011 0x3ec004404f85ae 0x156165800880a7 0x2202dc2c70011)) (q (w 0xa40da4061859a 0x1c6014823480cf 0x2203bc1b70011 0xb44004405f80be) (w 0x20e123800880f7 0x22042c2db0011 0x60c00440898592 0x23e4c38008811b))) (q (q (w 0x22048c2b10011 0x1940044093847e 0x2860148b2680cb 0x22051c02901e1) (w 0x298400440a78636 0x2ae65d80088153 0x22056c5030011 0x8c00440bb8692)) (q (w 0x1b603680088047 0x22006c00d0011 0x1c2400440bd831a 0x30e014843e8183) (w 0x22066c4910011 0xa40814007800e 0x33e014830c8013 0x21b2014c0290079)))) (q (q (q (w 0x8644f1403d93ae 0x118424382130b96 0x2bc401d40898112 0x12c18b8089044a) (w 0x1f8404086ff06b6 0x275c0d0824b0c1e 0x9e01e8077004e 0x8c432780a31659)) (q (w 0x14c055805708ce 0x183c024844b0212 0x1bfc1b2835b0496 0x1c6414886368077) (w 0x397c1058a0f15a2 0x20439585230076 0x214c407886510f2 0x1c1432e87e10f46))) (q (q (w 0x275c01e80270b86 0x1582013c1a1005e 0x2fc04c809b06f2 0x275c0138030805f) (w 0x15ac02a8564804f 0xf0472381c08063 0x32452f80d512b2 0x8943f0824b0c1e)) (q (w 0x275c259805f0062 0x18c0b04031804e 0xf601380068077 0x8943f0858700e5) (w 0x2b1c01d82768097 0x1f84326860f0192 0x14e111806b0077 0x14c01d81f30415))))) (q (q (q (q (w 0x10c03080910446 0x92c2e1865d044a 0xc401e804b0126 0x8c01389d70966) (w 0x32cc2ad40279322 0x21a2018c3790fce 0x1604039403b8d56 0x267a01ec02b101e)) (q (w 0xf401380370ef6 0xdc069880e806f 0x1f8201bc0730fc2 0x20443680090092) (w 0x275c42180e701d6 0x174c4c4824b0c1e 0x204004886c807b 0xbc00988430602))) (q (q (w 0x275c01e811f0242 0x174c4c4824b0c1e 0x72009c5cd12ae 0x19142668083000e) (w 0xdc4eb84b30026 0x1240044013804e 0x39c075808110da 0x92c30789d700d2)) (q (w 0x113a004c5d31312 0x8941e58ac7073e 0x210c381846d0012 0x1f8430786a310f2) (w 0x1752004c24b08a2 0x124249846d142a 0x1e8c429887910da 0x53401c842f092a)))) (q (q (q (w 0x89452f80c9158e 0x170c30786b1000e 0x244eb87e10496 0x8c4c880270026) (w 0x47426380ae8013 0xc04431883101de 0x264c880088027 0x2ec0278085062d)) (q (w 0x264fe8008803b 0x532011c1a106b2 0x268c1128abb1156 0x3040028061014a) (w 0x9e0118061049a 0x16cc0cd850105b9 0x8f201bc08f0c62 0x7ec1e585731b92))) (q (q (w 0xdc22886971086 0x29415989a3044a 0xadc0028223049a 0x9c03d80c100c2) (w 0xa409040058046 0x141c03e802385c6 0x89c14682708053 0xa63d18028806f)) (q (w 0x21b4043808b07fd 0xdc01480398102 0x17cc48586c30bde 0x203c12785d30b9a) (w 0x214c3f088650722 0x166c00280090f46 0x9e29d8005804e 0x174113857903a9)))))) (q (q (q (q (q (w 0x5c022802f018a 0x1d740b184ef0c72 0x1f443c48807101a 0x174c361880b1026) (w 0xb8a01ec5cd12ae 0x1c7c0f28043972a 0x1260048d0702c6 0x172025c07d0dad)) (q (w 0x3140fc810b097a 0xb8c34f8023005e 0xdc4ab84510be6 0x13e09885cd0bde) (w 0x12c02781e316bd 0x1741d281ec8097 0x9d41188b8b018a 0xa54468871f02fe))) (q (q (w 0x212c43488631a06 0x12401b804b0f36 0x17bc2e9890b00ea 0x31ba01bc0090b9a) (w 0x1bfc1c08b5f0016 0x170c32e85bb0e56 0x1260f086e68017 0x15e431e80cf0ab9)) (q (w 0x13e02e8001070e 0xb8c017801b064a 0x255c2e1865d03c6 0x1f7c0d687810b9a) (w 0x12426984ef09ae 0x1b0c1bc824b0fb2 0x2c5af87dd0ba6 0x1f741bc87e50fbe)))) (q (q (q (w 0xf400480370f02 0x1401585bb004e 0xf6c364400b8012 0x5fc02281ad1aee) (w 0x1d44bd8bfd002e 0x201c40689bb02c6 0x16ec40587d10f12 0x12a01bc5d30d86)) (q (w 0xf243a7404582c6 0x1a42022c0450093 0x1bfc0b2838104f6 0x174c48581ed0e56) (w 0x35dc19484d480a7 0x7d402981e10c72 0x2d7c04b848f03f2 0x1f7c1af836f00fa))) (q (q (w 0x1143c087dd06f2 0x174c361859b0b76 0x2c2cd853b006e 0x2e00280090056) (w 0x11442f984dd0045 0x9c2011c5d31216 0x50a01bc227051e 0x3834093815f097a)) (q (w 0x3140d681a50956 0x137436b8023005e 0x174c361890b05c6 0x17bc0b1803712ae) (w 0x116004807d0b9a 0x61c0d681bb0dc5 0x1a7c36b802f018a 0x134c2e6895705c6))))) (q (q (q (q (w 0x1562e986c302c6 0x1eac01d887100fa 0xf4a022c009008a 0x1b243668689063e) (w 0x96c1f8834309e2 0x9b41378a010a3a 0x15d42e186fb02b6 0x61c28e4057818a)) (q (w 0x7ac0f6805d052e 0xbc0628057006e 0x17cc1718ac70242 0x242c2e186fb08a2) (w 0x17344ab85ef0ba6 0x15d4431884b0f36 0x114434886b00fa 0xe242b440378012))) (q (q (w 0x18e2022ca3b0aae 0x123c02281650036 0x11442f982e30242 0x174c36183d70e0a) (w 0x1f4022c5c30df6 0xde43f28cb30fbe 0x1f643ee80310fce 0x17344ab80370f02)) (q (w 0x9e0058009004e 0x24283807d0045 0x15e00480498092 0x137401184ab00a9) (w 0x166c03e85d31216 0x10c02ac0090047 0x9c02b800900fa 0x31bc03d87d080af)))) (q (q (q (w 0xe2c2be855d0142 0x170c32e87d90392 0x431e85cd12ae 0xe1202fc78102ca) (w 0x6c19e81870376 0x18631c810b03d6 0x5142db8ae50fa1 0x18402f8b8f1b3e)) (q (w 0xb8c090802f091e 0x1bc3f387810b36 0x174c48584510be6 0xde43ee85cd12ae) (w 0x15c29d807d0fbe 0x14004800b004e 0x11442f98028800b 0x2e3f0800910ca))) (q (q (w 0x1e8c4298039101d 0x9440b181ef0b36 0x21942e986c31216 0x2400587e1008e) (w 0x271c2e9400b800a 0x2e29d800a804f 0x13d2014c0bf01a1 0xb8c0d281ad02b6)) (q (w 0x174c485802703d6 0x79401483a48073 0xa64058b8b0086 0x1e6c128807d0071) (w 0x11c01440399096 0x1e6c42588630072 0x17342f7800504a2 0xda014c0090016))))))) (q (q (q (q (q (q (w 0x24014800b0046 0x154025803c8047 0x58c01185bb008e 0x2400580050052) (w 0x694017838a8047 0x9c0f582e3035a 0x17344ab85d31216 0x1f440fa838a804f)) (q (w 0x9442cd804700c2 0x112014c7d90f02 0xa43f280311966 0x484013802f091e) (w 0x9443f3807d05c6 0x174c48584510be6 0x1f643c085cd12ae 0xa63ef83790fba))) (q (q (w 0x1f64128807d004d 0x135a013c7df0fba 0x123c093838b0036 0x17cc1718121005e) (w 0x255c2e986c308a2 0x5c26b402f8b9a 0x2e2c01781e503c6 0x9c02387d103ea)) (q (w 0xde43ef80290b76 0x8c3c087d90fba 0x2400585d30d86 0x240a5800504a2) (w 0x2e03e8008800b 0x2c29e804d05c5 0x1200bc0050017 0x1600b87e10a7a)))) (q (q (q (w 0x2aec00bc36f0011 0x9e02e81ec8047 0x17fa014c28d04da 0x5cc006402f8856) (w 0x38c1b74031855e 0x29a01bc07d0496 0xd8c5e7832f14b2 0x2341dc8219038a)) (q (w 0x210c121821c8073 0x2d405b80d50072 0x1d4c171835f0166 0x12d442987a300fa) (w 0xe600480050a82 0xf635b850907fd 0xdc22882fb03ea 0x214c3d188790ea6))) (q (q (w 0x2400f8039101e 0x8741c34039800a 0x10e04b80eb0376 0xe601c86c70009) (w 0x11e52980f308fd 0x33201cc0390799 0x12bc0048955021a 0x143638039000a)) (q (w 0xa0c21287528097 0x7472f404d90a6 0x1342f6857d0ada 0x7d401887a310a6) (w 0x2400f880f03f2 0x21e435d843d0e16 0xc621e804c803b 0x742be871b1085))))) (q (q (q (q (w 0x1aec38580310bda 0x7d443c87a310a6 0x2400f880f03f2 0x7600f880f1a6e) (w 0x1aec30781d10245 0x1d4c14d85091716 0x2a40bc86af006a 0x7e400e828b001a)) (q (w 0x1e8c429800903ea 0x7600f880f10f2 0x1aec01884370b8d 0x1e8c004801d0dce) (w 0x7600f880f10f2 0x35437580350aa9 0xd7c358806d0be6 0x170c058845105de))) (q (q (w 0x1f43d188531066 0xc0c252403190f2 0xd7c3a986b7091e 0x20422882ef05c6) (w 0x1e8c4298009003a 0x11a00ec86d10f2 0x11445af86670d6e 0xc400e88770496)) (q (w 0x1e8c03e8879101e 0x1400f804b10a6 0x15ea00ec0390012 0x14f400e4031808a) (w 0x2bc1828050806b 0x40dd82230d16 0x1840ac81650512 0x255c0598097091e)))) (q (q (q (w 0xdbc1af82ef0c66 0x202c4dd824b0b9a 0x1f43c48807101a 0x1682000c59b003e) (w 0x35c1d4839d08f2 0x10c016877301b2 0x1d4443182ef016e 0xe62288685109e)) (q (w 0x18ac2d083b107c9 0x1dc406c80d70752 0x1d3c17780b7005a 0x14c0f08060805b) (w 0x137404b84ab091e 0xb2022c24b0c66 0x103401c80451096 0xd7c2dd859b04ce))) (q (q (w 0x92c31984dd06de 0x102016c07d0a76 0xbbc19280c70026 0x1a142f9883110c6) (w 0x25c22886a30d2e 0x1140ca882e8027 0xdbc2dd859b0026 0x13741af84510be6)) (q (w 0x4e03e824b0c66 0x4c4258045109d 0xdbc1af81f5005a 0x16ec29d859b006e) (w 0x14ec01a800100fa 0x4e0048005003a 0x1d3c016c03d08a1 0x7e40fa884b10d6)))))) (q (q (q (q (q (w 0x92c31984dd006e 0xb43a8403980fa 0x2dc061402d90e6 0x213c03c874b091e) (w 0x17344ab84bb0282 0x564030403d812e 0x12ac145848f001a 0x99c01e802d07fe)) (q (w 0xd7c1b780970b36 0x137401b81f903ea 0xe403e824b0c66 0x5b4013400d8a76) (w 0x9e0fc8b3f0c32 0x4c29d800d0001 0x740028009006a 0x7b4285855c8003))) (q (q (w 0x6c00c80711a22 0x3659f80270c76 0x32009c06703d9 0x17344ab84510d0a) (w 0x1f4125863309ba 0x27c04e896e801b 0x255c2f082e30196 0x26c12d40198b9a)) (q (w 0x15dc0ea401b8132 0x19413d8223048a 0xbbc37e80030022 0x204c403878907d2) (w 0x25c00f84510d6e 0xdbc1af848f01aa 0x205429d880d1376 0xc2013c01f0012)))) (q (q (q (w 0x15d429d880d1376 0x201c4058813004e 0x1400f807d0f12 0x401a8009003a) (w 0x15e42bb8014804f 0xb629d801c802b 0x21a437381f50089 0x1f41af836f10e2)) (q (w 0x5401b40398496 0x88c1e0807904b6 0x1bf4001806512b2 0x114435b800f05de) (w 0x1f426e85cd12ae 0xd7c06a824b0c66 0x25441f40378072 0x1b9c00a80330086))) (q (q (w 0x44032822300f2 0x3c17786fd0006 0x255c22886b704ce 0x1f426e836f0b9a) (w 0xd7c06a824b0c66 0xe0048039006e 0x18e40128329009d 0x7e4247805303c2)) (q (w 0x21cc37384ab03ea 0xe4001886b10be 0xdbc1af84dd012e 0x18cc333826700fa) (w 0x242e689570496 0x401a8005005a 0x14642414003804e 0x25bc1e9830907e6))))) (q (q (q (q (w 0x2cfc336863b00e2 0x1b9c0fa81f91716 0x199c529863309ba 0xe2c30e8012801f) (w 0x137437381f5167e 0x133c28b40118c66 0x1c44b7855d081e 0xfc31d800f03da)) (q (w 0x1b9c0088b3f01d6 0x18cc22885f30242 0x17344ab85c30df6 0x6c125866714a6) (w 0x2841ff400f8032 0x49c2be863f0aba 0x7d403081650716 0x21a401d86e7091e))) (q (q (w 0x17344ab885b10e2 0x92c319807d09ba 0x461b7835f012e 0x212c431800d0dcd) (w 0xdbc1af80970496 0x3c2558030801b 0x15d4125863309ba 0x123c0b280c2801f)) (q (w 0x12ec427807918fe 0x294c006800f097a 0x137404b80110aea 0x199c03e836f06be) (w 0x255c4d3824b0c66 0x9c001853b0b9a 0x99c0048001006a 0x2f2000c01d000a)))) (q (q (q (w 0x348c09080b301aa 0x2403e80010012 0x14ec00080068007 0x16400140058046) (w 0x5a002c0050007 0x1e3a187d10172 0xc4c2b280ad0cbd 0x7e401483fe801b)) (q (w 0x1d441258b5f0c66 0x2fc05c80c50e96 0x3e004807d06de 0x1cfc01082bd0fad) (w 0x1c0028001001e 0xac001c0030046 0x242a08048800b 0xc29d801f0fc2))) (q (q (w 0x14f400587e0800f 0x15aa005c003003e 0x3600f800d00b6 0x11b41b0802f1511) (w 0x2cc05c807f0eb2 0x1400f800d06de 0x1f400584b30002 0xc003846f0012)) (q (w 0x24001801f05fe 0x1e00f82bc800b 0x1f5c010821f0449 0x1cfc00f87dd000e) (w 0x2c00f800500fa 0x480010006 0x0 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2541071 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1210,(R u98 Z2145 98),Z3452⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),Z2354,Z3683⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1663 1) 34),Z2693,Z3866⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2989,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4095 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1231,(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨(R u1 Z426 1),Z1412,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3738⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1752 39),Z2761,Z3901⟩,⟨Z1023,(R u39 Z1965 39),(R Z3092 u59 59),Z4008⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4128,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,(R u48 Z2242 48),Z3561⟩,⟨(R u15 Z525 15),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u18 Z898 18),(R u34 Z1811 34),(R u127 (R u119 Z2843 119) 127),(R Z3924 u76 76)⟩,⟨Z1069,Z2064,(R (R Z3199 u30 30) u61 61),Z4027⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z626,(R u94 Z1538 94),(R u119 Z2627 119),Z3816⟩,⟨Z934,(R u39 Z1866 39),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z1130,Z2103,Z3318,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1214,(R u98 Z2157 98),Z3463⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),Z2364,Z3697⟩,⟨Z671,(R u34 Z1723 34),Z2710,Z3875⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2994,Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R u65 Z449 65),Z1424,Z2488,Z3745⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u39 Z1765 39),Z2781,Z3908⟩,⟨Z1037,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3111,Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1282,(R (R Z2275 u76 76) u112 112),Z3577⟩,⟨(R u15 Z531 15),(R u94 Z1481 94),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u119 Z2886 119),(R Z3930 u76 76)⟩,⟨Z1076,Z2074,(R u94 Z3221 94),Z4031⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4156,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1343,(R u48 Z2330 48),Z3620⟩,⟨(R u15 Z632 15),(R u94 Z1542 94),(R Z2644 u123 123),Z3835⟩,⟨Z938,Z1877,(R (R Z2959 u123 123) u125 125),Z3950⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2112 u97 97),Z3325,Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,Z1223,Z2179,Z3488⟩,⟨Z405,Z1399,(R Z2376 u112 112),Z3716⟩,⟨Z701,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3003,Z3996⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4119,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1251,(R u48 Z2229 48),Z3542⟩,⟨Z472,Z1433,Z2525,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,Z2793,Z3915⟩,⟨Z1044,(R u48 (R u39 Z2016 39) 48),(R (R Z3118 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1528 94),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z2911 u128 128),(R Z3935 u76 76)⟩,⟨(R u18 Z1089 18),Z2083,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4035⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4160,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1363 u31 31) u59 59),Z2335,Z3637⟩,⟨Z643,(R u94 Z1551 94),(R Z2670 u56 56),Z3841⟩,⟨Z951,Z1898,(R (R Z2964 u123 123) u125 125),Z3955⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),Z3335,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨(R u1 Z420 1),Z1404,(R Z2381 u112 112),Z3724⟩,⟨(R u94 Z717 94),(R u98 Z1742 98),(R u119 Z2738 119),Z3886⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3017,Z4003⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4123,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1260,(R u48 Z2235 48),Z3547⟩,⟨(R u15 Z518 15),Z1447,Z2541,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2804,(R Z3920 u76 76)⟩,⟨Z1052,Z2053,(R Z3123 u128 128),Z4020⟩⟩,⟨⟨⟨Z276,Z4148,Z276,Z276⟩,(R u18 Z1303 18),Z2309,Z3596⟩,⟨(R u15 Z620 15),(R u94 Z1533 94),(R u119 Z2621 119),Z3808⟩,⟨Z917,Z1850,Z2932,(R Z3939 u76 76)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2091,(R u63 (R u48 Z3270 48) 63),Z4042⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4164 u56 56),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1370,(R u48 Z2342 48),Z3665⟩,⟨Z653,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2682,Z3854⟩,⟨Z963,(R (R Z1904 u97 97) u103 103),Z2969,Z3959⟩,⟨Z1187,(R u34 Z2131 34),Z3422,(R Z4061 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1211,(R u98 Z2148 98),Z3456⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),Z2361,Z3684⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1666 1) 34),Z2696,Z3868⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),Z2990,Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3517⟩,⟨(R u65 Z443 65),Z1413,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3739⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1754,Z2762,Z3902⟩,⟨Z1025,(R u39 Z1971 39),(R Z3093 u59 59),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4129 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1274,Z2252,Z3572⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R u127 (R u119 Z2847 119) 127),(R Z3925 u76 76)⟩,⟨Z1070,Z2065,(R (R Z3200 u30 30) u61 61),Z4028⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,(R u82 Z1329 82),(R Z2327 u125 125),Z3617⟩,⟨Z628,(R u94 Z1539 94),(R u119 Z2632 119),Z3817⟩,⟨Z935,(R u39 Z1867 39),Z2947,Z3945⟩,⟨Z1132,Z2106,Z3319,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4073,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1215,(R u98 Z2160 98),Z3464⟩,⟨Z401,Z1394,Z2365,Z3703⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1726 34),Z2719,Z3879⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),Z2995,Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1245,Z2223,Z3538⟩,⟨(R u65 Z450 65),Z1425,Z2499,Z3747⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1770,Z2782,Z3912⟩,⟨Z1038,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3112,Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1283,Z2276,Z3578⟩,⟨Z536,Z1490,Z2594,Z3794⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u119 Z2888 119),(R Z3932 u76 76)⟩,⟨(R u18 Z1077 18),Z2076,(R u94 Z3222 94),Z4032⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4157,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1344,(R u48 Z2331 48),Z3632⟩,⟨(R u15 Z633 15),(R u94 Z1545 94),Z2647,Z3837⟩,⟨Z940,Z1886,(R (R Z2960 u123 123) u125 125),Z3951⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2114 u97 97),Z3327,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3489⟩,⟨Z406,Z1400,(R Z2377 u112 112),Z3719⟩,⟨(R u94 Z707 94),(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3004,Z3997⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4120 u56 56),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1254,(R u48 Z2230 48),Z3543⟩,⟨Z512,Z1438,(R Z2537 u97 97),Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u97 97) u103 103),Z2794,Z3916⟩,⟨Z1046,(R u48 (R u39 Z2020 39) 48),(R (R Z3119 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4145 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1529 94),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2912,(R (R Z3936 u56 56) u76 76)⟩,⟨(R u18 Z1095 18),Z2086,(R u63 Z3265 63),Z4036⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4161,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R (R Z1364 u31 31) u59 59),Z2337,Z3639⟩,⟨Z650,(R u94 Z1552 94),(R Z2673 u56 56),Z3847⟩,⟨Z952,(R (R Z1899 u97 97) u103 103),Z2965,Z3956⟩,⟨Z1182,(R u34 Z2122 34),Z3337,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1228,Z2200,Z3496⟩,⟨(R u1 Z421 1),Z1406,(R u48 Z2446 48),Z3733⟩,⟨(R u15 Z735 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2739 119),(R Z3895 u76 76)⟩,⟨(R u82 Z1011 82),Z1955,Z3071,Z4005⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,(R u48 Z2236 48),Z3553⟩,⟨(R u15 Z519 15),Z1464,(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R u127 (R u119 Z2834 119) 127),(R Z3921 u76 76)⟩,⟨Z1059,Z2056,Z3177,Z4023⟩⟩,⟨⟨⟨Z277,Z4149,Z277,Z277⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R u15 Z621 15),(R u94 Z1534 94),Z2623,Z3809⟩,⟨Z922,Z1852,(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2093,(R u63 Z3271 63),Z4043⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4165,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1375,(R u48 Z2343 48),Z3670⟩,⟨Z654,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2690,Z3858⟩,⟨Z964,Z1905,Z2971,Z3960⟩,⟨Z1190,(R u34 Z2132 34),Z3424,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1212,(R u98 Z2151 98),Z3460⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1391 u123 123),Z2362,Z3686⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1668 1) 34),Z2697,Z3873⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2991,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1236,(R Z2220 u123 123),Z3521⟩,⟨(R u65 Z446 65),Z1418,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3741⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1763 39),(R Z2776 u56 56),Z3903⟩,⟨Z1027,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3094 u59 59),(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,Z2257,Z3574⟩,⟨(R u15 Z529 15),(R u94 Z1478 94),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R u127 (R u119 Z2850 119) 127),(R Z3926 u76 76)⟩,⟨Z1072,Z2067,(R (R Z3201 u30 30) u61 61),Z4029⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4154 u56 56),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u94 (R u82 Z1332 82) 94),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u15 Z630 15),(R u94 Z1540 94),(R u119 Z2633 119),Z3823⟩,⟨Z936,(R u39 Z1868 39),Z2948,Z3946⟩,⟨Z1135,Z2109,Z3321,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,Z2170,Z3465⟩,⟨Z402,Z1395,Z2374,Z3704⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2997,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u48 Z2224 48),Z3539⟩,⟨(R u65 Z452 65),Z1427,Z2511,Z3749⟩,⟨Z830,Z1780,Z2787,Z3913⟩,⟨Z1039,Z2011,Z3113,Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1285,Z2283,Z3579⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2597,Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u119 Z2891 119),(R Z3933 u76 76)⟩,⟨(R u18 Z1083 18),Z2077,(R u94 Z3223 94),Z4033⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4158 u56 56),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1349,(R u48 Z2332 48),Z3633⟩,⟨(R u15 Z634 15),(R u94 Z1546 94),Z2655,Z3839⟩,⟨Z941,Z1887,(R (R Z2961 u123 123) u125 125),Z3953⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2115 u97 97),Z3328,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1225,(R (R Z2193 u47 47) u59 59),Z3491⟩,⟨(R u1 Z408 1),Z1401,(R Z2378 u112 112),Z3721⟩,⟨(R u94 Z711 94),(R u98 Z1739 98),(R u119 Z2727 119),Z3884⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z3015,Z3998⟩⟩,⟨⟨⟨Z194,Z4121,Z194,Z194⟩,Z1256,Z2232,Z3545⟩,⟨(R u15 Z513 15),(R Z1441 u76 76),(R Z2538 u97 97),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u97 97) u103 103),Z2795,Z3917⟩,⟨Z1048,(R u48 Z2026 48),(R (R Z3120 u123 123) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4146 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3594⟩,⟨Z618,(R u94 Z1530 94),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2920,(R Z3937 u76 76)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2088,(R u63 (R u48 Z3267 48) 63),Z4039⟩⟩,⟨⟨⟨(R u39 Z316 39),(R Z4162 u56 56),(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1366 u31 31) u59 59),Z2339,Z3641⟩,⟨Z651,Z1606,Z2678,Z3848⟩,⟨Z960,(R (R Z1900 u97 97) u103 103),Z2966,(R Z3957 u56 56)⟩,⟨Z1184,(R u34 Z2125 34),Z3339,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1229,Z2205,Z3498⟩,⟨(R u1 Z423 1),Z1407,(R u48 Z2449 48),Z3735⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1746,(R Z2751 u125 125),Z3896⟩,⟨(R u82 Z1012 82),(R u39 Z1959 39),Z3086,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4126,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,(R u48 Z2240 48),Z3559⟩,⟨Z522,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u127 (R u119 Z2837 119) 127),(R Z3922 u76 76)⟩,⟨Z1063,(R (R Z2058 u103 103) u112 112),Z3194,Z4024⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R u94 (R u82 Z1319 82) 94),(R Z2324 u111 111),Z3614⟩,⟨(R u15 Z622 15),(R u94 Z1535 94),Z2624,Z3810⟩,⟨Z924,(R u39 Z1854 39),(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1121 82),Z2096,(R u63 (R u48 Z3274 48) 63),Z4044⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z4166,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1381,(R u48 Z2344 48),Z3680⟩,⟨Z663,(R (R Z1631 u16 16) u31 31),Z2691,Z3860⟩,⟨Z966,(R u34 Z1906 34),Z2972,Z3981⟩,⟨(R Z1205 u56 56),(R u34 Z2134 34),Z3445,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1213,(R u98 Z2154 98),Z3462⟩,⟨Z353,(R (R Z1392 u95 95) u123 123),Z2363,Z3688⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1669 1) 34),Z2700,Z3874⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z2992,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1239,(R (R Z2221 u111 111) u123 123),Z3524⟩,⟨(R u65 Z447 65),Z1421,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3742⟩,⟨Z817,(R u39 Z1764 39),(R Z2779 u56 56),Z3907⟩,⟨Z1032,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3096 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,(R (R Z2271 u76 76) u112 112),Z3575⟩,⟨(R u15 Z530 15),(R u94 Z1479 94),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R u119 (R Z2855 u103 103) 119),(R Z3929 u76 76)⟩,⟨Z1074,Z2070,Z3220,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4155,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1341,Z2329,Z3619⟩,⟨(R u15 Z631 15),(R u94 Z1541 94),(R u119 Z2639 119),Z3830⟩,⟨Z937,Z1872,Z2958,Z3947⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2111 u97 97),Z3323,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4075 u56 56),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1222,Z2174,Z3467⟩,⟨Z403,Z1398,Z2375,Z3706⟩,⟨(R u94 Z700 94),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z2998,Z3995⟩⟩,⟨⟨⟨Z186,Z4118,Z186,Z186⟩,Z1248,(R u48 Z2228 48),Z3540⟩,⟨Z460,Z1429,Z2513,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2788,(R Z3914 u56 56)⟩,⟨Z1043,(R u48 (R u39 Z2013 39) 48),Z3117,Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨Z558,(R u94 Z1527 94),Z2598,Z3800⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R u119 Z2892 119),(R Z3934 u76 76)⟩,⟨(R u18 Z1088 18),Z2080,(R (R Z3224 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4159,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1355,(R u48 Z2333 48),Z3635⟩,⟨Z637,(R u94 Z1547 94),Z2656,Z3840⟩,⟨Z948,Z1888,(R Z2962 u123 123),Z3954⟩,⟨(R u119 Z1168 119),Z2117,Z3333,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4081,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1226,(R (R Z2195 u47 47) u59 59),Z3493⟩,⟨(R u1 Z417 1),Z1403,(R Z2379 u112 112),Z3722⟩,⟨(R u94 Z713 94),(R u98 Z1740 98),(R u119 Z2729 119),Z3885⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3016,Z4002⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4122,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1259,Z2233,Z3546⟩,⟨(R u15 Z517 15),(R Z1446 u76 76),(R Z2539 u97 97),Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2802,(R Z3918 u76 76)⟩,⟨Z1051,(R u48 Z2029 48),(R (R Z3122 u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨Z244,Z4147,Z244,Z244⟩,(R u18 Z1302 18),Z2307,Z3595⟩,⟨(R u15 Z619 15),(R u94 Z1532 94),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2922,(R Z3938 u76 76)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2089,(R u63 Z3268 63),Z4040⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4163 u56 56),(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2341 48),Z3644⟩,⟨Z652,(R (R Z1628 u30 30) u31 31),Z2681,Z3849⟩,⟨Z961,(R (R Z1901 u97 97) u103 103),Z2968,Z3958⟩,⟨Z1185,(R u34 Z2128 34),Z3341,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1230,Z2211,Z3500⟩,⟨(R u1 Z424 1),Z1411,(R u48 (R Z2456 u47 47) 48),Z3737⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1751 39),Z2753,Z3900⟩,⟨Z1021,(R u39 Z1962 39),Z3087,Z4007⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,(R u48 Z2241 48),Z3560⟩,⟨(R u15 Z524 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),(R u127 (R u119 Z2841 119) 127),(R Z3923 u76 76)⟩,⟨Z1064,(R (R Z2059 u103 103) u112 112),(R Z3198 u61 61),Z4026⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z625,(R u94 Z1536 94),(R u119 Z2626 119),Z3813⟩,⟨Z926,(R u39 Z1855 39),(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨Z1129,Z2102,Z3317,Z4045⟩⟩,⟨⟨⟨Z329,Z4167,Z329,Z329⟩,(R Z1388 u95 95),(R u48 Z2345 48),Z3682⟩,⟨Z664,(R (R Z1657 u95 95) u128 128),Z2692,Z3861⟩,⟨Z970,(R u34 Z1910 34),Z2981,Z3982⟩,⟨(R Z1208 u56 56),(R u34 Z2137 34),Z3451,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
