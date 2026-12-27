import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1466419) (lf 5973286937) (lf 3391835)) (node (lf 10537345173) (lf 1414162721943142426) (lf 133056343867619) (lf 113259361976336)) (node (lf 52229017165847) (lf 14564270217) (lf 1666395641519816754) (lf 119858445107246)) (node (lf 15637881001) (lf 14027448465) (lf 3260709) (lf 15637881001))) (node (node (lf 5033517067) (lf 16308953267) (lf 50033349713947) (lf 3506535)) (node (lf 118209782161559) (lf 21475295264) (lf 1612345848116068390) (lf 119856968712216)) (node (lf 2214830097) (lf 119860593524939) (lf 958549) (lf 12482797626)) (node (lf 128655344107691) (lf 16309199059) (lf 3277107) (lf 128655344107691))) (node (node (lf 81605370723237347941498886) (lf 1499191) (lf 6241820701) (lf 3424627)) (node (lf 7969822186296669536392) (lf 1630279) (lf 1925227) (lf 15369207836)) (node (lf 1482925) (lf 15906513101) (lf 25502318684) (lf 117661569302606)) (node (lf 26941189349415) (lf 14832836821) (lf 3440961) (lf 26941189349415))) (node (node (lf 6493974569610265067656) (lf 3825655833) (lf 6375989279) (lf 3441021)) (node (lf 1286173) (lf 126458200129735) (lf 893005) (lf 16241279006)) (node (lf 127005875314855) (lf 114912858300615) (lf 3547567) (lf 128657491050586)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3359055) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 14564384969) (lf 3244381)) (node (lf 117108525703317) (lf 103366643826842) (lf 860261) (lf 126453501706256)) (node (lf 10551960966121102983182) (lf 50033081294923) (lf 133605898215603) (lf 128654538260526)) (node (lf 58827831877675) (lf 1728595) (lf 3211559) (lf 58827831877675))) (node (node (lf 112161729937549) (lf 7852171315) (lf 12765570287405265141786) (lf 3441003)) (node (lf 48930482233365) (lf 614467) (lf 127558852821158) (lf 128653061865496)) (node (lf 10805813401) (lf 1679437) (lf 134705476960436) (lf 12483076154)) (node (lf 7315267629) (lf 16309248211) (lf 3408183) (lf 7315267629))) (node (node (lf 13825851535) (lf 1396146674501730326) (lf 14832853197) (lf 3375481)) (node (lf 32437673631771) (lf 56630687948871) (lf 1630362445917470762) (lf 286750)) (node (lf 1368103) (lf 15906480269) (lf 3187075) (lf 126457662455886)) (node (lf 1360113478899417126) (lf 16443416725) (lf 3178821) (lf 1360113478899417126))) (node (node (lf 7674638256168252833928) (lf 466997) (lf 1810593) (lf 3383707)) (node (lf 121506572181645) (lf 5973286983) (lf 130307430383788) (lf 13825064995)) (node (lf 126456052383911) (lf 114363102478478) (lf 3359007) (lf 15704342629)) (node (lf 3288719401) (lf 119311441748167) (lf 3244369) (lf 3288719401)))) (node (node (node (lf 110511187435657) (lf 102816619602099) (lf 14564270233) (lf 3162467)) (node (lf 47832447000599) (lf 103916399665309) (lf 1908965) (lf 10200793112)) (node (lf 18144022470681) (lf 58829979607051) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3309867) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 12685058227) (lf 120960977617098) (lf 3375473)) (node (lf 119307280507017) (lf 11953940565911115726914) (lf 127008761233574) (lf 95667980976156)) (node (lf 352291) (lf 6241787981) (lf 7047159865) (lf 133053390143546)) (node (lf 15906218155) (lf 6241820755) (lf 3359035) (lf 15906218155))) (node (node (lf 79724190736521) (lf 828762948696850582) (lf 14832803997) (lf 3473785)) (node (lf 32437673615371) (lf 98530627489893313900199942) (lf 130307900137643) (lf 548894)) (node (lf 30239724199943) (lf 52232238784587) (lf 3285391) (lf 14362124374)) (node (lf 97318524510375) (lf 48934106587207) (lf 3293509) (lf 97318524510375))) (node (node (lf 1728661) (lf 101717107974297) (lf 120960776274080) (lf 3506559)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 7047094321) (lf 15435874339)) (node (lf 11879653543) (lf 5436465229) (lf 3522847) (lf 128658296356966)) (node (lf 401453) (lf 118761685926038) (lf 3342675) (lf 401453)))) (node (node (node (lf 2885804043) (lf 133603213615283) (lf 52233044189259) (lf 3359079)) (node (lf 47832446984199) (lf 103916332482716) (lf 57731273482311) (lf 102264782405656)) (node (lf 2214846489) (lf 120410416455883) (lf 958579) (lf 15369420854)) (node (lf 129205167038635) (lf 133605092925651) (lf 3440943) (lf 129205167038635))) (node (node (lf 43432789794827) (lf 16443187381) (lf 1810525) (lf 3482023)) (node (lf 119309428007049) (lf 1745101) (lf 860233) (lf 113260167282716)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 206715166064696) (lf 1876035)) (node (lf 12684992653) (lf 14564368595) (lf 3522875) (lf 12684992653))) (node (node (lf 114908697059465) (lf 100617260679318) (lf 6376087631) (lf 3219847)) (node (lf 14698127515) (lf 127008023060679) (lf 129758144315562) (lf 827422)) (node (lf 88858040197222780681601030) (lf 12322785372643846045710) (lf 3416479) (lf 133055269191766)) (node (lf 96768768688294) (lf 48934106488855) (lf 3342663) (lf 96768768688294))) (node (node (lf 1466523) (lf 1531963) (lf 106994141352965631956762658) (lf 9663922192)) (node (lf 18144022454295) (lf 14564335817) (lf 202317119488048) (lf 102266258800686)) (node (lf 12416589993) (lf 14027448525) (lf 3326241) (lf 12416589993)) (node (lf 97318524526737) (lf 5973401685) (lf 3490135) (lf 97318524526737))))) (node (node (node (node (lf 1543626759) (lf 32439284441139) (lf 12691760790363645214744) (lf 3440987)) (node (lf 12147957909) (lf 103916399648939) (lf 133056612303075) (lf 117657408552976)) (node (lf 52229017165839) (lf 15638012041) (lf 1666395641519685682) (lf 11677769774)) (node (lf 15637749897) (lf 14027432081) (lf 3309861) (lf 15637749897))) (node (node (lf 95118293082253) (lf 16308986035) (lf 12765570287955625001034) (lf 3539303)) (node (lf 14429905047) (lf 21475229728) (lf 1612345298024710182) (lf 10201374744)) (node (lf 2214797329) (lf 128656686547147) (lf 958517) (lf 113262180548666)) (node (lf 1417261) (lf 133605361377491) (lf 3309875) (lf 1417261))) (node (node (lf 113811198713999) (lf 31339772796951) (lf 6241755165) (lf 3506547)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 59930565173323) (lf 126454307012636)) (node (lf 1876141) (lf 14027432077) (lf 25502253148) (lf 119860592590926)) (node (lf 26941189349391) (lf 16443449557) (lf 3473729) (lf 26941189349391))) (node (node (lf 7674566190327676371080) (lf 466999) (lf 14832836817) (lf 3473789)) (node (lf 103914386186389) (lf 126458200178887) (lf 892973) (lf 11677319203)) (node (lf 127005875364007) (lf 114912858267791) (lf 3383707) (lf 133055537627226)) (node (lf 3288719405) (lf 12617996333166656897046) (lf 3440975) (lf 3288719405)))) (node (node (node (lf 4764917767) (lf 11289668611578937106466) (lf 14564384921) (lf 3342685)) (node (lf 1237015) (lf 103366643761306) (lf 893029) (lf 128652524994576)) (node (lf 10551960966121102950414) (lf 58829979623499) (lf 134156727894226) (lf 133052584837166)) (node (lf 58827831894059) (lf 50033618231379) (lf 3326247) (lf 58827831894059))) (node (node (lf 112161730035853) (lf 7852204085) (lf 121510733439179) (lf 3457387)) (node (lf 48932092911641) (lf 680003) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 10805813393) (lf 5436448843) (lf 7852597337) (lf 15369453626)) (node (lf 11879686315) (lf 1089990970954121427) (lf 3424567) (lf 11879686315))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 14832853149) (lf 3408249)) (node (lf 50029859676187) (lf 47834057990151) (lf 1630362445917274154) (lf 11677319198)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 3195139) (lf 128656685744206)) (node (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3195205) (lf 1360113478899417102))) (node (node (lf 1237141) (lf 466985) (lf 1777873) (lf 3408255)) (node (lf 121508719730829) (lf 7047028807) (lf 7315726417) (lf 14362001443)) (node (lf 1384489) (lf 114363102445710) (lf 3408159) (lf 15705350250)) (node (lf 3288719377) (lf 119311441748119) (lf 3293521) (lf 3288719377)))) (node (node (node (lf 109962438246537) (lf 12282405043) (lf 977398781112287384) (lf 3260771)) (node (lf 30238650327047) (lf 103916399599773) (lf 1941733) (lf 10200834072)) (node (lf 18144022470673) (lf 99739700883462732043010058) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 90068884532266470469812234) (lf 12470404365078758056002) (lf 3326251) (lf 90068884532266470469812234))) (node (node (lf 43432789811215) (lf 16443154611) (lf 120960977617050) (lf 3408241)) (node (lf 101715094446217) (lf 1679561) (lf 1908841) (lf 100066027552796)) (node (lf 417827) (lf 7315529805) (lf 206715971502168) (lf 13825065027)) (node (lf 12685025453) (lf 6241853525) (lf 3391803) (lf 12685025453))) (node (node (lf 97316511015053) (lf 101167352135846) (lf 14832738461) (lf 3506553)) (node (lf 50029859659787) (lf 98531217785703672605851654) (lf 129207851638955) (lf 13825064990)) (node (lf 56628540203047) (lf 52232238784583) (lf 3293443) (lf 15369683030)) (node (lf 97318524510351) (lf 48934106587159) (lf 3342661) (lf 97318524510351))) (node (node (lf 1269911) (lf 101717107875993) (lf 1859683) (lf 3539327)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 202317388120144) (lf 15704342563)) (node (lf 12416524455) (lf 5436465225) (lf 3178785) (lf 133056342933606)) (node (lf 3288670225) (lf 118761685827734) (lf 3359063) (lf 3288670225)))) (node (node (node (lf 5033287691) (lf 16308936883) (lf 51133398278219) (lf 3408231)) (node (lf 10256777044238889312262) (lf 103915929829532) (lf 57731273252903) (lf 10201096216)) (node (lf 2214846481) (lf 129206509478091) (lf 7852679253) (lf 126456051843126)) (node (lf 129205167055019) (lf 14430150867) (lf 3457327) (lf 129205167055019))) (node (node (lf 25840603750407) (lf 16443220149) (lf 6241869909) (lf 3539313)) (node (lf 6789122479188201341064) (lf 1876173) (lf 860201) (lf 117658213859356)) (node (lf 1417385) (lf 15906480331) (lf 7852630109) (lf 15435874371)) (node (lf 15906349229) (lf 14832804051) (lf 3350935) (lf 15906349229))) (node (node (lf 114909770817679) (lf 1515577) (lf 6376087583) (lf 3375485)) (node (lf 120409073885339) (lf 127008023109831) (lf 129207784521898) (lf 1875998)) (node (lf 88859811084653856798556166) (lf 12322848423588720623630) (lf 3449251) (lf 14630559834)) (node (lf 96768768688270) (lf 52232641470535) (lf 3162443) (lf 96768768688270))) (node (node (lf 1728667) (lf 172627285393450) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 18144022454287) (lf 15638077641) (lf 1990771) (lf 11677491246)) (node (lf 11879653513) (lf 114912858316945) (lf 3178789) (lf 11879653513)) (node (lf 97318524493969) (lf 5973401673) (lf 3539287) (lf 97318524493969))))) (node (node (node (node (lf 2617368583) (lf 63225610018867) (lf 14564384981) (lf 3473755)) (node (lf 14295474325) (lf 103916399583387) (lf 1876069) (lf 119856431841296)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 15369355310)) (node (lf 1400875) (lf 14027399313) (lf 3326245) (lf 1400875))) (node (node (lf 112710479126669) (lf 1482805) (lf 12765570287955625000986) (lf 3359083)) (node (lf 1253401) (lf 175925618933792) (lf 127008828350631) (lf 15369175064)) (node (lf 10625473221738958618640) (lf 128657491853515) (lf 134706483601589) (lf 117660227125306)) (node (lf 3288703019) (lf 14698602707) (lf 3522869) (lf 3288703019))) (node (node (lf 11678122127) (lf 1396146674501828646) (lf 12839352759550854397980) (lf 3539315)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 58830516477995) (lf 128653330300956)) (node (lf 1876149) (lf 15906611405) (lf 3129438) (lf 13825253454)) (node (lf 26941189316623) (lf 16443482325) (lf 3522881) (lf 26941189316623))) (node (node (lf 7674638256168252850316) (lf 3825655849) (lf 1810649) (lf 3539325)) (node (lf 121506572230797) (lf 1646665) (lf 130307900154029) (lf 12214255651)) (node (lf 100067236446375) (lf 113813078204559) (lf 3244303) (lf 15435874405)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3457359) (lf 3288719405)))) (node (node (node (lf 4765048839) (lf 11289920813158069854242) (lf 119311441666201) (lf 3318163)) (node (lf 30238650343447) (lf 846779546229620890) (lf 958565) (lf 133050571571216)) (node (lf 10551960965571011592206) (lf 58829979639883) (lf 134156727894194) (lf 102266795671606)) (node (lf 58827831861259) (lf 63227757764691) (lf 3162411) (lf 58827831861259))) (node (node (lf 1171471) (lf 11363716797751741530132) (lf 121510733373595) (lf 3539307)) (node (lf 101715094462613) (lf 811075) (lf 1044962122311188646) (lf 10469228572)) (node (lf 10805780625) (lf 6241755211) (lf 7852597305) (lf 126456320278586)) (node (lf 12684992683) (lf 1744981) (lf 3473719) (lf 12684992683))) (node (node (lf 44532435656719) (lf 101717107957927) (lf 121510733455517) (lf 3424633)) (node (lf 50029725442059) (lf 56630151012359) (lf 1630361895557480490) (lf 12214255646)) (node (lf 56628003282983) (lf 1695823) (lf 3227907) (lf 133054732320846)) (node (lf 1360113478899384334) (lf 1761367) (lf 3227973) (lf 1360113478899384334))) (node (node (lf 1269909) (lf 466969) (lf 1777825) (lf 3441023)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 7315726385) (lf 14630469667)) (node (lf 3825606697) (lf 113813011087502) (lf 3473695) (lf 16241279077)) (node (lf 401455) (lf 118211661586583) (lf 3162451) (lf 401455)))) (node (node (node (lf 109962438312073) (lf 133602945179827) (lf 1794139) (lf 3309923)) (node (lf 47830836371463) (lf 103916332548268) (lf 2007269) (lf 95667712540696)) (node (lf 2214846493) (lf 99740291179273090748661770) (lf 133605831098546) (lf 119858981978166)) (node (lf 102816082665643) (lf 12470512453668838203458) (lf 3359023) (lf 102816082665643))) (node (node (lf 43433863553039) (lf 12685090997) (lf 120960977551514) (lf 3441009)) (node (lf 119307280490633) (lf 1745097) (lf 860263) (lf 102265050841116)) (node (lf 811043) (lf 7315628109) (lf 206715971502136) (lf 14362001475)) (node (lf 11879686285) (lf 7852466261) (lf 3440955) (lf 11879686285))) (node (node (lf 114908697059469) (lf 101167352135830) (lf 995415378645057692) (lf 3539321)) (node (lf 50031738740763) (lf 118211393167559) (lf 129758144512202) (lf 14362001438)) (node (lf 56628003266567) (lf 52232104534031) (lf 3326211) (lf 126458199326806)) (node (lf 97318524477583) (lf 52232775721031) (lf 3162439) (lf 97318524477583))) (node (node (lf 1466519) (lf 101717040857256) (lf 63229100089443) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 202317388120112) (lf 16241279011)) (node (lf 11342766217) (lf 5436465169) (lf 3244321) (lf 133056611369066)) (node (lf 401449) (lf 118211594469526) (lf 3408215) (lf 401449)))) (node (node (node (lf 2885902347) (lf 12550856883) (lf 51133398278171) (lf 3424615)) (node (lf 12282175639) (lf 3825606689) (lf 1612345848116297798) (lf 113259898847256)) (node (lf 18143888220177) (lf 129207314784459) (lf 7852679221) (lf 128655075131446)) (node (lf 102266259734699) (lf 133605361361107) (lf 3522863) (lf 102266259734699))) (node (node (lf 43432789794823) (lf 16443154581) (lf 6241869901) (lf 3359091)) (node (lf 7969714099905612644488) (lf 1876181) (lf 128108541542568) (lf 119857237147676)) (node (lf 1482921) (lf 13758980237) (lf 208914994790492) (lf 15704342595)) (node (lf 15906218125) (lf 16443416787) (lf 3375425) (lf 15906218125))) (node (node (lf 114908697043081) (lf 3825655861) (lf 6376054863) (lf 3391869)) (node (lf 14698373275) (lf 117661570236615) (lf 1941613) (lf 15435874334)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 3482023) (lf 15369715802)) (node (lf 96768768655502) (lf 52232641470487) (lf 3293515) (lf 96768768655502))) (node (node (lf 1728691) (lf 172627285393434) (lf 133606435250403) (lf 100065222246416)) (node (lf 52229017165851) (lf 14027399305) (lf 64329148424243) (lf 113261375242286)) (node (lf 15637815465) (lf 14027448521) (lf 3195173) (lf 15637815465)) (node (lf 97318457409704) (lf 5973401625) (lf 3342681) (lf 97318457409704))))) (node (node (node (node (lf 4764852231) (lf 63225878454323) (lf 119311441764505) (lf 3490139)) (node (lf 99516339658901) (lf 103366643826858) (lf 827491) (lf 15369109520)) (node (lf 10551960966121102983190) (lf 1663051) (lf 134706483716307) (lf 126455514972206)) (node (lf 58827026571307) (lf 941365585509941392) (lf 3162407) (lf 58827026571307))) (node (node (lf 112711552868493) (lf 3825639475) (lf 12765570287955624935450) (lf 3391851)) (node (lf 48930482233367) (lf 581699) (lf 127558852821190) (lf 126454038577176)) (node (lf 88521223381137) (lf 128657491869899) (lf 134706416615604) (lf 119859250413626)) (node (lf 7315234859) (lf 16309215443) (lf 3359031) (lf 7315234859))) (node (node (lf 13825605775) (lf 1396146674501828630) (lf 14832853205) (lf 3252619)) (node (lf 1269787) (lf 56630687899719) (lf 1630362445917470794) (lf 133051376877596)) (node (lf 125356406571176) (lf 14832738445) (lf 3162371) (lf 15369617486)) (node (lf 25841409253391) (lf 14832803989) (lf 3547567) (lf 25841409253391))) (node (node (lf 7674638256168252850312) (lf 3825655833) (lf 1810641) (lf 3359103)) (node (lf 121508719730843) (lf 5436416071) (lf 130307833233580) (lf 12482723875)) (node (lf 126455515512999) (lf 114363102478534) (lf 3211543) (lf 15436914790)) (node (lf 3288719401) (lf 12617996332616565440534) (lf 3490127) (lf 3288719401)))) (node (node (node (lf 92919001391241) (lf 11289920815357093109794) (lf 14564368537) (lf 3514795)) (node (lf 47830836387863) (lf 102816283967642) (lf 1876195) (lf 85772107743256)) (node (lf 1318945) (lf 50033081278475) (lf 134156727763122) (lf 12214362166)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3244331) (lf 90067113590792198824411146))) (node (node (lf 43431850270727) (lf 12416622771) (lf 120410684874907) (lf 3285391)) (node (lf 101715094462601) (lf 630857) (lf 127558852591782) (lf 10469269532)) (node (lf 319523) (lf 7315497035) (lf 7852466233) (lf 128655343566906)) (node (lf 11611234445) (lf 5973385299) (lf 3522871) (lf 11611234445))) (node (node (lf 44533509398543) (lf 101717107859607) (lf 121510733389981) (lf 3449251)) (node (lf 50031738724379) (lf 56630687883271) (lf 130307900334283) (lf 12482723870)) (node (lf 56628540153895) (lf 44535523139655) (lf 3260675) (lf 119861129461846)) (node (lf 1360112928808026126) (lf 52232775721043) (lf 3260741) (lf 1360112928808026126))) (node (node (lf 1466517) (lf 3825541145) (lf 1712289) (lf 3473791)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 7315529777) (lf 1876003)) (node (lf 7046897705) (lf 1712209) (lf 3490079) (lf 16242221170)) (node (lf 3288719377) (lf 118761685926086) (lf 3277139) (lf 3288719377)))) (node (node (node (lf 1812062219) (lf 12550840499) (lf 52233044189267) (lf 3342691)) (node (lf 47832447049751) (lf 103916332548252) (lf 1892455) (lf 100065759117336)) (node (lf 18144022437905) (lf 99740291233316286277107722) (lf 2007157) (lf 12214640694)) (node (lf 129204361732267) (lf 120410953392339) (lf 3408175) (lf 129204361732267))) (node (node (lf 25840603750411) (lf 12416622741) (lf 120410617757850) (lf 3457393)) (node (lf 119309428007061) (lf 1876169) (lf 7047274569) (lf 10469531676)) (node (lf 434221) (lf 14027432139) (lf 206715971371064) (lf 14630469699)) (node (lf 15906250925) (lf 7852499029) (lf 3473723) (lf 15906250925))) (node (node (lf 97316511015049) (lf 101167352037526) (lf 6376087639) (lf 3187075)) (node (lf 12550643867) (lf 127007486189767) (lf 129758144512170) (lf 14630469662)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 3350935) (lf 128657222615126)) (node (lf 96218744414351) (lf 52232775720983) (lf 3211591) (lf 96218744414351))) (node (node (lf 1728663) (lf 101716906541208) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 202317387923504) (lf 100067235512366)) (node (lf 15637749927) (lf 12396576851988690042896) (lf 3293473) (lf 15637749927)) (node (lf 401425) (lf 1777753) (lf 3424599) (lf 401425)))) (node (node (node (lf 5033385995) (lf 133603213631667) (lf 52232909905995) (lf 3457383)) (node (lf 14429659287) (lf 21475295280) (lf 1612345848116297766) (lf 117657945423896)) (node (lf 2214830105) (lf 129207314800843) (lf 7852679253) (lf 133053121708086)) (node (lf 128654538801323) (lf 14698586323) (lf 3162419) (lf 128654538801323))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 6241869853) (lf 3391859)) (node (lf 7969822190145161576596) (lf 125358554317000) (lf 128108407095464) (lf 10469810204)) (node (lf 1876137) (lf 14832771277) (lf 25502318700) (lf 16241279043)) (node (lf 1433647) (lf 14295916693) (lf 3408193) (lf 1433647))) (node (node (lf 114910844559497) (lf 3825655861) (lf 6376054815) (lf 3416479)) (node (lf 119859250954395) (lf 126457663258823) (lf 893035) (lf 15704342558)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 3514795) (lf 126458467762266)) (node (lf 96218677297294) (lf 47834326425623) (lf 3342667) (lf 96218677297294))) (node (node (lf 945853788618670228) (lf 172627285327898) (lf 128658297356515) (lf 102264245534736)) (node (lf 18144022421519) (lf 15638143177) (lf 1666395641519816786) (lf 117659421818926)) (node (lf 12416524425) (lf 114912858284177) (lf 3227941) (lf 12416524425)) (node (lf 97318323159184) (lf 5973385241) (lf 3359067) (lf 97318323159184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ea3bbc3a307dd 0x12723bcc1f703da 0x127a3bdc2a7055a 0xafa3bec12f026a) (w 0xbc41b4477f85f2 0x1de427c478186da 0x1e1601881ca8f07 0x15a23c3c6690c31)) (q (w 0x1e262de85698cd2 0x16f22ccc64f0b31 0x354083478b8cd2 0x1e3e03982888f1b) (w 0x10c3c8c37b06d1 0x14d42ae86508f27 0x15842e247958c3e 0x1e5e327864c8b8b))) (q (q (w 0x193c31a47998b82 0x7dc152464d8c9a 0x1e7623e84a68f37 0x16523cfc40d057d) (w 0x12d429947a18cd2 0x1d7c06a872c8f47 0x1e9e33885448f4b 0x1eae2b787a98abe)) (q (w 0x199c2a247ad8216 0x1ec632487af8ac6 0x199a3d9c6690c91 0x1e1c32447b58cd2) (w 0x12d43d1849d0f6f 0x16c633485b08f73 0x4e42e8860d0b05 0x1ec429b47bb8562)))) (q (q (q (w 0x14dc3cc82a48f7b 0x1f062ae861e8f7f 0x1e8a3e1c17304a9 0x1ed432447c58f62) (w 0x1f2632485348f8f 0x169a2cac78b0b29 0xc7c21847b38f66 0x1f363d885348f97)) (q (w 0x12fa3e7c795093d 0xe8c21847d182ee 0xdac19b877e8fa7 0x1f5e33486308fab) (w 0x12d42a284f90cce 0xdec1bf82be8fb3 0x274110825486ff 0x1f7625282588fb7))) (q (q (w 0x194a3efc2210a2a 0x1e0417046538abe 0x15842b847e186da 0x1f8e0c284d68ae3) (w 0x7223f2c19b03bd 0x87c12a47e782a6 0x1fae3d086308fd3 0x1fb62a285610ce5)) (q (w 0x1b3a3f7c2c107c1 0x9523f8c6cb0336 0x52412c47f38116 0x15123fbc4a30feb) (w 0x18742ad87f98cda 0x1ff606a81088ff7 0x94a3eac7d506d9 0x58425787ff8302))))) (q (q (q (q (w 0x1e0e25a87829003 0x13e2401c18b0395 0xe041b545318a62 0x167e32b859e900b) (w 0x201e09c820d0af6 0x14a2404c2630489 0x148c29f480b8472 0xbc417c83f2901b)) (q (w 0x13cc3eb8618901f 0x14e432684f49023 0x205626f84b51027 0x158c40bc5bd0541) (w 0x206e2d885bc9033 0x182440ec6470b99 0x12a2304c4450562 0x1e24085481f82c6))) (q (q (w 0x158c32d48218546 0x209631c85e49047 0x16aa2f3c60f0bcd 0x197c2df48278ab6) (w 0x20ae15188298cba 0x17fa416c4570dad 0x197c2d9482f8cd2 0x35c06c87269063)) (q (w 0x20d6417865a9067 0xafa41bc5570ba5 0xb6c1b3483986fa 0x20e622488389077) (w 0x1e7a3f6c7ed0b5d 0x15742cd479f880e 0x20fe1bc82be907b 0x2106369845f0e81)))) (q (q (q (w 0x210e230845d0da9 0x19a42d348419082 0x194e32985368b4f 0xa8a422c7990a6d) (w 0x169c2de48478b8a 0x212e100827c9093 0x17ca2fbc64f0bed 0x213e324884d8cd2)) (q (w 0x15142cd86390cdd 0x1672428c1cd0b37 0x194c2fc459d8ac2 0x214e13187128ca7) (w 0x197242ac16304b1 0x157c2b748578cbe 0x15be3c585f28abf 0x160410785510b41))) (q (q (w 0x21663a981468aa3 0x161242dc5c90561 0x14322abc1390aae 0x21762478585892a) (w 0x76242fc3a507e1 0x66c26c48618336 0x219623e84d690c7 0x1802433c6690bc1)) (q (w 0x21a62fa86018cbe 0x1282435c47d0a29 0x20942b6486d8c3a 0x156e2ad886c8adb) (w 0x1bfa2ccc5990b55 0xdaa2d5c6cb08be 0x117c3a9486d808a 0x1184365486f8db6)))))) (q (q (q (q (q (w 0x20b436a48718dfa 0x117c22d874e905b 0x58c257482d905a 0x21d60b181de90e7) (w 0x199a43bc3910ebd 0x1e2e2a282a30f16 0x1b7a43cc4b50941 0x21f6370887b88ea)) (q (w 0x21fe24784950a15 0x101c440c39b07e1 0x1b7406486c29107 0x183c33848858e5a) (w 0x27410e82548ce3 0x22262ae8636910f 0x1924445c6690c49 0x223e0c5827e911b))) (q (q (w 0x19023f5c7eb09e9 0xcdc19246418c9e 0x1892448c36b06da 0x19a431e46258fae) (w 0x9d244ac5bd1127 0xc8a44bc13b0282 0x226621984370672 0x1504414c8290541)) (q (w 0x2276445865a9137 0x224c318489f898e 0x18fc32f85a89143 0x208e411863c9147) (w 0xa22452c6490a71 0x192a453c22f046a 0x14d429e88a990ae 0xa8440d827c9157)))) (q (q (q (w 0x16662cc81ce915b 0x15ec457c6570a8d 0x14d2458c1390002 0x197c31f48b38966) (w 0x14dc1eb8246916b 0x158c2ac86490b52 0x14da1ebc63d0c7e 0xf741e782470f66)) (q (w 0x186a1ebc3d70a06 0x4a1eec63f0cbe 0x80412843018602 0x151c00045598292) (w 0x215c31945478a92 0x18fe28c85028a93 0x1bda45bc1ab0341 0x99c34848b984c6))) (q (q (w 0x22f626f84c69177 0x15022b0c5610b71 0x54c25148bf8a32 0x120624784809183) (w 0x16b2461c5b10cb5 0x14641eb48c58aba 0x2292463c20907af 0x12d429c48a5896a)) (q (w 0x17863eb85e09193 0x157631b855d0b85 0x14123ebc4f7054a 0x1fac0e548cb8412) (w 0xa8442482468fd7 0x233606e84329093 0x16dc315c6390c55 0x6b40d981da919f))))) (q (q (q (q (w 0x234e0b881da91a3 0x9f2462c8c50c3d 0x233c13f48d58412 0x189a46bc18b0996) (w 0x16a62d486278cbe 0x233e13f88cf0991 0x12aa46cc56104f5 0x195c2f644ab8292)) (q (w 0x17b615883930b92 0x17242edc6570bb5 0x20e246dc2b10626 0xc7c21b4839888e) (w 0x237e26f854291bb 0xfc416a8405057d 0xbcc16f48e187ea 0xfca471c3f507e2))) (q (q (w 0x10da472c40905aa 0x137c27b48e78746 0x23ae327861c91d3 0xafa3e1c7c302cd) (w 0x112421848ed8892 0x23c61e082be91df 0x203e19f880f07e2 0x7fa479c3390865)) (q (w 0x102415f48f58282 0x4ec13b48f7880a 0x158c31e84fe91f3 0xeec15f463d88ea) (w 0x23b622388ec91f7 0x23f628c83fd0a6d 0x92247fc36107dd 0x150a462c4a1118a)))) (q (q (q (w 0x18ac265489f913e 0x240e0b284a89203 0x72a41fc37d107d 0x1f0c12c4905907a) (w 0x242632d8542920f 0x22bc2e445638ac6 0x22c2457c2b10002 0x8ec294490b8406)) (q (w 0x243e239850c921b 0xa3a488c21f04b1 0x14843dd4913843e 0x117437f49158a46) (w 0x115c38049178dfa 0x123c23f49198dfe 0x246e17982dc88ff 0x142a48ec3a307e1))) (q (q (w 0xe74219891f878a 0x248e18f83669243 0x1c1c16486fd107e 0x2496160870508fa) (w 0x10da2a8c5510271 0x23c08348f391e6 0x87c28a492788be 0x24ae25284809253)) (q (w 0x1ef2496c21304a9 0x1804335492f8a32 0xc2418788ae9263 0xbec17884ae9267) (w 0x24de23e850a926b 0xa8249cc3230861 0x158c2ff4845908a 0x522ffc4230ac7))))))) (q (q (q (q (q (q (w 0x20742f4493b85ee 0x22ba40ec3770562 0x19bc2a2493d8716 0xafa4a0c639127f) (w 0x109a4a1c411081e 0x181a4a2c30d0196 0x8ec14347a98f52 0x32408349478466)) (q (w 0x19d4089868e9293 0x5600a80688227 0x77a4a5c2db07e9 0x19ac2a248d391a6) (w 0x13fc30786428cd7 0x1de415146438c0e 0x2fc0bf8012929b 0x15542dd85de929f))) (q (q (w 0x14e24a8c001062a 0xc643c847b18f62 0x254e0fa84f48f23 0x254a4aac21f0a19) (w 0x80428749538976 0x1fb63f6824692af 0xd7c2f2c9410bc9 0x256e28b895692b3)) (q (w 0x59a4aec7ab020d 0x197c335495f82e2 0x14fc32ec65d0cbf 0x151433885f892c3) (w 0x1e324b1c3e50ce3 0x197429e47ab8f56 0x174e2e982b092cb 0xfc24b3c0bf0d29)))) (q (q (q (w 0x25ae1e189698146 0x12d44b6c7fb0939 0x25c6365845b12df 0x143a4b9c0a10d29) (w 0xfc24b5c96b0442 0x22e429a497580ea 0x1864334864912ef 0x6c426d8473093a)) (q (w 0xfbc16084e9096a 0xae438285170786 0x1edc29c49798e0e 0x25ee38384b5093a) (w 0x18e42d688b9048d 0x1bdc25a849d0c3e 0x12722d6c08b0e0e 0xb042d648119022))) (q (q (w 0x80447b88e107de 0x25e4285850f08e6 0x16b615c870512d6 0x13cc31bc9410c6d) (w 0xd9c1b784b51283 0x13742d6891905c2 0x23dc1f745ad8e0e 0x24224b5c2b90e0a)) (q (w 0x17e23dac5450f6a 0x25c4b149098c1e 0x25be4b7870692c7 0x25f6285897988e6) (w 0x6c426d847312d9 0xae438284e9096a 0x1bfc16486fd08b2 0x16b437e82df12d6))))) (q (q (q (q (w 0x19ca2d6c7070e02 0xa062a282810ac2 0xf144b5c0790a1d 0x16b62d684370862) (w 0x25824bfc7c50e0d 0x142c28b84dd1232 0x1e42194981899e 0xf0c1e289751302)) (q (w 0x16b4267850b0a2a 0x1e8c32684f2899f 0x19362e282a08b5b 0x1fb24c0c5c70b5d) (w 0x11c24c1c09104ce 0x22e43e64985825a 0x12a411081648f9b 0x11f44c3c13b097e))) (q (q (w 0x262e4c0824a9313 0x1c1415c898909d1 0x133e267847d0a2a 0xfba4c4c2df07dd) (w 0xb841b3498d87ee 0x2646111819c931f 0x25c24c9c45b0d95 0x1c1c4c884db08e6)) (q (w 0x1924129897692e3 0x12740b386190cd2 0x202c29484b5027a 0x143c28a851708e6) (w 0x1c141b382c112e2 0x23c36546198e0e 0x25de119852892e3 0xfc437f49958e0a)))) (q (q (q (w 0x14e424e83f70592 0x19a432786490c3a 0x1fb4333866d0116 0x12d437b88b90a8a) (w 0x9f406a86ca932f 0x19cc2e385b91333 0x265c10f86f90a8a 0x8044ca850b08e6)) (q (w 0x186437e84590e0e 0xafc19d834109ca 0x1f324cac4cf0e0a 0x94a3e6c4b50a2e) (w 0x14a409e87cd02ce 0x11644ca850f1016 0xd0419d86190dfa 0x133c15f870709ca))) (q (q (w 0x4f40b346198e0a 0x10c438047cd84a6 0xd1419d8619132b 0x186638284cf057e) (w 0x11f428a899109b5 0xafc19d84e50c32 0x41a267c705099e 0x19c41f04619812e)) (q (w 0x265e09686949323 0x13d429c877904da 0x17224cdc6310c92 0x267615886110cae) (w 0x12741b9852108f6 0x192431084f30f46 0x17e4334860f0c62 0xb2425a83e10be6)))))) (q (q (q (q (q (w 0x185423d88108be7 0x174433d860d06ea 0x11c41588695025a 0xfdc1fd83f907fa) (w 0x1bf448b82c90be6 0xd041d386ff131e 0x1bec194833b068a 0x130427d87030dc6)) (q (w 0x12d4267838909ba 0xe8415f45f38e0e 0x1c142f984cf0bf3 0x204625a849c8be7) (w 0x9524cfc12d0cf5 0xc1c26d49a180ee 0x13940ce84da9347 0xac2272c2bf0676))) (q (q (w 0xb7425345cd8b9a 0x12c24d3c4b3134b 0x16ca3e8c4a70fa2 0x197e13f85b38cbe) (w 0x1434294823b0511 0x133c272807b00fa 0xe842f9870508fa 0xc6c4c744cf899e)) (q (w 0x17ce15f883f09cb 0x1c044d4c31d11dd 0x26b606a84269357 0x1a522e8c5d10561) (w 0x116c2a249af84da 0x26c447787009363 0x187c31c866f0d96 0xd9c23982c1093a)))) (q (q (q (w 0x12d418d837909aa 0x1f1c29c461f8e0e 0x142a31cc2671362 0x25dc28a466f88e6) (w 0x9b44bd47c78a16 0x23be38287c708e6 0x56415888370b15 0x14e424f852104de)) (q (w 0x193c324861d0f46 0x26c4333866d0cd2 0x1b8c37d86cb0c72 0x1f1c23984b50e06) (w 0x23bc16282cd0e0a 0x102c34a89ab0e0e 0x187c37e898907ee 0x1c1415f8329099e))) (q (q (w 0x1bf4164896c84df 0x1c1c25a84570be6 0x1bfc38287c708e6 0x1c1415f89ab04de) (w 0x9b408f82a084df 0x162e3078606859b 0x2112303c097048d 0xf2a307c3fd04da)) (q (w 0x16cc13e461f8112 0x18e620289888b67 0xf6429c4837922e 0x23be37b88b9048e) (w 0x23bc10f89990df1 0x171c32485af0b72 0x151433386730cd2 0x804383896f096a))))) (q (q (q (q (w 0x11cc28786ff0b5f 0xc8426a45b98a16 0x138421e853c8df3 0x196c2e482b111df) (w 0x199c30886690cae 0x25fc2a2847b07f6 0x1c0c37186fb0b5e 0x94a2d7c4c109f6)) (q (w 0x127c12d88b90292 0x193c324861d0a6a 0x1514333866d0cd2 0x12d42d7851508e6) (w 0x9bc28b8707075a 0x14522d7c6ff0b72 0xfbc160897512f2 0x16be2d7826f080a))) (q (q (w 0x16e645c826d12e5 0x25f22e4c7990541 0x111c3e586fd0592 0x1c04137861d8e0e) (w 0x11c2327c6ff0b5e 0x19a61b78375133e 0x183a2f2c5e506ad 0x19a42388695021e)) (q (w 0x1c1c16485e506de 0x10c43e583070dfa 0x9bc3278517078a 0x179637f85af0e02) (w 0x1bfc2f283c30c39 0x17962d7870104de 0x101422387cb1311 0x151440c86668c1f)))) (q (q (q (w 0x1c0430785e48c3b 0x1f2a2d7c26f0b5e 0x193e48c85e5888e 0x183c333c9930e01) (w 0x1272307c8370c9e 0x145c239864f8f2a 0x9bc30785ae8cdb 0x1514498842484df)) (q (w 0x183e16483568b5f 0x145411189870339 0x9bc432847d0e0a 0x1e4490426f899e) (w 0xb6c1f747958a2a 0x20de01981089033 0x24c613787050bf1 0x202a293c4950a4d))) (q (q (w 0x1254294480b892a 0x12f624884bc8a53 0x13a225fc491097d 0x124c27344e98926) (w 0x24361e2890c89cf 0xc5a0c8c1310321 0xaa418a43178552 0xc4e1548312862b)) (q (w 0x83a0c9c1310325 0x4cc106420f8266 0x82e099820a841b 0xe520acc12f02b1) (w 0xaac1c943958556 0x63e098818e8727 0xb4a0adc12f02b5 0xa9c16842d3854e)))))))) (q (q (q (q (q (q (q (w 0x11e609a847885a3 0x11ea23bc13508ed 0x27c441447b826a 0x1e3622d878c9107) (w 0x2542403c133100d 0xaa449949518552 0x24f6155893c9267 0x22a9c5530001)) (q (w 0x152c00045558aaa 0x15362a680008a97 0x4e2000c54f0001 0x15f409c454f8af6) (w 0x15f62bf81388af7 0x4e22bfc5810271 0x169411641398b06 0x16062e582b0845b))) (q (q (w 0x1512158c5cf0561 0x171c11645458ce6 0x160e32b8610845b 0x161a2d2c6570ba9) (w 0x195c2c645878cae 0x152e32c854a8b1b 0x16022bdc6590af5 0x191c2a645818cb2)) (q (w 0x15f6323857c8a9b 0x184a2e3c6470b99 0x18bc00045cb8c5e 0x15fe317857e8003) (w 0x15da158c62f0561 0x18342ee45778c1a 0x173e30685ea8b9b 0x17422a9c60d0aa5)))) (q (q (q (w 0x16ec2bc45d18c1a 0x164e2dd85928af3 0x11e22aac5bb0aa9 0xab423b4479855a) (w 0x11ee156847a88ef 0x11da23cc48708f1 0x121c23d4477890e 0x120e247848288f7)) (q (w 0x18622ddc4951219 0x117c4b145d588be 0xfec1fc85d08bbb 0x1854306c3e10bd7) (w 0x25bc3fc847b0bee 0x130427d86fb0e06 0x9bc49883290712 0x1bfc2f986fd0592))) (q (q (w 0xae438387051232 0xe0c3c146119262 0x43c150461386de 0x18be16083668c33) (w 0x184630883a704dd 0x10a41f3810506bd 0x24fc30085f7104a 0x1352323c66b0ff2)) (q (w 0x249448b831d12f2 0xc7437f85f309aa 0x133c38286110746 0x184649882b904de) (w 0x8ec0ce807b0511 0x1f428685290282 0x9bc38285f90572 0x1844267847d10ca))))) (q (q (q (q (w 0x17e6186860e84df 0x12d4307c4df09e5 0x2582308c26f0e12 0x142c28b84df1326) (w 0x9bc384870108fe 0x24fc44486108caf 0x1de2308c36f0e0e 0x266c27a83fd132e)) (q (w 0x24fc3d784711112 0x246426f84b50c22 0xeec1cc83b90dfe 0x9bc38487070cae) (w 0x1e52308c705057e 0xafc3088657873a 0x1846137847f0e0a 0x143232cc26d0541))) (q (q (w 0x9b4152467380fa 0x243603b89068f2b 0x67a498c1ad0535 0x258e1478289035a) (w 0x1ebc2de496d80f6 0x25de32d854092e7 0x18dc27b49798f5e 0x25f61f5825492f7)) (q (w 0x19ca4c3c5530b45 0x137c4c989610a2e 0x11fc38287010f8e 0x184415c826f0e12) (w 0x14dc42783e29333 0x267e064827c909f 0x25c6338897107c5 0xde430989170c6d)))) (q (q (q (w 0x7c40fa81389357 0x266c29184f50bd6 0x1c0c3d789610c62 0x263a4cdc6e30df6) (w 0xfdc1f049b18632 0x1e9c4cd890908e2 0x26c437e89170592 0xe8c25a86ff1356)) (q (w 0x11243e384df0712 0x184415c83291332 0x1c24383847f0e0a 0x2604123461184de) (w 0x247e1dd891e9333 0x26ae28683bd0a29 0x24fa4d9c32506cd 0x26d638488bd0c56))) (q (q (w 0x11641cc89390e01 0x246248bc6fd122e 0x227a48cc39d0732 0x247c3808473061a) (w 0x26de26f8439088e 0x26e6285851712c1 0x137c4da89bb88e6 0x24e4380830d0e12)) (q (w 0x1c1415f86fd136e 0x26d24dec26f0e12 0x191c36549bf88e6 0xc344df87d10582) (w 0xe741cc87010dfe 0x184437e87050712 0xafc4de826f0e12 0x10e43da49bd8e0a)))))) (q (q (q (q (q (w 0x270e3bc84f69383 0x15524e2c36f0702 0x1b2c4e3c10b012a 0x266c01684b90ba6) (w 0xc1c185831106d2 0xeb437186fb0e06 0x18c44e287a70abe 0x265408784df0f5e)) (q (w 0x11c44dd89b5060e 0x1bfc3d78631138a 0x1c2426f89c11032 0x1b2c04a893c932b) (w 0x8418583e107ca 0x132438082c10972 0x18ac21883670a72 0x24fc18386490bee))) (q (q (w 0x11cc4da87af0ff2 0x1bfc34a850b04da 0x1014235840f0786 0x1c0c4e0899507ee) (w 0x265638484df0dc6 0x266c29f852d0541 0x16f426f89bf0616 0x43c38487af0cb6)) (q (w 0x1a54096894c8617 0x1f4416083e107fa 0x2714238810f0616 0x1fe42de86310bee) (w 0xee438086ff0f5e 0xe241ce83bb0732 0xafc30889bd132a 0x9bc38484df0e0a)))) (q (q (q (w 0x1bf44db89168617 0x101440c49178e12 0xc2c48c89170b56 0x1c1415f861104de) (w 0x150c41a84268617 0x1f4248bc43f019e 0x179c23983570582 0x246638287a7136a)) (q (w 0x265616582c3115d 0x25124cdc55d0545 0xe2433749b7887e 0xb0423987d08cdf) (w 0x219c4458357098e 0xe0c3bc84f70c62 0x11cc263486786de 0xe2432d87c71116))) (q (q (w 0x1c1421c85ff0a86 0x158c4a249bd8572 0x1f5a2b1c6b1087e 0x19ec3bc826d06ea) (w 0x43c094812b0d2a 0x1f5c2b186ca8faf 0x137c43389bd08e2 0xc2c3088705061a)) (q (w 0x1ed22b1c26f0e12 0xa923ebc6b1087e 0x1de4136886792e6 0x2516094812b0d2a) (w 0x2704238810f0fae 0x158c37e837909be 0x158e13787090616 0x14fa3ebc473134d))))) (q (q (q (q (w 0x106c2a145498a92 0x1bf41b382c107c2 0x1fba4d3c307061a 0x11cc3e387d10712) (w 0x24244d388bd0fdf 0x19ac3d3862710ae 0x269e26f87050dfe 0xc1c186883b0df9)) (q (w 0x26ec1f487d0937b 0x137c38289b508e6 0x269c38489bd0e12 0xc2c15c861108d6) (w 0x9bc384856307ee 0x269e0f082a28ac7 0x143a2f8c5550be1 0x52425749bb8712))) (q (q (w 0x1e2a4dec2c10966 0x80448749c18ef2 0x1ed626f87b4921f 0x1ea421349c58e12) (w 0x25ee26f897a9393 0x1c241b783830ef2 0xc4a4e5c30b04de 0xdcc26384c90042)) (q (w 0x185c2ef85d308f2 0x14b40f884f30aae 0xa8c13582690882 0x1ac415085430a7e) (w 0x137c37186fb0e06 0x7c448a853e8627 0x131c1a784f703ea 0x1f4437e84730586)))) (q (q (q (w 0xe241f082c106ce 0x1bec38187050862 0x26d21a7c4df0dc6 0x1c141a783070fde) (w 0x19ac42b86270dfe 0x1e9c48487af0c62 0x4a4189434f8e12 0xff42388695021e)) (q (w 0x16f4318834f07ee 0x19ac3d7862710ae 0x184424b84fb0dfe 0x1c0422483290572) (w 0x1c244e5830b0ac6 0x464365431384de 0x26fa1a7c26d0542 0xe8c21887c7060e))) (q (q (w 0xae413787050626 0xc2c2b187010892 0xc4e1db87ba84df 0x21c22b1c3a707e9) (w 0x16ac1d184310632 0xc2c13786670892 0x1164499842684df 0x184616083568617)) (q (w 0x14643f7c43912f1 0x264c137870b122b 0x1c1415f84470e02 0x109443483e29327) (w 0x26fe1c883fd011e 0x213a4e5c4dd0df1 0xc342ff484f8122 0x17841ab45ff89be))))))) (q (q (q (q (q (q (w 0x15bc15245e189e6 0xff4136808f07c6 0x4a43bc86950d96 0x17822b7c10f0256) (w 0x137427481b11346 0x120425a82c90df2 0x18322f0c6fd0e0e 0x11dc3e886150582)) (q (w 0x22d448484ff08e6 0x183624b866b0f4e 0x1b2c34a80cb137d 0x196c47749a3825a) (w 0x1c142f087af0c1a 0x130420a86fb0e06 0x9bc38585190722 0x137426a45e186de))) (q (q (w 0x14f4183847311df 0x224c42b842309fe 0x26fe2de85bf105e 0x19ec365811b0545) (w 0x1de44b984710702 0x264c23885e10702 0x268c4df894c8bc3 0x43c2b786b1087e)) (q (w 0x1c2c1c885190bc2 0x20ac2a045e184de 0xfba415c519087e 0x18461c4841b0c22) (w 0x1be44d1c4dd0a7d 0x26fe20a84ff08e6 0x179c4df86110a81 0x19ac3d3865b116a)))) (q (q (q (w 0x1c2c28c86fd0f5e 0x264c238836f04de 0x27360d884e88c23 0x274626a89cf89b6) (w 0xfbc40c83610902 0x16e4136896693a7 0x46c36545b984b6 0xefc2dc8973054a)) (q (w 0xe0433d877913a6 0x1c1415f84710c22 0x9bc2f086ff1326 0x171432c86948b73) (w 0x15043bc8665025a 0x43c28c843f1056 0x17844a286b08bc3 0x9bc38585b9021e))) (q (q (w 0x17863e887068b73 0x2582308c30d1231 0x137c137870b0a32 0x1fca2dcc5b90e12) (w 0x9b449747f38402 0x1a541fb89709233 0x101437f8391081e 0x9bc3858705057e)) (q (w 0x99c42745b98b72 0x25161618932909f 0x1f5c29949678596 0x223445e47d789fe) (w 0x223628c84750f46 0xfc24b8c973069d 0xe5c4e9c43300e6 0x270608789c093ab))))) (q (q (q (q (w 0x96c45c807304a9 0x14041e88201125e 0x1c1c3e8847309fe 0xc1c1ab82c10592) (w 0x146438284310866 0x1e9c2f387f90c82 0x137c26a870893af 0x10be217853f09ba)) (q (w 0x1c1416082c90bc1 0xc1c21784348bc3 0x13fc23985e106ae 0x19042f389d70712) (w 0x1ebc3fc87a70cb6 0x10be1b785190dfa 0x26d43e884750e0d 0xc1c1b087090906))) (q (q (w 0x1c2c38284310f96 0x1c1415f842f073e 0x264c238826f0e16 0x2702217c5b90e02) (w 0x25c434a85e1825a 0x1c2426f8960936b 0x1bfc4da842e9383 0x264c38282bf13aa)) (q (w 0x1a52217c5b90e02 0xafc217840f12e2 0x27542d5442f8e0a 0x10142d545b98cce) (w 0x1c1415f842f0b72 0x13843dd442f9326 0x48c43345b989c6 0xe4437f47bb84da)))) (q (q (q (w 0xc1c06384349327 0x274618f89d093ab 0x13e24ebc38907e1 0x10922aec2a50aba) (w 0x24324ecc0cb087e 0x1e5434a490d80fa 0x4ac08781290ef2 0x276e32086028f2b)) (q (w 0x1f5a321c6430845 0x25fc3fc86410f2e 0x27760c288648faf 0x14d24efc8570a79) (w 0x278625d84f902da 0xfba4f1c4df0a79 0x14024f2c3f300ee 0x120c25349e788e6))) (q (q (w 0x27ae23e87c693d3 0xfca4f6c47d09a9 0xcb41ab49ef8142 0xb0425349f18662) (w 0x27d6121820a93e7 0x14fa4f3c20113cd 0x1404113813909c6 0x12e42e8861508ee)) (q (w 0x146449789e10a66 0x215c3fc87970c82 0x27de49f88890cd6 0xd741ab801b062d) (w 0x27e606c8432862f 0x131a4fdc2c107e5 0x274a4fec335065a 0xb641f749ff8746)))))) (q (q (q (q (q (w 0x280e28c89e29403 0x133c0d882b309d1 0x133e23e89ed09b6 0x281625882f50951) (w 0x1be2503c23b0a51 0x282623e89ed0672 0x10d2505c5bd0549 0xc744d48a0d80f6)) (q (w 0x11c2508c449141f 0x18341fb87070c26 0x15bc49f88890fae 0x1c0c382842f0652) (w 0x130428c834d0df6 0x15be37f87010722 0x19ac3208857137d 0xd342b782b30ff2))) (q (q (w 0x1bfc38083910a32 0x137c29f456f8d62 0x143c063884a8c1b 0x9ac14f47d78866) (w 0x13b429a484b83ea 0x285616483e09427 0x27024b6c07d12d9 0x28663858a178a32)) (q (w 0x25e421c843f0add 0x10bc50c8a110e02 0x24ba2b7c70b0a32 0xfdc20889af935e) (w 0xc1c1e883569433 0xe241c6843113ee 0x137c270847309fe 0x1de438384f7094e)))) (q (q (q (w 0xe1417d82f10f06 0x1b8c37d870306de 0x179c3fc86410dfe 0x146449f88890f4e) (w 0x24661fe891893ef 0x178450c89f708e1 0x27de37f89190d2a 0x215c4fb84390a81)) (q (w 0x15bc38585190cd6 0x137c1c289c293ef 0x10e4384866908e2 0x1c041c88979137e) (w 0x246434a85e113ee 0x14642b782b31432 0x190437f834d0e16 0x222433588570ff2))) (q (q (w 0xb34358456f927e 0x1ac4090894c859b 0xb344cb45e18cf6 0x137c38445e18bc2) (w 0x10441a786948cd3 0x1e74334434f84de 0x1e0c3bc870709ee 0xdbc1c282fb05e2)) (q (w 0xd3c238466984de 0xa7a1a7c5450b8a 0x212c2dc491983ea 0x150c2a085230a42) (w 0x265e0cc84e8929b 0x1bec38184391299 0x215c2a285c50dc6 0x9bc4dfc2e50cd6))))) (q (q (q (q (w 0x17824fbc56f1387 0x27dc1a785e18f2a 0x15142e2856f0cd2 0x25e21a7c93f1112) (w 0x10ac4f5456f8a32 0x11c2267c705099e 0x13524fbc2ff05f6 0x13ca4cbc4db132e)) (q (w 0x11c250cc37109c2 0x11cc20584d50682 0xe244b884ff0d2a 0x190428c831d1352) (w 0x11cc27f49718ff2 0xfbc3838389094e 0xdbc1c282f10f06 0x10bc47b89f708e2))) (q (q (w 0x190444485e112e2 0x15143fc893f0b8a 0x1c2c28c834f0e0a 0xfdc20589ae8f07) (w 0x14643c189c092e3 0x1c2c28c87ef0e16 0x108420d830a8f07 0x12e427f802f071e)) (q (w 0x13e4239835d06ae 0x19ec3bc84d50582 0xe0c1a0833713ca 0x1c0438586e30e06) (w 0xbc44f2402f86de 0x1c1c30887088617 0xc2c2178613005e 0x22242f0847106de)))) (q (q (q (w 0x171432086010bce 0x19ac3d3893f12e2 0x14641a785450ff2 0xbe3c187010e16) (w 0xba185c2d913c9 0xbe38585190fde 0x11c21c7c6370cd1 0x10241c7841b936a)) (q (w 0xd3e1a7802f04de 0x19ac2e288571299 0x270c1a7438f8a8a 0x87c129402f805e) (w 0x30c03580c4869f 0x113c22682be8c23 0x136c1a289cc889b 0x163c0c8444f89aa))) (q (q (w 0xcfc3bf46138afa 0x283421846378782 0xa1c03c828a8cd3 0x153c2c6818e8e0f) (w 0x1fe432084fe8e13 0x1e0e18388ee8eff 0x30a3f7c21d04b1 0xae421748ef801e)) (q (w 0x266c27c49af856a 0x19c41c88a149337 0x87c0cc82868ce3 0x270e1d48514936b) (w 0xafa4e6c99d08f1 0x87c14449f7867e 0x286e3e0849c942b 0x142a4cec99d08f5))))))))) (q (q (q (q (q (q (q (q (w 0x160c2a746738ce6 0xc1c3174a1d88f6 0x20bc1f08423143f 0x113c3344a21909a) (w 0x289616d84a69447 0x289e1b382f3131d 0x19a2514c3b90f95 0xc6c15f4a2b8632)) (q (w 0x6c60d8819c945b 0x7c42d85db0629 0x176e18f8a22862b 0x206416d807707e5) (w 0x28be16a89e49447 0xd9a514c3c11451 0x28343e54a3185ae 0x16042eb4a0d863e))) (q (q (w 0x7c40fa85568b03 0x28ce04b810a8baf 0x201a510c3911441 0xce44784a35844e) (w 0x26461608990946f 0x10da4b4c3a712d1 0xd9a51cc3a901ba 0xe9c1f84a3b8636)) (q (w 0x139615984e4947b 0xa3a51fc0970f19 0xce447d4a418446 0x290e2d0820a91f7) (w 0x291623981850999 0x27e2424c2091091 0x1cc4a54a478752 0xbfc3e84a4980f6)))) (q (q (q (w 0x5c40b24a4b894e 0xd061a082be949b 0x10a2527c39107c5 0xdac18382db1326) (w 0xe444c8499386d2 0x10741f086fe9323 0xdac4c982c105b6 0xf8220ec58b1212)) (q (w 0x102c37f49938722 0x196c1368a210d2a 0xfdc28c85411136 0x1c144d7883f08e2) (w 0x288601786fd0256 0x1a543d7826d102d 0x2884385826f0822 0x1c144d7883f08e2))) (q (q (w 0x1c0401786fd0256 0x25fc20e87a6902f 0xbcc137870b0a32 0x1bf44d7883f100a) (w 0x10761fb8705005e 0x954012807901dd 0x1a5404e89430102 0x1c1412d826d1172)) (q (w 0x146442248b98256 0x174c4e386fe9443 0x1c2c13782e50812 0x15a408480d31442) (w 0x1b2c45c82a10b7a 0x10f421d841d005a 0x1bec3818701102e 0x20fc23883f70dc6))))) (q (q (q (q (w 0x1bf40958705135e 0x2884385441d805e 0xfdc20e8a471172 0x1c144d7883f08e2) (w 0x107601786fd0256 0x1044137892f0e15 0x22e436581190d2a 0x26bc41f847107ee)) (q (w 0xbc37e812b0e0a 0x196c4a6441d883a 0xb541d383ee8dc7 0x205e11182888e07) (w 0x107422989bf085d 0x22963d788a4883b 0x22e6211886907cd 0x1f441b3831b0905))) (q (q (w 0x264627d89910566 0x1a54091826d0f7d 0x25c437f89911286 0x26bc41f83f712fe) (w 0x1464382802f0dfa 0x1efc48a84708f7f 0xbc37e89af107e 0x1c043bc867b0e0a)) (q (w 0x10443dd86948f7f 0x11c248ac26f0f77 0x19ec3bc8915137e 0x10743df870b04de) (w 0x1bf438289af107e 0x25cc3ca47bf805e 0x11c23dfc7bf0f2b 0x1c2c13787bb0f2a)))) (q (q (q (w 0x1efc2258a0d142e 0x20fc20e867b0ef2 0x1c1401786fd135e 0x1c0421f8978883b) (w 0x19ee28c841d0d62 0x113c21782d70901 0x283418f844906ce 0x13ec28c867b1382)) (q (w 0xbc37e89af107e 0x25cc166442f8e0a 0x9bc20e84110d2a 0x25ba166c42f0e16) (w 0x133c4e88473124a 0x20fc22a841a899f 0x1c1401786fd135e 0x10bc385826f0566))) (q (q (w 0x1dda20dc2cd083a 0x133c506441d85aa 0x107437f82b3135e 0x1c2c13782cd0836) (w 0x106e01786fd085e 0x10e42e285e108e1 0xb3420d89c50a8a 0xbc37e89af107e)) (q (w 0x804129402f8e0a 0x106e0c284c8859b 0x10be17f817d097d 0x133e29185210b71) (w 0x13a22f0c47d0fa1 0x72a33dc5290282 0x102c1f94695830a 0x1c061d484368dfb)))))) (q (q (q (q (q (w 0x136a3cac19b051d 0x12ec2dc47bb88fa 0x3442aa47bf8972 0x249613482a0922b) (w 0x25be150822b0a81 0x25c60f181e70a9d 0xafa4b9c0d30aa5 0x4e24bcc45308a2)) (q (w 0x1e4a0f1c1e303ce 0x8c414741e78636 0x1c640a3497f8516 0x7560ea8a4c9323) (w 0x26be1e183b90a15 0x26ba4dfc19b0515 0x5a40ef49c188fa 0x13ec49549c591a6))) (q (q (w 0x77445b81de938f 0x285e0af84a8916f 0x21a6214886907c1 0x136c26b833b0641) (w 0x1940bd893a949b 0x10c0ee493b80c6 0x14e43db84a094a3 0x3cc03680f68f6f)) (q (w 0x27b423e89ce81e7 0x294e11189c2939f 0x762337c66f1179 0x6e40144a5582be) (w 0x422014c0ef01e2 0xafa52bc0cb08b6 0x230c46f4a5985ae 0xf0421948c3911e)))) (q (q (q (w 0x5240e643c1857e 0x297651086e094b7 0x13ca52fc2090a01 0xf7427f48a19142) (w 0x2986183836687bb 0x298e4d789751355 0xa6a532c62b1179 0xeec4fb4a678462)) (q (w 0x27de1788437086a 0x238a534c13b0341 0x1e5c29a4a6b874a 0x29be1d1851494db) (w 0xfc447982f30781 0x23cc1e04a7187ea 0x29ce0b182568783 0x59253ac3c30a51))) (q (q (w 0x29de25384b102ee 0x135253cc18b0391 0x12ba0d8c4db0362 0x27dc1b44a7b85fe) (w 0x53445849f786da 0x11d427f415582aa 0xa9c2c082d094fb 0x29fe45a85028b03)) (q (w 0x912540c59d0391 0x28943b34a838412 0x1f52542c48f0922 0x722543c3b907d2) (w 0x121c45845958b2a 0x70413d4a89855a 0x2a360dd84e89517 0x18fa4fdc3f713f5))))) (q (q (q (q (w 0xb641e04a8f8402 0xb321e0c3f507e2 0x15840e4827b0292 0x22a429f42cd8b3a) (w 0x2a4603b850e9153 0x29ea549c20304f5 0xbcc1704a7b85ae 0x135c19d84da952b)) (q (w 0x1fae0f687ea8677 0x2a5e01a803f0cf1 0x2a5c36980310d01 0x2a66438802e952f) (w 0x13e254dc2c906b9 0x166c0e74a9d86ea 0x2a7e01f87ac839f 0xa2a550c09707c5))) (q (q (w 0x2a3619d84d7151a 0x15122adc55b0bc5 0x154c2c845e391b2 0x1b6c0a3418f831e) (w 0x2a8e454853491b3 0x2a9628689ab1015 0xb72553c07d086d 0x11f42584aa9940a)) (q (w 0x2ab623e84a89557 0x762557c235050d 0xa2a558c17902e6 0x2aba559c19511a2) (w 0x185c23c4aaf845e 0xd5a55bc557156b 0xe9c4714ab9861a 0x2af61cd82be9577)))) (q (q (q (w 0x1d32281c8930a05 0x14643ba4abf8a32 0x2b0e28c868c9583 0xaa562c4750e35) (w 0x18603080670686 0xc2618783091279 0x29321a1c17303b9 0x66c26d4a4d8336)) (q (w 0x26ee28b89ba89b7 0xade15b84911349 0x269615982b508a9 0xafa563c4df0dbd) (w 0x13d2564c383070a 0x2b360f68acb896a 0x27d2567c0110179 0xfd442049f5844e))) (q (q (w 0x19ac31384c895a3 0x2b5618686d695a7 0x127256bc30d084d 0xb7c4f243dd87ba) (w 0x250626f894095b3 0x132256dc2ff097d 0xbcc3ce4add8316 0x1b6c3e34adf85fe)) (q (w 0xc52570c47d1382 0x108c21283f907f6 0x196c426882f07c2 0x3d4356843f0a7a) (w 0xea403d86d7105a 0xe2436a86d90da2 0x19cc28b85290476 0xd141a487c700e2))))))) (q (q (q (q (q (q (w 0xca418d89ed09ba 0x11f426086db0572 0x3d43564315869a 0x13a448b81bd0376) (w 0x12fc48140f589ba 0x213609d8197105f 0x57c254817d03b9 0x219442688d9033a)) (q (w 0x88403c86cf01ea 0x273c18383650446 0x14941e486d7105a 0x26ac1d0850b0f96) (w 0xb5c18a82bf123e 0xb0423e86db05b6 0x30445d853481eb 0x11643d78ae10c92))) (q (q (w 0x142c28b80f50da6 0xf0436b431588fa 0x6040c182dd062a 0x57c2548a050966) (w 0x11f436d88d9033a 0xae43e3431581ea 0xbd416e83c10642 0xc5409d81971206)) (q (w 0x1e403780750d9a 0x1b6c03e821b0442 0xbd611180f508fa 0xb7415983a90df1) (w 0x134417a8515074e 0xc8217ac0f508fa 0x1b6c15a87c70752 0x11f417a833b01ea)))) (q (q (q (w 0x1d41e082dc862b 0x26ac07a839d00f2 0xbd419d8315057e 0x26e21e0c47d0db6) (w 0x1b5c22c82dd0732 0x137418a82bf0782 0x1b6c17a84d70676 0xbd607a86d308fa)) (q (w 0xe9c3e382b9139d 0xb7417a847d0db6 0xff442742f581ea 0x213c12a86cc862b) (w 0x1c4060869107fa 0x202c1c4807d00ee 0x210433985170f8e 0xbcc16c82f70daa))) (q (q (w 0x11f436d82f5056a 0xacc4e740c181ea 0x12c40bb84d1097e 0x3d6060879d08fa) (w 0x83c2cf89710391 0x19542ce8981048a 0x1b6436482630a6a 0x13ec365819d04f2)) (q (w 0x6140a4879d0966 0x9543668517044a 0x1b6c29287c700ee 0x50433982330472) (w 0xbd623e80c10962 0x10e4356812901e1 0xf062148423019e 0x180c3cb82630a69))))) (q (q (q (q (w 0x20b418a86910782 0xe9c03d86d70daa 0xbd40df87f10752 0xe2403b82550d9a) (w 0x8ec11c823d0f8e 0x19cc28b85250466 0x1e74259847d0db6 0x3d44f683070182)) (q (w 0x3d41de852881eb 0x8ce23e807d0a1a 0x145211ec22114ed 0x23640cb823d0466) (w 0x11f4258817701ea 0x178207ac0c10f3a 0x1b6c03e87c7056a 0x19ea060c47d0182))) (q (q (w 0xcec060850d1356 0x30623e80f509ae 0xda207ac31f06d1 0xa62119c3810086) (w 0x22e211ec2970282 0x33c4e442978722 0xbd617d84be8533 0x14fa18ac07b07e1)) (q (w 0x11fc28a43bd9046 0xf2603a82528783 0x81c116460384ae 0x1b2e17e8012845b) (w 0x772411c0c10dc1 0x1e020bec17d02ee 0xa22427c2b3064a 0x57c0a348b9842e)))) (q (q (q (w 0x31245dc48f08fe 0xfc3884917810e 0x26b622d89ac9373 0x293a4e4c45f1541) (w 0x11642fc4a4f88ae 0x276622d89d88bf3 0x26da41bc461106d 0x116c3fe49b788b2)) (q (w 0x28ce22f8a328ffb 0x1f1a544c1351511 0x116433847c790fe 0x63e098818e8ce3) (w 0x16e24d8c2b31361 0x115c43445b98916 0x122624487be90d3 0x552267c48b099d))) (q (q (w 0x11843234155825e 0x1efe22b89928c8f 0xa5a2ffc4590bfd 0x1594020429788ae) (w 0x10b419240418a9a 0x26ac294850c8a9b 0x264e18f82328acb 0x194e3df85190ca5)) (q (w 0x562550c475093d 0x185c23d4159801a 0xaec24986f895c3 0x1ec28a4ae3891e) (w 0x213e42782e095cb 0xda4160830710d1 0x12a450284be95cf 0x20d641a88be95d3)))))) (q (q (q (q (q (w 0x2bae26b833b09d1 0x1dc2576c4b50ee5 0x2aa42584aef896a 0x2bc628c87589553) (w 0x1442579c30d0999 0x66c38345118a2e 0x2bde050825495eb 0x11fa57cc21f1549)) (q (w 0x87c1a7856502c2 0x2bf61c884fe95f7 0x1dba57fc45311ed 0x2c0e0a38b018a32) (w 0x51a582c48f028d 0x1f414442118422 0x14d2583c0dd119a 0x2a9c1444b09896a))) (q (q (w 0x218c38e4aa781ba 0x142a585c4dd09be 0x36c21a4b0d8746 0x2c460b08480961f) (w 0x174a589c50f0dc1 0xbcc4784b158bae 0xa3a478c3f107ea 0x2843484b1780e6)) (q (w 0x2bac0db84d69633 0x2c760f786789637 0x94a58fc0a304a9 0x5841084b2182c6) (w 0x1502108c25504ae 0x196c4ddc4251376 0x2c8e3d387af0b16 0x1b7a592c2c90da5)))) (q (q (q (w 0x2ca63708b278182 0x16e424483fb0a65 0x20441a984f29657 0x196c33187871112) (w 0x2cb628c84b50a7e 0x1402597c209048d 0x2ac458243bd877a 0x8241de4b31955e)) (q (w 0x6041e48210877b 0xd9a108c1610952 0x1a42599c3ef0856 0x1a4259ac6a108b6) (w 0x143a59bc69d08c2 0x1dac0a34b3992da 0x9cc0ae82569677 0x2cfe0ca8706967b))) (q (q (w 0x1af25a0c747028d 0x7625a1c0d50192 0x23434f4b45830a 0x54c4624b47812e) (w 0x33c06a86ac918b 0x116422d86d29693 0x1a5c04787129697 0x1d9c0a3408f968e)) (q (w 0x2d3e18384ca969b 0x29c2540ca810a89 0xfc1af4a718746 0x25c1244b518592) (w 0x127c28b890e96a7 0x209c47585351012 0x6140e4490f8f2e 0x2d5e0f682a296ab))))) (q (q (q (q (w 0x9ec13e801d0321 0x884548825496b3 0x2a4603a8a9096b7 0x2d4a5aec34909d1) (w 0x138c27a4b5f9302 0xbf402c801296c3 0xb24186877085fb 0x1dc25b1c35d06b6)) (q (w 0x734401871d02a6 0x2d9e0bc81fc96cb 0x7f256ec4df15b9 0x2da6032806302f6) (w 0x2dae35381190db9 0x143a433c26310cd 0x1f44ba4b6d843e 0x23e60a088f896df))) (q (q (w 0x1925b8c37512f5 0x2ba25b9c1bd036e 0x6740e4813b0292 0xc436a4b75830a) (w 0x1d041b483810d06 0x1fac01687af06aa 0x15921aac307096a 0x2b323e6caa50f9a)) (q (w 0xd5626283550c62 0x137426184d50ead 0x1f32261c30708e6 0x28723e6c725043e) (w 0xe3a50ec5190a46 0xbb408784710872 0x171427c82a306de 0xfdc49f85451112)))) (q (q (q (w 0xbb4270899c96ef 0x13e427a85190a42 0x170c3cb88890a6a 0x16e24cec29f0b82) (w 0x14fc27c83b305da 0x170c42b88890a82 0xe0c4d84b798b7e 0x210408d89d10d06)) (q (w 0xa8c5bdc6d5105a 0x9ac297826916f2 0x1d4439a8b77133a 0x2de63ab84730dd6) (w 0x1e6629c8799053d 0x1e8c27a84e31439 0x17042e187971112 0x22245b04b7d896a))) (q (q (w 0x12d43e2893f143a 0x9ac5be82a316f6 0x1bac3a88b790f32 0x12d43ab849708e6) (w 0x1cd45bd8b7696c3 0x1e625bbc6eb0ea2 0x2dec1504799933a 0x195432485c50f5e)) (q (w 0x1bac3a88a1d0a6a 0x21024cec75708e6 0x1d025bcc82d0bb6 0x16e41c082e906ae) (w 0xecc26184ef08e2 0x2584412843907ee 0x2de449f856f0f8a 0x11cc39a8a1d025a)))))))) (q (q (q (q (q (q (q (w 0x11ec136869f0eae 0x267413485d70c2e 0x7c40fa81f70d06 0x1d443758497096a) (w 0x6ec38344c396c2 0x26760cd84d715d6 0x2d8628b895515e1 0x1b525bec1010da9)) (q (w 0x2dfe13e80fd81fa 0x145c2868b818402 0x24a25c1c2a30a7e 0x1c943f48b8580ee) (w 0xa7c12d88531706 0x17142b087af10ae 0x13d431d86310c66 0x10e41fb8470970f))) (q (q (w 0x2a8c28b86729713 0xa825c5c4df096a 0x145c5ad4b7f96fe 0x6825c7c961171b) (w 0x10c0ed8065035e 0x4b41b78b8f1082 0x76c0c284ca8343 0x8cc021888b060e)) (q (w 0x13cc4208631171f 0x6825c8c4df1282 0x9b434f8b91110e 0x1a0c5c5825b10a6) (w 0x13045c381e103ee 0x1f320d0c4df096a 0xa7c26588530316 0x18ec31885c51116)))) (q (q (q (w 0x1bfc0f68acd06aa 0x1d6424b84730342 0xd5626184df08ea 0x76c1b48185169d) (w 0x61457544c38086 0x1f365ac827b0346 0x58c1e4c3c914e5 0xa7c12d88531717)) (q (w 0x2de25c9c3550eaa 0x2e4c2de87af08e6 0x2dd426b4b938eae 0x12e419885d096eb) (w 0x150c27a84f70a42 0x22245ba84dd0a7e 0x16fc2e187a110ae 0x6745754b958b7a))) (q (q (w 0x212c13485570346 0x2e4c37f8b95053e 0x11cc37587510e6a 0x185c30a87570eaa) (w 0x14d25c9c35508ee 0x2ba4259821110a6 0x6640e481490952 0x11cc3a984d7030a)) (q (w 0x16f43d083550eaa 0x1bfc4d185c10f2e 0x11cc3ab8b93133a 0x1e625cac5bf10ae) (w 0x9140a484a90966 0x143438988530402 0x1cd428b8af116c2 0x2e4c1aa87550ea2))))) (q (q (q (q (w 0x16f42d38b9508e6 0x9b4443869e8b4f 0x169c14f825b10a6 0x284c40645a79726) (w 0x7d42eb8a1d04d2 0x185c375875103e2 0x215c2d3835508ee 0x1e662e087970b7e)) (q (w 0x2e4e4ce81ed0dfd 0x12a410087ff0e25 0x15840af87cd1526 0x6140cb865510b2) (w 0x137427684d70a6a 0x164c3ab875508e6 0x1bfc1aa84770c2e 0x80c38947ff844a))) (q (q (w 0x12cc2b0881f0f9a 0x1ffc4068aa30cca 0x7c42eb8a1d04d2 0x11cc37587511096) (w 0x1e642c987570eaa 0xd5423b86170b4e 0x1e662d381ed0dfe 0x11cc3cc8b930e49)) (q (w 0x11e22d3c5a70eae 0x14644e647998c2a 0x13d41778331076e 0x137c47488df0a7e) (w 0x175c28c8ab48f9b 0x1f343ffc80d0a7e 0x1bac3a8873509be 0x22242df885706aa)))) (q (q (q (w 0x2ada4e6c5a70b86 0x1ffa50ec5190a46 0x2e0c3d747ff89be 0x2bc431d86310ac2) (w 0x1d4439a853f0f9a 0x169c26f835508e6 0x29e437f47cd939a 0x12cc254881f0292)) (q (w 0x198c2ce888909ea 0xa7c42987cd0cca 0x27341aa875508e6 0x7623e6c5a709be) (w 0x185a534cae914d2 0x202423c82030bae 0x58c38988531506 0x19944c08a690292))) (q (q (w 0x7840f686ff0ffe 0x11cc37587510f9a 0x169c26083550eaa 0x40c36a47cd8e4a) (w 0x52437f8103839a 0x13d425984a9103e 0x198c2ce87af1112 0x2d8429f86650cb6)) (q (w 0x11cc151829f10a6 0x27343e683550eaa 0x842534c5a709be 0x8460b18ae90276) (w 0x12a40a48b7d0491 0x214c1508aa30966 0x26043d782110e26 0x1bfc50e86650cb6)))))) (q (q (q (q (q (w 0x7b40fa81f10ffe 0x1d4c3a884df14d2 0xd543aa84730dd6 0x8462d389cd0f9a) (w 0x22e21aac36f1711 0x240ad45a781ae 0x1f3640482470b0e 0x1ffe254817d15d1)) (q (w 0x12a457481810c05 0x273601087089173 0x58c57481810791 0x2de43d743c9903e) (w 0x8045bd85e294d3 0x1e8c28b8af10a1a 0x16f432482a316ee 0x12d426b818514d2))) (q (q (w 0x267439283c90eaa 0x13d4578854894f3 0x12d453c84dd170e 0x1d3a53cc3c90eaa) (w 0x107c18384390862 0x29f445e8a030712 0x2584445889310ae 0x1d6457886310c66)) (q (w 0x1d5c26f81a109ea 0x1d5425a821114f2 0x19cc578441f8792 0x61454946338a2e) (w 0x13741d985b909ae 0x150429b84b90976 0x1e5c31985350a7e 0x16fc2e085b110ae)))) (q (q (q (w 0x2674392829f0b7a 0x29e638986eb0e6a 0x14841a884b911b5 0x13d40108419065a) (w 0x132446f853f11d2 0x1ebc42b8889117a 0x16f42df85c31116 0x132220cc4df053e)) (q (w 0x236e26f88bd139a 0x1cd453c84190ead 0x107c42982110ea2 0x273612d8602883f) (w 0x29e637f8b7516f5 0x20c4549c0fd04fd 0xb342a28a790b2e 0x135c44381850e4a))) (q (q (w 0x14b429f42cd8dfe 0x137453cc4f50b2f 0x96c136869f059a 0x18c432d82a3053e) (w 0xb3620f8a690b7a 0x4ec0a48b5515d5 0x133a55ac9030952 0x14d429c84f905da)) (q (w 0x52c3aa8ab50966 0x135c0c281c902a6 0x1bfc375873509ba 0x22242e087970e26) (w 0x12cc55a414b8b86 0x52c56684f50eaa 0xa7c37f85c31112 0x16f414f414b8f42))))) (q (q (q (q (w 0x1d5c16688530296 0x13452d414b883e 0x12e43aa83770952 0x2b3419583510966) (w 0x173c15188e909ea 0x198c09c85c51112 0x14fc134826b0cca 0x1bac3a887350832)) (q (w 0x61c5b084df0422 0x22f456e84c90e4a 0x8443d0888b0f5e 0x165c20c404d89be) (w 0x196c0c3c4f509be 0x1d4439a804d0c62 0x137c20f86ff0422 0x214c20c404d8296))) (q (q (w 0x52c10887510e6a 0x54c24f404d809a 0x1e520a5c755096a 0xb3610e87ef00e6) (w 0x14fc29a83b10911 0x215c3cb88bf06a3 0x96c14f85bf0b82 0x1404100820704a6)) (q (w 0x58c3ac8af109fe 0x844375873508fa 0x1d04491882c883f 0x165e160836f06a6) (w 0xa7c12d8b8104a5 0x13e431d85c50b9f 0x127c0a485971336 0x107c3aa84b51022)))) (q (q (q (w 0x1e1c2d882110f5e 0x58c166441f9126 0x127c0a482cc9337 0x8444cd8755096a) (w 0x1d5c20f87250f0e 0x2bc452f42cd8dfe 0xd442a0441f8eb2 0x16fc2e088570f2e)) (q (w 0x13fc2808205053e 0x1bac39a875915e2 0x171414f43518422 0x13e452fc63b1337) (w 0x1d5425a88110b2e 0x8443d7835108fa 0x13442988930f0e 0x1d5c02682cd0e26))) (q (q (w 0x1d041b982b0859b 0x12243e585ef09f2 0x105c1d8874f0726 0x14fc2a084e10872) (w 0x16fc2e188571112 0xe2437587510e6a 0x94c0a481028563 0xac4151829f04b6)) (q (w 0x13fc2808201040e 0x1e84108875915e2 0x1502081c7af1126 0x133c2c085330766) (w 0x13e427082e706a6 0x215c3cb8889159a 0x1cd42df85c10b86 0xd4625a86eb0ea2))))))) (q (q (q (q (q (q (w 0x5341a885cf0545 0x204424f800d0292 0x40c23e8755096a 0x1ebc3c385b10422) (w 0x105c1d885ec8207 0x12e427088bf06a7 0x16fc42b84f909ee 0x16e21c9c5c31112)) (q (w 0xbb420bc26904d6 0x14cc29a84f5075e 0x14f419883528b63 0xe4c2d884b909d6) (w 0x170c42b87971112 0x1a7a1a9c5bf0b82 0x96c1368255013a 0x14041008353053e))) (q (q (w 0x1cd43ac8af109fe 0xd4e10886eb0ea2 0xd441c9c25b053d 0x340a4814d069e) (w 0x1d5425a8811093e 0x40c392835308fa 0x224c3c382110f5e 0x814158829e8207)) (q (w 0x1d6457884ff0a02 0x11f40a5414d8422 0x8443d78853029a 0x40c38988930f0e) (w 0x40e3ab82cd009a 0x8443a887350831 0x2b7444387248297 0x9b434f8b8b0dfe)))) (q (q (q (w 0x8440a5825b10a6 0x40c260847f1116 0xc7c4204103809a 0x1d3c3bf814b8cd2) (w 0x1d64108843b0762 0xbb4299414d8872 0x53424485d309f2 0x14fc19a84e30aae)) (q (w 0x11f43ac8af1117e 0x53637587510e6a 0x11c421c8b8d0a81 0x12043a984e51286) (w 0x16e41d987a28563 0x1d041b9894d099e 0x13e427a836f0562 0x1a7c0a68755096a))) (q (q (w 0x214c425826d04d2 0x13437587510e6a 0x43c32d86490c62 0x16f414f825b0546) (w 0x127a026c7570206 0x137c0c3414d8ff6 0x18c410887510e6a 0x13602681030cb6)) (q (w 0xef444984ed0f91 0x8443898853083e 0x1922081caf10eb2 0x20420c3c53514d2) (w 0x1f041d8840305d2 0x24fc2b7877f0f8a 0x9a42eb85fd16f2 0x1d5425a818704da))))) (q (q (q (q (w 0x1d6457881030792 0x1bfc10886eb0ea2 0x14d2158c04d03da 0xb363fc87970c66) (w 0x14342a782010f99 0x209c29a85170a46 0x13744ee43518f2e 0x18cc07e853f04fe)) (q (w 0x17042da86610542 0x1bac3a882cd06a2 0xd4e38984970e4a 0x19ac42b86330a7d) (w 0x1b5408082a08763 0x19942e289810492 0x5241d886330a7e 0xd4c25984ed0952))) (q (q (w 0x7c41e4871310a6 0x1340f686ff03ea 0x127a080c7250562 0x1f040acc81102b2) (w 0x163c2c38b590b6e 0x14342be854f0402 0xd4e25a85170a46 0x27420acc4b502b1)) (q (w 0x24fc416884103ce 0x153c2c381590f82 0x9041a9818704d2 0x7c410886eb0ea2) (w 0x1a0c0f686ff03ea 0x1d5c158804d03ee 0x2a4c1504187896a 0x135c2e28561030a)))) (q (q (q (w 0x2a8c29a84dd0caa 0x61c42982cd0c66 0x1d5c0808755096a 0x3543a741018e4a) (w 0x158421c827f0cd2 0x1b5442085450ade 0x1d640c284d30086 0x58c23e81d903ba)) (q (w 0x1624291857a830f 0x1f043cb81590a6a 0xac625a893f0ff2 0x17142b0880716fd) (w 0x153c2c381590c46 0x7c40f681f50562 0x1d443758211009a 0x5245a2827e859b))) (q (q (w 0x1e1c150849f01fa 0x195432485c50ac2 0xac416685230a6a 0x78410886eb0ea2) (w 0x7b437f81f503e2 0x20b2158c4b5009a 0x1f0449f88411326 0x9a42a7858702b2)) (q (w 0x1d5424084fb0562 0x1bac3a88241030e 0x7d40f881e10422 0x7dc34181ed0dfe) (w 0x4043928757009a 0x61e19884f282b3 0x175c267894d0ba6 0x14e4291852105d2)))))) (q (q (q (q (w 0x215c3cb88110a6a 0x1fe444487c10b8a 0x7d449f85450cd6 0x133c27942b1896a) (w 0x2044464859705d2 0x170c3c387971112 0x1bac39a85bd0b82 0x1d02166c4b50422)) (q (w 0x127c162814914a2 0xd4e25a82111022 0x6402183590e81 0x64417481db0042) (w 0x192413f88c9030a 0x18843c385610bce 0x13bc26783530c46 0x148c2be858f03c2))) (q (q (w 0xb3415080fd03e2 0x84415881f50eae 0x1a0c39a87510dd6 0x1340f686ff03ee) (w 0x55c42182d086b3 0x844408849f06a6 0xd5446442d1896a 0x18c4324854309e6)) (q (w 0xb4430d878710ae 0xb34150810f06b2 0x78429185d70bb2 0x1a0c0f686ff03ea) (w 0xac425a871303ee 0x1d5c081847d0eaa 0x1c940ac88530202 0x1d443758211009a)))) (w 0x2cd8e6a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(10,515043509127709532471063355532),(20,66498447071048940483936400),(23,11677712430),(32,193138595101796550231355113478),(38,14362001456),(48,53199082463666751791022216),(71,963870386016215063),(96,133606435250206),(121,990895282853224588),(122,1058466322915647630),(126,963822552831238171),(128,1017931176013021270),(129,8929188002057010241585),(137,5756068777307792465944),(156,14905419600110310195234),(165,1058466873409716319),(166,468430992672800806),(170,255045873673483133110347685898),(172,963872587120459862),(173,10847144907794660253702),(190,128104850071694),(195,1657384043480326221),(199,19949416053143706691256326),(200,10994736874783114616842),(201,10994736881380184383498),(208,73450582433776573786939478),(216,1058470170803519662),(231,423364206314962958),(234,100067437764751),(241,14905419600110645796898),(243,1058459725644292241),(261,1378133375436881971),(262,1378164161762459699),(263,1378164162030895155),(264,14362107990),(278,130870500135855105277075476),(281,113813010899089),(286,12685099164),(311,133604085973038),(320,423370803921633306),(331,34760011924705551143452694),(332,3468402267055859392541),(344,255045874854263915458274402338),(347,1040457423172321486),(358,963872582691274838),(360,59489565406797311764222878467513565239),(361,12027736546106405347334),(378,15638077608),(382,114910240563337),(384,119308287082633),(388,2028466291749516073564784185065478),(389,127008090284233),(393,19441987909594579362542394847122489378),(394,118761685475478),(395,6775141880085588885621298107613254),(413,129207784546474),(416,1067478470241165512),(417,833262699832221838),(423,1094477526137757862),(424,4694637656304143827572401505758545078248603682),(447,1026937277300465809),(455,3689772203689250406434),(457,21476352048),(458,1522279352254496851),(480,1094503367748239538),(484,127008761110703),(491,4243179026750311424050),(494,35063091988392191936053318),(523,4021768550024229625890),(525,1630397080600928354),(526,8966104026902922125513),(535,15638143153),(550,1026942225773822109),(551,129207784677578),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,15705358563),(576,16242229475),(577,16242262243),(580,4021863132213474132002),(597,1044962122311188519),(606,15638249640),(607,15638003880),(609,896331460222980056011221336171),(615,4317029045194266574882),(621,1058470170803527855),(626,8671005660219488985293),(627,15906717868),(628,15906472108),(641,1860050425496617010),(648,1094498968359288949),(659,16443654324),(660,16443408564),(664,1657373596508954672),(674,3539038),(675,1751936541212622854),(676,24764121196),(677,1769950939722104838),(678,1053963822531436699),(679,14315123789751604543522),(680,282280554242613596177798856738),(681,1823994135250550790),(682,1842008533760032774),(683,15089887040847405711394),(684,828762946816860199),(685,1508763056686546982),(686,468418345470132256),(687,3514655),(688,3547451),(689,133605092802710),(690,133605830852786),(692,3383583),(694,2744607),(695,7718289500),(696,3547423),(699,3318049),(700,3350817),(703,14794739135668052885538),(704,247614002861602096447494873094),(705,3187043),(706,133606032556210),(709,3514715),(710,3186987),(713,3350827),(714,1445681871819456550),(716,1400645325454360590),(717,2482270),(718,3547439),(719,3186995),(722,3187015),(723,103366643851421),(724,2974007),(725,117659421892654),(726,4280131071041889566800),(727,423388948615282714),(729,51681006338074),(732,32946327961798488759795746),(733,16443482301),(738,3547457),(739,14647165200672710262850),(740,25300500512),(741,3285347),(742,3318091),(744,14942313105852063088706),(745,15052993570294320398402),(746,10551929453568162258970),(747,1842027226665984034),(749,129207784661199),(750,396364600662482975),(752,8966176092744169619654),(753,51681006338090),(754,1058466323251216591),(755,3514703),(757,14942313108601580388418),(760,1526756559844098054),(761,71032878431571747421151432),(763,3449175),(764,100949254004974105169363023),(767,481935743771099215),(768,3416411),(769,12349530278),(771,11437373169657520209951),(772,247616118703174372530829410332),(774,25502318699),(775,202317321011280),(776,972878685320454280),(777,2150183021712667094620374800023562),(780,21476155448),(782,6308692000),(783,73752592536779443454320793),(786,3023211),(787,3416427),(789,3481963),(791,114363102478407),(795,125359158403281),(796,8486470664938361307336),(798,15237533085669964701778),(799,203417369329714),(800,3449203),(801,287236849347507371761057022026),(803,27506272499040244306853919),(806,29058596896),(807,4280113056093288579128),(809,4243161012903638253624),(811,133605831172309),(812,21475098649),(814,3121246),(815,51681006272538),(819,119858445148206),(820,14765744330),(821,3407966),(822,9039926970414610825272),(823,13356541721272637874250),(824,4243215057748501389391),(825,16376553698),(829,134706080940236),(842,1360181098931675150),(869,114910240571529),(881,124531165786924524212076578),(892,8707921672962785788108),(894,118210788794518),(896,133605361270938),(897,1094493471136932041),(899,12617998506),(900,2028384577127457100133599765872650),(955,1094495120471548102),(956,11678122033),(957,196819561537603),(958,196819561537571),(959,522480785271013458),(960,113813011112078),(961,129207783759947),(962,11142049619144025038865),(963,3383655),(964,2629919),(965,6308626464),(966,10551947470165694996502),(967,103366643826839),(968,986402131606118542),(969,932357836364963985),(970,1058448728716075162),(971,3449209),(972,222109000056931),(973,175925618802705),(974,1094503917638443206),(975,1026940026482163865),(977,206715971493976),(978,8486484160886587252763),(979,3506270),(980,2842718),(981,3468397745861227175958),(982,423355959239426062),(983,3383390),(984,57180913598520),(985,3088695),(986,7181418588),(987,3837386686476415598630),(988,522474188201197638),(989,1094503917571096746),(990,63777983365176),(991,12618090910408166268998),(992,3481959),(993,8486326530506415726742),(994,63778587394136),(995,133605831114962),(997,1058466873409683663),(999,4280113056093288464422),(1000,1040456873416392902),(1001,1094495670428688586),(1002,8412692695292820635790),(1003,94909679945352030904270907),(1004,56631157719088),(1005,133603012305049),(1006,8523418188582915293334),(1007,8966158066798841749654),(1008,1035945575932575886),(1009,129758144512043),(1010,1058448728514674830),(1011,11142297321521979711530),(1012,1094477526137757846),(1013,486445937515118606),(1014,423369154989801494),(1015,102816619479190),(1016,1058439924568932382),(1017,101167351095319),(1018,100617260548135),(1019,108205613165563492789141574),(1020,3440734),(1022,10551947470165694996494),(1023,1040455770481934478),(1024,1040440377856114857),(1025,11142315338119512449038),(1026,113812742217870),(1027,34458075451054643992690728),(1028,170427993702438),(1029,16443408569),(1030,25502253109),(1031,8412710711340798976150),(1032,196819494387782),(1033,486445940266696752),(1034,481941790883512368),(1035,133603280773274),(1036,1040450275608510671),(1037,2629947),(1038,247613398288011824690650169360),(1039,1044962122311065775),(1040,3468204076233776087054),(1041,129208119345182),(1042,3481935),(1043,3449143),(1044,25568935968),(1045,517963988148158493),(1046,14631485535),(1047,8523413685532976595112),(1048,3416379),(1049,86322065391674),(1050,23287717980),(1051,10551893412126692425745),(1052,1026942225773895887),(1053,1040449725382910154),(1054,3481903),(1055,125358554357967),(1056,14362984543),(1058,63777580449824),(1059,29058531360),(1060,4243016880121228558358),(1061,2621481),(1062,71032915316044996990574763),(1063,70730646931632093518160014),(1064,423364756406321166),(1065,117659958689849),(1066,1040432131183337622),(1067,3416445),(1068,963869287847886934),(1069,14315123807345938333762),(1070,16309330098),(1071,120411020517526),(1072,1058448728581857446),(1073,1062978718233223343),(1074,1094504467595583658),(1075,51680737886240),(1076,27506309415048039130251290),(1077,1094503917571162290),(1078,936862535235518608),(1079,15369683039),(1080,113261375381550),(1081,1044962120432017583),(1082,1040432130981970062),(1083,8486484121853924925523),(1084,196819494158374),(1085,1053905541636317214),(1086,1089999759597133854),(1087,16309330130),(1088,118761685950614),(1089,14430150809),(1090,1035930179346415643),(1091,102816686727321),(1092,3481969),(1093,3383659),(1094,517972787932627018),(1095,1414189110826229786),(1096,1053962173465280654),(1097,3383667),(1098,3039553),(1099,12416630957),(1100,1053962723422486682),(1101,63777848885280),(1102,3121515),(1103,486447590205521994),(1104,203966655561808),(1105,3039543),(1106,56631157784632),(1107,102816753819802),(1108,25300992108),(1109,522476937382953016),(1110,265743167696142362),(1111,247613398103517356855681695750),(1112,247607957051759260403119505414),(1113,206723823337528),(1114,3416435),(1115,1053944579131490446),(1116,127008761110694),(1117,8634098642579275219111),(1118,199018786078794),(1119,25502310492),(1120,13208332681418425950255),(1121,481935741623328794),(1122,31435871654542306642878486),(1123,4243179026750512758839),(1124,206715098955832),(1125,13651108582383788974135),(1126,120960977617083),(1127,3984978658961421320218),(1128,103915594293390),(1129,96218677321870),(1130,1414193508872806426),(1131,3984978645767281827866),(1132,98967590600734),(1133,60149737274712662657345770250830151714),(1134,1058466323049865370),(1135,25502244956),(1136,8412683686994054316182),(1137,1035946125889749142),(1138,118211393167510),(1139,1094495120404332698),(1140,202317320814640),(1141,3449191),(1142,125359158419656),(1143,65288783422205408773849233),(1144,8412710711340798935190),(1145,120410617782426),(1146,99517681959056),(1147,125358889951436),(1148,12416557208),(1149,1026942225236975816),(1150,1693416687648833561),(1151,7969961829225159319755),(1152,1914089222441615402),(1153,8560329705972183711912),(1154,1914056233065988110),(1155,1035928531555958934),(1156,3514711),(1157,16616688732438838669006218255830958086),(1158,126457998663854),(1159,127248408100490533333819430),(1160,1094477526070509718),(1161,1094477526070542490),(1162,123615100291544634567647238),(1163,65288783476248604570755208),(1164,21475295273),(1165,119311374598343),(1166,1094495120471548054),(1167,133605831188693),(1168,1094498968963555482),(1169,1058466322915647686),(1170,21475270688),(1171,10551929440923711389721),(1172,1094498968359362743),(1173,133056142303399),(1174,101167352160406),(1175,63228227551288),(1176,103915929821340),(1177,247615514018881117783834509318),(1178,127007620407462),(1179,1099011915513651410),(1180,8634067138824709456076),(1181,62871485144761566481203340),(1182,2028466291749516060052333485178886),(1183,3473502),(1184,58830852178000),(1185,125358889861273),(1186,2028466291749552967052931537059846),(1187,134702725243050),(1188,86441664356061815668711446),(1189,1040449725517127830),(1190,114859759230007490814427170),(1191,534850549165912247018506551433),(1192,32039412254177977467748358),(1193,24696946729),(1194,1099011914909311159),(1195,134156727762995),(1196,423381800648753166),(1197,133604756594739),(1198,423355959239458838),(1199,126455716888743),(1200,7785513054),(1201,1053945129088696474),(1202,63778922938460),(1203,247615514129584102423453556770),(1204,133605160050871),(1205,134156727763099),(1206,128657021952174),(1207,1711543786435682336),(1208,14315123789751940145186),(1209,122407096840658888262115334),(1210,118761685926067),(1211,27649802332),(1212,125359158263965),(1213,58830180974640),(1214,8006855317920656318642),(1215,102816485294234),(1216,3547447),(1217,423386197420032025),(1218,990910679237206161),(1219,1382641371768242182),(1220,8486475169637500305608),(1221,1950088878576943126),(1222,118211594469465),(1223,8486466158589753508040),(1224,819754099772031030),(1225,1058466322848276625),(1226,2028456387322359838346025126608906),(1227,1058470170937868475),(1228,1950089428668399638),(1229,29058596912),(1230,129207784399023),(1231,1414162721943052317),(1232,116010826260658),(1233,25503309940),(1234,121510666248348),(1235,21476286496),(1236,129207314825421),(1237,133605831123122),(1238,12765561280205473407007),(1239,133605831155925),(1240,8486488679886492393677),(1241,8634058125577939419334),(1242,8966176069101918019757),(1243,12765628834200219279389),(1244,7600878243190485016591),(1245,940939010906204986586681794586),(1246,127000640020519),(1247,1058449279075868826),(1248,1094503917571219669),(1249,133605831172274),(1250,1035927981598785678),(1251,124807925784691),(1252,12617969311018801094687),(1253,8670987648019868516461),(1254,12282282041),(1255,1094503917571113162),(1256,1058470171944542412),(1257,990912329042026706),(1258,120960976511003),(1259,118761685434451),(1260,1558295504352436253),(1261,3039579),(1263,229255959904348),(1264,1693555777816100905),(1265,208914994782300),(1266,14497276102),(1267,1666456668710273139),(1268,1089999768255258822),(1269,8966176092744169717970),(1270,1094504467595583690),(1271,972895730301067417),(1272,12322848430735546228806),(1273,127558852821063),(1274,1378133375638200343),(1275,8412701699742960402574),(1276,120960977617053),(1277,118207567044679),(1278,1630361895557636173),(1279,1094495670428696791),(1280,1040450275608510665),(1281,208914927673436),(1282,127008761258150),(1283,16443408573),(1284,73450951463264434129682638),(1285,226503153811488),(1286,129207382008015),(1287,129207382008013),(1288,15772377293),(1289,1693417238881042481),(1290,1094478076094898330),(1291,1044962122311000233),(1292,202317119479885),(1293,1914087023150121030),(1294,35364843809933331624427554),(1295,114363101438023),(1296,63227824635936),(1297,127008090284239),(1298,1044962122311327951),(1299,8486479672687237652682),(1300,1058466323519676623),(1301,120960977592525),(1302,8670996651920655474888),(1303,118761685901513),(1304,1040445877025063113),(1305,10551929453568162258958),(1306,34458075464566542386429992),(1307,1026942225639629000),(1308,133605361270971),(1309,1058460275534569670),(1310,133605160050838),(1311,86441553801713007995387935),(1312,133603213525146),(1313,1801471740409708595),(1314,1630427871154364490),(1315,133605428519069),(1316,127008023109787),(1317,1040456873416532166),(1318,8670987648019868377263),(1319,12618090910408166268950),(1321,133605831172283),(1322,1040428282691272873),(1323,10551947455322220896270),(1324,8523422699330979070151),(1325,1360178899908419598),(1326,1089919492093640734),(1327,24763629616),(1328,114363102445643),(1329,1094498968695120082),(1330,233653402353738),(1331,103915862720668),(1333,1035948325248549014),(1334,231454983127096),(1335,1094498968963571890),(1336,8966144560948835467414),(1337,1040432681274695830),(1338,16443449524),(1339,1040455772025569454),(1340,1711570175788523568),(1341,1040450824827379878),(1342,13651113095330943262802),(1343,1878064824006098994),(1344,423364756406353958),(1345,11437499272096421175334),(1346,125908511481958),(1347,8412692696942356586638),(1348,3652689537967054733318),(1349,11584821018158692687911),(1350,1058470169796755610),(1351,203421664567378),(1352,16376553623),(1354,126458401571015),(1355,113259361722383),(1356,13825851438),(1357,100949106390486919353589774),(1358,1657381842778980369),(1359,3468343696068628963350),(1360,13208386729564038815782),(1362,133605830893746),(1363,120410080772283),(1364,1040455773099507878),(1365,1094503917571063974),(1366,1094503917638443174),(1367,102816753819818),(1368,101716571013289),(1369,842269349196808334),(1372,100949253964441708053258310),(1373,1094501167718318230),(1374,1026938926702100680),(1375,133054732345422),(1376,133056611393642),(1377,133050571595792),(1378,8486321992267675230262),(1379,15704367134),(1380,125358554357905),(1381,202317388111920),(1382,202317388111919),(1383,65289410570967669760229521),(1384,945869184734249055),(1385,486447590205538346),(1386,981843547941068830),(1387,104576031423286146071388186),(1388,1035946675981107400),(1389,15638143144),(1390,1630361895557357615),(1391,1094503917571219657),(1392,224308023345251),(1393,129207985979598),(1394,133605830836379),(1395,4219253764885110406635521900691482),(1396,127008760987814),(1397,129207784276138),(1398,133056342933609),(1399,128658296356969),(1400,133055269216342),(1401,13355924648408021327914),(1402,129205234262191),(1403,968375087236792473),(1404,1094498966815842487),(1405,73450877460089516103991465),(1406,13651113095330339184727),(1407,1026942225639727261),(1408,16242221173),(1409,1089970077414260853),(1410,124806650757288),(1411,120960977436859),(1412,206715971493944),(1413,7453326878976280207414),(1414,1099011914909573335),(1415,990912328102273181),(1416,1089995916675719335),(1417,1098993769745629214),(1418,247613398103517356856889974818),(1419,102816283967639),(1420,968374535332282392),(1421,129207784317098),(1422,79168125919262),(1423,118209849516210),(1424,1040432681274720431),(1425,8965919312239735300122),(1426,927798153926205470),(1427,133606165790750),(1428,127001244287006),(1429,7626473246008580983934069625913378),(1430,4243237582344379162703),(1431,11437499272096421175318),(1432,8375664084311025746090),(1433,66801232180508277658476742),(1434,119856968753176),(1435,113259898986520),(1436,9003105611335123484846),(1437,1053941280395296874),(1438,824254950418882710),(1439,103366643802285),(1440,927840490828922958),(1441,981870484633411611),(1443,963853886832238615),(1444,85768014356507),(1445,13825204315),(1446,1035926881885814886),(1447,1630414672786972714),(1448,826975079550868842794516340767),(1449,11437373169657520111647),(1451,21475221536),(1452,94911671576630320557309996),(1453,134156727550135),(1454,15906209933),(1455,15975272211790069809183),(1457,6774904233074746505169469876854798),(1458,747786514375139103323181146126),(1459,101716705263788),(1460,62870562861605474578579596),(1461,126454038577185),(1462,1099011913835569335),(1463,14497276083),(1464,481936842477142033),(1465,8744693534779314937998),(1471,792376533715117477120902103090),(1474,1094498966815826071),(1477,127005942538415),(1479,124829228619986729459089515),(1480,64684025391506263173300304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4410185d70bb1 0x17142b0878716fe 0xb3429a86550c92 0x11f43aa84b50562) (w 0x56438988530206 0x1d4439a87250202 0x1bfc0f082110dd6 0x1340fb868303da)) (q (w 0x284c29f41018eae 0x19ac3fc88570f2e 0x58c23e885315e2 0x5320acc1ed0dfe) (w 0x21040ac8755096a 0x7640ed81490086 0x844080899d0336 0x1a0c0f686ff03c2))) (q (q (w 0x4063ab804d03ee 0x2814258804305b9 0x2e3c3a0414d83ba 0x258429f8b2d0cb6) (w 0x137c0d0875915e2 0x7b437f81e10422 0x40402681f70d06 0xf240d0c75502b3)) (q (w 0xac602681ed0dfe 0x14fc25c832d0625 0xd4445e8543101a 0x19ac3fc862b10ae) (w 0x2102166c4df127e 0x3f432642d18086 0x61426488cf0c5a 0x40c16682d103b6)))) (q (q (q (w 0x1bac3a8873509be 0x7d40f881e10422 0x7dc34181ed0dfe 0xac44298713009a) (w 0x236a07ec1590202 0x19ac3158857101a 0x14fa081c4df127e 0x20242d0820f0a32)) (q (w 0x8944c0865b0afe 0x132442c862d1116 0xb440ed8185032a 0x1bac3a884df0206) (w 0x4040fa81f10422 0x3f439282b10e26 0x1a0c0a6815f0292 0x7b437f81e103ee))) (q (q (w 0x2e4207ec1a1009a 0x174c3a084b906e6 0xcb42eb83b70466 0x20342a1853f060e) (w 0x19ac3158857117a 0x1bac3a88735127e 0x7b437f81e10422 0x137c02681f70d06)) (q (w 0x201442041038202 0x40c16881dd094a 0x1a0c0f686ff03c2 0x3f423f804d03ee) (w 0x1322026c1010982 0x3442a340fd8c56 0x40e06486ba8203 0x14fa0a6c4df15a5))))) (q (q (q (q (w 0xc7c4164159913a 0x7dc54e41a19082 0x215c30089ba8423 0xb3601681dc8563) (w 0x9fa168c4491455 0x5240ec418d831a 0xd4610485b28627 0x22ca1a9c1ed0f15)) (q (w 0x62c2f143558f2e 0x11dc28e850086b3 0x154a1d8c6150272 0x1b5201dc03b006e) (w 0x2a9412a43bd811e 0x106651a827a8807 0x107e118823504a5 0x1b1a275c15d0c05))) (q (q (w 0x98c35944ef8a32 0x15ee1c8863e8a3b 0x2642107c987041d 0xa3a2bec2910526) (w 0xf9a2bfc2891262 0xba2c3c2a70556 0xb40a481c503ba 0x4cc10741c583c2)) (q (w 0xc60188820841f 0xa3a2c7c2c91181 0x165e0cd828b14ce 0x76a018c1eb0061) (w 0x16d60ca85b183f2 0x1a5a2dbc9b90d99 0x1a422e7c26304da 0x17661e6808f0122)))) (q (q (q (w 0x7722f6c03f0215 0x13522f7c1fb02ba 0x54c42845fd945a 0x18ce3b781468c43) (w 0x1872326c2630cf9 0x17fc39e469f84c6 0x1b32375c2ab0e6e 0x96c57b469f8d3e)) (q (w 0x1e8610085b28dff 0x197c2af81c30ff9 0x1f2606a87a70f16 0x95a3e6cb110c05) (w 0x1c523fdc14904b6 0x295a421c74f012e 0x35438648518abe 0x22ce01280ee90a7))) (q (q (w 0x26a460c27311dd 0x7b4433409b8ace 0x16662cc824a8acf 0x2362467c2c90945) (w 0x1d2a46dc2930522 0x98c38848ef89be 0x261e13189909263 0x3ba4dcc17502cd)) (q (w 0x2a0a4ddc2950372 0x30a4eec2091516 0xc442144a1382ea 0x6ac0a3431181a6) (w 0x28d65848770945b 0x223a528cb090e59 0xfc367488f8192 0x40c3924a578e46)))))) (q (q (q (q (q (w 0x299e3ae81468207 0x51a534c2c1095d 0x23bc2a14a8b8d0e 0x13bc3d186c29527) (w 0x292c18587d0953b 0x2a8e24b82db150a 0xfca552c491094d 0x32c3934ab585b6)) (q (w 0x2744964ab78d6a 0x2bdc03780be925b 0x59c3014ad38142 0x2b0626f8ac09623) (w 0x296a596c4df12c9 0x1b040a34b45907a 0x153619c854c96ab 0x169a0dec1bd16b9))) (q (q (w 0x9042ec4b5d8522 0x2a6e22e8a9a8bb3 0xc4255cc4591571 0x1d43c7431188b6) (w 0x117622e8b508f1f 0x2872384c1310e11 0x88c59c4a1d826a 0xc608d80309673)) (q (w 0x242a22bc45716c5 0x118454f490b8266 0x2bee09e8afa953f 0x2b5a4acc45912b1) (w 0x123450e445988b2 0x2b5e0d5819e943b 0x19da592cb250db9 0x44c3484117822e)))) (q (q (q (w 0x44c08881168227 0x45e164875e8223 0x2b2a5a8c3e5149e 0x161c39a4b6189be) (w 0x230e06788c28b0f 0x21825b1c1bb15d5 0x4521486182ba 0x1ec44978aec8003)) (q (w 0x127c00685809487 0x16060cb81da801b 0xe8c4d488f71311 0x2dde2dc853e96eb) (w 0x1ab436b843f1185 0xafa461c6cf0dbe 0x223c3ba4a019402 0x19e2447c6c70e62))) (q (q (w 0x44408986ad023a 0x44e10e8b1e8223 0x2c7a08ec195028d 0x28c42f4b798442) (w 0x7260f681c896f7 0x1f0e10f87c31221 0x2df610e80a3120d 0x9625bfc52f0541)) (q (w 0x8741444b8180fa 0x16562ca82a29707 0x2e1e04081270175 0x1fba5c4c3990a1d) (w 0x49c0764b8d8146 0x1fbc0ae814681db 0x24a44aa8077092a 0x96c23987ce971f))))) (q (q (q (q (w 0x95428a85170292 0x2ea3e7c50f04b2 0x1f3a180c0bf0602 0x4403147cf896a) (w 0x2e4e11089c29723 0x14125cac31f0fc1 0x1b7a5cbc133026a 0x9525ccc6d30bfe)) (q (w 0xfc4014b9b84e2 0x16f45bf853c973b 0x1f44d0453d8cb6 0x2dfe0d288069343) (w 0x29c2572c07915c9 0x117c3ab4b9f8146 0x11843a14ba18dbe 0x27da5a5cb4b0dae))) (q (q (w 0xf541ee4ba3863e 0x87c40043cf879e 0x1b6c230874687ab 0x1b74230874887bb) (w 0x2e9e08c869c974b 0x7740ef81790239 0x1d7c22d86dc9753 0x1b6c22d875c9757)) (q (w 0x11fc03a89c2975b 0x11fc11084029387 0x1cc38049c39386 0x1f3a380c9c3063e) (w 0x117c36e82210752 0x1c064208701009a 0x11fc4d488f712d1 0x1c041d1887f1726)))) (q (q (q (w 0x1c04051882c8e03 0x11cc16087b88f9f 0x14541fa83f70a2e 0x8841d389690a1e) (w 0x2ebe1f483669387 0xde441f839911c1 0x1f3c4e18baa9763 0x202a380c701105a)) (q (w 0x223437047cf880a 0x117c36e49c38dba 0xf6c31e47558eaa 0xf3c3d187b90c92) (w 0x12d4370887d0a32 0x1c0402683cf88be 0x12042ed8ba10eaa 0xf6e420882d0e02))) (q (q (w 0x23821e7c3cf1741 0x263231ec8e5157a 0x29f429982c10712 0x1e1c44987971022) (w 0x12d423a865b0cc2 0x23fe47f843091c3 0x1d9c3b7888d0ed5 0x263618383190c7a)) (q (w 0xfdc4c684650cd1 0x28c1d28b7b11c6 0x1d8a4c6c3db0e02 0x2eac44689c308b6) (w 0x130c23a868c9387 0x1e1c44586671022 0x19240f081ed03ee 0xd9c46488150582))))))) (q (q (q (q (q (q (w 0x270c59a830704da 0x2d2c5d583f70816 0x130c561481589be 0x1e6c152853503c2) (w 0x1e1c2e286270c92 0x96c25086230c36 0x954160810f0292 0x27942388259120e)) (q (w 0x1c0426f881516de 0x2eb4051863d06f2 0x2eac25a8b4b07b6 0x1d8422d86de8c37) (w 0x1e1c088853c8f37 0x4c25087b7017a 0x1e4c0a4815d04b6 0x241c12c825500e2))) (q (q (w 0xd9c5b783f10582 0x114c19c846908ca 0x2eac25a861b0872 0x28c31e837911ca) (w 0x137c5a583db175a 0x238a234c98d0f36 0x28c1d289a913a2 0x11a41ed87010902)) (q (w 0x297422d86848943 0x3bc409811103ee 0x1bc1fb840b08da 0x96412d83f100f2) (w 0x79c0eb82571702 0xd1425a87eb0cce 0x61401684dd0692 0xc6c19d836909aa)))) (q (q (q (w 0x2eb4051863d06f2 0x11a42508bab1696 0xd261ed87010902 0x2c041edc8e11405) (w 0x11a63b3876f0ed6 0x1d2a250c4610e99 0x1b8229ec6df08c2 0x14641ed44a18942)) (q (w 0x186e2048a2e87b7 0x1c063b1845b0dc1 0x11d44468a1f0f71 0x1e4e3b7876b1602) (w 0x1dac58084df0b59 0x189427945ad896a 0x228453e4625898e 0x28c53547b789be))) (q (q (w 0x12841368a208f73 0x40c46b87248fd7 0x564265410388be 0x1b3c370818b0a32) (w 0xb5c52541038206 0xee41d482bf0906 0x235c0b185aa82b3 0x31c039807904b2)) (q (w 0xd2446684330d9e 0x19a40d08ba1060e 0x4ac0814813905a 0xb5c2d5896d10da) (w 0x120c15f84710792 0x204c1d4839f02b2 0x68418c8ba109be 0x13422f8669060e))))) (q (q (q (q (w 0xd24420886f105a 0x5660f681cc8207 0x28142ce85ab0292 0x150c23986650792) (w 0xc1c01684df113e 0x248c1b3836b1742 0x112422382bf05ae 0x21bc41681030872)) (q (w 0x292a081c3491082 0x28c2b141a1954a 0x28ec3e884830ac7 0xb6c511840911ee) (w 0x40c1a48497150a 0x20561d288cc9027 0xe8c1f484830fa1 0x1c8c23086ce911b))) (q (q (w 0x40c2368b7a9143 0x7f400a811091af 0x23e40b081630fd6 0x2b4412a82590fbe) (w 0xcf4051807901b2 0x2cdc44684330862 0xfdc205840911ee 0x40c1a488d708e2)) (q (w 0x211a088c81307ba 0x283c47b47eb83da 0x40c08888d708e2 0x13d2088c81307ba) (w 0x21c4259888903da 0x280c1e484a70cc6 0xd2429e848309be 0x224c4bb46638942)))) (q (q (q (w 0x21c6227847309fe 0xe2421585190cc6 0xb643bb83ef0942 0x112422388f7057e) (w 0xd241ee81110872 0x204c5a588130206 0x40c2358b7a8207 0x1a0a088cb4b1082)) (q (w 0x198e0f78b1d08be 0x1c96392845f0d9d 0x125c54288f71445 0xd24088810306f2) (w 0x137c2a488e89027 0x19e40fb836f1742 0x146408181110702 0x52c026845f0dc2))) (q (q (w 0xd222a4c813105a 0x223608184631446 0x2234416886f1071 0x15262a481110206) (w 0x18c42d5866311d1 0x131c259888b10e6 0x137c5c984730c4a 0x10c45d0830706c2)) (q (w 0x20fc41c839d0bca 0x1524409882d10de 0xdbc1a481110702 0x118438841038206) (w 0x14da088c1030d9a 0x102c59b82671152 0x137c1fb81111082 0x12aa1a4c5190a7a)))))) (q (q (q (q (q (w 0x20a429f44618966 0xd24238810f0957 0x137c08882630a32 0x140a1a4c4a10a7a) (w 0x14dc4d486490712 0x18fa281c3f711ee 0x16f41f888930712 0x43c42482a10116)) (q (w 0x1464104850308e2 0x225427f450384c6 0x228440a88408a93 0xf7442083490a06) (w 0x23a21a4c1110942 0x2102281c1f714be 0x11ac1d285ab93a6 0x23da1a4c3491082))) (q (q (w 0x98c46345e58632 0x16b62d687668c4b 0xfdc2f287930ecd 0x10c2331c4831546) (w 0x198e1a48663175e 0x198c49183e90f95 0xe944e946638692 0x117c38946638cc6)) (q (w 0x1b82389c1030d9a 0xee4466479388be 0x68439282d7057e 0xf3c37086dd118e) (w 0x120c026826308be 0x21bc1a482d10e26 0xf3e331814b0cc6 0xfe42e0848914d9)))) (q (q (q (w 0x81425588450542 0x1b24370851907ae 0x43c22f82630da2 0x1c4c1e78471009a) (w 0x2a8c2d643cf8cc6 0xfdc47b848f13a2 0x1d9c25a87b687af 0x20fc3b78b010ed6)) (q (w 0x20fa255c389072e 0x1f2c4e88397091e 0x12ac47f45ad86f2 0xf5c2d684831546) (w 0xd241e7837906de 0x2bc428c879287af 0x20fc1cf88cc8957 0xd241eb83cf10de))) (q (q (w 0x117c31286e08693 0x1c4c1a4804d0e4a 0x266c322434987ae 0x1a0c22f8678879f) (w 0x1b3422d871487af 0x238429f445f8206 0x20b455184df1756 0x1e6c38085191696)) (q (w 0x23da2d6c4830692 0x20ec51186258636 0x198e0f081d88c8b 0x192c42b89a309a9) (w 0x20b41fb86250f46 0x1b3a341cb4b175a 0x14d2392c72708b6 0x11c408782630b92))))) (q (q (q (q (w 0x2eac24084b50d06 0x2eb45a5882d0c8a 0x16b4380851908be 0x23dc41645ad8692) (w 0x288c5a545c9975a 0x1a0e1a485c9105a 0x19e23c9c26308bd 0x7dc22dc68508b6)) (q (w 0x14d4328888909f2 0x1a0c5d584b504c6 0x16b41b7838106f2 0x117c3808b4b0a32) (w 0x145c4b543498692 0xfdc31487970a6e 0x4442058b3704ce 0x10cc2188307117a))) (q (q (w 0xfc22d6c3490746 0x16b44e94651813e 0x24e415c87c708e6 0x16b61a483a30a7a) (w 0x21fc2d685e513a5 0x10c61a483a30862 0x131a2d6c2630e25 0x52423982490b52)) (q (w 0xbfc1798a7b094e 0x8044cc862c85ff 0xf0c239850f098e 0x1f1a2d4c39d135e) (w 0x1a0e23f85e58752 0x17642d482bf05fe 0x19a418383191286 0xd2402684df04c6)))) (q (q (q (w 0x2e84389886f1082 0x195c2f242ff8862 0x222c45e84730b53 0x19a418386190b7a) (w 0x1c4c131834908e2 0xe0428183d68bcb 0xbfc13185e506de 0x10c442087131742)) (q (w 0xef62ec83bc85ff 0x1f2c4d488f70b55 0xbfc1a483a310fe 0x252a0a5c2ff0296) (w 0x52412483a70116 0x1e5c29c84b3095e 0xb6c31686291302 0x6841838473117a))) (q (q (w 0xbfe1fb883b05b6 0x11fc1ebc3a70f8d 0x101459a826705fe 0xd2422f8b4b0816) (w 0xbfe0a5882d0f36 0x11fc1d38b6f0a29 0x20b45a582ff1446 0x144217fc14b0692)) (q (w 0x98c12385350402 0x18ec31a89810f2e 0x11fc26f84b509e6 0xe6404588191756) (w 0xde441f8bb111ee 0x2d2c3cd82ff06de 0x52c416845f175a 0x11cc3e342ff8692)))))))) (q (q (q (q (q (q (q (w 0x232432487871022 0x99c5d582c107d2 0x189459a883b06ce 0x117c1fb840b080a) (w 0x2d2c5d682ff0692 0x1452218c14b105a 0xfc403a8a910cda 0x288c5d584b50f26)) (q (w 0xb0441683490862 0xe9c0a58b4b06ce 0x140e0a5882d0692 0x134c46289c50ccd) (w 0xfbc28a82c106ca 0x18f41d38b6f0116 0x2eac25a85030636 0x40c21887931446))) (q (q (w 0xd24416845f175a 0x40e0a58b4b05fe 0x116a17fc14b0f25 0x52c5a581030702) (w 0x2cd4091855c8863 0xbfc218809f03ee 0xe6440c8bab096a 0xde441f8bb10b92)) (q (w 0x2d2c5d6810306de 0x40e1a4814b105a 0x14d20a5c2630221 0x26043cb824908c2) (w 0x280c04586650cc2 0x40c21c82d907e6 0xbfe28c853d0222 0x52c17f83db1749)))) (q (q (q (w 0x128421c84830a7a 0x111c22482bf11ee 0x21c217fc3dd0206 0x10e41f783890856) (w 0x146422483dd11ee 0x1e5454c43498206 0x22c59788c51142 0x195447880751302)) (q (w 0x113c29a842b085a 0xb645d28481096a 0x52c28c83490582 0x128408882bf05fe) (w 0x40c223844907ba 0xafc4e884688297 0x2ccc51182d50902 0x111c224843908ca))) (q (q (w 0x14d20a5c1030296 0x2604324824712b6 0x11cc24e86230f0e 0x2e943e38263096a) (w 0xafc3bb82c105b2 0x22c223811111ee 0x21fc081844911e2 0xafa088c14b0746)) (q (w 0xe8c43f88f7083a 0x111c224814b0222 0x119c08141118206 0x52e2d681118222) (w 0x2e8432584df13bd 0x120425a85db0a6a 0x12ac42084390eaa 0x22aa17fc1110206))))) (q (q (q (q (w 0x2e8425384df0966 0xbfc16b89230906 0x20e421c84ab0296 0x112443782bf1082) (w 0xbfe0888103088e 0x227a1a4c4650205 0xc1c21587c708e6 0x20e421c82d706ce)) (q (w 0x112443782bf1082 0x44426f82ff088e 0x111c5d086830206 0xf7608882ff0206) (w 0x145c1d4896b086d 0x12d43c386490a6a 0x11cc16087551022 0xc7c4e88923139e))) (q (q (w 0x21bc41c844907ba 0x52c17f88410206 0xf6c5d541118222 0x10e43cd84831546) (w 0x40c4168b4b0e02 0xd142fe414b8222 0x2d2c0818bad0572 0x2cbc39242ff8222)) (q (w 0x195433389810f2a 0x98c0398535118a 0xfbc04582c100ea 0xafc47b83bb11e2) (w 0x2eac24084b505fe 0x2eb428c845f0c8a 0x2d2c30d814b0206 0xbfe0888701105a)))) (q (q (q (w 0x2cba1edc1110f25 0x1c941ed85350f66 0x2eac2408997096a 0xfbc40c808b06c2) (w 0x118c41f83bb101e 0x14640a582ff06f2 0x2eb45a5882d0206 0x52e088870108be)) (q (w 0x288c23f891f07ad 0x52c5a581030692 0x113a17fc111105a 0xd8648f87c711f6) (w 0x143c16085170c9d 0x98c1d38b6f07de 0x11f45d584b50692 0x2eb4081836108e6))) (q (q (w 0xbfc0a5882d08be 0x102438141038222 0x2d2c416814b0206 0x6d401541038222) (w 0x52e03180670223 0xdb217fc8df0e5d 0xbc41f74349864a 0xf6e08187ae87af)) (q (w 0x10941eec8df0ec1 0x107608188570c02 0x19da215c1030d3d 0x1a92218c11b022a) (w 0x1b5a22dc719011a 0xe242ff445f9732 0x22c4eb841c88c3 0x118e081878a883b)))))) (q (q (q (q (q (w 0x1164234c1030f51 0x1b5c08a86bc8943 0x140e08c868e8957 0x2c8a288c1030f69) (w 0x115229ec1030f42 0x282423e8345123e 0x33e067853c8abb 0x118a2d5cb490a79)) (q (w 0x35429e45ad83c2 0x40c0a981ce8b93 0x10e428886de839f 0x179643f8a008bb3) (w 0x172621c85c90bb1 0x17f64bc82e51299 0x17241eec65d07b9 0x1ae22e4c1030872))) (q (q (w 0x33c2e288570bfa 0x1d1421c85450cd6 0x40c3a386e90e66 0x16ae21c85aa8bfb) (w 0x1bc44bc82e50b71 0x204230cc7670e76 0x155c162861708f6 0x12d43be877b129a)) (q (w 0x122c21c884b0c32 0x148c29080c109c6 0x14f42a1854101aa 0x171426084fb0872) (w 0x23ac33588570a8a 0x17f42d581030ff2 0x53c124453d8b92 0xb1418b45ab84ca)))) (q (q (q (w 0x282409c875f0b9a 0xdcc26e84e30a46 0x25342a18541055e 0x171442b85e71096) (w 0x10e42a2866b0f4e 0x1bb43ad87370982 0x172429e81030e86 0xb1608a8502855f)) (q (w 0x1a02281c30d1179 0x240a29ec6d30236 0x1726247813f0922 0x1736040809f0179) (w 0x29da2fec1ed053d 0x1b7230cc47d05b2 0x2d2413e461b9022 0x21fc230876a8c47))) (q (q (w 0x11cc28144618e8e 0x18a644587c70c4b 0xbfc2ff865b0712 0x187217fc7230e5e) (w 0x173c30e462d8206 0x47c356461d8206 0x1b1231ac2c50d22 0x109406586b90bfe)) (q (w 0x40c22f866b0c02 0x25a430e445f8712 0x262231ec4650c77 0x18d431e4645874e) (w 0x117e22f89888c7b 0x192e081865d1525 0x40c335841d12b9 0x32c3da86c4883b))))) (q (q (q (q (w 0x1076081842b083a 0x1294201464f8872 0x87c050825907e6 0x269422f840b0c9e) (w 0xabc17f863d0816 0x1ed436f42ff8872 0x19ba22fc103022a 0x2cb42ff86270a2e)) (q (w 0x1ae4362830d0cd6 0xb7a22fc10308be 0x117c17f42df894a 0x227446f42ff8872) (w 0x18f6391872f0a06 0x18f45b6845f0839 0xf1448f840508e6 0xabc21c82ff0776))) (q (q (w 0x10761dd863885ff 0xbfc4d2855d0c89 0x45436b42ff88ca 0xf7621c83dc88bf) (w 0xd4a31cc10305fe 0xce4431826f08be 0x157420e8455068a 0xbfc39386bd0c72)) (q (w 0x9be08189a5055e 0x166a08ec2190239 0x47414442ff8206 0x17fc397411d8516) (w 0x192a20ec4390e46 0xc2c4bc445f8872 0x17fc3b5455d88ca 0x17941c4845f0aba)))) (q (q (q (w 0x114c228843908ca 0x166e06b881688bf 0xf7222fc45f04dd 0x117e22f83dd8206) (w 0x1f1c1c4859b0839 0x9bc22f847f123e 0x1bcc26745e5855e 0xb940b585430a82)) (q (w 0x25e40a388570bfe 0x1184335864b0dd6 0xe2421c82910526 0x40c23f891f0f8e) (w 0x1f1c1c4841d0bca 0xabc22f847f123e 0x14421eec3dd04de 0x1b9c1c7441d8872))) (q (q (w 0xb9408187210e52 0x1cac137843912f2 0x11cc0d842af855e 0x166c0738a40871f) (w 0x39e1ee819b04de 0x117e1a2833910c5 0xd82073c0e7055d 0x118623e85c90c32)) (q (w 0x16f42f2c263053d 0x186608181ed0f5e 0x1c3c37287171299 0x25e417284390c32) (w 0x16f43358857005e 0x40c13780e70f5e 0x1fe4131890e8c73 0x1c6438284b502a6))))))) (q (q (q (q (q (q (w 0xf7423086390ece 0x25a2073c10301ce 0x39c10f885d15fe 0x2db2073c2af04de) (w 0x1fe2137c3bb078a 0x40c43342af8206 0x1ab4090867887bb 0x40c2d741218862)) (q (w 0x118656a86de8863 0x22b22d7c0a304b1 0x29cc12c825b0402 0x40c083463982c6) (w 0x42e081810a820f 0x4221f0c10307c1 0x40c08641098206 0x109e0818426821b))) (q (q (w 0x108a212c1030849 0x40c1f244238206 0xf9e08183e687cb 0x10a21f1c10307c5) (w 0x40c1ad44298206 0xd76081835c86b7 0xd7a1abc10306ad 0x40c410435f8206)) (q (w 0x191608187ac8c7b 0x2522325c103125d 0x40c3f6464f8206 0x195e08189828cab) (w 0x258232ec1030f79 0x40c2a246618206 0x1996081866a8a8b 0x24fa333c1030f4d)))) (q (q (q (w 0x40c321466b8206 0xc5e08183168c87 0x2572140c1030501 0x40c4f8466d8206) (w 0xbe081802e8cdf 0xa622f1c1030bc5 0x40c4a042998206 0x1a7e081877e8d07)) (q (w 0x2592375c1030f89 0x40c2b747018206 0x16ce08185b28adf 0x2dc2382c1031645) (w 0x40c0a647138206 0xd660818358829b 0xd4a392c10312f5 0x40c15843538206))) (q (q (w 0x1d560818a808563 0x712310c1030c41 0x40c32f41c58206 0xc608180308cbf) (w 0x159a3bdc1030f91 0x40c1a845678206 0x1dfe0818a4286a3 0x2cb23c3c1031149)) (q (w 0x40c5a8478b8206 0x1e6e08187b08f27 0x1f622c3c1030b0d 0x40c3d547a18206) (w 0x40e08185ec8f4f 0x199a2f6c0c70851 0x11a44db47a990a2 0x1eb60ed802e8f57))))) (q (q (q (q (w 0x1b323d7c90907c9 0xf9a047c08f077a 0x77401743bd8712 0x1d5a3d9c1490f63) (w 0x42a22bc30d08ae 0xb041ae47578066 0x1ede5c5802e8f6b 0x1ef65ab82a104b6)) (q (w 0x76455481970905 0x84c58f47c583f2 0x1f2605188808427 0x237a3ecc03f06b9) (w 0x32408447ed8872 0x18de31b80c48ff3 0x1512407c0eb00d1 0x206608688138ae2))) (q (q (w 0x4e217ec2fd0179 0x171437145778aee 0x1b82371c54507b6 0x1b8a410c68d0236) (w 0x10e437a873f0eda 0x1b1c3b7897905ca 0x1b82414c6e1022a 0x16f2416c6c7022a)) (q (w 0x2e1a420c29f07b6 0x6cc5b44851813a 0x2d402b8a7301ee 0x11c441688510162) (w 0x98c38f825b021e 0xdcc3a648519052 0x13d456084cf0636 0x1bac1ed863109f2)))) (q (q (q (w 0x210413586f50e7e 0x12d43b7894307ee 0x219c428877290cf 0x11c44a1834b1082) (w 0x21463b78829021e 0x2144416c0251059 0x43c41484711286 0x20b44a148518ede)) (q (w 0x3542d9482d8ede 0x1e447987310ec6 0x268444386e10402 0x2104131871f04aa) (w 0x20b403480b10172 0x43c238894310a2 0xa7a3b1c76f1052 0x25c131810d0f12))) (q (q (w 0xa5411a82550e3e 0x6ec06380d700f2 0x20b604080f301de 0x20b4428c07301dd) (w 0x20b60de802d0102 0x24b42e285e50e3d 0x3c05c86330a8a 0x1b1c416806316e6)) (q (w 0x102c3ac86e1022a 0x20a42388763037a 0x215c33241bd821e 0x20b61ed86308ec7) (w 0x164433c0730179 0xf2c11a852690df 0x3dc039807b017e 0x219e044886700ba)))))) (q (q (q (q (q (w 0x8d429380770795 0x3bc02e80c5017a 0x1b1c433808901e2 0x11ac56486e1022a) (w 0x1dbc414810f037a 0x197c06b8730837b 0x22443781db030a 0x2b2437081150d8e)) (q (w 0xbc063810f08d6 0x1dbc0de81e103da 0x15140a48b5e90cf 0x12fc53984af0e3e) (w 0x10c00780b91236 0x1b1c012806500d2 0x1dcc03986e1022a 0x250c20887590f0e))) (q (q (w 0x219c23883f70816 0xbc14e81e1021e 0x6f43b7882903da 0x3bc05a80688eb3) (w 0x250c437c02510cf 0x1541a1487188e2 0x8c06282350c66 0x22407780f100ba)) (q (w 0x1b1c438846b1592 0xbc3ac86e1022a 0x1dbc0de81e103da 0x6f64108829021e) (w 0x6f435581190dc1 0x135c495836a837b 0xd0e0cd804303be 0xbe617c82f31245)))) (q (q (q (w 0x2c5a0f7c1ef0f09 0x18042144633843a 0x37403b88988eb3 0x1e163ca847e8edf) (w 0x10a2410c3910861 0xce419048718722 0x22060e6802e90ff 0xba445c30710e1)) (q (w 0x69c13f488d83be 0x22764ed84249127 0x106a44fc10507cd 0xf6c505441b8c4e) (w 0x1cb4310870c9143 0xa5c39348a596ca 0xe441f348a98e62 0x22b612d88a09157))) (q (q (w 0x13e2463c641055d 0x7dc151482d905a 0x235e163849c9193 0x14c2470c9090ccd) (w 0x14c633588a11112 0x1952067c43f019d 0x10fc15848e58412 0x16c60cb85b091e3)) (q (w 0xf9a479c119124d 0x26042a248ff91c2 0x246e04b866c921f 0x179c08683df06bd) (w 0x248e0f688a0923f 0x199222bc45706b5 0x24be1c8892794fe 0x10f421d8311115d))))) (q (q (q (q (w 0x17fc16582c30c02 0xc4618686470cca 0x24fe24684870d3d 0x250609881350999) (w 0x191c49f82a70621 0x199431389410722 0xfc0864311861a 0x24fe412866a8c8f)) (q (w 0x19aa4a0c25b0c59 0x114c45949019202 0x256e045866c9293 0x257609e814103f9) (w 0x19824b0c62b0cd5 0x1ed4257496589be 0x127c3e0866a8f6b 0xdac18c8a5892d7))) (q (q (w 0x18b24bbc37f06d2 0xc34480497b84c6 0x80448782449307 0x265e4098108931b) (w 0x25aa4ccc31d161d 0xa440a3496b88e6 0x210c086499b8526 0xc3421449a38dae)) (q (w 0x1c744e1c391135f 0x1b824e8c7150e22 0x1b4c36b86df1386 0x22962ce88a49387) (w 0xd9a4e9c7630a85 0x62445849d78672 0x42413f80190006 0x20c4333855f0cda)))) (q (q (q (w 0x24fc2fc41898cca 0xdcc1b885d284ff 0x17e60fb846286e3 0x1ebe16487af0ccd) (w 0x28da458c5190e01 0xbce1b4836b05e6 0x118a4edc1150541 0x11fc49449df8236)) (q (w 0x66c1a7816300ee 0x280608a846293e3 0x1d6c37687370dc5 0x8e45488829052e) (w 0x2f448b804d0116 0x112c172801105aa 0x250c238843912f2 0xc1c0a380871292))) (q (q (w 0x10c1b582c10466 0xac03142978702 0x1fa414c3390022 0x8fa48bc0bf045e) (w 0x8f448b80af00ea 0x220c17089370686 0x18c021836b064a 0xf141e381470056)) (q (w 0x13a447688fb057e 0x8cc19c82f31052 0x2be14b83810086 0x6f211ec8e107c1) (w 0xe241c8807f0436 0x18c05a80b1047a 0x1e4419e81470956 0xfdc2058943009a))))))))) (q (q (q (q (q (q (q (q (w 0x8cc14b80af08e2 0xe04021836b0582 0x2c621f86c4815f 0x2fa11fc9610999) (w 0x79c0cd8943155e 0x1454522894683cf 0x109c0de80b10a1e 0x21a42c5862b0722)) (q (w 0x102c02686670cd6 0x79c2a6847107ee 0x51c03c806d00f6 0xc1c25580df00e6) (w 0x10c1b582c10466 0x11c2058c381018e 0x10b418c81e79286 0xf9442186d6852f))) (q (q (w 0x6f447082f38f7e 0x8ec496807b0a1e 0x18c07b80b90462 0x102c4a1804d004a) (w 0xdac16083f708ca 0xe0411982970086 0x2e444bc4087810e 0x51c043847101ca)) (q (w 0xe0405782970162 0x78423180430466 0x1aca043c1fb03f2 0xfdc2ee8463022a) (w 0x28043df86bc815f 0x15144848561111e 0x230c0578b5b0cce 0x2e405a80f70e0e)))) (q (q (q (w 0x18c16081ab0366 0xfdc0f0836b16d2 0x14a42058381009a 0x2be017840f12ba) (w 0x75425788a50a89 0x2c601681e1013a 0x39624187d10efd 0xa5e0a482ff0399)) (q (w 0x39411082ff84b2 0x2ec12d817904ea 0x10441fb81e10162 0x2292072c02d085e) (w 0x75424185450962 0x2dc03882550a1e 0x1c1c05880e500de 0x103c294842f03c2))) (q (q (w 0x35c4a440b1805a 0x6cc14a829b0102 0x2b5c02b89430162 0x257401780af06ca) (w 0x250c51b831b067a 0x1ad2057c0870822 0x2c635686bd135a 0xe4a072c4ab0541)) (q (w 0x118a0eac3db0b7a 0x22c45482990956 0x162c05881d5017e 0x6ac0d987070cce) (w 0xb8449b811116d2 0xf141e38883009a 0x7844bc88fb057e 0xce41928439060e))))) (q (q (q (q (w 0x2d9a0d5c2c108e2 0x20403180c5036a 0xd940d589a50022 0xe040578471010e) (w 0x2d9c04e88968357 0x11520dac0c5017a 0x15c0da83c70102 0x11c419c81ab06d6)) (q (w 0x2be0438381015e 0x39405880cb084d 0x151433285c50c02 0x6d403782fe8163) (w 0x2d9c44b802f013a 0x440318611005a 0x11c422588ed0222 0xe0405783191286))) (q (q (w 0x10da031c08703c2 0x274486825900f2 0xb5c5b3889712be 0x19a423288ed0c22) (w 0xe041b4836700ae 0x225a057c063010e 0x1bc0618b6705fe 0x78423281b500d6)) (q (w 0xbcc0de40e5805e 0xfdc33384631212 0x12a423e87cd0816 0x7f45b384e702e2) (w 0x13454a834b036e 0x11c42058943085e 0x15c02982c101ca 0xe041b48367005a)))) (q (q (q (w 0x2bc031808703c2 0x18e3ca802e80a7 0x1512043c353005d 0x62c11f40af9316) (w 0x44628c850081cb 0xa020d5c3d910f1 0x59425741b58412 0xa0640987fc836f)) (q (w 0x1f9214cc127159d 0x5c60cd81db02e2 0xbfe139827114cd 0xd7a18cc4b51189) (w 0x7b43d84343807e 0x7b4474439383c2 0x10b656384f487b3 0xaa217c2c91155))) (q (q (w 0x15b41a14455867a 0x66c26b44cd8206 0x15b610a8b9a8a9b 0xe141c08747057d) (w 0x1e461ba835c8eff 0x1f360b988a7028d 0xba414c3071179 0x198e1ec88e90cc6)) (q (w 0x1b7a1f2c09107c9 0xf6c322865b0c1a 0xdb419b836a8c1b 0x19b43f985b2866f) (w 0x158e16d856286db 0x2a445ad87cd04b1 0x285448981ad043e 0x2be2434cb6d00f6)))))) (q (q (q (q (q (w 0x5243a484b512d6 0xbc0f681d4911f 0x223c127821f10aa 0x18cc0d6878e911f) (w 0x22a65d386d2914b 0xbc0f685950fb6 0x524319818513e2 0x165610f888f04aa)) (q (w 0x1d0408c83fd1089 0x21a405186d30a2e 0x2d04139869d0e8e 0x1e3c11a8633035a) (w 0x1654488834f04b6 0x1f3458285848b2b 0x5cc10f8913035a 0x12941a44585846a))) (q (q (w 0x141c46887c310d6 0x3740b98239160a 0x202c15c82590b0a 0x87c12a848f10d2) (w 0x1141c089b28693 0x1ab2422c85510d6 0x15a408486d711e2 0x16fe15085bd0b7e)) (q (w 0x16fc08782fd08e1 0x202c1e18349005a 0xa4c06380dd00da 0x9dc12d85850b76) (w 0x123c4348239160a 0x87c12c825502e6 0x202c15c884484ef 0x3743e184a51122)))) (q (q (q (w 0x9dc50a8b3f136a 0x21a411c8507160a 0x96412a8173091e 0x87c12a8af9043e) (w 0x15413780ee8473 0x14a202dc05b06fe 0x11402d898f056a 0x5840cf84d30fc2)) (q (w 0x1ac051834f13e2 0x15fc4528b050c66 0x21a411d8073043e 0x8e43c78b85091e) (w 0x263c1c0804480b7 0x67c23e84d30fc2 0xa4087860c808b 0x2ea40cd8043005a))) (q (q (w 0x14a415a82b9008a 0x15fc02d824f0b76 0x1ac45285170476 0x28c434863300e6) (w 0x22c3c78b85091e 0x11610f85950472 0x95412c85851429 0xe5c49c405b843e)) (q (w 0xd720cfcac90702 0xe0c3bf423986de 0xbf6138892c84ef 0x14a1a4c12b1291) (w 0x6545c74053825a 0xe5e098861286ff 0xbca1e1c12710dd 0x66c0ed42f3879a))))) (q (q (q (q (w 0x16160cd8a8c8a0f 0x2d4a2cac2630d99 0x78416645bb838a 0x1e041a08368859b) (w 0x16fe28b865c8683 0xb401f8581005d 0xd7408b874e8b03 0xcc46c411788ae)) (q (w 0x2c9443c44579516 0x1b82306c6d50dba 0x15ec36b46138ade 0x1dfe0ae802e8c67) (w 0x2a6a3c0c7630a81 0x18b22adc2c90ab6 0x3c431a47c384c2 0x26ec0784845821e))) (q (q (w 0x21be136869890d3 0x1c8a447c5b5005d 0x2296369874301aa 0x1452461c0d5135d) (w 0x83a462c3a70446 0x92c12488e9844e 0x14c60fb85309223 0x1b7248bc2630e19)) (q (w 0x2d2432f492d9612 0x252613182a09273 0x17324aec1f70cf1 0xb241f0479f8f3e) (w 0x258604e8a7292bf 0x128e15788eb0945 0x25ae238887f09a9 0xd7a4c5c38907c5)))) (q (q (q (w 0x6a42a749ad805a 0xa840b6854312de 0x6941cb496f8546 0x9f413d801d135f) (w 0x26ee1368690936b 0x23624f8c25b15ee 0x2ea504c1f903f6 0x1d403782831562)) (q (w 0x5cc31b80f09417 0x1b6c0ee80d70102 0x184504800f00ce 0x186504800f0276) (w 0x259428b85191625 0x1b7c4a180bd00ee 0x35c04087950692 0x4ec36d829b1416))) (q (q (w 0x2d3c5534637801e 0x260c33286d70c4e 0x2b1c02181850da6 0x2bd403087070dbe) (w 0x2112030c10f0c6e 0x1b8403788b10872 0x18d406b859b0512 0x26343ca4637958e)) (q (w 0x1b3406b814904c2 0x6fc3f8886103b2 0x2b1c264484584f2 0xa3c0c288c510fa) (w 0xa4c45d86df01ae 0x57c36e86650c4e 0x804047829111b6 0xabc41382450492))))))) (q (q (q (q (q (q (w 0x5240ae86cd04c2 0x236c1488a09108a 0x287426448618d22 0xa7c563896503e2) (w 0x1b7c0b5849704da 0x199431381d9030a 0x182245dc3db0b7a 0x10041ff898d866a)) (q (w 0x192c45f84c915e6 0x1b6436886e110fa 0xff43d7487d8dbe 0x23141bf86d5011e) (w 0x614348826d10fa 0x215c45d86dd08fe 0x10c36986650c4e 0x211443081d903ba))) (q (q (w 0x47c14888db1412 0x18dc08fc6910c6a 0xdfc06b89be86ff 0x183208fc635023e) (w 0x1ec33588e30f82 0x93412781630afe 0x184a126c149112e 0x37436b843f11e2)) (q (w 0x914100857f018e 0x165433282af104e 0x52412688870d9a 0x1ab42da81d90086) (w 0x93608f88d9032a 0x17fc2b783891625 0xc1c480424f887e 0x6142888439086a)))) (q (q (q (w 0x93c36b80dd051e 0xdfe36986df158e 0x1ec21f850f0c25 0x184e3ca80dd0dae) (w 0x1154032437f86fe 0xe0411980430c6f 0x504118823b06fe 0x93608786ad049a)) (q (w 0x8cc02185b50c6d 0x9c191437f8702 0x23b4583445588aa 0x1b6c0348011064e) (w 0xe0c19145b595ea 0x2bd41bf84550b6a 0x1b7c21f85108647 0xc8c5538af50dae))) (q (q (w 0x43c08f86ad049a 0x47c09e8060849b 0xc8e20d866480c3 0x864286828708e6) (w 0x14fc28b85190dc2 0xdfe36f8ac70ec6 0x1b8433288b50221 0xa1c23982010432)) (q (w 0x6fc1bf87f115d6 0x86650481f904f2 0x74420f85951081 0x37436b41d183c2) (w 0x74414786df049e 0x8c436d80530da6 0x8ec3098a090476 0x93450482190462))))) (q (q (q (q (w 0x47e030811f0d5a 0x47c03088db0b4d 0x74459f88d883a3 0x18608f806111b6) (w 0xf020e8c8e1149d 0x86611083a70ac6 0x484126c95d08c5 0x1b6c4bc802f0086)) (q (w 0x1b8420e8b26849f 0x20821bfc4390ade 0x10e42b743c1818e 0x1e0220fc6e10837) (w 0x19aa22ac4390a2e 0x1b3a2b1c4731436 0x93c1b545a7819e 0x204424f82c102a6))) (q (q (w 0x11425a84730d9a 0x33c1a683610d9e 0x1ab447686d701ce 0x1f041bf86dd12f2) (w 0x93e20f86db0cd6 0xbc1b0c2230f29 0xf7c48845b58d9e 0x16d40a98879059e)) (q (w 0x334367826f0d9a 0x108c21380c71692 0x1b442f9898f060e 0x1ab447686d70872) (w 0x199c2c584fb12f2 0x15144c0837f0dba 0x107c36d866b0f82 0x21e2066c24f0daa)))) (q (q (q (w 0x24345b642cf82a6 0x6fc16786cd0b4e 0x25e435688ed0dae 0x19ac3e0837f0dba) (w 0xb3e20f84550db6 0x1b3c22f826f057d 0x1552137c6db019e 0xd741af8371061e)) (q (w 0x1f9415f802d075a 0x1b2436886db08be 0x8448544558db2 0x188c2a18893084e) (w 0x11543678b491272 0x21e40a4814f02ae 0xb3c017826f0d9a 0x1b5406686d3164a))) (q (q (w 0x10e436c86d1049e 0x25e435688ed0dae 0x1b74333858b0bce 0x15841ed865b06fe) (w 0x1b6c33587c10a8a 0x33623385d9083e 0x93e36d81150d81 0xd7a137c4b509f1)) (q (w 0xd6a167c66b104a 0x11d4408437f861a 0x8dc05e44558592 0x2d0c55b42378186) (w 0xb8e171830488bf 0x247a2d3c18b0e95 0x62c32f45b58abe 0x17ce23b869e8bb3)))))) (q (q (q (q (q (w 0x16ca08bc93f022d 0x46c33e46138402 0x18de08d86848c47 0xba3c0c8530e29) (w 0x2c9445547f195ea 0x1d32422c6d70dc2 0x1d063a08743125e 0x1b72429c6eb0d85)) (q (w 0x1e5c42981150f46 0x18ac2634861855e 0x2c9430d487d8cd6 0x147408a85948c37) (w 0x199c2da87589157 0x16d601f830d0cca 0x1d7a3acc1ed09ed 0x1d3e3b0874f08aa))) (q (q (w 0x127245dc3fd0d21 0x9b4347400d801a 0xcac19984c691b7 0x4644a186748657) (w 0x2152470c6790d0e 0xfc2480c22100e6 0x298a203c399080e 0x2b1438e49118732)) (q (w 0x28a417c82be923f 0x1314475858e85f3 0x24fc1af81cf055e 0xb44cb44c58592) (w 0x188e31186cc8b1f 0x24be208837d08e1 0x24e64e08adf057d 0x11361cf844d13f1)))) (q (q (q (w 0x211a4e0c0d50851 0xee405e41eb83d6 0x1db457e8750908f 0x121e24684870eb6) (w 0x1b5a2bdc57b0d09 0x146449646378c6e 0x1dcc5b087748ea3 0x6c618d81b08ee7)) (q (w 0x1e320f5c1eb0a89 0x211a504c2a10f12 0x1dc02d4847877e 0x2372494c92900f6) (w 0x190a505c07700e6 0x6f425585190722 0x11c421c841f132e 0x23e4096802d1286))) (q (q (w 0x50c436836b009a 0xe0c44182be883f 0x93c31a8121070a 0x15fc22f84308c87) (w 0xe2421c807b00fa 0x12ac1f88ad304e2 0x93c23880a111da 0x43c31a840b0c86)) (q (w 0x269416c87b884e3 0x102c238827105aa 0x43c32180a10dfa 0x12f417142718c6a) (w 0xaba16cc04902c6 0xb641b2830506aa 0x52c28781bd0a32 0x202c0388259086e))))) (q (q (q (q (w 0x2694037806d04b6 0x230423880bd0186 0xacc15a84110022 0x9c40908635021e) (w 0x31c239841e80db 0x241c435807f094e 0x52c10e80b08297 0x26cc1e380bf04b6)) (q (w 0x23ec19c8043057e 0x10e41b38805060e 0x1b425f847111da 0x48446082fd028e) (w 0x9c4087824f0c6a 0x18fc22f889c8163 0x1fa0a5c201043a 0xe440a582d98782))) (q (q (w 0xeec1e387df037a 0x23b42558439009a 0xb84127810f08e2 0xb8e138806d0162) (w 0x52c12a80b305b1 0x1340de83ab0722 0x12ac21c863504e2 0x8843ee86728167)) (q (w 0x14a41a380690166 0x2c417082e3057e 0x43c23888ed05fa 0x484029806d04e2) (w 0x952058c24f0c6a 0x250c1a380690172 0xe0408782210162 0x18d40908053013a)))) (q (q (q (w 0x221c06f40b3849e 0x2d405c814b00fe 0xeac25580690722 0x250c20788ed068e) (w 0x13408780b100da 0x14c04e838104e2 0x10e40908635049e 0x952059c0b3037a)) (q (w 0x17d412d88b5151e 0x12ac1c887bf0ca6 0x52e02681bd1456 0x52c11087dd0805) (w 0x18d404e82c105c2 0x1f6c4f48b108297 0x1a400780b9097e 0x201451d833d0086))) (q (q (w 0xfdc4a1814b06ce 0x14c058806d0166 0x93c31a810f013a 0x2c6090838104e2) (w 0x117c35a861300fd 0x111c1dd83c701be 0x250c15f870708e2 0x2d5401381b9035e)) (q (w 0x4404e811505fa 0x43c0328067001e 0x2ce0908635049e 0xc34239844f0d89) (w 0x179c3e0835f1022 0x1b0c16486670cd6 0x23b443f88730956 0x43c4608471097e)))))))) (q (q (q (q (q (q (w 0xb40908635049e 0x13bc43040df8d72 0x9c03480b90fb6 0x43c25f814710e6) (w 0x18d417e824f0242 0x37c4a18b3d07ee 0x9c4026806d05ba 0x12431a809d049e)) (q (w 0xdbc08a80b10166 0x12d40fc85810ab6 0x1b0c23f8149028e 0x1f6c42a825904e6) (w 0x4841278565013a 0x2c435c8271009a 0x9e110863505fa 0x1b0c0a482c910f1))) (q (q (w 0x14fa036cb2104a6 0x2c241fd80b3882e 0x11cc1e486c3153a 0x1abc31f8501071a) (w 0x1b0a05cc4ef0d6e 0x96c04e8b0910aa 0x1e5c05c820100da 0xabc45a88570f82)) (q (w 0x6f427786650cd6 0x2c402686b9004e 0x1822013c63504e2 0x11cc4f1850313fa) (w 0x1b0c55684a90d8a 0x2c241fd83f90966 0x1adc35f865d0a6a 0xa7a036c2af0f2e)))) (q (q (q (w 0x14ac50c85d30bae 0x143c1c489c907f6 0x1b428b85230a42 0x26042fb82490292) (w 0x151415788570b8a 0x1adc35786bf0cca 0x189c3038201012e 0x260433588890cca)) (q (w 0x17f4017406d8a8a 0x171403686b3004e 0x1f6c455406d8a8a 0x1b631a806d04b6) (w 0xeec28782010ca9 0x15bc0de40b9878a 0x225c30840df8872 0x112400880690056))) (q (q (w 0x14c1c0846511da 0x28ac4a1402b8d82 0x1b041c0802b08e2 0xd9456d81b68057) (w 0x1a4032800f0086 0xb042ee414b867a 0x1e1c361814b06ce 0x14c1c083f71286)) (q (w 0x52e35986c10d72 0x1e2c444852b09e9 0x1b1433585dd09be 0xbc4f682c103da) (w 0xce4119898f06ce 0x269405c82bf068a 0xac0a584710872 0xe041e6810f1156))))) (q (q (q (q (w 0x25c16286c10242 0x1ae435680b10d66 0x11c4455814a8057 0xe04058802b01be) (w 0x1ab40878121058a 0x11d40a6402b8d72 0x7840f687ac8173 0x52e0fb88a081bf)) (q (w 0x23d20a6ca911479 0x147431641af827a 0x96c4d0851c836f 0x1ab4036802a8373) (w 0x15a451f86ac80db 0x1ad403682a10b7a 0x100c50386b30512 0x1dc2d486bd15ca))) (q (q (w 0x14341d386bb0742 0x6da0dcc1b900fa 0x244435d822100da 0x145410d850b0a52) (w 0x604574406d8372 0x60c25f41818952 0x12cc3cd41838606 0x137c26441b9895e)) (q (w 0xa942dd8a3283f3 0xb162e285711302 0x63a16cc0430d71 0x92435680931216) (w 0x58c359851d1012 0x1c940a486b103e2 0x1adc35f866307b2 0x1f6c28e418f830a)))) (q (q (q (w 0x2c52171c25b11b6 0x1e6c290852305da 0xcac42084f10cc2 0x1adc35786bf031e) (w 0xabc41383db0c62 0x18ac26488bd0042 0xb8c4a984df0cd6 0x137c23f83db0c62)) (q (w 0x63e03684730982 0x1ac433b837105b1 0x13cc0fb83930bae 0x1abc35f84f5159a) (w 0x16e216cc4b50d6e 0xba429182d91232 0x1abc3c38b09076a 0x192431885bd0d6e))) (q (q (w 0x127c0a482e307b6 0x12d415788eb1022 0x63c362847d0d86 0x2c7a036c06d08e6) (w 0x63e0db8b6f1282 0x1adc357884b16ed 0x249416cc06d09de 0xfec1ed85bd0cb6)) (q (w 0xfdc0c786bb07f2 0x1acc37f8534831f 0x82410383b30912 0x18fc2b7853f0402) (w 0x27c1f8838909de 0x19241fb86b70d5e 0xabc32083db0cb6 0xb8e03686c70d6a)))))) (q (q (q (q (q (w 0x138458485d10761 0x14fc09b8269040e 0x13bc16c884b12ca 0xb8c35d83fb07f2) (w 0x16f4324865b0c82 0x1abc35f83db055e 0x1b436386b50d6e 0x196c11682d8826f)) (q (w 0x1ad41ed85450b7a 0x100403684ef0d8e 0x236c34783ff0152 0x63a054c18f026e) (w 0x6b43e641378c6a 0x1c41478289017e 0x1b0c25984a900f6 0x9c428e8b090a6a))) (q (q (w 0x1a7c10084730d5a 0x27c1f883890c7e 0x63c08783f70d82 0x19041ed864909de) (w 0x4dc03686c7055e 0x229c05f40a98152 0x4de03d80710afe 0x4dc03f80830afd)) (q (w 0x20e276853e80ff 0x63e29a8137853e 0x1aec1fd83f90166 0x16f4324865b0152) (w 0x1adc35784ef07b6 0x192c36340a980da 0x214a0d6c0a900da 0x147404e8a7309de)))) (q (q (q (w 0x1b40d6825b11b6 0xd4c35841ad8152 0xa5c30141ad835a 0x9c35c86b1007e) (w 0x96c28e829d0162 0x1b1c32581ad0d5a 0xec2013c0a900da 0x98c303406d844e)) (q (w 0x6b65b184d68153 0x16ac0a781ab0f35 0x15144c084b504ca 0x1f9c01d8798829f) (w 0x11e20d5c18b1006 0x4e42c1803b039e 0x6ac0f281e90a9e 0x6220c5c18b15ba))) (q (q (w 0x4c412187170e1e 0x16cc33681f3044e 0x6ae231862d0cbe 0x26220e7c1f70d15) (w 0x147c2f941e587ae 0xc342a989330c2a 0x2bcc37941e9861e 0x52a0f9c131026a)) (q (w 0x25ec38f414b8236 0x12cc576870b103e 0x120c392868303da 0xdc43a6422d8982) (w 0x1a3433084c30a42 0x7b40fb85d70e16 0x1db439f86f503c2 0x17fa132c36f09be))))) (q (q (q (q (w 0x1ea2138c43b0716 0xd4c3854297805a 0x49c43342d9837a 0xb8e32286e0824f) (w 0xb8a176c2630491 0x99c12442e3805a 0xc160de84628607 0x1aaa176c08b05d9)) (q (w 0xbb438f809d0cb2 0xc140f081dd0292 0x26041ed85bd037a 0x6f417182d90a8a) (w 0x2e2c38f42e38116 0xb64316825b04c6 0xc161fe83e485db 0x201a19cc8071369))) (q (q (w 0x8bc42a433d83ea 0x2594115862c845f 0xde451d43458bae 0xd5649f8ab8868f) (w 0x18b2176c1bd05d9 0x2cc21bcc263037a 0x6f4116438b8366 0x8045ac822d84ca)) (q (w 0x96c2a782550b1a 0x118c150884b03e2 0xb640df876d0dea 0x19ac31585450ac2) (w 0x16f40de892505c6 0x9961bc871f07b6 0x26743ba822d0ee5 0xb6449282650e62)))) (q (q (q (w 0x18c42de8481037a 0xbb4335862b07b6 0x8b6296862c837b 0x764590838b050d) (w 0x1fb421a426582c6 0x1baa16cc8bd060e 0x158c3e342e38a32 0x1a9c25a82e3037a)) (q (w 0x28ec41d82c107d2 0x1a9447b83f70636 0x173a176c69d080a 0x1a741fb87870432) (w 0x18bc40842198d4e 0x1a7441f866b0f82 0xba1bcc4050d4a 0x7840e0838b83b2))) (q (q (w 0x6140a482e704de 0x3411f849f1022 0x146c18386310f82 0x1bac1bc83db0cd6) (w 0x8640de8475096a 0xfdc1e686a30d4e 0x1aa435288f70652 0x68423988bc8383)) (q (w 0xb6c354866b0c56 0x20fc0e0883b060e 0xbb4352869d080a 0x1014352869d107e) (w 0x383 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602537183590800769030),(6,59485062437019639940397353020015870024),(10,515043509127709532471063355532),(19,1277980),(20,66498447071048940483936400),(21,702609375860367388),(23,1425454),(24,25840603807761),(29,14942159963120948469775),(32,193138595101796550231355113478),(34,133603213631566),(38,1753174),(41,1026934526373470353),(45,1094477526070411414),(48,842269347316768798),(49,1058448728715903022),(54,549957784071781187855503771780592544579618),(63,534846620821112814623561818262),(65,208914994765873),(67,1425440),(71,117659959230487),(77,14462634693044667080710),(84,1396163716932059167),(87,30239925518358),(88,932345738648887327),(89,114852232886356827760435234),(92,63229100089386),(96,133606435250206),(102,14832697374),(103,133596770164765),(111,11409670193),(114,481939041164943407),(115,1094496220117393614),(118,56825306493165181198278796),(121,990895282853224588),(122,1058466322915647630),(126,1914089222441812010),(128,117570471193471488694116358),(129,10551893420373096783894),(131,1288047087694594070),(132,1288047087694594062),(133,1288047087694561294),(134,1288046537603203086),(136,203417369460786),(137,118210050850999),(139,70730646931632084994351118),(142,73450656103665879947215002),(143,6899870499273800163358),(144,10470162465),(147,4462667441651053929332178511077516),(155,1711543788046721080),(156,14905419600110310195234),(165,3758350353),(166,134156727812311),(167,1612345297286389801),(170,255045873673483133110347685898),(172,166029410222094),(173,10847144907794660253702),(184,1058448728514699406),(190,128104850071694),(192,127008761127078),(193,1908873),(195,1657384043480326221),(196,17780452848009533727281872568123121690),(197,4036845960976952687652427991552967602361090079),(198,1414189110826057739),(199,1711574588062597176),(200,10994736874783114616842),(201,10994736881380184383498),(207,579424855274829801477872648337),(208,127008761389254),(213,55010072661427373574668305),(214,129207784415402),(215,12148154512),(216,8670987641972487307438),(218,517946396431958042),(219,100066027372572),(220,1040440376714526776),(222,1982578),(224,977399326840569880),(226,3288653839),(228,166029410254886),(231,128652524994609),(232,517963990832963606),(234,1515568),(241,14905419600110645796898),(242,8486475169637500330190),(243,8412706203892477853849),(244,156546838469044241108743050036491812356102),(245,3154378769),(247,1360112928807968785),(249,1630431714076123171),(252,199018786078762),(261,1378133375436881971),(262,1378164161762459699),(263,34456821090472030252384262),(264,202317119479825),(265,118209849516213),(278,7852597280),(279,8523229028602338467990),(281,113813010899089),(283,7969808679346279465096),(284,1504317179809021966),(286,48384350765126),(294,9663938590),(295,15369207841),(306,69823841746828046554751146),(312,481935193746874447),(315,116562259484750),(319,3948067152569081397327),(320,409860003831472142),(331,644064776640782365),(332,65289410557456870878118033),(343,420),(344,15385679030045926711322),(347,1040457423172321486),(354,15975272211790069760031),(358,96218407903247),(359,43435675926542),(360,14698537165),(361,12027736546106405347334),(364,14021155919491226230882),(367,1022430378534166695),(369,7718363224),(377,103371201177185291808202822),(378,15638077608),(380,8670996655769617293516),(382,12282405017),(383,8043613682685285965914),(384,55616786528941771532173456),(385,1396146123604959254),(386,1540278906014588953),(388,2028466291749516073564784185065478),(389,127008090284233),(392,4243233072146943696927),(393,96768768688167),(394,118761685475478),(395,827043686533867342118183862342),(396,3800344561948100517910),(401,94015492808802),(405,1630361895557537869),(411,113813212414094),(412,427413596501821668989769849068161033666600),(413,129207784546474),(414,34458075451054643992731692),(416,8744783628215493673102),(417,12322780866295170981919),(418,15089918592433411866656),(419,129206509478086),(420,923324245609709713),(423,1094477526137757862),(424,63225878470682),(425,385056),(426,481935193277063238),(427,1504246261309063238),(428,58827831918639),(429,1504246261309063182),(430,1504246261309030414),(431,1504245711217672206),(432,1094503914618085530),(438,6789226010294664552474),(440,15052993570294656000066),(447,12322906976431257542670),(453,96768433111086),(455,1058456975590146147),(457,11141234737),(458,1522279352254496851),(459,262473513392659557448776220682),(478,1540347076876484630),(481,4462667441652123926058495919726737),(484,127008761110703),(487,24897847344),(490,8966158060200966676649),(492,202317320814639),(493,413),(494,3691380768),(496,1540279456911474758),(497,1540279456911474710),(499,1540278906820018198),(513,1094498966547349654),(515,1094492921246458006),(524,6368958896100904042723409526079528),(525,1810547),(526,1810539),(529,1558296054712647754),(530,1558296054712647706),(531,1558296054712582170),(532,1558295504352788506),(533,12214075422),(534,1657453312712507422),(535,103367400792108542871592982),(536,50583642456090),(550,1026941125859541149),(554,13208386729563971575887),(555,6641602578039987363855),(556,12765628834750780792858),(557,1031424380426772503),(558,100949106358957323512569887),(560,1053962164874338334),(561,393248),(564,347),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,15705358563),(576,16242229475),(577,16242262243),(579,1666464917665529957),(580,4021863132213474132002),(592,481935743771074586),(593,56631426072614),(597,119857237147681),(607,15638003880),(609,896331460222980056011221336171),(610,32342566095827116572925966),(614,23879015370789649801011222),(615,4317029045194266574882),(621,1058470170803527855),(626,8671005660219488985293),(627,15906717868),(628,15906472108),(629,101167352111273),(641,1630361895557619791),(643,1058448728581857422),(648,876636),(654,100066027577372),(659,16443654324),(660,16443408564),(664,48933636407313),(670,113259361976353),(674,432),(675,1751936541212622854),(676,1445719259778662482),(677,1769950939722104838),(678,1062978719843836079),(679,14315123789751604543522),(680,282280554242613596177798856738),(681,1823994135250550790),(682,1842008533760032774),(683,15089887040847405711394),(684,828762946816860199),(686,1040456873080971421),(687,3514655),(688,3547451),(690,133605830852786),(691,3691372576),(692,3383583),(694,1094475326912929942),(695,942172),(696,3547423),(699,10662668463157113323554),(700,3350817),(701,111833681743350910123655184),(702,6973711533059362496566),(703,842272098311438490),(705,3187043),(706,1058470169796796570),(707,188030850195478),(709,3514715),(711,78617229123610),(713,3350827),(714,12214280222),(715,8670811983992618975386),(716,16624574905800796888285198),(717,133603280773277),(718,3547439),(719,3186995),(722,3187015),(723,8634004010904221769771),(726,1450016),(727,118209782366374),(728,1058442131310518414),(729,3959832602),(730,32342123373969347006685210),(731,927841582420713487),(732,32946327961798488759795746),(735,16442392632),(738,3547457),(739,14647165200672710262850),(740,127008962429102),(741,3285347),(742,7969961801733878521992),(743,12215058489),(744,14942313105852063088706),(745,15052993570294320398402),(746,10551929453568162258970),(747,1842027226665984034),(748,58827831894042),(749,129207784661199),(750,396364600662482975),(752,8966176092744169619654),(753,3959832618),(754,21475287088),(755,3514703),(757,14942313108601580388418),(758,1558330689328922698),(759,824254950418817166),(760,1526756559844098054),(763,3449175),(764,262161),(766,21475295279),(767,481935743771099215),(768,3416411),(769,12349530278),(771,11437373169657520209951),(772,247616118703174372530829410332),(774,13208904702351903080478),(775,202317321011280),(780,450607),(781,13208904697946609213470),(782,12215058464),(783,73752592536779443454320793),(784,463901001410535438),(785,100065222246433),(786,1630427866859266127),(787,3416427),(788,124830556947708862035353679),(789,3481963),(790,458784),(793,13651572462491592441886),(794,10470228001),(795,119856431841313),(796,69822218379288214656778266),(797,1094493471136481312),(798,216190376380383246),(799,203417369329714),(800,3449203),(801,118211527016481),(802,17594266599438),(803,10551893420373029634070),(805,7718240312),(806,100065222270992),(807,10551803340134145040406),(808,118761685926041),(810,30790016974870),(811,47832447205401),(814,7785349176),(815,3959767066),(816,950380),(818,416),(819,428),(820,14765744330),(821,424),(822,17594266632214),(823,1504253408134668358),(824,4243215057748501389391),(825,16376553698),(829,134706080940236),(833,7181500496),(842,1360181098931675150),(847,63779392733266),(869,114910240571529),(881,450410545104306210),(885,7785472088),(892,8707921672962785788108),(894,118210788794518),(896,7785513052),(897,1094493471136932041),(898,1094472572160663578),(899,12617998506),(900,247605539200129040543652315146),(905,58829174079505),(914,7181303856),(928,73148055830984780174442546),(935,886435798775263908915116195919),(936,1693479911446478878),(938,26391433527334),(939,10551893412126692392977),(940,202317387923503),(945,381),(951,1053962723153895575),(955,1094495120471548102),(956,11678122033),(957,409860004838113311),(958,196819561537571),(959,100616656707630),(960,8043618185727237677083),(961,129207783759947),(962,8486524693838090854554),(963,6912933944),(964,2629919),(966,10551947470165694996502),(967,12617998487),(968,1504245710948802574),(969,846820508149126327687409426454),(970,1058448728716075162),(971,3449209),(973,6980042808),(974,1094503917638443206),(975,68916704736807853516595336),(976,6912868400),(977,206715971493976),(978,8486484160886587252763),(979,409860003831472150),(980,409845160357371918),(981,481935193209561117),(982,96768432914478),(983,463919145969901590),(984,96768164479022),(985,96766553079847),(986,100953866267494516076961806),(987,127005942538286),(988,1035948325248549047),(989,1094503917571096746),(990,175937364090912),(991,12618090910408166268998),(992,3481959),(993,3691249689),(994,599232802376341099175820443793),(995,133605831114962),(996,118761685950647),(997,1058466873409683663),(998,8412557572458243481754),(999,134704738787513),(1000,1040456873416392902),(1001,1094495670428688586),(1002,8412692695292820635790),(1003,94909679945352030904270907),(1004,12322785372643577421855),(1005,133603012305049),(1008,1035945575932575886),(1009,129758144512043),(1010,1058448728514674830),(1012,1094477526137757846),(1013,29058523168),(1015,102816619479190),(1016,129205234262062),(1017,101167351095319),(1018,100617260548135),(1019,108205613165563492789141574),(1020,10551803340134145040398),(1021,100615380738087),(1022,10551947470165694996494),(1023,1040455770481934478),(1024,1040440377856114857),(1025,11142315338119512449038),(1026,113812742217870),(1027,34458075451054643992690728),(1029,16443408569),(1030,25502253109),(1031,547232368480420023590592848008),(1032,196819494387782),(1033,287),(1034,120960977658043),(1035,133603280773274),(1036,17044175241230),(1037,2629947),(1038,247613398288011824690650169360),(1039,1044962122311065775),(1040,517964540790104090),(1041,129208119345182),(1042,3481935),(1043,3449143),(1044,199025228603490),(1045,517963988148158493),(1046,6979977264),(1047,8523413685532976595112),(1048,3416379),(1049,86322065391674),(1050,23287717980),(1051,10551893412126692425745),(1052,1026942225773895887),(1054,3481903),(1055,125358554357967),(1056,458800),(1057,8043744286519219970071),(1058,846824135369770964976767582230),(1059,7859263322892843270280),(1060,4243016880121228558358),(1061,2621481),(1062,71032915316044996990574763),(1063,70730646931632093518160014),(1064,8117288054694379421836),(1066,1040432131183337622),(1067,3416445),(1068,963869287847886934),(1069,14315123807345938333762),(1070,16309330098),(1071,120411020517526),(1073,1062978718233223343),(1074,1094504467595583658),(1076,66497783078335928956305556),(1077,1094503917571162290),(1078,936862535235518608),(1079,102264782405689),(1080,12765664862997775466522),(1081,1044962120432017583),(1082,1040432130981970062),(1083,8486484121853924925523),(1084,196819494158374),(1085,1053905541636317214),(1086,59380809351242),(1088,1360182748199043086),(1089,14430150809),(1090,1035930179346415643),(1091,102816686727321),(1092,3481969),(1093,12766061192959392145434),(1094,93469629595694),(1095,842268247806033966),(1096,1053962173465280654),(1097,1414190210337841178),(1098,3039553),(1099,12416630957),(1100,1053962723422486682),(1101,63777848885280),(1103,103366367679853274331308047),(1104,3758489632),(1105,3039543),(1106,981897980947316763),(1107,102816753819802),(1108,113259898847265),(1109,100066027577377),(1110,12415533088),(1111,247613398103517356855681695750),(1112,7718404188),(1113,66498483964537087903039633),(1114,3416435),(1115,1053944579131490446),(1116,127008761110694),(1117,83568857112606),(1118,199018786078794),(1119,25502310492),(1121,104576031409769848825667615),(1122,133605831139515),(1123,371),(1124,21475098641),(1125,13651108582383788974135),(1126,120960977617083),(1127,13208332681419566997542),(1128,103915594293390),(1129,96218677321870),(1130,1414193508872806426),(1131,13208337187768711700553),(1132,98967590600734),(1134,1058466323049865370),(1135,25502244956),(1136,977393278989377552),(1137,1035946125889749142),(1138,517946396499173398),(1139,1094495120404332698),(1140,34456821090474779031453702),(1141,3449191),(1142,125359158419656),(1143,128656685768782),(1144,15385679030045859094554),(1145,1288077324264357913),(1147,125358889951436),(1150,1693416687648833561),(1151,47834259308566),(1152,1094501715326394523),(1153,8560329705972183711912),(1154,1914056233065988110),(1155,1035928531555958934),(1156,3514711),(1158,126457998663854),(1159,311),(1161,1094477526070542490),(1162,123615100291544634567647238),(1163,102266795671609),(1165,391843406298734618),(1166,1094495120471548054),(1167,8634112154473641828406),(1168,1094498968963555482),(1169,3758481440),(1170,21475270688),(1171,63779392602162),(1172,133605830910135),(1173,133056142303399),(1174,1693479911513587742),(1175,990905730965176473),(1176,113261912113209),(1177,247615514018881117783834509318),(1178,127007620407462),(1179,1099011915513651410),(1180,8966176092744169758924),(1181,62871485144761566481203340),(1182,2028466291749516060052333485178886),(1183,335),(1184,1515552),(1185,125358889861273),(1186,2028466291749552967052931537059846),(1187,134702725243050),(1188,21475287072),(1189,1040449725517127830),(1190,114859759230007490814427170),(1191,534850549165912247018506551433),(1192,32039412254177977467748358),(1194,1099011914909311159),(1195,134156727762995),(1196,409871001766641678),(1197,83015275634714),(1198,9664077854),(1199,12618036865563303231567),(1200,1040432681274695833),(1201,1053945129088696474),(1202,950379),(1203,247615514129584102423453556770),(1204,133605160050871),(1205,584378731273512074013100851360),(1206,128657021952174),(1207,117279825469321911719968800),(1208,14315123789751940145186),(1209,122407096840658888262115334),(1210,118761685926067),(1211,69823878784447326914224270),(1212,125359158263965),(1213,450592),(1214,8006855317920656318642),(1215,102816485294234),(1216,3547447),(1217,486447589735653418),(1218,990910679237206161),(1219,819754099772031033),(1221,1540347076943732758),(1222,269901155141203033518137425948),(1224,819754099772031030),(1225,1058466322848276625),(1226,2028456387322359838346025126608906),(1227,17594266632206),(1228,8670960626971792859293),(1229,1026924631440031901),(1230,129207784399023),(1231,1414162721943052317),(1232,14161477815),(1233,86446239846732505211420686),(1234,121510666248348),(1235,21476286496),(1236,129207314825421),(1237,133605831123122),(1238,1504280895925338182),(1239,262473513392673069347169959946),(1240,8486488679886492393677),(1241,8634058125577939419334),(1242,6368939089060275454118814315561000),(1243,12765628834200219279389),(1244,126455515504777),(1245,10201014302),(1246,127000640020519),(1247,1058449279075868826),(1248,12765556771658043711519),(1249,856727655831627959765636988954),(1250,1035927981598785678),(1251,124807925784691),(1252,12617969311018801094687),(1253,8670987648019868516461),(1254,12282282041),(1255,1094503917571113162),(1256,7018293144695921571928420030791706),(1257,884828),(1258,120960976511003),(1259,995409880751382726),(1260,1558295504352436253),(1261,175925618794525),(1262,777520040665255826518918438959),(1263,3221479441),(1264,1693555777816100905),(1266,14497276102),(1267,1666456668710273139),(1269,8966176092744169717970),(1270,1094504467595583690),(1271,972895730301067417),(1272,968374537144442910),(1273,127558852821063),(1274,1378133375638200343),(1275,8412701699742960402574),(1276,120960977617053),(1277,118207567044679),(1278,1630361895557636173),(1279,1094495670428696791),(1280,3221479453),(1281,208914927673436),(1282,127008761258150),(1283,16443408573),(1284,3357573164581626568726),(1285,129207314800791),(1286,129207382008015),(1288,15772377293),(1289,65288783422209257534333078),(1290,1094478076094898330),(1291,1044962122311000233),(1292,202317119479885),(1294,526977238139502632),(1295,114363101438023),(1297,127008090284239),(1298,1044962122311327951),(1299,8486479672687237652682),(1301,120960977592525),(1302,1026919682966642856),(1303,118761685901513),(1304,1040445877025063113),(1305,10551929453568162258958),(1306,13873005512194010202168),(1308,133605361270971),(1312,133603213525146),(1315,133605428519069),(1316,127008023109787),(1318,8670987648019868377263),(1319,12618090910408166268950),(1320,13872987473606244515896),(1321,133605831172283),(1322,1040428282691272873),(1323,927843781712404495),(1325,1360178899908419598),(1328,114363102445643),(1330,233653402353738),(1331,981883686357368922),(1332,127558852329543),(1335,1094498968963571890),(1336,8966144560948835467414),(1337,1040432681274695830),(1338,16443449524),(1339,1040455772025569454),(1340,1711570175788523568),(1341,1040450824827379878),(1345,11437499272096421175334),(1346,125908511481958),(1347,8412692696942356586638),(1348,3652689537967054733318),(1349,810742502202146832),(1352,16376553623),(1354,126458401571015),(1355,113259361722383),(1357,12322888959833724805134),(1359,355810211233259542),(1360,13208386729564038815782),(1361,127008761372879),(1364,1040455773099507878),(1365,1094503917571063974),(1366,1094503917638443174),(1368,101716571013289),(1369,842269349196808334),(1370,1040450275608486038),(1372,12322906976431257542726),(1373,1094501167718318230),(1375,133054732345422),(1377,133050571595792),(1379,15704367134),(1380,125358554357905),(1381,202317388111920),(1382,202317388111919),(1388,1035946675981107400),(1392,224308023345251),(1393,129207985979598),(1394,16309305499),(1395,4219253764885110406635521900691482),(1396,127008760987814),(1399,128658296356969),(1403,968375087236792473),(1404,1094498966815842487),(1405,8966171564952333508777),(1407,1026942225639727261),(1408,16242221173),(1409,1089970077414260853),(1410,124806650757288),(1412,206715971493944),(1413,7453326878976280207414),(1414,1099011914909573335),(1415,990912328102273181),(1420,968374535332282392),(1421,129207784317098),(1423,118209849516210),(1424,1040432681274720431),(1426,1035941169831927838),(1428,127001244287006),(1429,7626473246008580983934069625913378),(1431,11437499272096421175318),(1436,1099011915446182062),(1437,1053941280395296874),(1440,927840490828922958),(1442,1914121654074990606),(1443,963853886832238615),(1446,1035926881885814886),(1449,11437373169657520111647),(1451,21475221536),(1454,12550840477),(1461,126454038577185),(1462,1099011913835569335),(1463,14497276083),(1466,601709891971126388097375912136),(1467,940869491805035133013149941794),(1468,133605092688055),(1470,1035946124346056878),(1471,282280554095039643588458012712),(1472,116010759012502),(1473,103366643867802),(1476,1099011914171326642),(1478,118210050842790),(1481,133605831172279),(1482,8671005662968670707854),(1483,203417369329699),(1486,91277847339953085911261215),(1487,8966144560948835704986),(1489,8670996655768945770638),(1496,8966144558749409992854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db210cc2e30379 0x143a11fc7e907d6 0x35413e820112fa 0x173c348823f0d32) (w 0x1e1c2b0851704b6 0x2dd435085450dd6 0x1a9420483f70432 0x86635381c1069a)) (q (w 0x138c24485d100d9 0x1a4c2a0853f0876 0x196c28c86a30d36 0x5bc157864107b6) (w 0x11cc0d0406d8972 0x26a41c483e909fe 0x1904299806d0d42 0x192c1ed82af0c92))) (q (q (w 0xca41fb81bd0a32 0x125c26086a511ee 0xfa44f5423f8432 0x1024352823f0bc2) (w 0x1f5a10cc219080a 0x209455c423f8746 0xdd43e8866b0582 0x9bc315862484df)) (q (w 0x26b449d426f8cd6 0x140c23981a10582 0x19ac18688250c56 0x18a40de42e3804a) (w 0x17fc458865b0712 0xb9e26f843f11be 0x1a3c171826f0ce9 0x1a9447b840905ce)))) (q (q (q (w 0x11b423581c1080a 0x2592137c2190d52 0x11cc43e42e38a32 0x1f4c1d183070f8e) (w 0x9bc35082e3037a 0x1aa4202846509be 0x175c565426f8432 0x18c411585210ba6)) (q (w 0xf6c3cd86eb06e6 0x1a6c34984df0d06 0x23dc19483f70d46 0x8640e086a90d4a) (w 0x70613786a7096a 0x277a10cc2011641 0x80458f422b83ee 0x18b44da825b0b9e))) (q (q (w 0x1a8c492835308c6 0xa7427c426f9096 0x1b430442e78a6a 0xb9c25a84b9026e) (w 0x11c41b78ac9075a 0x1384137810f022a 0x196c41884390a7e 0x222433a85bd0c92)) (q (w 0x8ac1ed86650ade 0x6f417185190cd6 0x70435286a30d36 0x94a036c6990d22) (w 0x127c1f781490a12 0x1a9c40884b50582 0x185c43284d708f6 0x1a4c20c8557030a))))) (q (q (q (q (w 0x96c35484fb0d46 0x9a453c84dd09c6 0x222414e85cf04c6 0x532137c66b0f82) (w 0xbb627685350a2e 0x11c41008b891591 0x203421c8517136a 0x7b417689d30a7e)) (q (w 0x1b4351826f053e 0x192433288571062 0x15142e2884b07b6 0x19d4352810f0d32) (w 0x9be0e086910236 0x3541cc89570b65 0x8fc23886a11592 0x259446f85170872))) (q (q (w 0x1994418885704de 0x19d4352810f00da 0x1a640e086910236 0x1b60e0806d0c76) (w 0x1aa401780dd06c1 0x215c2de88df16ae 0x18d4083856b0ad2 0x70448e844b0116)) (q (w 0x41e21c806d0d22 0x10c4382838912e9 0x10e40e081070d42 0x8fe20d81bc820f) (w 0x1c0c0734107820e 0x704352844b12f2 0x25d43ca876e84df 0xc1c34e84cd005e)))) (q (q (q (w 0x239c16082d50116 0x1ddc1d1891d11da 0x1a3c31a80cb0d42 0x31c03686910d4a) (w 0x41c11f826f0382 0x8fe23a8502820f 0x1a841aa82c113c9 0xe041c1869d033e)) (q (w 0x13040e081070d4a 0x9be4b481bc833f 0x43c30e82ed85c6 0x704083819f08e2) (w 0xfcc4b4892a833f 0x26740cd80a303b2 0x118c0f081ed005e 0x1b4087861d06ab))) (q (q (w 0xde60cf86a90382 0x13e42448269026d 0x1714318865b09ee 0x1a4c28c854507b6) (w 0x21ac0f241378d36 0x4dc0de821f0732 0x173c4204137875a 0xb7c4f24137826e)) (q (w 0xbc4ce819b03b2 0xe1409b81e103da 0xde423883811592 0x704352819f0d52) (w 0x13d209bc10700da 0x170c29f8889045a 0x1aa20cfc2a30ec6 0x43c30e835505da)))))) (q (q (q (q (q (w 0x1b409b836f08e2 0x19d2036c1c1020e 0x1b6348806d0456 0x24ea083caab0379) (w 0x4de1bd8337004a 0x18ac10482030315 0x151433583590b3a 0x70653781bc8317)) (q (w 0xce33e80330e21 0x2a220f2c08d00d9 0xfcc02642038596 0x7960f28b46845b) (w 0x1a7a16fc1190c59 0x18ac26385ff0a76 0xd7a176c30d0cd6 0x10e44b74337861a))) (q (q (w 0xd6652081bc86ab 0x205a1bccabb0379 0x2b9428689ab140e 0x2574450437b8446) (w 0x141c01743a18b2a 0x13e414e879a8757 0xf6c31884b906e6 0x9ac2dc8a78875b)) (q (w 0x9a1d8c29f04d2 0x2c9411e43b5822a 0x26a418e8a270712 0x11ac1fb83b50182) (w 0x102c026824f1286 0x175c1d8423d8c6a 0xa74216431d8ba6 0x196c18e84b90f36)))) (q (q (q (w 0x148429185bd0c62 0x8f436f896507b6 0x93c1fb89430652 0x1b2436886d90c6a) (w 0x12e4279423d876a 0x110c238831d06de 0x18c432d88df0872 0xf6c29085230b7a)) (q (w 0x1b6436f8ac712ca 0xeb21ddc6c90da2 0x13436983ad87f6 0x23b423889ff0702) (w 0xb9a1e0c10f05ca 0x11c418e836f0a46 0x253421c84430882 0x16f4318865b0782))) (q (q (w 0x43c15783db0f2e 0x12d436486d10db2 0x8f41dd80c10dba 0xed4090824f021e) (w 0x11445540c1804e 0x7b4416829f06e6 0x47c4a6802f0972 0xf6c36785bd0cb6)) (q (w 0x304255843f019e 0xed436c86d10d92 0x265a060c121004e 0x46c34440cf807e) (w 0x19e408c8674823f 0x48c08d8690847b 0x4bc2cc4123847a 0x1a7a11ec1310266))))) (q (q (q (q (w 0xf061c883bb8a32 0x1c021e2c0d504f9 0x177c18b866f065e 0xd7400d803d0aaa) (w 0x6e33385e706ae 0xc5e21e84e10e01 0xcbe069830f0851 0xd6a1e3c8110e59)) (q (w 0xa4458243d792ce 0x82412e89b487cb 0x71c057425d82da 0x6f2057c1b50412) (w 0xe8c0de41b590ca 0x85610a81bc838f 0x6f210dc21b0379 0x14340de43a38a4a))) (q (q (w 0xfae28581bc87d3 0x6f21fec50f0379 0x11f40de43ff8a26 0x88e11181bc8803) (w 0x6f2204c4fb0905 0xe740de43998732 0xea61d481bc873b 0x6f21d3c3a70379)) (q (w 0x13ec293421f843e 0x88611081bc8823 0x6f220bc4fb0901 0x1f1c0de44199242) (w 0x10de4f581bc883f 0x6f2221c79d0379 0x27b40de44499356 0x117e33981bc889f)))) (q (q (q (w 0x6f2232ca390379 0x273c0de446d948e 0x120652981bc88fb 0x6f2241c4fb1585) (w 0x2c340de449f8aca 0x132627d8b00897b 0x6f2266c4fb1605 0xd3c0de44ef92aa)) (q (w 0x13c657d81bc869f 0x6f227cc7050379 0x29c40de4503923a 0x142e57c81bc8a13) (w 0x6f2286cb390379 0xac40de450f9522 0x144e3dd81bc8563 0x6f2201c4030379))) (q (q (w 0x24dc0de45158fb6 0x147e5c981bc8a37 0x6f2292cb790379 0x2e7c0de45279762) (w 0x155e57281bc8a57 0x6f2073c0e70379 0x4740de455b8b36 0x158e27d8abe823b)) (q (w 0x1f122b2c9130379 0x21ac0de456989f6 0x163655681bc8b03 0x270a2ccca150379) (w 0x1140de459b89f6 0x16a647881bc808b 0x6f202dc05b0379 0xf540de45ab90ba))))))) (q (q (q (q (q (q (w 0x16ee27d874087ab 0x21122e1c8c50379 0x24e40de45d189f6 0x121e27d84868bbf) (w 0x6f20a6c14d0379 0x101c0de436186c2 0x13ee48081bc880f 0x6f22f0c9290379)) (q (w 0x15b40de437b86f6 0x30606081bc8adb 0x1ec20dec7791101 0x5ec31e8031005a) (w 0x314045801302ea 0xc608d8089017e 0x14d2250c43f0941 0x173c45045f38a32))) (q (q (w 0x17fe4c187108beb 0x1d2c335847501f9 0x17fc38e40fd8e92 0x184625a8aa08bff) (w 0x28022dfc5bf07f9 0x146429986cd0106 0x1acc1ed86490cb6 0x63423b408387ee)) (q (w 0x6362c185470202 0x14fc0c684e30a9d 0x172c1718476831b 0x12640c6820b0b42) (w 0x1c5c1ef863f0d3e 0x190432d870f0dca 0x5bc2a28561055e 0x14641ed86490a66)))) (q (q (q (w 0x2541fb864b04d2 0x28444b2871c82df 0x15ba0c6c04d05e6 0x293c1f1838d0c12) (w 0xca40c682eb02de 0x1c5c2058943009a 0x20c07087190e1e 0x14cc33389090d9a)) (q (w 0xfdc28c83db0c92 0x22fc4c6853e8107 0x20c2e7416f8a32 0x1b32041c3f70c96) (w 0x1b320c6c6970232 0x250a105c6b3022a 0x82c38c80730692 0x20408780bb018a))) (q (q (w 0x1e41fe40c58416 0x8d44c842eb80f6 0x1a407b82f382f2 0x1c645648453112e) (w 0x2dc15c820b021e 0x2de38c8943018a 0x1c6405b80251285 0x2b2423840b78416)) (q (w 0x3a604480e90653 0xe4406a88350849 0x1e3c287804d0e1a 0x3ac2258715013e) (w 0x2b2440584710872 0x1c6410580e9017a 0xe4c14f43df821e 0xf6c0b985bd084b))))) (q (q (q (q (w 0x187c078823b1322 0x96c105807700e6 0x11c402a810f017a 0x1b3407483df08a2) (w 0x82c08787190046 0x2142011c0b7018a 0x8c105810f08a2 0x1a202ac0c5015a)) (q (w 0x2b24076889705e6 0x82c087871900e6 0x3140118055015a 0x9d40bc806880ab) (w 0x8c06287191592 0x15405e8089046e 0x8e10580b7021e 0x103c07b8a0705d5))) (q (q (w 0x11c405a8083024e 0x16402b805112f2 0x44105810f0e32 0x8d413a40518046) (w 0x11ac03980be80ab 0xff202bc10f00ca 0x20c11d823100f6 0x17c0d984711322)) (q (w 0x3c071805500ae 0x444bc810f00a2 0x3e38c820b0046 0x25e404480b50651) (w 0x1740f340518022 0x1560088979004a 0x15407b800f01dd 0x43c38c897900a2)))) (q (q (q (w 0x188c01180110416 0x250c07480bc801f 0xe241f54023804a 0x3e007818c80af) (w 0x1660b8857d137d 0x23a02ec00f0c59 0x1b3202fc08b156a 0x14406140898456)) (q (w 0x17ac026809f017e 0x9ac27084e30272 0x19f42e789250cc2 0x1e8c584825b0112) (w 0x1c3c37287170a32 0x16f4041800f0e32 0x14638d83db0c92 0x14409588c90cf9))) (q (q (w 0x14600783db0b7a 0x13fc28282290001 0x10844b9861508ee 0xdfc1ad80d30016) (w 0x1d5c41b87910502 0x1c3c372867d0066 0x179c2af8711001e 0x2b615786410cce)) (q (w 0x2c21080010c7d 0x4241ae835b01a6 0x1c3c37286450502 0x179c2af8715001e) (w 0x2e15786410cce 0x218c0c2865f0e19 0x1c742d884e909b2 0x8b205ac307061a)))))) (q (q (q (q (q (w 0x2d41ab88710582 0x2d6016808b020a 0x4e438e81f10e49 0x1c34063897300b2) (w 0x1bdc05a87a70cda 0x2c01685b7007a 0xe0c28c89e1124a 0x1b9438b836f015a)) (q (w 0x20c366800f0e1e 0x1c543888051092e 0xf6c32486310b7a 0x2e333858b0bce) (w 0x4ac02cc41b08e1 0xdd405640b58106 0x2d2056c7110cfa 0x1b3438a80ad0016))) (q (q (w 0x14c2005c051092e 0x173c33e864b06ea 0x3c23881290256 0x2c22587110106) (w 0x20dc4ea835a815b 0x1b34007867d0066 0x179c2af844b0e22 0x2b241c2844c8067)) (q (w 0x2c38c86670066 0xc2005c0ad06de 0x11bc0fb85f5115a 0x20fc04186cd001e) (w 0x2c1be83810cfa 0x106c49740318e32 0xb4322805f0252 0x1b3400782d706d6)))) (q (q (q (w 0x2c01880510106 0x1a5c2e788fc8067 0xcc4bc84710252 0x288c02683db0c92) (w 0x20c38c800b0062 0x7c4403400b80a2 0x197c0c280de8063 0x3543fe802d08c6)) (q (w 0xce38686cd001e 0x2c028c44b08d9 0xce40980330e2a 0xe4a02fc4011339) (w 0x3c2be819f02be 0xdc427940ad8066 0xd14290852d0e22 0x118c31689650086))) (q (q (w 0x1c7426f855b015a 0x1c3c372871700be 0x1c6c044867d001e 0x2c01983db0c62) (w 0x2243f586f68113 0x1faa044c00f0a8a 0xa8a056c545001e 0x11fc1bd40b5801e)) (q (w 0x2d605a81e10a0e 0x88c063878506f5 0x1bdc05a802d0212 0xf6c2af85bd015a) (w 0x3c04484970cce 0xce00580330d9a 0x2265a98a830d9d 0x1422057c0af1031))))) (q (q (q (q (w 0x2d60e0855700ea 0x17413481f10679 0x1acc06484630b66 0x1c3400787170066) (w 0xe341db869e816f 0x38e17788d6818b 0x51a074c2e30e39 0x123c15b40ed82fa)) (q (w 0x3c6131884081df 0xfe41fd825f16ed 0x1ce437786eb1612 0x53c33288570f2e) (w 0xf0207bc2af11d6 0x4ae3b5812788ea 0x125427784930a9a 0x126429c414f891e))) (q (q (w 0x80412b850504b6 0x22c3df890702ce 0x1254277839103a2 0x17dc3cb8859091e) (w 0x50c5a682af0c82 0x135a0b3c145027e 0x124c24780370d2a 0x5f60d38192806f)) (q (w 0x7bc0e5803f06ed 0x164c2f4803702fa 0x1e8419985d30b8e 0x1ce4242876b1596) (w 0xfe41fd812704f2 0x53c01781ed02ce 0x13bc3358889107a 0x23643ae8495091e)))) (q (q (q (w 0x5140a18859169a 0x13640954037827e 0x18040c28871060e 0x2d3424986650cbe) (w 0x50c42c872b01aa 0x21a2093c13f028a 0x1ec36084390252 0xe2403889d90862)) (q (w 0x80447983ff0d4a 0x16cc09386010abe 0x1cac06a86650cce 0x12542478859006e) (w 0x4fc0a188d90eba 0x8041f44037828a 0x35424a848f0b66 0x4ae171876a824f))) (q (q (w 0x49c32f818509ae 0x124c247872b01aa 0x4fc0a188d90eba 0x15345be4127828a) (w 0x123c09380370926 0x14e413686a4829f 0xb044f283f70816 0x53c3b584751022)) (q (w 0x23ac3cb8037096a 0x125409384ef055e 0x4fc0a18b4d091e 0x46c0f54037828a) (w 0x52453441278d0e 0x9dc01f81cd0fb2 0x7b415e836f024e 0x123c248881f005e)))))))) (q (q (q (q (q (q (q (w 0x7340a484a8824f 0x53e248848f007e 0x6d41c8889f10e1 0xb41b48307064a) (w 0xb043aa81cd030a 0x12a425388590292 0x49c0a78747144a 0x17dc300883d104a)) (q (w 0x7b415786650cd6 0x236401b881f005e 0x124c24882bb091e 0x1d740a18145027e) (w 0x209c4c38b52806f 0x50c0a2813f055e 0x4fc51288590e32 0x52401b8143028a))) (q (q (w 0x49e24784910952 0x102c22c843908e1 0x92422d8105025a 0x19941b788270c02) (w 0x1d743b58ab9055e 0x4fc0a2814308ae 0x261c571893f0e32 0x4fc093874701de)) (q (w 0x12a40a48143028a 0x27cc2478491006e 0x116a077c491091e 0x261c124808b0dfa) (w 0x1c640a18145027e 0x4fc0a28986824f 0xcdc3a3412d8286 0x1d743b38a8501de)))) (q (q (q (w 0x3bc571876a81df 0x23ac4128879150a 0x49c16082af0cd6 0x4b44878b530ea6) (w 0x14d2077c0370e32 0x12b45a6849b0992 0x5141c883e70582 0x12440a1813f091e)) (q (w 0x117c2fb87970292 0x25c3ae8495091e 0x4fc0a2814310b2 0xdc38c812d055e) (w 0x13240a6412781de 0x2d343c38b0907ee 0x4fc24781450952 0x5242488143092a))) (q (q (w 0x3bc09382af0f2e 0x206201bc037025a 0x1b6a077c29f038a 0xe942194037806e) (w 0x125425e856f0872 0xdb2093c037091e 0x18b4063814d84b6 0x4fc39588d9024e)) (q (w 0x4aa093c143028a 0x118c0f6802f0a9a 0x125425e81270926 0x18b2093c48f006e) (w 0x2332093c127025a 0x14443b5412b9342 0x10e41a9802f0a9a 0x123c316825b0256))))) (q (q (q (q (w 0x25ec38c80370926 0xb244c987468257 0x2a2c30888790ed6 0x23ac301814903ee) (w 0x18b4157846304b6 0x1244247881f169a 0x21644bd8719006e 0x4fc0a28143024e)) (q (w 0x14842224127810e 0x14444b2860b0662 0x1dac4cf85d70c1e 0x135c46c8269096a) (w 0x178c4188889030a 0x2d3431686650cd6 0x118c0f6802f103e 0x1cac09385ab0402))) (q (q (w 0x123c4bd87190256 0x1bbc2498491090a 0x10540a18145027e 0x123c28f4127806e) (w 0xfe4595412b806e 0x1bac330826b04d2 0x1e5c39c86ef0a6a 0x4aa0a7c4b5055e)) (q (w 0x50c42c814f0992 0x1b6a095c13f028a 0x209c2d582010c0e 0x3da0a7c719055e) (w 0x1c64096814f099a 0x5140a188590256 0x2d4c36d40f7827e 0x1c6409684a90292)))) (q (q (q (w 0x216407b8767103e 0x51409f8491091e 0x3de15788270286 0x92423880ff0471) (w 0x93c0a482c10896 0x1d1c25484a711b2 0x43c2488767150a 0x192c1fb8719024e)) (q (w 0x123c24a84bd025a 0x5140a1813f006e 0x209c3cb812d1612 0x13343358825055e) (w 0x5142478495097a 0x3dc09f80370286 0xb9c1b784708257 0x112c35284b50816))) (q (q (w 0x2d3446c824f0232 0x12f4266812b103e 0x19ac3cb888901ee 0x124424a848f055e) (w 0x43c0a18145027e 0x92207bc037024e 0x2d340a9862101fe 0xabc41388d90b92)) (q (w 0x7b40938719025a 0x51409f80f7005e 0x93c093412b8286 0x21a40ea8886825b) (w 0x46435280d90102 0x7b4093810f11b2 0x50c0a2813f005e 0xdc095812d0896)))))) (q (q (q (q (q (w 0x5245a9403781ee 0x3de1c0898481b3 0x2242093c3e70099 0x96c129412b805a) (w 0xb041f68126825b 0xff2093c3890116 0xdc15f413f940e 0x51601b883e8287)) (q (w 0x1f420a7c03711ed 0xdc3ea4167806e 0x63601b894282fb 0x51a0c9c037086d) (w 0xdc4fb4147806e 0x75601b8a86834f 0x20e20f3c0371591 0xdc28441eb806e))) (q (q (w 0x8a601b85268417 0x472116c0370a55 0xdc476411d806e 0x8d601b8afe8463) (w 0x266a11bc03712f1 0xdc0294239806e 0x8ee01b8a2c80a7 0xd02127c0370f99)) (q (w 0xdc4bb425f806e 0x9de01b8ba284eb 0x113215bc0370bbd 0xdc17c42bb806e) (w 0xafe01b855c857b 0x8a02ac03700a9 0xdc3cf4023806e 0x2d601b80b485d7)))) (q (q (q (w 0xc0a01bc03701d9 0x17c41ca40918122 0xb243d788ff075e 0x19143368017007a) (w 0xbbe1eb835c81db 0x482179c95d0545 0x25c2c342f980c2 0x39401743038e6a)) (q (w 0xa8a072c2ad0552 0x232a12ec2a104ba 0x2702151c2ab055a 0xa8a194c2ab0552) (w 0xab41dd42a3918e 0x11a419443338556 0xca436843378da2 0xa9c0a984a28653))) (q (q (w 0x2994335433d855a 0xd1615682a90683 0x240c34d81731425 0x12cc1fb80a70b1a) (w 0xfa428b85350a6e 0x924122808b0402 0x1e5c08784010482 0x29c34d4249904e)) (q (w 0x49c10080c3048e 0x145c1fb851b07d2 0x209c2fb85350a72 0x60c08784010f2e) (w 0x41c2c681810966 0xa7c2e082490292 0x1cec200826303da 0x159c39e86fb067a))))) (q (q (q (q (w 0x29e1a283330df6 0x2042093c3030da1 0xab415382af11d6 0xd0439e42498e76) (w 0x199c48481268607 0xb6c1a3814e867b 0x92419e83419446 0xd1420481a0868b)) (q (w 0x92419e8a2305b6 0xab445e873c867b 0xd16154866b0c56 0xd1428381e101e1) (w 0xd7c151802d0e42 0xaa4153833d0e66 0x3c633385e7014e 0xca439b80b5024d))) (q (q (w 0x1004333858b1212 0x924078805f0e42 0xab41548303014e 0x1c3c200851e814f) (w 0x3041a940f1814e 0x1c8410f896301b6 0x1bec053870f01ca 0xc0a072c0f10e7a)) (q (w 0xaa407283c90802 0x924053870f055a 0x3c619b872081cb 0x22c30085ed00b5) (w 0xaa415388ff0cca 0x1cdc053870f0556 0x100439e412781ca 0x18ac40888bd0e76)))) (q (q (q (w 0x31c21486050f82 0xaa4153805b0806 0x1c3c10f82ab055a 0x87e0728737014e) (w 0x1a6c368826d05bd 0x49c39a821f0142 0x1cdc07880a70e1e 0x17143de40a781ca)) (q (w 0xb3408540e58a8a 0x3c62e28571054a 0xb6c511840502f9 0x29e19980a6824f) (w 0x19ec26b81d706d5 0xad423e845f0642 0x5dc25f82f50566 0x100453b81070886))) (q (q (w 0x5f6159847c82ef 0x6741108141093d 0x5dc0b184010bc2 0x8842244107820e) (w 0xcec33d845e8283 0x5dc0a08107036a 0xb5c19041078802 0x100419d85130286)) (q (w 0x4ec4174141820e 0xd942748b1b03b6 0x144c0da82210642 0x112415a81070676) (w 0x50a0a0c4010282 0xb720bbc2d70636 0xacc0c9c193074e 0x41c20081770df2))))))) (q (q (q (q (q (q (w 0xdc50b4177889e 0x86c426819d028e 0x1be41b282230442 0x5dc15a82b90892) (w 0x5040838401089e 0x134415c847c806f 0x41a0bbc141006e 0x5f2083c1770326)) (q (w 0x5f60a0803709a2 0x5940c9c13d0a51 0x50c0eb81b10bc2 0x41c12f840108be) (w 0x50401b84d102fa 0x64c574403782ee 0x10040bb803708be 0xe40698108806f))) (q (q (w 0x50626f8322820f 0x7f20b2c3e50239 0x11c200ac0150366 0x79c23841778896) (w 0x1f940b8816882fb 0x2acc4bf814682d3 0xba0b8c19b02e2 0x5c47440f181e2)) (q (w 0x1754519824b16a6 0x64e05385711302 0xb0416d85dd0099 0x6c64988922833b) (w 0x12dc24e82e90a65 0x5c33788ae836b 0x24cc4ac84230852 0x29c1c883fb07f2)))) (q (q (q (w 0x4d446786f0802f 0x5343164135825e 0x75e0538994829b 0x4a42e6817f017d) (w 0x1c1a05fc0810816 0x3d20bfc2930332 0x11fc15e87cb067e 0x1cc0e0850306f2)) (q (w 0x8a07ac07b00f2 0x11cc53b402380aa 0x54c04841c18582 0x25243c48a3283b7) (w 0x19c02a806483fb 0xff202ac38100a6 0xe9c13785250f9e 0x256c12a40658442))) (q (q (w 0x87e233880e80cf 0x2fc00982f70df9 0x92604f80138b9a 0x154a12fc0a70bd5) (w 0x29c2aa426f814e 0xa9605385c68547 0x174a153c0a710b5 0x29c2a342a9814e)) (q (w 0xab6053854a8557 0x16e215cc0a70c11 0x29c24442bd814e 0xb6e0538972859b) (w 0x245216fc0a7099d 0x29c0aa42f5814e 0xc0e0538b2a82ab 0x40201dc0a70075))))) (q (q (q (q (w 0x29c1074101814e 0xc8605386e2841f 0x20720c4c0a70311 0x29c1b84323814e) (w 0x10605380408653 0x7a2059c0a70165 0x29c00041e9814e 0x62e053818a8003)) (q (w 0xec218ec0a70639 0x29c00d4333814e 0x5be053816e8037 0x1592053c0a701d9) (w 0x32432f40ed81ae 0xa840fb864c866f 0xcf62a285c508c6 0xee41df894f108d))) (q (q (w 0xd164a4871c867f 0xd1e3c389fb10f1 0x98c29b84fd048d 0xd5e4ae829e848f) (w 0x1fda1b2c5d10da9 0xdb6110840308e6 0x1e8c4af851700ad 0x9ec00e827c80af)) (q (w 0x16cc121866c803b 0x9f600c83968487 0xac21b8c8930a85 0x10e445842b18402) (w 0xdf621c882086ef 0xb3a1cac4df1305 0x8bc53942cf8592 0x235440d8948845f)))) (q (q (q (w 0x1e9c01e8000875f 0x199c2af81070c8a 0x26e156809a8003 0x41c3fe878d007a) (w 0x179c25987b48763 0x9a1dcc667105a 0x2bba1ddc56f087e 0x8ea1dfc82d07b2)) (q (w 0x5e60ee81df02f2 0xe9431a840b0ca1 0x77e22589f883bb 0x1b7a0eec3a503ba) (w 0x220c036423b85c6 0xe96367811903ce 0x7b45418313005d 0x6142f281e1053a))) (q (q (w 0x16f44c0856104f6 0xe9410483db0a8a 0x79c0a787c884f7 0xe8c43443138706) (w 0x1d41fe808500e6 0x79c0a7839907e2 0xe0c0ee810f01ce 0x9ec00740858c86)) (q (w 0x1b2a042c0850626 0x43c04f85cd017e 0x46c34540bf8816 0x2fc090427b9652) (w 0x21604280bf8246 0x2160428381017d 0x2fe2388a2f046d 0x43c09181210816)))))) (q (q (q (q (q (w 0x33411b83b48627 0x2140878471145e 0xe66021802e8707 0xa521c1c40b0705) (w 0x10c00a813d0276 0x114c012813701e6 0x53c05f40158566 0xc4c1c18635002a)) (q (w 0x192a05fc085021e 0x107451a429584da 0xa541fb80ab08e2 0x43c28c83db0c92) (w 0x10141d3841e8157 0x11fc05580e708e2 0x43c042806d03ba 0x281c28740ab817e))) (q (q (w 0x941bc80f30627 0x39c2388405029e 0x43c04280bf03ba 0x22c2073c1230c6a) (w 0x11c44b5843909ba 0x39c20b829507ee 0x774087806d0156 0xbaa055c0bf010a)) (q (w 0xacc4d289e505ee 0x43c205847115b2 0x2ac05f808503ba 0x50c03d88b28157) (w 0x27c040888307e2 0x39e2068298817f 0x39c11b840b017d 0x2fe040809f021e)))) (q (q (q (w 0x43c05f840b0025 0x4540664013813e 0x102c185802708e2 0x2ac042810f0026) (w 0xafc1da80cc8027 0x21408784710616 0x6ec27340bf8156 0x192c01b83270696)) (q (w 0x9400a80f304da 0x2fc0a783f7046a 0x4c31a812300da 0x43c0ee80850156) (w 0x1fc00882368027 0x1f40388471017a 0x220c1f881e700f6 0x102c009810f013e))) (q (q (w 0x541248120802b 0x16200ac10f0816 0xfc41d3839b03ce 0x87c0e98048804b) (w 0x3ac51782f71276 0xfbc1478471046e 0x2dbc144802500ee 0x48c087801301ae)) (q (w 0x63a024c0150c6a 0xf6c42b85bd0c92 0x79c1e585170cca 0x1dc2e7804908ce) (w 0x43c012806b0146 0x1972012c0150246 0xff428c83f704da 0x1bc5ae8a7500e2))))) (q (q (q (q (w 0x35c012814f0692 0x48c31a806d0026 0x46c2ca4013802a 0x7541fa40158c9a) (w 0x1694169402587e6 0xf417a4049854e 0x1ae0ca802e80b3 0xba03fcab3005d)) (q (w 0xa4c08e408582e2 0x2b84071409f82ca 0xf8a055c3090546 0x1e5c41385f7048e) (w 0x17e02f802e817b 0x1b7436986710dad 0x136c01740bf8daa 0x1b7c1c882ec819b))) (q (q (w 0x38e36a887b0dae 0x20c41ed85bd04b9 0x3ae1a980e78cca 0xfdc07c837d08e1) (w 0x242408787bf11fe 0x11c2079c3910cce 0xb341bb411d846e 0x181c29a8471040a)) (q (w 0x98c28c83f907ee 0xf6c32482af017a 0x1bb404b85451302 0x53e01986b2817b) (w 0x29ca0b2c5d513a1 0x25c05b417182f2 0x15c12f8614816f 0x15e50c847308f6)))) (q (q (q (w 0x5c60b1822f02e1 0xa8c30b84770781 0x65638b89ae82f3 0x8620ddc08b0c71) (w 0x20c450483c504b6 0x3540dd878d0ad6 0x74e4a487108377 0xdaa0eac9170c95)) (q (w 0x6ec01741dd95ce 0x275c4d941bb8ef6 0x87e4bd8714840b 0xbc28084730791) (w 0x61208a9f0002 0xbc1e489e710a9 0x2494000808b06a6 0x19942e288b50a32))) (q (q (w 0x6ec37387230a8a 0x6ee48b862c8003 0x3541a8800b0775 0x1c52000c0010376) (w 0x15142e280e51292 0x134c43a40018002 0xf240218409046b 0xb142fd42478466)) (q (w 0x1341c8809707ce 0x10c1b581270582 0xbc0a5867f0702 0x39438689170ace) (w 0x222c02642498002 0x162c016812706d2 0xe0406a86670502 0x3940008249067a))))))))) (q (q (q (q (q (q (q (q (w 0x49c42188488493 0xbc0a586850086 0x1c9c38a82630ace 0x600080e50492) (w 0x61429f833b1395 0xf0432f865b08e6 0xb2c3df412787b6 0x11dc30a825f04de)) (q (w 0xc441e08317065e 0x199c484858b0a32 0xe4439486e70e46 0x9261b780f28297) (w 0x9761e484730781 0xba400383f90091 0x191c47f81d1021a 0x10a419685450ae2))) (q (q (w 0x20841c886670b16 0x200c0108178800f 0x1c07f80950396 0x2e5c12e802f03da) (w 0x162c45a8429090e 0x151433386650b3a 0x1340a580d50722 0x12624b80010026)) (q (w 0x11cc17f82190a01 0x5e60b183c90ad2 0x96c301803f14b5 0x5e401781ed0bfa) (w 0x17142ce88b50a32 0x18dc35085450cca 0x4c08c80490e86 0x3541a840498002)))) (q (q (q (w 0x52e009804d0296 0x1c9c0bcc26311c9 0x12400780970296 0x4009804d092e) (w 0x72c01089508093 0x1c07f80951006 0x974196802f03da 0x20842ce858b0852)) (q (w 0xe4424b85450cce 0x59a010c013009a 0x8c16080690022 0xf0404e80f308e6) (w 0x19fc34c838100a6 0x2c4009804d021e 0x121c5cb80208023 0xe441a68665116a))) (q (q (w 0x4406a8013009a 0x408d81190092 0x1a7c0e088fe8023 0x1a6402a80430a32) (w 0x228c2bd40218cfe 0x4c0268015165e 0x472011c00f0412 0x7741b583f705ae)) (q (w 0xbc01183810086 0xac01080d5015e 0xe44008800f012e 0x45408d804d021e) (w 0xd3400080130232 0x52430140118092 0x1674007825b039a 0x7b42a280bd1082))))) (q (q (q (q (w 0x1540168043005e 0x12ac31b86a10702 0x13408c80490022 0x6000810f0026) (w 0x46106826f0b45 0x8601784010791 0x6ea011c001006d 0x62438e404981ca)) (q (w 0x9a413587170dca 0x12431680d504c6 0x39410f80e50046 0xd0c16582da80a7) (w 0xf2430a802f0b6a 0x189c263847308f2 0x199418684df0bce 0x1c8c01b872f0cce))) (q (q (w 0x4c02684970dce 0x2152034c0530002 0x58c45b40af813a 0x4761108258817b) (w 0x2f4016810d0116 0xdc2a2857102c6 0x52e000806901aa 0x73404587fb053d)) (q (w 0x17643a5803f0c8e 0x15c40a5802f03da 0xdc2a285c50b3a 0x1a6000806901aa) (w 0x2e72057c221015d 0x1674057802f03da 0x1a8401b87610a8a 0x403487430e4e)))) (q (q (q (w 0x2aa2034c0530232 0xc340a488bd08e6 0x1c8c48b872f16a6 0x15144c0804d001e) (w 0x8c00986650c4e 0x1092057c05300d2 0x1341318b530292 0x35440c802d0026)) (q (w 0x1340078097015e 0x4c2a289810b8a 0x502057c05300d2 0x7840f881d9143a) (w 0xa7c4258965005e 0x98c5a981490316 0x1d84376875b0e4e 0x15142e28981015e))) (q (q (w 0x125c034800f0046 0x1a60298013009a 0xc8a057c0430179 0x73205ec3fb07f2) (w 0x7b4110809d0fea 0x1514016802f0b3a 0x19fc34c8055015e 0xff403b88548283)) (q (w 0x16cc28b802f0402 0x1a2c06a89650bb2 0x14520a5c11b0c6e 0x1aa414f818b84b6) (w 0x4dc19283688383 0x704401802d00aa 0x7b42a285c50b3a 0x52c0578381005e)))))) (q (q (q (q (q (w 0x30408780230282 0x14c08c811b0002 0x10c02a414180d2 0x2d4a0a5c67f0d32) (w 0x18dc00a80d501de 0x1714026800f012e 0x3be00985451302 0x10c02a81370649)) (q (w 0x43c0a580ef0466 0x8c08c811b0182 0x402980690282 0xbc0f685e48003) (w 0x3c2a285c50002 0x5c2000c0530282 0x9bc2c84023808e 0x8d41e440538322))) (q (q (w 0x1a6016803f005e 0x25c2077c3c9005d 0x18b404a810104d2 0x4de54f80cf08c6) (w 0x21545c0807911b9 0x212203cca0b02c6 0xe43fc4141812e 0x7d4134855f072e)) (q (w 0x174333865f03e2 0xebc067871708c6 0x217a02ec0270192 0x239404581e50816) (w 0x130402e800b04c6 0x6c407341718002 0x1240b887450e22 0x5e2024c4c101ca)))) (q (q (q (w 0x2e02e800b012e 0x2c38889310281 0x394024804d0376 0x147c000400b8982) (w 0x19b2024c00b0802 0x1764bd86b30192 0x174073c97b0065 0x2d402680b70376)) (q (w 0x400580490802 0x8c40f58a308017 0x2c024c31f0cd2 0x1a40de400b8002) (w 0x24d443981490cd2 0x20f41c382fb05e2 0x14f4470866b08e2 0x9c225811b021e))) (q (q (w 0x40058a11022a 0xe1415d81e680bb 0x1a6405ac18d08e2 0x81c18140b78896) (w 0x146428080c50283 0xabc32083db0c92 0x6140f681ca818b 0x135426b802f00d2)) (q (w 0x137406284730792 0x196c2ce884b0a7e 0x15bc1ed85450b7a 0x46402686930a32) (w 0x2d2034c00b0026 0x1a445440b58896 0x43c02e80b7016a 0x284408a80270232))))) (q (q (q (q (w 0x19fa02ec0010016 0x1a6007801511ca 0x22417389bd0035 0x1924413851906de) (w 0xf6c15784710c62 0x1c8c48b8699031a 0x43c26084150dce 0x1340078a110232)) (q (w 0x9c225805d0026 0x6e0058001022a 0x6c05a85cf11c9 0x174007809700d2) (w 0x9c08d804d021e 0x2c0098a11022a 0x9c2258a0d0002 0x6e000800b022a))) (q (q (w 0x2c08a8051004d 0x276a005c01b0002 0xf6c2de80c90486 0x176049810a8037) (w 0x19b2034c12f0391 0x21a02cc64500b2 0x21e00584090792 0x197a049ca5702b1)) (q (w 0x56407d803f0b4e 0x24e2a2859d0126 0xbc04981491171 0x39400584090792) (w 0x2d602880c08127 0x24e00080e50126 0x63416b82bb0825 0x2a8c51584710342)))) (q (q (q (w 0x1a2a05bc10f0896 0xdbc1c0875909be 0x1024058811b016e 0xf2401783db0c62) (w 0x40058409010e 0x14405840878126 0x4049808701ca 0x622049c1bb010f)) (q (w 0x267c38b86e5044e 0x14740b680c90036 0x15142b0862d08c6 0xd1404980e70037) (w 0x21c00583db0b7a 0x10d423c88288127 0x19b402c80c70c2e 0x2de021827480b3))) (q (q (w 0x209c04481491551 0x98c204804d055e 0x3da062c013001e 0x19fc34c81d507ee) (w 0x9c22580c511ca 0x46c08a811904c6 0x3c009804d012e 0x40058093010e)) (q (w 0x60008093016a 0x12fc1fe813d14e9 0x6744e484af0712 0x8045a9814914f6) (w 0xabc32a8909104e 0x21e1fb80970cce 0x26840a4825b068d 0x132049c8e31702))))))) (q (q (q (q (q (q (w 0x9f43fc40b595ee 0x316333855f066e 0x69400c800300a5 0x193c3fc81310386) (w 0x14e333855f066e 0x18fa073c44b1419 0xb041c488790ab2 0x13405089ef07e2)) (q (w 0x1384271813904be 0x96c48b886f04d6 0x190429a8661124a 0xfdc2de864911d6) (w 0x1bac1ed82af096a 0x146439486e70e5a 0x4e412f804c825f 0x1a4c353806d0f46))) (q (q (w 0x80412f80b4827b 0x13b409c89b50a66 0x6a424586f106a6 0x80418180b482b3) (w 0x1e8c4da877d0766 0xcc0ac8353096a 0x23ac3248053004e 0x5b42a28561055e)) (q (w 0x18b4134826304b6 0x14fc2b783350916 0x118c28c83db0cb6 0xcd40d4813d09be) (w 0x9a4136853f0916 0x15bc324865b02da 0x14641ed84630c5a 0x10ca029c001025e)))) (q (q (q (w 0x1a7c1c480b58836 0x29a097c0c70a32 0x4aa082c2cf020a 0x238a095c02d109e) (w 0x14c032413d838e 0x5c64a4878082b3 0x6520bcc3db0b7a 0xa844a4865f04d6)) (q (w 0x33c01c81bb08c6 0xf6c2de89250982 0x199c2af81790212 0x8a41b4418982b2) (w 0x1a6420381430636 0x9416a870d011a 0x6404d40258116 0x252432f826d0dca))) (q (q (w 0x6240e980250542 0x19b4084802d0006 0x199c2de855f02f2 0x14c1e6815907b6) (w 0xf1c25a8056804b 0x18c4394872d0592 0x199c48483db0c92 0x15e02682af11d6)) (q (w 0x4dc04a80111369 0x1d7c3ad80a704d6 0x35406884630542 0x14c260813500ae) (w 0x158415788eb009a 0xf6c2de89250a8a 0x461208001004a 0x15e12d851510dd))))) (q (q (q (q (w 0x37c28b84d307d1 0x88402b88a114a2 0xb41ed86490fc2 0x4e40fa846280af) (w 0x15c085809505b6 0x2494333855f009a 0xf6c37387290b7a 0x26c0f884628137)) (q (w 0x1454350409b8e4e 0x354150825b04da 0x44452809b01bf 0x401283db0b7a) (w 0xb241b6401180a6 0x19b404582af11d6 0x26c02b87228137 0x199c2af81090e5a))) (q (q (w 0x14c008814d009a 0x83a008c001004a 0x2d4c30380d302ae 0x1c9c38689170baa) (w 0x15e02980010e5a 0x1c5c2d98b7f0cbd 0xa844a4826b0f02 0x2494008805708c6)) (q (w 0xabc2de855f104e 0x9402683db0cce 0xa8c194401180a6 0x9c4167803d004b) (w 0x1b9c394827f061a 0xc1c119410b81a6 0x7dc384867f0996 0x2b2c01781f103ea)))) (q (q (q (w 0x42c45284df159a 0x1c9c394863101a6 0x42e1ed85bd124a 0x9fc08382710049) (w 0x1c8a012c6e70e52 0x42404a80250256 0x1c9c397810b0cda 0x199c2af804d0e5a)) (q (w 0xf6c2de80de804b 0x19943138025029a 0x44029800102b2 0x1c5206fc1bb004b) (w 0x6400180410762 0x4242ec82430266 0x6ac33685b30cbe 0xa842e780a502e2))) (q (q (w 0x199c2af83cd01be 0x441ed85bd068a 0x249402b4003804a 0x5c42ea80328033) (w 0xc02680190036 0x16f42af8827068a 0x941ed8667055e 0x21bc31640038022)) (q (w 0xd52008c20b0142 0x7c04a84350556 0x105408280a7060e 0x31c1ed865b0b7a) (w 0x6e1d488dc8033 0x1c8c00d847f0a3d 0x31c008804d0032 0x1b9c39480530006)))))) (q (q (q (q (q (w 0x82a008c0010e5a 0x1c8a00cc02d01ea 0xb4396809b172a 0x4240458019009a) (w 0x6633686670abe 0x249401d81e308c5 0x1c8a00dc3db0b7a 0xdbc194867f0986)) (q (w 0x14840f085d7009e 0x12d43308acb0d06 0x1cbc00d802f09be 0x249400881090032) (w 0x16f4318855f0c4e 0x14c1ed86670cca 0x1cb437387290006 0x31c11640118002))) (q (q (w 0x1d9401889b48033 0x18b40b680a70206 0x15142b086670abe 0x6e15788eb026a) (w 0x7e246848b0a7d 0x90400d87f31369 0x96c2a2856102da 0x112c02c401b8c5a)) (q (w 0x4d420a80a7110a 0x51a012c2af11d6 0x57410a854f0346 0x25412b82550202) (w 0xbc00d80250116 0x5b420a8135026e 0x189c15788eb08c6 0x18b4134825b0cca)))) (q (q (q (w 0x6e1ed865b003e 0x79c23883c30319 0x10cc1ce822b0d02 0x1ae434e844b0252) (w 0x150419a82b8804b 0xba41fc852f0a7e 0x107c1c488ff07c6 0xb413b847f0832)) (q (w 0x199c48484150c8a 0xc61ed865b003e 0xc4045822104a9 0x96c136801b004a) (w 0x134231862d03c2 0x406380c90032 0xe008800300a6 0x89c0d2801f100d))) (q (q (w 0x16cc32f816d0cb6 0xc23183db0c5a 0xe02982410022 0x252401940118376) (w 0xf6c2de80c9036e 0x2dfa001c0030022 0x90c2d9865f04d2 0x5b432d801f0006)) (q (w 0x4423183db0c5a 0x25400b400380a6 0x179c33882c9085e 0x46333858b1212) (w 0xfe43d2842f02dd 0x3e4452879307f6 0xf6c32d8115009a 0x190424386671212))))) (q (q (q (q (w 0x49a00cc013055e 0x21dc46187710a32 0x162c026872d0ebe 0xc00c80130cce) (w 0xfe4059401b8002 0x1bac584802587f6 0x4d400d85190063 0xf6c32d8649009a)) (q (w 0xc00982af11d6 0x212c0a0401b8002 0x146431f843b0cc2 0x1d0c37483911042) (w 0x13400c801b0e46 0x19041ed86490b7a 0x40018013055e 0xb9c27080bc8033))) (q (q (w 0x12d428c853f0dd6 0x46c02687a50037 0xf6c32d86490c62 0x41578641090e) (w 0x641a680030026 0x21c450f80f28077 0x13408f875f0702 0x289c07b40418026)) (q (w 0x13e33f86990702 0xd3401d801b0081 0x162c32084870032 0xabc31886490cb6) (w 0x4c02683db0cce 0x66001811b0002 0xe43d783fb1279 0x10a416780ff007a)))) (q (q (q (w 0xc343378013009a 0x4c02682c908b2 0x2044021838e8037 0xe61b383690582) (w 0x43449e800510f1 0x161e983fb07a2 0x1e1c29d829d1595 0xeb4026403b8f46)) (q (w 0x148c0c740418026 0x14ec27a405384d2 0x12e43cd8533053a 0x10ec029831d07f6) (w 0xf1410084f9087a 0x18c4324865b0ac2 0x1e941ed85450b7a 0x1cb43b286f10ebe))) (q (q (w 0x640008013009a 0x10841f340578006 0x55202cc2c9059e 0x73442084e304d2) (w 0x52c01781ed159a 0x34c3948059114a 0x43c07c80fb01aa 0x30408c811b009a)) (q (w 0xf6c31880570032 0x15142ce86671212 0x2a6a02cc0030026 0xc3c07f80950156) (w 0x179c09a801b0f5e 0xabc47586670b16 0xf1200dc013009a 0x1400d40a78562)))))))) (q (q (q (q (q (q (w 0x4c0268a19061e 0x1df42af83db0c62 0x10c415788eb096a 0x16333858b084e) (w 0x199400280a70e45 0x15c02c85450ac2 0x1600080030032 0xec1fd80530639)) (q (w 0x134002843d0876 0x196c32486310b7a 0x15c25a877d07b6 0xc00982af11d6) (w 0x161ed865b003e 0x114420f803908fd 0x6e33f804f0702 0xb1c1fd85dd100d))) (q (q (w 0xf14190837100a6 0xe24183801b1096 0x19242de8431084e 0x199c2c583db0cb6) (w 0x12d43be85450ac2 0xb9a00dc2af11d6 0xfec19184f30a76 0x6c21e843b0076)) (q (w 0x18c408c811b009a 0xd3400983db0c92 0x164002801f096a 0x196c02b80190182) (w 0x16000800307b6 0x1ebc19083f90571 0x4c02680411432 0x6e25a83db0c62)))) (q (q (q (w 0x2b340e684e302a9 0x154021802f03da 0x3ec068801b114a 0x18c408a810f01f2) (w 0x1d6c37685450b3a 0x192432d872700a6 0x46435083db0b7a 0xae41d9803a8037)) (q (w 0x18c40208a190642 0xe625a83db0c92 0x4344d1808b120d 0x1d0c02a802d0086) (w 0x6c2d982010072 0x1bb43ad86370d42 0x199c2af80050e4e 0x4540008013021e))) (q (q (w 0xc00c80c10232 0xef4219400580ae 0x4c02680c701f2 0x4bc27182028033) (w 0x212c029853f0032 0x22143a480d10896 0x16f4002804d0e5a 0x24241ed865b0c92)) (q (w 0x400180130cce 0xdbc0bb40198a32 0x43c3d78a9b07ee 0x5ba00dc013009a) (w 0x1d1437583fb07f2 0x3e407d80190036 0xf6c32d8415009a 0x9c00986670bce))))) (q (q (q (q (w 0x14640028003022a 0x13743f187708033 0x1cb429f82e30cbe 0x420b83db0cb6) (w 0xe200cc0190a32 0x10540268135003e 0xabc47583db0cb6 0x1400181150026)) (q (w 0xaf200dc0190002 0x198413483fb07f2 0x1ba44258b090dd6 0x13428c80190036) (w 0x4c1ed86490b7a 0xfdc0bb40198006 0xe241ce83e303ce 0x43c06380f90866))) (q (q (w 0x6e2258013009a 0x9c225801908d9 0x660028003022a 0xe0407b89b10319) (w 0x112c009811f16d6 0x1a2a00fc115004e 0xfdc3d1403b92ca 0x146401d838102ee)) (q (w 0x192408784170bb6 0x7c236802707b6 0x4013844b0032 0x1400181150236) (w 0xe01e805c8003 0x51a002c0a306f1 0x6e200cc5b10bde 0x102c0f2401f8292)))) (q (q (q (w 0x10e0cb802e8077 0xba027c19b005d 0x57c017405582c6 0x1660fd802e80af) (w 0xba02ec1bf10d9 0x234c01740a391a2 0x2ae0df896c814f 0xba05ec1bf1219)) (q (w 0x295401740d1938a 0x37e558802e81ab 0xba07aca4d005d 0x2c2c01740f78466) (w 0x416261802e8203 0xba085c1bf0a19 0x6fc4dc410d89d6 0x49e0df89628237))) (q (q (w 0xba094c9bf005d 0x15a4017412f8b0a 0x4de50b802e826b 0xba030c061005d) (w 0xd84017414192c2 0x52e27d802e8287 0xba0a6c99d005d 0x99401741558b2e)) (q (w 0x5663ff802e82af 0xba0aec2f9005d 0x5a4017409f813e 0x58e117802e82bf) (w 0xba011c023005d 0x91c01740198032 0x1e603c802e82d3 0xba05bc0b7005d)))))) (q (q (q (w 0x4c026402f815e 0x7e160801e815f 0x5be12080010855 0x14c16f81870639) (w 0x19240fa8321125a 0xfec44488570b7a 0x19941ed884107f2 0x1b2425a87870cd6)) (q (w 0x16540b8c6dd0db2 0x40b780af0482 0x98404680f082f3 0x3c600586ce811b) (w 0x130436786d901d5 0xab2075c1790016 0x2240ad8589003a 0x20c44c080990976))) (q (w 0x19942a286550f36 0xf4c31f401d8412 0x199432a801d116a 0x1b241208595015e) (w 0x2c24b86cf0412 0xa7a00ec0eb02f2 0x17144c0856113ba 0x113))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,10551893424771143294983),(2,1035946125621125234),(3,2332729674414459505956166010355734),(5,129208119935007),(6,59485062437019639940397353020015870024),(7,12214255649),(8,284757342565251230070105980959),(9,1761313),(10,100065222271009),(11,471006293420127573605149673973784644960262),(12,8670793972341076508718),(13,846817181352754732743461691419),(14,1058448174731419694),(15,1040379897199394855),(16,1058472918306930734),(17,8523323604192432619566),(18,14020047962510140579874),(19,1277980),(20,66498447071048940483936400),(21,702609375860367388),(23,70730683775565250262343726),(24,14021218913257737871394),(25,12215099446),(27,129208120197234),(28,31133529609258842613620764),(29,977399320330625047),(32,5302198305),(33,129204227498030),(34,102816619053134),(36,129208120205519),(38,1753174),(39,129205167022126),(40,14698127474),(41,208932444831797),(42,127005875298350),(43,127004935774254),(44,97318121644078),(45,842273745968218226),(46,936862535235272751),(47,1058472918575366190),(48,842252847998574622),(49,1058448728715903022),(50,14429905010),(51,6789226075715606405146),(52,166029410254883),(53,102815948431406),(54,14429650968),(60,8671010166567828119598),(63,842268248410013742),(65,119309226369078),(66,1058448727105191982),(67,571993890013025285341912162335),(68,15975398314228970872879),(70,130872344540039350153633817),(71,117659959230487),(72,1396163716931960857),(73,108207347326170399394414695),(77,453120512564729333329164492826),(79,68613440102104832433602606),(81,103915459821614),(83,93469830922286),(84,1396163716932059167),(85,128657021952047),(86,12214255663),(87,704545),(88,932345738648887327),(89,14020047959760354877474),(90,120410617364595),(91,8523382166934332252206),(92,63229100089386),(94,126457998663727),(95,69521278372140892583297054),(96,10469916705),(98,17614299331203142851646336048474349597),(102,1058470170803527726),(103,355810211233259546),(104,1035927981263011886),(106,1040428282355720238),(108,11437733474670207229983),(111,101716235460654),(113,70730204191705493173559326),(114,15503646752),(115,129207314800797),(116,128655075205174),(118,842273747042017394),(119,127008761110574),(120,129208119935034),(121,62868385780973069826007071),(122,8670987648019868377134),(123,113813010653230),(126,70730646877534465519370282),(128,7453326878971850571822),(129,10551893420373096783894),(130,896331460222980039516063883310),(131,10551947481160811274251),(132,1288047087694594062),(133,1099006964489142319),(134,101167352061998),(136,203417369460786),(137,118210050850999),(139,70730646931632084994351118),(141,126455045496879),(142,100616455241842),(143,1035907085977788447),(144,10470162465),(145,10201727009),(147,1053945129088532527),(148,1058449279075696686),(149,8634112174271495790607),(150,100617260679225),(151,1058470169796624430),(154,571992983282032842037309366318),(155,1044962122310950958),(156,14905419600110310195234),(158,8486488680436113522802),(159,954878582408495218),(160,1040432681274515502),(161,1058448727104962606),(162,14228791503),(163,12081004712),(165,1040432129639333934),(166,129207784398894),(167,12214255644),(170,8670811982342277775406),(171,69823841746828046554710062),(172,1040455769877757998),(174,842258895312527390),(175,8671005645374336647214),(177,1040432131384459310),(178,470998320466051795553780915749505871372314),(179,127008761249990),(180,8523328107791724208174),(183,12482699296),(184,126449676124190),(187,986407079609893021),(188,15436562487),(190,990910679505698961),(191,129205167038621),(192,127008761127078),(193,1908873),(197,100615582531641),(198,14564294809),(201,71946777681972486200700469567958466566),(207,7248150560),(208,127008761389254),(211,986402131404865678),(214,129207784415402),(215,12148154512),(216,927841584031326240),(218,13873563895874768879689),(226,3288653839),(231,128652524994609),(232,517963990832963606),(235,247614305093061503704348508170),(237,11437445244293988343833),(239,14698561693),(242,83566574952471),(244,19109721492803252088469610600157429766),(247,1360112928807968785),(249,1630431714076123171),(252,199018786078762),(254,391843406298734606),(258,8634071641874446803142),(264,202317119479825),(265,118209849516213),(269,12148170866),(272,12282388594),(273,12550824050),(280,14832853192),(283,14832697501),(284,103916399558813),(285,15704416286),(286,247723820377620494),(287,13355960682153648021583),(292,34759975013199706411245599),(294,9663938590),(295,842274846687944858),(303,1824012830639841356),(311,222653386407942),(312,481935193746874447),(317,8634116637182481219617),(331,644064776640782365),(338,1787984033285242952),(340,1837523629186318408),(343,420),(347,1058472920589369458),(359,463918595677175822),(360,14698537165),(364,14021155919491226230882),(365,14942272545964605792262),(369,942187),(375,6774572423133787505701355407032334),(377,175931524382750),(382,12282405017),(383,8043613682685285965914),(384,55616786528941771532173456),(385,930965972413156858389449736226),(386,1540278906014588953),(392,4243233072146943696927),(393,116560917356658),(394,118761685475478),(395,7785373773),(396,3800344561948100517910),(400,54981755994146),(404,1837523629186359375),(405,1630361895557537869),(407,12765556771658379026443),(409,114861531108226086906232866),(411,32438411845661),(412,427413596501821668989769849068161033666600),(414,12214992928),(415,64383085321286005657092240),(416,129208120172751),(417,12322780866295170981919),(423,842274297670320242),(425,385056),(427,175931524579358),(428,102815746965618),(429,1504246261309063182),(430,1504246261309030414),(431,1504245711217672206),(434,846820508149572248923583791126),(444,1035946125620854898),(445,15168135282),(447,12322906976431257542670),(453,96768433111086),(457,11141234737),(458,58829979639850),(460,113809185431598),(462,120410819158130),(464,100065222066206),(467,14430134386),(468,14698569842),(469,1058448728581586990),(474,10469253151),(476,8523143403577723453454),(477,10469924955),(479,13577857607012240982063),(480,63228496011351),(487,24897847344),(490,8523287577596651708530),(493,413),(494,3691380768),(496,1540279456911474758),(497,1540279456911474710),(500,134155586650226),(512,129208120270962),(516,15705333875),(520,16443146355),(523,15436898419),(524,1017933926604423282),(525,1810547),(529,1558296054712647754),(532,1558295504352788506),(533,12214075422),(534,1657453312712507422),(535,103367400792108542871592982),(536,50583642456090),(548,124259109585010),(554,13208386729563971575887),(558,100949106358957323512569887),(560,1053962164874338334),(561,393248),(562,120410080764018),(566,120960977182834),(572,194621209362531),(575,15705358563),(576,124259512311922),(577,79172689879056),(579,1666451723256750181),(591,124256894992498),(592,481935193209544730),(597,119857237147681),(610,32342566095827116572925966),(626,8671005660219488985293),(628,15906472108),(632,8633918500793740501106),(645,1017916332539568242),(650,101167351930994),(655,124259512279154),(670,113259361976353),(674,432),(676,1445719259778662482),(680,282280554242613596177798856738),(683,15167873138),(685,103366643654770),(687,3514655),(688,3547451),(689,113257550340174),(694,824258247879999602),(695,942172),(696,3547423),(699,10662668463157113323554),(700,3350817),(703,842272098311438490),(704,1058472920119394418),(709,3514715),(711,78617229123610),(714,12214280222),(716,846779546565034098),(717,856725237389638826925274415130),(718,3547439),(719,3186995),(724,15385386260885707923482),(726,1450016),(727,118209782366374),(729,3959832602),(730,32342123373969347006685210),(733,65894353303266140340469810),(735,945853785933807672),(737,124259243876466),(738,3547457),(743,12215058489),(746,10551929453568162258970),(747,1842027226665984034),(752,124257364795506),(755,3514703),(761,206715904393272),(764,262161),(766,21475295279),(767,70729761325728686972256298),(768,3416411),(771,11437373169657520209951),(774,13208904702351903080478),(780,450607),(781,13208904697946609213470),(782,12215058464),(783,73752592536779443454320793),(787,3416427),(789,3481963),(790,458784),(793,13651572462491592441886),(795,119856431841313),(800,3449203),(802,17594266599438),(805,7718240312),(810,30790016974870),(811,47832447205401),(814,7785349176),(818,416),(819,428),(821,424),(822,17594266632214),(833,7181500496),(885,7785472088),(905,58829174079505),(935,886435798775263908915116195919),(936,1693479911446478878),(951,1053962723153895575),(959,100616656707630),(960,8043618185727237677083),(961,129207783759947),(963,6912933944),(973,6980042808),(976,6912868400),(977,206715971493976),(980,409845160357371918),(981,481935193209561117),(982,96768432914478),(984,96768164479022),(985,96766553079847),(987,127005942538286),(988,1035948325248549047),(992,3481959),(993,3691249689),(1015,102816619479190),(1016,129205234262062),(1024,1040440377856114857),(1026,113812742217870),(1033,287),(1034,120960977658043),(1036,17044175241230),(1040,517964540790104090),(1041,129208119345182),(1042,3481935),(1045,517963988148158493),(1049,86322065391674),(1056,458800),(1057,8043744286519219970071),(1061,2621481),(1063,70730646931632093518160014),(1067,3416445),(1080,12765664862997775466522),(1085,1053905541636317214),(1091,102816686727321),(1092,3481969),(1094,93469629595694),(1095,842268247806033966),(1096,1053962173465280654),(1098,3039553),(1100,1053962723422486682),(1101,63777848885280),(1107,102816753819802),(1108,113259898847265),(1117,83568857112606),(1134,1058466323049865370),(1135,25502244956),(1141,3449191),(1143,128656685768782),(1150,1693416687648833561),(1151,47834259308566),(1154,1914056233065988110),(1156,3514711),(1159,311),(1165,391843406298734618),(1167,8634112154473641828406),(1171,63779392602162),(1176,113261912113209),(1184,1515552),(1186,2028466291749552967052931537059846),(1187,134702725243050),(1188,21475287072),(1189,1040449725517127830),(1198,9664077854),(1202,950379),(1213,450592),(1215,102816485294234),(1216,3547447),(1217,486447589735653418),(1221,1540347076943732758),(1228,8670960626971792859293),(1232,14161477815),(1235,21476286496),(1243,12765628834200219279389),(1245,10201014302),(1246,127000640020519),(1251,124807925784691),(1254,12282282041),(1272,968374537144442910),(1274,1378133375638200343),(1278,1630361895557636173),(1280,3221479453),(1281,208914927673436),(1282,127008761258150),(1283,16443408573),(1288,15772377293),(1294,526977238139502632),(1297,127008090284239),(1305,10551929453568162258958),(1316,127008023109787),(1328,114363102445643),(1331,981883686357368922),(1340,1711570175788523568),(1354,126458401571015),(1355,113259361722383),(1359,355810211233259542),(1361,127008761372879),(1364,1040455773099507878),(1379,15704367134),(1381,202317388111920),(1382,202317388111919),(1396,127008760987814),(1399,128658296356969),(1410,124806650757288),(1415,990912328102273181),(1420,968374535332282392),(1437,1053941280395296874),(1440,927840490828922958),(1442,1914121654074990606),(1446,1035926881885814886),(1449,11437373169657520111647),(1454,12550840477),(1461,126454038577185),(1463,14497276083),(1473,103366643867802),(1478,118210050842790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x151204cc0f102f1 0x2c12085950112 0x7604c801d02f2 0x208a044c173028d) (w 0x2e0bc800b003a 0x760e689bd06b9 0x1182034c13100d1 0x7c182409988da)) (q (w 0xaa425c879a803f 0xedc50e89fd04be 0x7c44b285d70272 0x212c02988df092e) (w 0x1b2436c8171053e 0x90400085950dbe 0x16f433288570c4e 0x5bc05783db0c92))) (q (q (w 0x10e4190400b8016 0x99c00f809081d7 0x199c48485451302 0x2464278890803f) (w 0x6940fa82270189 0xcdc23185b30c5a 0x1c3426080c58192 0x2c01986b30e2e)) (q (w 0x26ea064c00b0d9a 0xbcc3a8801905fa 0xf6c32485450b8a 0xbca00cc0c90002) (w 0x15142e280190732 0x7d419c40198002 0x192432d805303e2 0xf6c23185c50ac2)))) (q (q (q (w 0x436786d90a8a 0x66260800b0032 0x1e8c21d83fb0165 0xe4421185190ea2) (w 0x2bc183831f0dae 0xf6c32d86490d92 0x199c2c580010dba 0x96c08683008167)) (q (w 0x48c14f809d0102 0x2cc07b812112ba 0x43c00083db0b7a 0x2060058019001e) (w 0x5c412d85151375 0x2bc00780810002 0x41200cc00b0032 0x189c12681e106de))) (q (q (w 0x12d42318ac70d06 0x436f86dd0cca 0x257421640818032 0x3ac23840b3896a) (w 0x20141708a9505ca 0x18c405983810732 0x1b7436486d907b6 0x20408780130002)) (q (w 0x436640198032 0xe442a440818016 0x5a423986d705e6 0x8407780790a32) (w 0x2041a0804d0002 0x102407740798032 0x25741cc87b08193 0x4563819f03c2))))) (q (q (q (q (w 0x1e400c808100aa 0x13fc12d83ce80f3 0x48c4ae84730282 0x5a407785190722) (w 0x401080490dae 0x2c03c800f015e 0x257453c40218032 0x196c0178357158e)) (q (w 0x15141ed85c50c62 0x2c03c800f0002 0x2b200cc0210032 0x62010c0190016) (w 0x46c12b402f86a6 0x26ec0c6809d0186 0xdbc272829f04b6 0x436e81ed0f42))) (q (q (w 0x4c1ed85bd021e 0x860108019005e 0x1b740f684b50859 0x6401083db0c62) (w 0x10ec18140218002 0x14c425853f0ade 0x196c02486d70a32 0x1b241ed85bd0c92)) (q (w 0x84411802f015e 0x14b44b240218002 0x16f40f6842d053e 0x8436f83db0c62) (w 0x51a00cc0010032 0x640118163026a 0x13a426a402180aa 0xe2c1678043060e)))) (q (q (q (w 0x118c0a481e1038a 0x1ee4026860d1422 0x436e86d3082e 0x64040866b0f82) (w 0x11543dc804c8047 0x1b7436980230dbe 0x20433587c10002 0xb2400b40238032)) (q (w 0x13430680bf0012 0x8c36b809306ca 0x199430086d90d92 0x242433587c1104a) (w 0x1b7436980810cce 0x1d42004c0010032 0x8c1b28b1904da 0x192448480090116))) (q (q (w 0x400c83db0cce 0x26ec31640098102 0x8e09e80a1002f 0x13430d84730a3d) (w 0x433587c10046 0x8e00480190102 0x312017c0010db9 0x1c543c086b30942)) (q (w 0x1c5c36680330e22 0x8c00c800b0e1a 0x1600c80048047 0x10e4dd88bb0f0d) (w 0x134021818b02e1 0x8c0048001000a 0x1b32002c353005e 0x14000800b01ca)))))) (q (q (q (q (q (w 0x1d440a489cc800b 0x19ac32487c10c1a 0x400c801307b6 0x260058005001e) (w 0x16f414e843b0665 0x5c4190888910ae 0x19ac33283db0082 0x2bc06080e10072)) (q (w 0x6436986d90d92 0x1400480010dba 0x1edc13980208013 0x2c0078013013a) (w 0x8447e86908043 0x8600080af053a 0x146427f838d0665 0x2bc07784730042))) (q (q (w 0x104005800f0d92 0x192431885bd0da6 0xabc32083db0cb6 0x400c80091046) (w 0x138c2bb4021800a 0x9b453c8441024a 0xc8442580530666 0x196c01081ed053e)) (q (w 0x1042de86310c92 0x1b64364800507b6 0x12c00c80010da6 0x131c21c80988047) (w 0x60456388df08e6 0x15406480c10f6e 0x1b7c005800f0da6 0x199442b866b0c56)))) (q (q (q (w 0x160008019000a 0x7b414f8ac714f1 0x222442b85bd000a 0x8c335866507b6) (w 0xee2002c0090002 0x8454b866b168a 0x19e41ba895d0012 0x6400086d3000a)) (q (w 0x2438986de8013 0x1b4c002895d0cf2 0x9e4000c0010032 0x418f8464800b) (w 0x2e20b814c8013 0xc7c06684170011 0x2c00040098002 0x660a180008017))) (q (q (w 0x86000800b01ba 0x1c7457782630be5 0x2262011c3db0c92 0xbe000828f00fa) (w 0xb42658307034d 0x2e438d8a3309be 0x19ac31585450ae2 0x85c0004039809a)) (q (w 0x1e614880008097 0x2040c1990001 0x88c000404f809e 0x26606e80008127) (w 0x2050c0db0001 0xa1c00040ad81ae 0x30e1458000817f 0x2062c28d0001))))) (q (q (q (q (w 0xa3c00040c98512 0x1ae0358000819b 0x206bc21d0001 0xa4c00040db8506) (w 0x396142800081bb 0x2075c0051065 0x251c00040f1910e 0x2ae0558000820b)) (q (w 0x208dc3590001 0x3d400041318fde 0x4d600289f481eb 0x203fc07f0001) (w 0x404000413d914e 0x5061a780008203 0x20a1c4f10001 0x42c000415b8a16))) (q (q (w 0x58e5ae80008217 0x20b4c4810001 0x44c000416f911e 0x5c65c180008227) (w 0x20b9c55b0001 0x49c00041798afe 0x61e5878000824f 0x20c4cb8d0001)) (q (w 0x4a4000418b8fe2 0x18e03180008253 0x2097c12f0001 0x8e4000418d8ede) (w 0x6462cc8000831f 0x20cac8150001 0xeac0004045808a 0x6661278000832f)))) (q (q (q (w 0x154202dc05b0001 0x184000419b800a 0x6761ea800080c3 0x20cfc5c30001) (w 0x554000414d829a 0x68e2f0800082ab 0x20d2c37b0001 0x25fc000415782ae)) (q (w 0x6a64cc8000834f 0x20aec15d0001 0x27c000405f80be 0x3b60768000813f) (w 0x20afc15f0001 0x140c94085810a 0x60bf8000800b 0x19f2053c0a7028d))) (q (q (w 0x1fc053417f8bf2 0x11fc0b4407f834e 0x247c28c84fe82d3 0x6240cc81128327) (w 0x62605c871a8227 0x5fa0d5c3dd0d99 0x1ab20bfc645012e 0x23bc07e41b7815a)) (q (w 0x6e620b80f481fb 0x6520b7c39902dd 0x16543a841958836 0xf6c01c86490377) (w 0x240c281950046 0x3441cc833c8013 0x64a004c0090073 0xe242de86411292))))))) (q (q (q (q (q (q (w 0x13c44c83db055e 0x4bc01741938012 0x2600484170326 0xbe223839d0865) (w 0x5a2097c17f0741 0xfa2004c0090032 0x2e436f4169940e 0xb8c011417f8dba)) (q (w 0x2e43b040238016 0x4042ff40b98ebe 0xb41cc812e8203 0x67c02680910327) (w 0x24027847f0046 0x140018930832b 0xe04b898116a6 0x28cc001802d0f65))) (q (q (w 0xc08087148007 0xc9c0c2819f009a 0x199c2af8195009e 0x8c027847f0a8a) (w 0x2b1c4c140038012 0x1636f86d30dae 0x65400285ad0005 0xe02781850012)) (q (w 0x28cc42180cb029d 0x157c02686450212 0xc08d40098cce 0x26dc38840038046) (w 0x1c54019871d0d66 0x1c72080c9490197 0x264001414f8312 0x13420583148313)))) (q (q (q (w 0x19b42ea808b03ca 0x53c333855f018e 0xc0bf8185009e 0x320a7c04f030a) (w 0xc5c0da83c10876 0x1b5c43d84b51406 0x1b6436e86df0a32 0x196c2af87c10212)) (q (w 0xf6c333866b0c92 0x2c068802d069a 0x6240a78003018e 0x59418a804c801b) (w 0x22c333858b0abe 0x102c06381b90cda 0x32c336804d03ca 0x157c00180c702ca))) (q (q (w 0x340dc86670b16 0xf6c32481bb0312 0x5ec0ba838a801b 0x424016815e81a3) (w 0xa6a0a7c003018e 0x204c0a7415f835e 0x4ac084414f8856 0x157c23f819f018e)) (q (w 0x3dc1d0412b8cce 0x1b7c56384cb060e 0x19ac31581890256 0x53c0018185001a) (w 0x1cc1bc40398072 0x157c2ea80ca81ef 0x4ae02686670b16 0x67a05fc169017d))))) (q (q (q (q (w 0x36006814f08fe 0x18340a483930355 0x1b4c23082cf005a 0x34026812b0dba) (w 0x53c0c4866b0f82 0xe00180c70072 0x302006c00b0031 0x2c0018019815a)) (q (w 0x11fc0d24003801a 0x2ca001c0230006 0x1b4a011c6dd00c2 0x1dc201cc6dd01c6) (w 0x2e407e842f0622 0x2cec11f8b408167 0x112071ca67169a 0x2e001834d0016))) (q (q (w 0x16a430d809b0ebd 0x11433586650f82 0x9c07b804d0442 0x11cc20b80ad0182) (w 0x2c001802101ea 0x942005c00d018e 0x77c3bf80771282 0xc06b8171031e)) (q (w 0x4f44d080b4801b 0xd3402280d702f2 0x4c2006c00d0006 0x63c0ef877f00ee) (w 0x614006817f0162 0x2c0b880d7019a 0x36001834d008a 0x18b412d810d028d)))) (q (q (q (w 0xc0b8807901ba 0x5fc14b80908043 0x5e40c282130172 0x18b412d80d7019a) (w 0x114006800b004e 0x860108003069a 0xe6412982730245 0x36c0a380910efe)) (q (w 0x35c06640778026 0x1e406e80770123 0x18c401180b102e2 0x2c006802107b6) (w 0x66412c400d8006 0xc06b818d1342 0x34005889900d6 0x18b2010c0030122))) (q (q (w 0x1ac0894077825a 0xf4137409b8006 0x89401381390f52 0x5b40f880e3031e) (w 0x1dc31684630efe 0x199c2af806b020e 0x3f4335862b03e6 0x7a201ec1850172)) (q (w 0x45c21483730022 0xe4407f80f9012a 0x162c48480af0166 0x19ac31581f30cce) (w 0x190424380b901fa 0x121c0c2803d055e 0x11fc0d182af0c82 0x68c01c80030192)))))) (q (q (q (q (q (w 0x34010809b08fe 0xc06b800b0006 0x264006c0030122 0x2e405683ba8043) (w 0x2c00681850042 0x34005847f0aae 0xe64084824c807b 0x118c0f087ad005a)) (q (w 0x3406386670abe 0x2b40584077807a 0x18c400680770046 0x1de005800307b6) (w 0x96c03389f10071 0x31c2a285c50542 0x2c0108077001a 0x2b400640218006))) (q (q (w 0x840118115004e 0x35c00583db0c62 0x112405f400d8006 0x11fc001800d0442) (w 0x1ec2001c03d0016 0x25ec074400b934e 0xa2010c063001b 0x77c1cf8071016e)) (q (w 0xaa011c0030896 0x8c014c15d022a 0x8e087834d05a2 0xd8c31b80f30475) (w 0x56425883990582 0xc0b1814700ae 0xd34014840900d6 0x13401080630046)))) (q (q (q (w 0x18c20480031546 0x64c2e2800a8047 0xea409f400b8a8a 0x101409f4029805e) (w 0x2242015ca23074e 0x2e0c9800b094a 0xac02681a500c6 0x54420402b8192)) (q (w 0x563d8839300b2 0x541cc81f904f5 0x27c02b866b0c56 0x11cc014802b0182) (w 0xc01180c9034a 0x1a1200ac18500c6 0x8e0e78681072a 0x8ec13180d91551))) (q (q (w 0x2bc00984090006 0x3c2a2898100c6 0x2262010c0150042 0x162c2e281010752) (w 0x10ac03186670a8a 0x8a014c0150042 0x66a011c68b05b2 0x7e4099876900a6)) (q (w 0x7dc01180610c0e 0x614131884103e2 0x26042e2800f015e 0xf6c32d86490a8a) (w 0x11cc031866b0c56 0x1e40a3816b093e 0xa403580c90182 0x5606680150042))))) (q (q (q (q (w 0xe82010c2310865 0xb41cc80210012 0x10245518159140a 0x51c02b807d009e) (w 0xc00a806b0096 0x1342058b6e8043 0x98c32a860703ca 0x1f444c80050196)) (q (w 0x199c2a2858b1302 0x540c282010042 0x2ec0914021809e 0x6040c183990047) (w 0x51c02b813702b2 0xc037804b00ea 0x43c027840900d6 0x226405480048053))) (q (q (w 0xa42a2898100fa 0x80401080af001e 0x24c00a804f030a 0x7dc4154021802a) (w 0x226a014c7150cfa 0x1b5c28c802b887e 0x9c01481fd0b2a 0x2254319402f831e)) (q (w 0x55401981fd1292 0x252c026802f0276 0xb4100839911ba 0x1d403e8129010a) (w 0x2d4004842a805f 0x6cc1c584a507ea 0x4a4042802d028e 0x53403a81a700fa)))) (q (q (q (w 0xce00180150042 0x11c019805901a9 0x540018085005e 0x25c2ca402f8042) (w 0x32019c2450496 0x374090400d805e 0x69c03f81470732 0xbe010800d0186)) (q (w 0x2c1403080010769 0x2140a681a7008e 0x2ba40a480328003 0x420485451302) (w 0x541008003005e 0x3400780af0042 0x1bc03a80228003 0x35406f80d100b2))) (q (q (w 0xc006810f0002 0x132000c021002a 0x408d400d825e 0x1eac35940018042) (w 0x1b3438e87110e2a 0x146401586ac802b 0x2082010c5950dae 0xae36b8023887e)) (q (w 0x9c015891b01d1 0x13405680990057 0x13c20480031546 0x2017c001018e) (w 0xec33640338132 0x1ec1f88083000a 0x40c280c700e6 0xe6019804f005e)))))))) (q (q (q (q (q (q (q (w 0xe402681650b35 0x199c2af858b0066 0x13c00080c7005e 0x9c01184aa805f) (w 0x2bc0638099015a 0xbe000802f0047 0x155c026804f0015 0xbc00080991492)) (q (w 0x23400a400b8006 0x102c03680050a8a 0x1ec1f883f5094a 0x2640b9855700e6) (w 0x13c00080e5030a 0x56017800b0006 0x54019812b0009 0x13c0008185018e))) (q (q (w 0x3940b9400b8016 0xbc00580c10002 0x5652480028017 0xe2c1cc81b302bd) (w 0x20140ff402f911a 0xa201cc1970146 0xe4016839903fa 0x840178057138e)) (q (w 0x6b40138015009a 0xc04c80ad0316 0x223200ac00b0002 0x1ec1fa40298b1e) (w 0xa44e3802f80e6 0x5407a8021018e 0xcc000800b015a 0x260168008802b)))) (q (q (q (w 0x5400485ad032d 0x405680330042 0x134056802a8013 0x406380031546) (w 0x5601980090812 0x7840568a01004d 0x31c084802d0f5a 0x199c2af800b0002)) (q (w 0x1b4c25081b68043 0x5401086df0dae 0x406380090066 0x2401180008013) (w 0xfa425288048013 0x2234053821b020a 0x3200ac16f0732 0x43d6802d1492))) (q (q (w 0xc0058009002a 0xbc095400d8b5a 0xe2c2ab84a50856 0x2402f800d0016) (w 0x16b400080c70006 0x400c80010132 0x35c0ab40018012 0x40778409009e)) (q (w 0xad418940098006 0x4f40a3819d05ba 0xd340a0811d0322 0x8842d7806b008a) (w 0x8840ab814b00aa 0xc00080ef0012 0x2001c3530003 0x186400740098c32))))) (q (q (q (q (w 0x332005c0010006 0x19aa006c201030a 0x2a7c0004015920a 0x406b81268033) (w 0x1e00387428043 0x108a004c009001d 0x75c4a282ef0662 0x28401340238596)) (q (w 0x13fc23981668053 0xae29e8563070a 0xdbc015803f06b5 0xf8c16083f702ee) (w 0x77c1c4810f11fe 0x179c2258187060e 0xabc32086671212 0x134c048402b815e))) (q (q (w 0xdbc23881a10812 0x43c1a1835b0582 0x34493402f860e 0xbc0f68563002a) (w 0x199c2f3802b01fe 0x77c2258389030e 0xc08a8029004e 0xa006c0010016)) (q (w 0x11cc0884027876a 0x4c06682011552 0x7340c2814901d6 0x15142ce81ed002a) (w 0x108a015c2af0c82 0xb2c01181e90766 0x179c0e888ff05d2 0x8e1c886670b16)))) (q (q (q (w 0x10ec161824905dd 0x254214843103d2 0xe44197802301f2 0x162c2f384970056) (w 0x15142ce80690cce 0x2bc1578641090e 0x400680270026 0x604129402b8006)) (q (w 0x13fc0a4820108e6 0x158c0e683910b76 0x4c01581ed0e86 0xabc32085450b3a) (w 0x2c000800d015e 0x3ec003402b8006 0x121c015803f01fe 0x400682af0c82))) (q (q (w 0x125c00180af0026 0x9c05e81de800f 0x3600080070016 0x1d3c22e87831599) (w 0x105c05780130ebe 0x2540f484288057 0x44011804101f2 0xfc0158391065e)) (q (w 0x18c4333858b0bce 0x190424388eb07b6 0x16740348013055e 0x1c00680af0a8a) (w 0xc2006c0010006 0x1a400687490ac6 0xf6c2ce86490cb6 0x1c00180af0a8a)))))) (q (q (q (q (q (w 0xc7c05540078002 0x9c0ef844b030e 0x312006c0070002 0x52008c08101ba) (w 0xbfc078401583da 0x4640b886a101ba 0xcfc30f402381d6 0xfdc1c081450246)) (q (w 0xf8407982370116 0x43c16082d711fe 0xe443338909000e 0x2002015c003015e) (w 0x11cc58285050402 0x12c40b08146805f 0x1e4208802b005e 0xabc320817101ba))) (q (q (w 0x9c00580230722 0x2b400180af001a 0x94375402b804e 0x20140168014804b) (w 0x2bc1c080f30582 0x10ec0298302805b 0x47c2418acb0a82 0x7bc0b5802d03da)) (q (w 0x3340088185028e 0x171406b80ad02c6 0xf6c32d86490c62 0x2bc2a2859d00d2) (w 0x11c2008c0010046 0x2984438402d840a 0xb41fb81d101f2 0x43c1c080f30582)))) (q (q (q (w 0xbe05786670b16 0xdbc02e82c101e5 0x4401781ed077e 0x1c013800b0046) (w 0x401583db0c62 0x1e0068003015e 0x14642a084410665 0x17140f686c90d5a)) (q (w 0xf6c32d86310a8a 0x23f2006c0070002 0x13da008c6911376 0x15d4152832909c2) (w 0x4d41f140238af2 0xfe41c6864b124e 0x24242b9859f0046 0x8e1ed86310cce))) (q (q (w 0xd41ba801d0421 0x440528023024a 0x10400680e10a32 0x179c0f686d90da6) (w 0x18c42a2859d0cce 0x400383db0c92 0x8ea006c003015e 0x341dd84ab0092)) (q (w 0x1b5a008c003000e 0x8ec181843b01ce 0x9a41358a790ade 0x3428c80110bfa) (w 0x15142e281ed0d92 0xf6c32d86490c62 0xc0578001000e 0x14640128750801b))))) (q (q (q (q (w 0x192432d800d0dba 0x1b2400180af07b6 0x10040cf4007800e 0x22c063805a801b) (w 0x11400081030212 0x114000803f000e 0x6c2008c813000e 0x1c41180010032)) (q (w 0x106415b817c8033 0x48c050844b0352 0xdc200810f0182 0x23c00c801d800e) (w 0xc62006c007001a 0x23c2e78b6b0592 0x4c057800f1152 0x36000800d0c3a))) (q (q (w 0x10042c0815b1341 0x5a00cc0070442 0x5200bc00d0022 0x6140008045007e) (w 0x2dac021800701da 0x6400b80af0182 0xcaa006c007001a 0xd7c30a81d708f2)) (q (w 0xc3416d837f01a6 0x2d4c350815104e2 0x24244c086270036 0x199426288190bce) (w 0x1a8c35486670a8a 0xfc2e7823d0232 0x3c09188a9011e 0x187400980af0182)))) (q (q (q (w 0x5e000800d000e 0x6636687c30d21 0x804484898b0b7d 0x23c45d86570cce) (w 0x98400c8013015e 0x1c00b86910d9a 0x4c00380648027 0x1140678000802f)) (q (w 0x16d43504019800e 0x46408a80290d52 0x1140008019015e 0x4c01080c7000e) (w 0x145c0854013801a 0x1b544dd88bb0cba 0x400680170026 0x1c028400d800e))) (q (q (w 0xb416b82368027 0x74009808708e2 0x3c06080af021e 0x1142e781230702) (w 0xc003800d069a 0x54c4878b528027 0x2bc000801316d6 0x11400185cf001e)) (q (w 0x4e003800d069a 0x7c5b5890f03b5 0x3c00986911176 0x1140008003015e) (w 0x36003800d069a 0x15b4044400f813a 0x204007811d04aa 0x34003822101da))))))) (q (q (w 0xc00380c10012 0x1c13981428013 0x44005400d801a 0x2840c78190801f) (w 0x61400a80008023 0xfc00780c101da 0x2c00380450002 0x61400880048003)) (w 0xc06080ed001a 0x2c0038045069a 0x10012 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u48 := (R u112 Z2435 112)
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1235,(R u60 Z2243 60),Z3735⟩,⟨(R u73 Z486 73),(R (R Z1473 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3906⟩,⟨Z731,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4024⟩,⟨(R u82 Z1011 82),(R u112 Z2046 112),Z3493,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u73 Z1277 73),Z2294,Z3791⟩,⟨Z548,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3930⟩,⟨(R u32 Z791 32),(R (R Z1900 u69 69) u97 97),(R u62 (R u60 Z2977 60) 62),Z4051⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2100 73),Z3559,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z323,Z1341,(R u62 Z2348 62),Z3837⟩,⟨Z615,Z1746,Z2700,Z3954⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4103⟩,⟨Z1130,(R u98 Z2154 98),Z3616,Z1130⟩⟩,⟨⟨Z400,(R u32 Z1400 32),(R u63 Z2402 63),Z3876⟩,⟨Z671,(R (R Z1796 u67 67) u97 97),(R u62 (R u56 Z2767 56) 62),(R Z3978 u79 79)⟩,⟨Z952,Z1985,Z3339,Z4128⟩,⟨Z1182,(R Z2191 u59 59),Z3680,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,(R u112 Z2254 112),Z3745⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨(R Z748 u31 31),Z1854,Z2958,Z4029⟩,⟨Z1032,Z2064,Z3500,Z1032⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1297 18),(R Z2302 u61 61),Z3805⟩,⟨Z578,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨(R u112 Z816 112),Z1905,(R (R Z3017 u124 124) u126 126),Z4057⟩,⟨(R u18 Z1089 18),(R u73 Z2109 73),Z3574,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R (R Z1366 u31 31) u59 59),(R u112 Z2357 112),Z3858⟩,⟨Z621,Z1763,(R (R Z2722 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨Z917,(R u98 Z1950 98),Z3318,Z4108⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3632,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z405,(R u60 (R u32 Z1407 32) 60),(R u128 (R u112 Z2477 112) 128),Z3881⟩,⟨Z715,(R u34 Z1801 34),(R (R Z2805 u120 120) u126 126),Z3993⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3460,Z4143⟩,⟨(R u56 Z1189 56),Z2198,Z3691,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z185,Z1262,(R u112 Z2267 112),Z3765⟩,⟨Z522,Z1532,(R u98 (R u82 Z2583 82) 98),(R Z3919 u79 79)⟩,⟨Z778,Z1872,(R Z2962 u123 123),Z4038⟩,⟨Z1046,Z2076,Z3524,Z1046⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨Z600,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R u60 Z3091 60),Z4062⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3589,(R u82 Z1109 82)⟩⟩,⟨⟨Z380,(R Z1388 u95 95),(R u112 Z2368 112),Z3862⟩,⟨Z632,Z1768,Z2736,(R Z3967 u79 79)⟩,⟨Z934,Z1960,Z3324,Z4116⟩,⟨Z1156,Z2172,Z3639,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1423,(R u112 (R Z2483 u111 111) 112),Z3885⟩,⟨Z720,(R u98 Z1826 98),(R u56 Z2878 56),Z4005⟩,⟨(R u82 Z997 82),(R u56 Z2014 56),Z3467,Z4153⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2219 u111 111) u123 123),Z3706,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1268,Z2278,Z3784⟩,⟨Z532,(R (R Z1550 u96 96) u126 126),Z2597,Z3924⟩,⟨(R u32 Z783 32),Z1880,(R u62 (R u60 Z2966 60) 62),Z4043⟩,⟨Z1058,Z2093,Z3539,Z1058⟩⟩,⟨⟨Z315,(R u82 Z1329 82),Z2329,Z3830⟩,⟨Z611,(R u98 Z1739 98),(R u60 (R u56 Z2664 56) 60),Z3949⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4088⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3596,(R u82 Z1119 82)⟩⟩,⟨⟨Z386,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3868⟩,⟨(R u73 Z651 73),Z1780,(R (R Z2750 u119 119) u125 125),(R Z3973 u79 79)⟩,⟨Z938,(R Z1981 u55 55),Z3331,Z4121⟩,⟨(R (R Z1177 u95 95) u119 119),Z2179,Z3651,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1447,Z2512,(R Z3897 u79 79)⟩,⟨Z725,(R u98 Z1836 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4018⟩,⟨(R u82 Z1007 82),(R u112 Z2039 112),Z3475,(R u82 Z1007 82)⟩,⟨Z1211,(R u60 Z2226 60),Z3722,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1236,(R Z2245 u48 48),Z3737⟩,⟨(R u73 Z488 73),Z1478,(R (R Z2539 u81 81) u97 97),Z3907⟩,⟨Z733,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R u82 Z1012 82),(R u112 Z2052 112),Z3495,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u73 Z1280 73),(R Z2297 u61 61),Z3792⟩,⟨(R u73 Z554 73),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3932⟩,⟨(R u32 Z794 32),(R (R Z1901 u69 69) u97 97),(R u62 (R u60 Z2978 60) 62),Z4053⟩,⟨Z1076,Z2102,Z3560,Z1076⟩⟩,⟨⟨Z336,Z1344,(R u62 Z2349 62),Z3840⟩,⟨Z616,Z1751,Z2706,Z3955⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4104⟩,⟨Z1132,(R u98 Z2157 98),Z3617,Z1132⟩⟩,⟨⟨Z401,(R u60 (R u32 Z1401 32) 60),(R u112 Z2472 112),Z3877⟩,⟨Z703,(R (R Z1798 u67 67) u97 97),(R u62 (R u56 Z2768 56) 62),Z3981⟩,⟨Z961,Z1991,Z3341,Z4130⟩,⟨(R u32 Z1184 32),(R Z2193 u59 59),Z3683,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1256 u9 9),(R u112 Z2256 112),Z3749⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨(R Z749 u31 31),Z1860,(R (R Z2959 u123 123) u125 125),Z4031⟩,⟨Z1038,Z2065,Z3506,Z1038⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1303 18),Z2307,Z3806⟩,⟨Z584,(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119),Z3937⟩,⟨(R u112 Z818 112),(R u34 Z1906 34),(R u60 Z3085 60),Z4058⟩,⟨(R u82 Z1103 82),(R Z2111 u97 97),Z3575,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),(R u112 Z2359 112),Z3859⟩,⟨Z622,Z1764,(R (R Z2724 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨Z922,Z1955,Z3319,Z4109⟩,⟨(R (R Z1153 u31 31) u55 55),Z2166,Z3633,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u60 (R u32 Z1412 32) 60),(R u128 (R u112 Z2478 112) 128),Z3882⟩,⟨Z717,(R u34 Z1802 34),(R u56 Z2871 56),Z3995⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z3462,Z4144⟩,⟨(R u32 Z1190 32),Z2200,Z3694,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1264 73),(R Z2273 u124 124),Z3771⟩,⟨Z529,Z1534,(R u98 (R u82 Z2586 82) 98),Z3920⟩,⟨Z779,Z1874,(R Z2963 u125 125),Z4039⟩,⟨Z1048,(R Z2086 u9 9),Z3525,Z1048⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3827⟩,⟨Z605,(R u98 Z1735 98),Z2647,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4079⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3591,(R u82 Z1113 82)⟩⟩,⟨⟨Z382,(R (R Z1389 u95 95) u123 123),(R u112 Z2370 112),Z3863⟩,⟨Z633,Z1769,Z2745,(R Z3969 u79 79)⟩,⟨Z935,Z1963,Z3325,Z4117⟩,⟨Z1158,Z2174,Z3641,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1428,Z2488,Z3886⟩,⟨Z721,(R u98 Z1827 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4007⟩,⟨(R u82 Z998 82),(R u56 Z2017 56),Z3469,Z4155⟩,⟨(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3716,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u73 Z1271 73),Z2281,Z3786⟩,⟨(R Z536 u9 9),(R (R Z1552 u96 96) u126 126),Z2604,Z3926⟩,⟨(R u32 Z785 32),Z1881,(R u60 Z2968 60),Z4044⟩,⟨Z1064,(R u73 Z2094 73),Z3540,Z1064⟩⟩,⟨⟨Z317,(R u82 Z1332 82),(R u62 Z2335 62),Z3832⟩,⟨Z612,(R u98 Z1740 98),(R u60 (R u56 Z2665 56) 60),Z3950⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u62 Z3194 62),Z4091⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3613,(R u82 Z1120 82)⟩⟩,⟨⟨Z388,Z1394,(R u63 Z2398 63),Z3873⟩,⟨Z654,Z1789,(R (R Z2752 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨Z940,(R Z1982 u55 55),Z3333,Z4125⟩,⟨(R (R Z1179 u95 95) u119 119),Z2181,Z3661,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2513,Z3900⟩,⟨Z726,(R u98 Z1837 98),Z2912,Z4020⟩,⟨(R u82 Z1008 82),Z2041,Z3488,(R u82 Z1008 82)⟩,⟨Z1214,(R u60 Z2231 60),Z3724,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1239,(R u112 Z2250 112),Z3738⟩,⟨(R u73 Z492 73),Z1481,Z2541,Z3908⟩,⟨Z735,Z1850,(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨Z1023,(R u112 Z2055 112),Z3496,Z1023⟩⟩,⟨⟨Z288,Z1288,(R Z2299 u61 61),Z3801⟩,⟨Z565,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2636,Z3933⟩,⟨(R Z799 u48 48),(R (R Z1903 u69 69) u97 97),Z3001,Z4054⟩,⟨(R u18 Z1077 18),(R u73 Z2103 73),Z3570,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R (R Z1363 u31 31) u59 59),(R Z2351 u48 48),Z3841⟩,⟨Z617,Z1752,Z2719,Z3956⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4106⟩,⟨Z1135,(R u98 Z2160 98),Z3619,Z1135⟩⟩,⟨⟨Z403,(R u60 Z1403 60),(R u128 (R u112 Z2473 112) 128),Z3879⟩,⟨Z706,Z1799,Z2789,Z3983⟩,⟨(R (R Z964 u67 67) u81 81),Z1997,Z3385,Z4141⟩,⟨(R u56 Z1186 56),(R Z2195 u59 59),Z3684,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1259 u9 9),Z2258,Z3756⟩,⟨Z518,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨(R Z750 u31 31),Z1866,(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z1043,Z2067,Z3517,Z1043⟩⟩,⟨⟨Z300,(R Z1311 u30 30),Z2311,Z3809⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),(R Z3940 u79 79)⟩,⟨(R u112 Z821 112),(R u34 Z1910 34),(R u60 Z3086 60),Z4059⟩,⟨(R u82 Z1107 82),Z2117,Z3577,(R u82 Z1107 82)⟩⟩,⟨⟨Z362,Z1369,Z2362,Z3860⟩,⟨Z627,Z1765,(R (R Z2726 u55 55) u61 61),(R Z3964 u79 79)⟩,⟨Z924,Z1958,Z3321,Z4111⟩,⟨(R (R Z1154 u31 31) u55 55),Z2170,Z3635,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u60 (R u32 Z1413 32) 60),(R u128 (R u112 Z2480 112) 128),Z3883⟩,⟨Z718,(R u34 Z1810 34),(R u56 Z2872 56),Z3997⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3464,Z4147⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2211,Z3697,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1265,Z2276,Z3773⟩,⟨Z530,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨(R u32 Z780 32),Z1875,(R (R Z2964 u123 123) u125 125),Z4040⟩,⟨Z1051,(R Z2089 u9 9),Z3536,Z1051⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3828⟩,⟨Z606,(R u98 Z1736 98),(R u60 (R u56 Z2652 56) 60),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4081⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),Z3593,(R u82 Z1114 82)⟩⟩,⟨⟨Z383,(R (R Z1390 u95 95) u123 123),(R Z2380 u126 126),Z3864⟩,⟨Z634,Z1777,(R (R Z2747 u119 119) u125 125),(R Z3970 u79 79)⟩,⟨Z936,Z1973,Z3327,Z4118⟩,⟨Z1161,Z2175,Z3642,Z1161⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1442 u96 96) u124 124),Z2499,Z3895⟩,⟨Z722,(R u98 Z1828 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4011⟩,⟨(R u82 Z999 82),(R u56 Z2021 56),Z3471,Z4159⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2222 u111 111) u123 123),Z3718,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u73 Z1273 73),Z2283,Z3787⟩,⟨(R u73 Z541 73),(R u32 Z1623 32),(R (R Z2615 u55 55) u59 59),Z3928⟩,⟨Z788,Z1886,(R u60 Z2969 60),Z4045⟩,⟨(R (R Z1070 u69 69) u81 81),Z2096,Z3543,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z318,(R u82 Z1334 82),(R u62 Z2337 62),Z3833⟩,⟨Z613,(R u98 Z1742 98),(R (R Z2695 u120 120) u124 124),Z3951⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4093⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3614,(R u82 Z1121 82)⟩⟩,⟨⟨Z392,(R u32 Z1395 32),(R u63 Z2399 63),Z3874⟩,⟨(R u73 Z663 73),(R (R Z1794 u67 67) u97 97),Z2753,(R Z3975 u79 79)⟩,⟨Z948,(R Z1983 u55 55),Z3335,Z4126⟩,⟨(R (R Z1180 u95 95) u119 119),Z2183,Z3668,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2525,Z3901⟩,⟨Z728,(R u98 Z1838 98),Z2922,Z4022⟩,⟨(R u82 Z1009 82),(R u112 Z2042 112),Z3489,(R u82 Z1009 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u60 Z2233 60),Z3732,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1242,Z2253,Z3739⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨(R Z747 u31 31),Z1852,Z2946,Z4028⟩,⟨Z1027,(R Z2060 u120 120),Z3498,Z1027⟩⟩,⟨⟨Z289,(R u18 Z1290 18),(R Z2300 u61 61),Z3803⟩,⟨Z572,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z814,(R (R Z1904 u69 69) u97 97),(R (R Z3013 u124 124) u126 126),Z4055⟩,⟨(R u18 Z1083 18),(R u73 Z2106 73),Z3572,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R (R Z1364 u31 31) u59 59),(R u112 Z2356 112),Z3854⟩,⟨Z618,Z1754,(R (R Z2721 u55 55) u61 61),Z3958⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1949 98),Z3317,Z4107⟩,⟨Z1141,(R u98 Z2161 98),Z3620,Z1141⟩⟩,⟨⟨Z404,(R u60 Z1404 60),(R u128 (R u112 Z2475 112) 128),Z3880⟩,⟨Z707,(R u34 Z1800 34),(R (R Z2801 u120 120) u126 126),Z3985⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3424,Z4142⟩,⟨(R u32 Z1187 32),(R Z2196 u59 59),Z3686,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z184,(R Z1260 u9 9),(R u112 Z2262 112),Z3763⟩,⟨Z519,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z777,Z1867,(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨Z1044,Z2070,Z3521,Z1044⟩⟩,⟨⟨Z307,(R u82 Z1316 82),Z2320,Z3823⟩,⟨Z599,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R u60 Z3087 60),Z4060⟩,⟨(R u82 Z1108 82),(R u34 Z2119 34),Z3579,(R u82 Z1108 82)⟩⟩,⟨⟨Z363,Z1375,Z2364,Z3861⟩,⟨Z628,Z1766,Z2732,(R Z3965 u79 79)⟩,⟨Z926,Z1959,Z3323,Z4114⟩,⟨(R (R Z1155 u31 31) u55 55),Z2171,Z3637,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u60 Z1414 60),(R u128 (R u112 Z2481 112) 128),Z3884⟩,⟨Z719,(R u34 Z1811 34),(R u56 Z2875 56),Z4002⟩,⟨(R u18 Z985 18),Z2011,Z3465,Z4148⟩,⟨(R u56 Z1192 56),(R (R Z2217 u111 111) u123 123),Z3703,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1267 73),Z2277,Z3774⟩,⟨Z531,(R (R Z1549 u96 96) u126 126),Z2594,Z3923⟩,⟨Z782,Z1877,Z2965,Z4042⟩,⟨Z1053,Z2091,Z3538,Z1053⟩⟩,⟨⟨Z314,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3829⟩,⟨Z607,(R u98 Z1737 98),(R u60 Z2655 60),Z3947⟩,⟨(R u18 Z894 18),(R u98 Z1932 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4083⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3594,(R u82 Z1115 82)⟩⟩,⟨⟨Z385,(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3866⟩,⟨(R u73 Z650 73),Z1778,(R (R Z2748 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨Z937,(R Z1979 u55 55),Z3328,Z4119⟩,⟨Z1167,Z2177,Z3644,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1446 u96 96) u124 124),Z2511,Z3896⟩,⟨Z723,(R u98 Z1829 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4017⟩,⟨(R u82 Z1000 82),(R Z2033 u48 48),Z3473,(R u82 Z1000 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2223,Z3719,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1274,Z2287,Z3789⟩,⟨(R u73 Z542 73),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3929⟩,⟨(R u32 Z789 32),Z1892,(R u62 Z2971 62),Z4047⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2097 73),Z3553,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z320,Z1337,(R u62 Z2339 62),Z3835⟩,⟨Z614,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2699 u120 120) u124 124),Z3953⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4097⟩,⟨Z1129,(R u98 Z2152 98),Z3615,Z1129⟩⟩,⟨⟨Z398,(R u60 Z1398 60),(R u63 Z2401 63),Z3875⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1795 u67 67) u97 97),(R u62 (R u56 Z2755 56) 62),(R Z3976 u79 79)⟩,⟨Z950,(R Z1984 u55 55),Z3337,Z4127⟩,⟨(R (R Z1181 u95 95) u119 119),Z2185,Z3670,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨Z729,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4023⟩,⟨(R u82 Z1010 82),Z2044,Z3491,(R u82 Z1010 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u60 Z2239 60),Z3733,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
