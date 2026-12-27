import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 128654538260526) (lf 286731) (lf 286731)) (lf 62126769446959) (lf 5973385241) (lf 8658034753)) (node (node (lf 122891) (lf 14630748250) (lf 122891) (lf 122891)) (lf 66524279119897) (lf 123709890928797) (lf 3326259)) (node (lf 7969822186296669536392) (lf 581639) (lf 136904835915977) (lf 3359079)) (node (lf 10847144907794593103878) (lf 6510223433) (lf 64329148555347) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 136903762026649) (lf 3547567)) (node (node (lf 10035389090457605750792) (lf 133056342933606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 32439015923739) (lf 123709890961617) (lf 3473729)) (node (lf 102814874558611) (lf 15638012103) (lf 130307900137643) (lf 3309933)) (node (lf 1450121) (lf 123709085524113) (lf 2007157) (lf 13087473688))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 133603213598867) (lf 1558295504352788506) (lf 3244315)) (node (lf 10403111059) (lf 175930450911288) (lf 133056343859394) (lf 3440975)) (node (lf 14832378013) (lf 129207314768011) (lf 68727060930605) (lf 3252619)) (node (lf 102816082649227) (lf 133605361361107) (lf 66528306077753) (lf 13087506460))) (node (node (node (lf 15944059559947) (lf 15705071722) (lf 15944059559947) (lf 15944059559947)) (lf 101717107957911) (lf 51133398229021) (lf 3309863)) (node (lf 100615582834823) (lf 630857) (lf 1071984270166999206) (lf 3440987)) (node (lf 123705863905425) (lf 14027432077) (lf 62129722695729) (lf 3441023)) (node (lf 25841409253391) (lf 14832804051) (lf 70926889492573) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 11677958190) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 8120901705) (lf 116061638501487749844697152)) (node (node (lf 3154239495) (lf 131956428636256) (lf 3154239495) (lf 3154239495)) (lf 11511308769138242387992) (lf 15034212570) (lf 3473719)) (node (lf 1946378259) (lf 109964519030918) (lf 16175145161) (lf 3506535)) (node (lf 12282290311) (lf 6510223377) (lf 1666395641519816754) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 136903761928345) (lf 3211529)) (node (node (lf 6493974569610265067656) (lf 133056611369066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824107) (lf 8302034753247350751392) (lf 3178821)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 1071986469458690250) (lf 3457393)) (node (lf 1908873) (lf 1080978823225868432) (lf 68727329415221) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 128655746220096) (lf 2885902347) (lf 2885902347)) (lf 133053390676114) (lf 8191345281055680184474) (lf 3359007)) (node (lf 14161240211) (lf 12953526433) (lf 893029) (lf 3162451)) (node (lf 19193348110) (lf 5436448843) (lf 132507057873101) (lf 3506553)) (node (lf 102266259726474) (lf 1089987672217763986) (lf 13872528070710125199416) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 16241942642) (lf 112710479126669) (lf 112710479126669)) (lf 101167352135830) (lf 68725987057741) (lf 3326251)) (node (lf 100065692762246) (lf 1745091) (lf 1071983720075411622) (lf 3244381)) (node (lf 1008894837687255184) (lf 5436432455) (lf 13577312604388730732592) (lf 3277185)) (node (lf 1360112928808026126) (lf 16443482325) (lf 1711438235534524508) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 11879702673) (lf 53332287332377) (lf 3227907)) (node (node (lf 79174434898054) (lf 15435874405) (lf 79174434898054) (lf 79174434898054)) (lf 12416639129) (lf 1585337444088905816) (lf 3309881)) (node (lf 50031738724379) (lf 5973286983) (lf 59930565173291) (lf 3309929)) (node (lf 127005875364007) (lf 62128917192777) (lf 134706483716275) (lf 9664692240))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 63225610002451) (lf 1794139) (lf 3375377)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816283967642) (lf 1013430876934635680) (lf 3293509)) (node (lf 1286173) (lf 7181393995) (lf 1071985919098699946) (lf 3359091)) (node (lf 58827026571307) (lf 5704933395) (lf 112434676543674628493180980) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 12885917760) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 999919527894007962) (lf 3490079)) (node (lf 29139004497941) (lf 581699) (lf 56631493189671) (lf 3359063)) (node (lf 19193348110) (lf 7315529805) (lf 16175194343) (lf 3375485)) (node (lf 3288703019) (lf 6241820755) (lf 136905641238713) (lf 136349911810076))) (node (node (node (lf 1140973579) (lf 1597564) (lf 1140973579) (lf 1140973579)) (lf 35737953558581) (lf 68725718491165) (lf 3457327)) (node (lf 1261056275853246472) (lf 116561924391106) (lf 66527500755017) (lf 3408225)) (node (lf 811043) (lf 183623811153990) (lf 132507057856721) (lf 85771570872336)) (node (lf 1071953480082866318) (lf 5973368903) (lf 1958111) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 132503030849681) (lf 66526963769369) (lf 3350935)) (node (node (lf 44533509398543) (lf 16643981413) (lf 44533509398543) (lf 44533509398543)) (lf 16711688377) (lf 123710025212113) (lf 3350935)) (node (lf 6107127819) (lf 7047159881) (lf 1630362445917274154) (lf 3457387)) (node (lf 1515687) (lf 132506252353741) (lf 134156727894194) (lf 100065759117336))) (node (node (node (lf 9731907719) (lf 136351925076026) (lf 9731907719) (lf 9731907719)) (lf 92487031319405306755432466) (lf 50033349713947) (lf 3375385)) (node (node (lf 3422773267) (lf 16644014200) (lf 3422773267) (lf 3422773267)) (lf 1573020) (lf 106994141352965631956762658) (lf 3293515)) (node (lf 1279072873654468620) (lf 99740291233316286277107722) (lf 62129722712109) (lf 3178869)) (node (lf 58827831861259) (lf 6107586579) (lf 16443654356) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (lf 170428060852274) (lf 68725987057755) (lf 3227941)) (node (lf 117108525703317) (lf 1630403) (lf 1612345298024710182) (lf 3490135)) (node (lf 106113677893777) (lf 14832738507) (lf 16040911023) (lf 3539325)) (node (lf 1433647) (lf 7852499029) (lf 136905574121656) (lf 12482723875))) (node (node (node (lf 3154255887) (lf 128657491050586) (lf 3154255887) (lf 3154255887)) (lf 66524816023607) (lf 123709890977997) (lf 3244337)) (node (lf 119307280490633) (lf 6912811079) (lf 13282196226605860028488) (lf 3539297)) (node (lf 56628540203047) (lf 1712209) (lf 1085498367919390896) (lf 102264245534736)) (node (lf 35737416622125) (lf 22951903302) (lf 8658067553) (lf 119858445107246))))) (node (node (node (node (node (lf 286739) (lf 131953073193006) (lf 286739) (lf 286739)) (lf 62125695688721) (lf 6510288969) (lf 8657969249)) (node (node (lf 3154239499) (lf 15033213024) (lf 3154239499) (lf 3154239499)) (lf 66524816023577) (lf 123709890863261) (lf 3359031)) (node (lf 7969822190145161576584) (lf 6912794631) (lf 16712016103) (lf 3408231)) (node (lf 12282355879) (lf 7583965257) (lf 64329148555315) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 12214829110) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 136904298930377) (lf 3383707)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 172627285393450) (lf 123709890961569) (lf 3506497)) (node (lf 120407060603027) (lf 14564335817) (lf 131407411962059) (lf 3342701)) (node (lf 1908913) (lf 132505178546321) (lf 68727597867123) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 102266796662930) (lf 122610379350227) (lf 3326235)) (node (lf 12013723795) (lf 175930450911280) (lf 133056612294850) (lf 3457359)) (node (lf 121506572181645) (lf 981896882577490058) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 129205167055019) (lf 120410819158163) (lf 66528305946681) (lf 119857237147676))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 100617327796375) (lf 68725718605853) (lf 3162411)) (node (lf 83573018345606) (lf 11953940565911115726914) (lf 8781695141208057757862) (lf 3473755)) (node (lf 123708011454617) (lf 15906611405) (lf 62129722499121) (lf 3473791)) (node (lf 1360113478899417126) (lf 16443416787) (lf 68727329366109) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 11216124826914795126800) (lf 5973286937) (lf 3162371)) (node (node (lf 385039) (lf 133055940280416) (lf 385039) (lf 385039)) (lf 12953526455) (lf 1843297) (lf 3506487)) (node (lf 1946378251) (lf 126457193447558) (lf 16712016073) (lf 3539303)) (node (lf 15503646887) (lf 7583965201) (lf 1666395641519685682) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 119859250413626) (lf 13356032135) (lf 13356032135)) (lf 63225475784723) (lf 1008925627771322520) (lf 3326217)) (node (node (lf 7674566190327676371080) (lf 136355146301546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 1013431976714764448) (lf 3195205)) (node (lf 120409073868947) (lf 1663051) (lf 1071986469458690218) (lf 3482023)) (node (lf 1044936280432230536) (lf 1728595) (lf 68727597867093) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 131954281152576) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 999920078253867162) (lf 3408159)) (node (lf 14161436819) (lf 12953460897) (lf 958565) (lf 3277139)) (node (lf 2342938) (lf 6241755211) (lf 15906717900) (lf 3539321)) (node (lf 128654538793098) (lf 1089990970752647314) (lf 13872528070710125068344) (lf 128653330300956))) (node (node (node (lf 112159850864778) (lf 16643981379) (lf 112159850864778) (lf 112159850864778)) (lf 101167352037526) (lf 53332555702301) (lf 3359023)) (node (lf 1253401) (lf 1679561) (lf 1908841) (lf 3342685)) (node (lf 319523) (lf 5436432399) (lf 13577380161132188794928) (lf 3309953)) (node (lf 97318524477583) (lf 14832803989) (lf 1711438235534458972) (lf 16643981347)))) (node (node (node (node (lf 106662426919046) (lf 119858981978166) (lf 106662426919046) (lf 106662426919046)) (lf 16174686383) (lf 66526426865689) (lf 3260675)) (node (node (lf 95667176464522) (lf 15704342629) (lf 95667176464522) (lf 95667176464522)) (lf 16711622839) (lf 1585337444088905808) (lf 3391803)) (node (lf 3959644179) (lf 7047028807) (lf 59930564976683) (lf 3342697)) (node (lf 127005338427527) (lf 53331750363153) (lf 134706483585203) (lf 85772107743256))) (node (node (node (lf 1188989885118226438) (lf 128655343566906) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 63225878437907) (lf 51133398278219) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 16107143280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953542813) (lf 1859683) (lf 3342661)) (node (lf 1279038238836817932) (lf 6107521035) (lf 1941613) (lf 3391859)) (node (lf 58827831877675) (lf 63228026200147) (lf 112434676557187076642734132) (lf 10201563160))) (node (node (node (lf 10403045515) (lf 14630469699) (lf 10403045515) (lf 10403045515)) (lf 7852171285) (lf 1810525) (lf 3522847)) (node (lf 46731190542357) (lf 614467) (lf 1612345848116297798) (lf 3408215)) (node (lf 88521223381137) (lf 7315628109) (lf 16175194287) (lf 3391869)) (node (lf 7315234859) (lf 7852433491) (lf 136905641107641) (lf 10469998620))) (node (node (node (lf 1140973575) (lf 123159932829786) (lf 1140973575) (lf 1140973575)) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3506479)) (node (lf 1261056277933662228) (lf 1630279) (lf 66528037642313) (lf 3440993)) (node (lf 1315106070263595042) (lf 183623811153934) (lf 132506789224625) (lf 9663963152)) (node (lf 1071953480082833550) (lf 188022394601542) (lf 1949918) (lf 105564793733166)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 12953460881) (lf 66526426767385) (lf 3449251)) (node (node (lf 44531361882121) (lf 1015909) (lf 44531361882121) (lf 44531361882121)) (lf 136902151184537) (lf 123710025179345) (lf 3375425)) (node (lf 6107389979) (lf 5973286921) (lf 1630361895557480490) (lf 3539307)) (node (lf 1368201) (lf 123709085556881) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 10268844169) (lf 12483264570) (lf 10268844169) (lf 10268844169)) (lf 102816619585683) (lf 1558296054712647754) (lf 3424537)) (node (lf 5570256915) (lf 1581121) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 1279072873654419468) (lf 129207314784459) (lf 68726792478797) (lf 3277173)) (node (lf 90067113590792198824411146) (lf 7718199315) (lf 16645005524) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 1597541) (lf 13624369291) (lf 13624369291)) (lf 170428060852262) (lf 53332555816989) (lf 3260709)) (node (lf 116558434312338) (lf 1663171) (lf 131407277777123) (lf 3539287)) (node (lf 123705863938193) (lf 15906480331) (lf 1080995317913796782) (lf 3359103)) (node (lf 26941189349415) (lf 7852433429) (lf 136905573990584) (lf 12885426211))) (node (node (node (lf 139279) (lf 131956025983066) (lf 139279) (lf 139279)) (lf 66524279136281) (lf 123709890977949) (lf 3162419)) (node (lf 6789122479188201341064) (lf 4899528711) (lf 136905372803303) (lf 3162467)) (node (lf 56628003266567) (lf 6510223437) (lf 1085498367650955440) (lf 105562780467216)) (node (lf 26941189365777) (lf 1777753) (lf 8658067521) (lf 123156980039726))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133052584837166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416605713) (lf 8120967257) (lf 8657969217)) (node (node (lf 3154239495) (lf 126458870415456) (lf 3154239495) (lf 3154239495)) (lf 11511056563710617616408) (lf 995415378645057692) (lf 3408183)) (node (lf 7969822190145161560200) (lf 6912794631) (lf 136905372803273) (lf 3424615)) (node (lf 11745419399) (lf 5436416017) (lf 64329148424243) (lf 9664503824))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 123709622395033) (lf 3424519)) (node (node (lf 114908697043081) (lf 15436054630) (lf 114908697043081) (lf 114908697043081)) (lf 172627285393434) (lf 123709622460577) (lf 3522881)) (node (lf 102814874558603) (lf 15638077641) (lf 131407411962027) (lf 3285391)) (node (lf 1515657) (lf 132506252353681) (lf 66528306159669) (lf 123155503644696))) (node (node (node (lf 2885804043) (lf 12885729344) (lf 2885804043) (lf 2885804043)) (lf 133053390700723) (lf 122610245001371) (lf 3375389)) (node (lf 14161207443) (lf 1441222253865271344) (lf 827491) (lf 3490127)) (node (lf 14832345229) (lf 1053954476615417994) (lf 110016824868412175078228012) (lf 3424633)) (node (lf 129204361715851) (lf 133605361344659) (lf 66527500640313) (lf 123155772080156))) (node (node (node (lf 9887797121271134789642) (lf 16107724912) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 828762948696850582) (lf 68725987057749) (lf 3244331)) (node (lf 100065759912082) (lf 1646787) (lf 1044962122311188646) (lf 3490139)) (node (lf 123708011454609) (lf 15906480269) (lf 13577380161132188991568) (lf 3506559)) (node (lf 1360113478899417102) (lf 14832836821) (lf 14020102025498824900700) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 11216124835161333661712) (lf 8120901657) (lf 3187075)) (node (node (lf 96216999387275) (lf 136354475212896) (lf 96216999387275) (lf 96216999387275)) (lf 106115288719513) (lf 53332555800657) (lf 3522871)) (node (lf 3959660571) (lf 1646665) (lf 1925227) (lf 3178857)) (node (lf 15503515783) (lf 62128917192781) (lf 1666395090623021106) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 123157785346106) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439284424723) (lf 1117012018828214424) (lf 3391755)) (node (node (lf 7674638247921714299016) (lf 15704490090) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550758555) (lf 1013431976714698912) (lf 3227973)) (node (lf 120409073868939) (lf 6107537483) (lf 1071986469458493610) (lf 3506545)) (node (lf 1400875) (lf 6107603027) (lf 68727597867061) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 133053792796736) (lf 5033517067) (lf 5033517067)) (lf 3557187605) (lf 999920078253801626) (lf 3440927)) (node (lf 7748434236364146507923) (lf 106115288670369) (lf 1892455) (lf 3342675)) (node (lf 19193348110) (lf 7315497035) (lf 16108069068) (lf 3187075)) (node (lf 128655344099466) (lf 1744981) (lf 13872528070709319761976) (lf 131951865233436))) (node (node (node (lf 112160656171146) (lf 16644595832) (lf 112160656171146) (lf 112160656171146)) (lf 100617260679318) (lf 68725987057693) (lf 3408175)) (node (lf 31337759285257) (lf 1745097) (lf 66528037642343) (lf 3318163)) (node (lf 352291) (lf 5436399631) (lf 13577380161131920359472) (lf 3342721)) (node (lf 792729753094504590) (lf 16443416725) (lf 1711436585663037532) (lf 1015843)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 106114751783057) (lf 66526963769417) (lf 3293443)) (node (node (lf 95667176464518) (lf 16107044965) (lf 95667176464518) (lf 95667176464518)) (lf 136901614297241) (lf 1585337444088873040) (lf 3506491)) (node (lf 6107127827) (lf 5973352521) (lf 1630362445917470794) (lf 3391851)) (node (lf 127005875298439) (lf 62127843385361) (lf 133605898215603) (lf 10200834072))) (node (node (node (lf 1188989885655097350) (lf 131953878499386) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 92484965266054652776169490) (lf 51133398278171) (lf 3522833)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 1573050) (lf 63229100089443) (lf 3162443)) (node (lf 10478164980977407000588) (lf 7181262859) (lf 68727060930667) (lf 3424627)) (node (lf 58827831894059) (lf 63227623530515) (lf 136905641320661) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 14631329882) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 53332555817045) (lf 3178789)) (node (lf 10182981059645553156114) (lf 680003) (lf 1612345848116297766) (lf 3424599)) (node (lf 106113677893785) (lf 7315496973) (lf 16040943847) (lf 3416479)) (node (lf 7315267629) (lf 5704933397) (lf 136904835801273) (lf 11677319203))) (node (node (node (lf 25839664226311) (lf 14630559834) (lf 25839664226311) (lf 25839664226311)) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 1261056277933662216) (lf 598087) (lf 13282160193960349040712) (lf 3490145)) (node (lf 1368103) (lf 183623811121166) (lf 1085498367919587536) (lf 95667175669776)) (node (lf 1071952929991475342) (lf 22951952466) (lf 8658067577) (lf 11677491246)))) (node (node (node (node (lf 9666409167489381498887) (lf 131953610063926) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 16174817457) (lf 136904298930389) (lf 3482023)) (node (node (lf 10035244958226898321416) (lf 128658296356966) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16711622809) (lf 123710025179297) (lf 3408193)) (node (lf 50031738707987) (lf 14027399367) (lf 130307900334283) (lf 3178861)) (node (lf 1908903) (lf 132505178579089) (lf 1099011914909499570) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 133603213631667) (lf 1558296054712647706) (lf 3490073)) (node (lf 5570453523) (lf 175926222979120) (lf 133606435250403) (lf 3359055)) (node (lf 10805813403) (lf 120410282221707) (lf 68726792478765) (lf 3309941)) (node (lf 90068884478223274941366282) (lf 63228026183699) (lf 2039929) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 15436636262) (lf 13624500363) (lf 13624500363)) (lf 170427993702438) (lf 68725718605909) (lf 3309861)) (node (lf 116558702747794) (lf 1728707) (lf 127008828350631) (lf 3359067)) (node (lf 123708011454621) (lf 14832771277) (lf 1974385) (lf 3383707)) (node (lf 26941189349391) (lf 102762974726248130400632852) (lf 136904768684216) (lf 1597475))) (node (node (node (lf 3154255887) (lf 133055537627226) (lf 3154255887) (lf 3154255887)) (lf 35737953542169) (lf 121510733455517) (lf 3277107)) (node (lf 7969714099905612644488) (lf 56629748359175) (lf 132506789404873) (lf 3309923)) (node (lf 56628540137479) (lf 7583965261) (lf 1085497268139327664) (lf 9664225296)) (node (lf 62125695688749) (lf 6510288981) (lf 8658034801) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 62126769446957) (lf 6510288921) (lf 8657838145)) (node (node (lf 122887) (lf 128657893703776) (lf 122887) (lf 122887)) (lf 11511308765289750364184) (lf 15101321435) (lf 3424567)) (node (lf 1269787) (lf 126457260597442) (lf 16712081641) (lf 3457383)) (node (lf 15503581351) (lf 7584096337) (lf 1666395641519816786) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 63225610018867) (lf 136904298930329) (lf 3522823)) (node (node (lf 97317584773261) (lf 131957099724906) (lf 97317584773261) (lf 97317584773261)) (lf 172627285327898) (lf 1013431976714764496) (lf 3547567)) (node (lf 120407060603019) (lf 15638143177) (lf 129207851638955) (lf 3375473)) (node (lf 1908921) (lf 1008921229187940496) (lf 68727329415253) (lf 10201374744))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 133053122240658) (lf 999920078253867210) (lf 3391773)) (node (lf 12013756563) (lf 12953526449) (lf 860261) (lf 3539279)) (node (lf 8117288054694580748428) (lf 1679437) (lf 110016824881924623227781164) (lf 3449251)) (node (lf 129205167022219) (lf 981901281160872082) (lf 13872528070710125199448) (lf 10469810204))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 101167352135846) (lf 53332555767837) (lf 3309867)) (node (lf 100065759912070) (lf 1679555) (lf 1071984270166769830) (lf 3539291)) (node (lf 864779649611399312) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 3539327)) (node (lf 1360113478899384334) (lf 16443449557) (lf 1711438235534524524) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 12214362166) (lf 1597579) (lf 1597579)) (lf 12953460911) (lf 66526963769429) (lf 3195139)) (node (node (lf 96216999387271) (lf 15033401440) (lf 96216999387271) (lf 96216999387271)) (lf 136902151184567) (lf 12987084341976316444752) (lf 3211577)) (node (lf 6107144219) (lf 5436416071) (lf 59930565173323) (lf 3211625)) (node (lf 100617059360903) (lf 53331750395921) (lf 134706483716307) (lf 136349106503696))) (node (node (node (lf 13745036271623) (lf 12483076154) (lf 13745036271623) (lf 13745036271623)) (lf 63225878470707) (lf 9150593986187708924056) (lf 3244301)) (node (node (lf 7674638256168252850316) (lf 133057014022256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816351084699) (lf 1013431976446263456) (lf 3260741)) (node (lf 837755303000948874) (lf 7181279307) (lf 1062978719843958954) (lf 3539313)) (node (lf 32438747504683) (lf 7718215763) (lf 112434528969722038816768052) (lf 133051108442136))) (node (node (node (lf 80396297311661228071944203) (lf 136352327729216) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7852171315) (lf 990912328639266970) (lf 3473695)) (node (lf 15944596496403) (lf 106115221553312) (lf 57731273252903) (lf 3375445)) (node (lf 2342926) (lf 6241787981) (lf 16175194347) (lf 3219847)) (node (lf 1053944579064422538) (lf 5973385299) (lf 136905641238745) (lf 133051376877596))) (node (node (node (lf 1171471) (lf 1015875) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 68725718556701) (lf 3440943)) (node (lf 1261038683667202056) (lf 1745101) (lf 62129454243913) (lf 3375457)) (node (lf 417827) (lf 5033746447) (lf 132507192074449) (lf 83572547584016)) (node (lf 1071953480082866342) (lf 9003002018649834406036) (lf 3129472) (lf 100067235512366)))) (node (node (node (node (lf 4764803079) (lf 12214640694) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 53332287234073) (lf 3326211)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 12953526425) (lf 123710025212121) (lf 3522875)) (node (lf 3959644171) (lf 7047094345) (lf 1630362445917470762) (lf 3441003)) (node (lf 1450151) (lf 62128917192721) (lf 134156727894226) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 92487031301390908245950482) (lf 51133398212635) (lf 3277077)) (node (node (lf 3422724115) (lf 16241361010) (lf 3422724115) (lf 3422724115)) (lf 1523868) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 1279072873654468628) (lf 58829979607051) (lf 62129722712141) (lf 3506547)) (node (lf 58827026554891) (lf 7718264915) (lf 16645005554) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 31339772796967) (lf 53332555817037) (lf 3195173)) (node (lf 86321931657363) (lf 811075) (lf 1612345848116068390) (lf 3473751)) (node (lf 123705863938201) (lf 14027432139) (lf 16040943791) (lf 3506557)) (node (lf 7315234829) (lf 6241853525) (lf 136905574121688) (lf 12214255651))) (node (node (node (lf 1140973575) (lf 126458467762266) (lf 1140973575) (lf 1140973575)) (lf 35737953558553) (lf 123709890978005) (lf 3211569)) (node (lf 119307817394327) (lf 6912811079) (lf 13282196222757368004680) (lf 3514795)) (node (lf 30239724199943) (lf 183623408467982) (lf 1085498367919587504) (lf 100065222246416)) (node (lf 1450033) (lf 22951952454) (lf 8658067569) (lf 13087653934)))) (node (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 123709622493337) (lf 3514795)) (node (node (lf 10035389073414974177288) (lf 131956831289446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1531963) (lf 123710025113761) (lf 3440961)) (node (lf 85232590957988797898440714) (lf 14564270279) (lf 130307900334251) (lf 3244397)) (node (lf 1515697) (lf 132506252353737) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 13490069641) (lf 13087801408) (lf 13490069641) (lf 13490069641)) (lf 133602945163411) (lf 1558296054712582170) (lf 3522841)) (node (lf 12013707411) (lf 1441222253865271344) (lf 128658297348290) (lf 3408207)) (node (lf 10537361557) (lf 129206375243915) (lf 68727060930637) (lf 3342709)) (node (lf 90068884532266470469812234) (lf 102158438020455122562727954) (lf 66528306077785) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 15704342595) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107957927) (lf 68725718605901) (lf 3326245)) (node (lf 100615582834835) (lf 1859779) (lf 1071984270166999238) (lf 3391835)) (node (lf 106113677861009) (lf 15906513101) (lf 62129722695761) (lf 3408255)) (node (lf 26941189316623) (lf 14564368595) (lf 70926889558125) (lf 14630469667))) (node (node (node (lf 3154239499) (lf 136354072559706) (lf 3154239499) (lf 3154239499)) (lf 66524816023605) (lf 121510733389981) (lf 3309875)) (node (lf 7969822190145161576596) (lf 843847) (lf 16175145191) (lf 3342691)) (node (lf 10846928735012479320070) (lf 5436448785) (lf 1990771) (lf 13087408144)) (node (lf 35737416622097) (lf 8120901717) (lf 8658034785) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ee3c182030ff5 0x22f610182090fe5 0x22f43ba82010ef5 0x23061c38370917f) (w 0x230e16882d709a5 0x23160b5817109a9 0x1e3a463c32305e1 0x22fc2b648c98412)) (q (w 0x23363ae87009197 0x1a6c324c75d0c91 0x19be3a3866e919f 0x234627684190f51) (w 0x1eb2469c75d0d35 0x235645888890832 0x20e446bc11b0295 0x188435248d990fe))) (q (q (w 0xb1430f86a28d4b 0x1d1c3a246a38ca2 0x20b234fc69f11b7 0x12f426f48dd8236) (w 0x23863ae866a91bf 0x1d14471c7470de5 0x239627685c68e8b 0x239e43b811b1061)) (q (w 0x53c474c6490ddd 0x188c3ad85ee91d7 0x23be3ae874291db 0x1d6a478c75d0ddd) (w 0x17bc37788f38eba 0x1d0a47bc49511eb 0x13b447284d3119a 0x227c1cb8786919b)))) (q (q (q (w 0x23ee30e870691f3 0x66413448fd89b2 0x23ce479874291ff 0x234c33549018bde) (w 0x240e47786828cd7 0x1c9a482c357118d 0x15b43ad89078eba 0x1bbc24a49098bde)) (q (w 0x243631086529217 0x151435687410e3d 0x70c0fa454585c6 0x24460bc81e2921f) (w 0x244e070818f04d5 0xb1248ac8e10e4d 0x1d942f749178402 0x246e328861f1233))) (q (q (w 0x24762f786210ecd 0x247e338872b0c9d 0x14a2490c2f307e5 0x532491c2db05be) (w 0x62c40e49258236 0x13b44654927913e 0x24ae0da81e49253 0x4a496c5c50ad9)) (q (w 0x1d3433d492f8482 0x8de0b982370caa 0xb0233dc9070e01 0xf7c48249078d36) (w 0x113422584ab095a 0x1d043564931890e 0x24ce23982e30dd2 0x177249ac19109c1))))) (q (q (q (q (w 0x233c0a74937884e 0xacc41d49398586 0x1d54378493b90a2 0x188c3a8493d8ea6) (w 0x250637b86f4927f 0x1d8c4a1c72b0d85 0xb3a4a2c5ef06ea 0xe7c2574947843a)) (q (w 0x252e37b86c49293 0x186c343494d8ce6 0x1d4c3aa869c8c37 0x4a4a7c2c30d3b) (w 0x4a4a8c123024e 0x1b724a9c121024a 0x1d5434949558eba 0x223a4acc64b12af))) (q (q (w 0x2154009495b8bf6 0x257e438801292bb 0x4a4b0c83f0025 0x20a4009496390b2) (w 0xb8c30c86b292cb 0x1d842f749678cbe 0x247648e868c92d3 0x4ba4b5c61d0ce1)) (q (w 0x111a4b6c00f0022 0x1a0a4b7c2db05ba 0x1a7c2e546838eba 0x25c630f868a8d3f) (w 0x1b524b9c65104b6 0x25de32689758e8e 0x1d74368497987ee 0xfdc4bec74312f7)))) (q (q (q (w 0x260630d864c92ff 0x25c6328897104b9 0x4a4c1c6210db5 0x1cac3b149859022) (w 0x79c4c3c5ef0ce2 0x19d631086749313 0x1b024c5c6db03ce 0x263e1fb898d92ea)) (q (w 0x644136499186ea 0x205420288209327 0x265e4bd86ee932b 0x19424ccc7550ea5) (w 0x234c368461f8c3e 0x210c13c888c9337 0x1d3c32b499d902a 0x5224cfc1730d1e))) (q (q (w 0x1aa417149a192f2 0x5cc30c865e9347 0x197e062844a8c33 0x7ba4d2c19d0bb9) (w 0x70c29649a78386 0x26ae4ba83f69353 0x14aa342c9570d09 0x1d7435e49ad897a)) (q (w 0x1b7a4d8c6ef135f 0x26d636989b38eaa 0x213a4dbc4bd0b3d 0x22ca4dcc5fb0bea) (w 0x22ca4ddc8a509f6 0x193a4dec809042e 0x27061ba89bf9286 0x270e2fc85f51119)))))) (q (q (q (q (q (w 0x260e346898307ed 0x1a1a4e2c8fb0dad 0x68c2ee466f8cde 0x58c16784270d0f) (w 0x27040a749c7851a 0x1874327814e9383 0x25e40a746718ce2 0x272e3a386c09393)) (q (w 0x27360c8855909cd 0x1d6a4e7c19103e9 0x234e2f782c311a6 0x13a24e8c1c103e9) (w 0x135a4e9c2d905be 0x1a8c0a749d589da 0x22644cf82868d47 0x267e3fb8012850f))) (q (q (w 0x51a4ebc4b5110d 0x43c43949d988fe 0x7040f849db8f8a 0x277e33881e693bb) (w 0x60c4f0c20f03e5 0x20c408687c893c7 0x279e37b876493cb 0x246c0a749e98ca2)) (q (w 0x37c11d826893d7 0xc8c193857a93db 0x27c630e872893df 0x3c02d852d0985) (w 0x27d6202880693e7 0x1f14447846310e5 0x27e61af854c93ef 0x1cd24fdc1b5054d)))) (q (q (q (w 0x15405447358e8e 0x14cc2bb49fd80a2 0x15dc1af854a93ff 0x280e0d38a018af6) (w 0x2816409817910ed 0x7a2398c93f0e61 0x1d34305466f8cde 0x5cc0028655127f)) (q (w 0x28260d881b7140f 0x7a2399c7550e65 0x9e44244a0b836a 0x19ac1614a0d9156) (w 0x182c002466b83ca 0x16842f3460b8c1a 0x283e2d1858a8c1b 0x8bc151868504b9))) (q (q (w 0x96c48185cc8d0b 0x19b63aa866c9207 0x9e43d84a118d26 0x6d44034a1384ee) (w 0x9e43f94a159072 0x188434b4a178fde 0x1a5e29985ea8c43 0x14c250cc17909b1)) (q (w 0x179a50dc05900b6 0x15c2984a1d8a66 0x13b42e64a1f80aa 0x1ca430e86a09443) (w 0x1a8639587188c3b 0xa92511c19703e1 0x6d428c4a25845e 0x28a63aa8714944f))))) (q (q (q (q (w 0xa8a515c21103e5 0x24540f24a2d8c42 0x19b63368714922b 0x1c5616d82dd08a1) (w 0x1b26354874d0d91 0x1ad2517c4eb09a5 0x7fc3c54a318e9a 0x7641008a339006)) (q (w 0x28ce45f8a32946b 0x213a51bc5350bd5 0x14d42b54a3984f6 0x28f63a387049477) (w 0x213a51fc47905e1 0x29062d085a30bae 0x15e235ec8ef0d79 0xbc2477c5750346))) (q (q (w 0x6d44124a438846 0x291e2dc85d6948b 0x172a524c477147d 0x12d44244a4b881a) (w 0x16842eb4a4d908e 0x175c0d385da949f 0x294e350851894a3 0x17aa3d0c7a10025)) (q (w 0x1aa2311c6230ea2 0x24fe1718005127e 0x34c0678031005e 0x12fa52ac0f301ea) (w 0x281a52bc5590aae 0x121252cc225045a 0xe7c1784a5b8566 0x297e11e826c94bb)))) (q (q (q (w 0x2986257835d0955 0x298e17582ef085a 0x299625689050955 0x5ca533c23d0561) (w 0xc8c255496792ce 0xc942574a69895a 0x29b601f82f094d7 0x29be2fc860710a1)) (q (w 0x1252538c31f0611 0x1bdc3964a73872e 0x29d61f485968e5b 0x1dda53bc3c10896) (w 0x26b253cc7ef00f2 0x75c4b349ad8aaa 0x17ac13f83db06aa 0xb0409b81390bd2))) (q (q (w 0x75e34d86450ea2 0xd5622883590895 0x191606382ab025d 0x192a53dc23d0b3d) (w 0x25640a64a7d8eaa 0x5941cd84ac94ff 0x17bc47985ca9503 0x1242541c5a311e7)) (q (w 0x26cc3af4a8591ea 0x24fa543c5ef0876 0x75a544c32d0666 0x139a0ebc601021e) (w 0xa9a545c325063a 0x434546c14b12b2 0x111c02d8344951f 0x26040a7405b8896))))))) (q (q (q (q (q (q (w 0x17ec1604a9184b2 0x180434f82c09527 0x12ac0ad83a88d3f 0x2a5617782ed094e) (w 0x1b7254bc3630a95 0x149c15846238c46 0x2a6e10e85769533 0x15ea54ec5350a29)) (q (w 0x2a862f88a9f89f6 0xfdc4cbc9970929 0x29f653e86de9547 0x24fa532c5f114c9) (w 0x1362552c3b9075a 0x1d8c2f7417f82fe 0x1c1c554c72b154f 0x2aae55283f88e0f))) (q (q (w 0x2ab6212841f05e1 0x7dc557c4eb0af5 0x2ac614182c50b9a 0x2972521c41d1485) (w 0x43c21f4a5d8732 0x2a5c2ba4ab38662 0x1c6439586e2956b 0x23a647484948e33)) (q (w 0x25e255bc10d0295 0x10fa55cc14b080e 0x288c0fa4abb88b2 0x17bc4f4814c9447) (w 0x1cda55ec08b13d3 0x2afe37285870dee 0x1592396c72d0de9 0x124a560c4ef0722)))) (q (q (q (w 0x15ec2a64ac3870e 0xc7427085f1032e 0x17c429583090642 0x6742744ac5897a) (w 0x17c4564c4df158f 0x14c419f8ac5097a 0xcfe25e85f10fee 0xcfc2cf81c70485)) (q (w 0x166a19fc00d097a 0x247412c4ac58446 0x12544d88370923b 0x2b3655486c29597) (w 0x16845624acf86ee 0x1d0c34585cb04b2 0x1b4436c875d0dee 0x1ffc17f840d07ee))) (q (q (w 0x1fbc3cb827b067e 0x2b4648d814a958b 0x1dd4569c07b13d5 0xe2c2bd880295ab) (w 0x6844e085f106f2 0xec3ba807b0352 0x52c4c0825895af 0x1edc2cd810f0446)) (q (w 0x3f413780d907da 0x58456a49818206 0x3a420f8ad71302 0x2b143f7800d0912) (w 0xcfc3ff82ff0ff2 0x2b1614c87f29303 0x176456bc26f04b1 0x1a2c38484d309d6))))) (q (q (q (q (w 0x1a2e1fb86d90dee 0xfec17f82230fde 0x165c2cd84b314a2 0x202256cc7ff0b6a) (w 0x238c2484adb8bea 0xbfc4fa83f70daa 0x121c22787fb08a6 0x2b644038adb1302)) (q (w 0x53a471c33f0ffe 0x1fc24c0c3f512ee 0x17e44044ad98562 0x2b7e474814a95bb) (w 0x1a2a570c3870ac9 0x166c1118a5107f6 0x1a2e3f787ff0b6a 0x41c4bcc9790295))) (q (q (w 0x10fa572c9f515c7 0x2a945448371069e 0x21c20483b915cf 0x1b940a883f707f2) (w 0x1bdc32886c50db2 0x1fec24387f91232 0xbfc345880715ca 0xf343fe87d50fea)) (q (w 0x14c425981070082 0x1ffc2f888e300b2 0xbfc3454ae5867e 0x12cc5728adb100e) (w 0x1ffc47180590a62 0x299a19fc5f1067e 0x13fc270468b838e 0x12f42a6818b11c7)))) (q (q (q (w 0x1252572c5f105de 0x86c1674ae98702 0x2a1422c880895d7 0xf94227848895db) (w 0xbbc2da8a511486 0x10c42444aef8fee 0x2a12579c48b15e3 0x2bd63fc844f08a6)) (q (w 0x52a57bc9f515e6 0x46c3b386a70ca6 0x121c3fc8af98bde 0x2bbc3f88af70ff6) (w 0x1e5a577c33f0d16 0x290c21087fb1572 0xbbc3fb85b514a2 0x2b943ff82ff020e))) (q (q (w 0x27d417f8ae295ef 0x9a40b180e295c7 0x153410e828b059e 0xbbc4a9823d0572) (w 0x2bf657c87f095f7 0x1fec24387f915f6 0x1ffc00687f715c6 0xcfc5778af715ca)) (q (w 0x2b8e56e87fa867f 0x201c2da8a511486 0x1fdc19f8ae595b6 0x1d7c2f7433f85de) (w 0x1d4c57bc75515df 0x2b6c57fc5e715f7 0x16842da88071012 0x14cc19f851d0b2e)))))) (q (q (q (q (q (w 0x17bc4f386d8867f 0xbfc580c3f713cf 0x1ffc582c3fb1607 0x16d42cb84bd14a2) (w 0x167c28f82b0960f 0x2bb457a4b09925e 0x10245734aed93ea 0xfdc1fc8081010e)) (q (w 0x1b7c36a86c302a2 0x1d543a3872b0ca6 0x1d7c3b087630d4e 0x1fe42f7811b0ece) (w 0xbfc57687fb090e 0x1f543fa8b090fe2 0x4c05a83cd0ffa 0x2b9e3ff88070fee))) (q (q (w 0x2a12576c6f10921 0x25443db8af588da 0x1fdc4fa8af30ff2 0x179422f8aa492a3) (w 0x1d4404080870812 0x1d740a883f707f2 0x1bdc3ad86510db2 0x121c3fc89190bde)) (q (w 0x202417f89510ff6 0x41c063859b0b42 0x1f543fa87ff15ce 0xcfc00985330ffa) (w 0x194658388070fee 0x167c298892f0391 0x1fdc57249518be2 0x12f43288ae585de)))) (q (q (q (w 0x19463fb833f12a2 0x17bc3b089f51355 0x1fec3ff895185fe 0x201c56d8343090e) (w 0x1fdc28e85970b6a 0xcfe19f82ef0ca2 0x147419f83091591 0xcfe2f887f70ca2)) (q (w 0x1fe422781071571 0x1e5c17f87fb15e2 0x2944521842107ca 0x1ffc17787f70b6a) (w 0x2b9e148826a8ca3 0x1d543af4af18312 0x2bec2f24b078ea6 0x1ace35982e29613))) (q (q (w 0x1d4e3a9875515d9 0x1b2576c0e115e1 0xdc05584b10902 0x1bc03d877502c2) (w 0x2a241b8837706f2 0x102420683b90f2e 0x1b641fb83f907f6 0x1fe448c86f70d8a)) (q (w 0xbfc4a887fb090e 0x1f543fa8651100e 0x1c1e682ef0ffa 0x19463ff833f002a) (w 0x1b1617787f70685 0x1b1424389510ff5 0x194428e85970b6a 0x194619f80070ffe))))) (q (q (q (q (w 0x6362a6818d11c5 0x632362c02b09c1 0x19420c6c2ef097a 0x17c419f818d15ca) (w 0xcfe38384d2831b 0x1c1e401865189da 0x124a34ec69d0bd5 0x141c2ec48e386f2)) (q (w 0x1fec20e8a5095cb 0x159433d84d295e3 0x2c2e27683870cf7 0x17aa586c6f70db1) (w 0x24ba583c5ef160e 0x118c3db4b0f838e 0xbbc2a7854c9623 0xea20c6c18d0be6))) (q (q (w 0x129c2558b1382c2 0x5842574b158a9e 0x90c00681c8962f 0x2c6e03d89c09633) (w 0x2472346c6a70d19 0x16d45284b1d84f6 0x1594396848e963f 0x2c8613782ce8e5b)) (q (w 0x52a591c2af0391 0x2c9636a87470c9a 0x29443018a430ff5 0x2bc2593c7f71006) (w 0xa41354af18bf2 0xa4c2ee4b298056 0x1ca655487289657 0x2c142534aa98aca)))) (q (q (q (w 0x2cbe48088e4965b 0x17940a5843507f1 0x1d1c3a886530daa 0x1d9c3b0875d0d4e) (w 0x1684598c5ef0eb6 0x2c0259ac5971667 0x201a59bca5107f6 0x12cc2c88b370ca2)) (q (w 0x1ffc40185f7166a 0x1944599859a8ca3 0x200c2fb853305fe 0xbc42a487ff1012) (w 0x2c8a328c7f7031a 0x167c2988b2380b2 0x1d8451e84d29667 0x19ea59ac5ef09d6))) (q (q (w 0x1e5c14e85dd09d6 0x201c58083fb080e 0xe1c59984b31616 0x17c424387fb05fe) (w 0x19443fc8447089e 0x17dc1b1835b0a66 0x15243ff88091006 0x19463fb818d05e2)) (q (w 0xac0c58b0f1631 0x16ec28184df09c2 0x15542cb859f0a62 0xbc41ad8651097a) (w 0x29420c6c7f7031a 0xbfc1f9465187c6 0xe1c4cb83f28cf7 0x1d942fb85ee932f)))))))) (q (q (q (q (q (q (q (w 0xbc452186508ecb 0x2c3e48085cc8ca3 0xfca58cc1610f2d 0xbfc206810f164a) (w 0x2c5454a87970f6e 0x17ca592c7f705e2 0x13b42694b338a9e 0x2ce60b08774966f)) (q (w 0xfe259dc19f04d5 0x2cfe1d58b3d93ce 0x2d063ff82ff031a 0x2d045a1c5f71011) (w 0x25d41fa4b459006 0x279e4f383f2968f 0x2d261d582ff1679 0x2d2e56d8a51100d))) (q (q (w 0xbc41ef83e31682 0x6343fb8b450a92 0x2d160cc85dc9683 0x13825a6c50309c2) (w 0x2c8c2264b4f8316 0xbc41ad83630a62 0x2c8e2aa84bd0782 0x2d045a8c5550be5)) (q (w 0x1ab635682e296a7 0xc245aac50309bd 0x2d5e2aa84bd0012 0x2d5c1e382ef0a99) (w 0x1fdc0c68b410862 0x265c1798b5496af 0x2d042aa84bd0756 0xfec5a64997831a)))) (q (q (q (w 0x1fe424387fb132e 0x155425e8b5316ae 0xc224cbc8031682 0x2d4e26f84e10056) (w 0x46c1534b5589d6 0xe1c275856496af 0x1b443ae872716a6 0x14cc3fb89f507e6)) (q (w 0xbcc401818d0756 0x12f42aa89971592 0x2bdc3494b599682 0x90a57bc2a70d27) (w 0xd0c2cc85310552 0x9ac1e382ef07c6 0x69c00380090052 0x10c45a98309033a))) (q (q (w 0x1554564818d0fee 0x16625adcb41097a 0xf042438b230b76 0x2d643fd8b5b0ff2) (w 0x12f40c687f7132e 0x13ec2eb49979682 0x12f427f8b529647 0x2d043fb89970aaa)) (q (w 0x2d661f185d6932f 0x152427d8a4305e2 0x17dc2fc88030ff6 0x265c56d88071012) (w 0x6360c687f71682 0x123a4cbc28f04d5 0x1bbc2494b4191ea 0x2d6e2f7875b0eba))))) (q (q (q (q (w 0xfec5424b5d88b2 0x13640be8aaa96bf 0x1ac437686fd0976 0x100c1fe833305c6) (w 0x1c14361848f1182 0x1d1c39586ef0daa 0x1d6c3b087630eba 0x1fd42f7838705fe)) (q (w 0xd1c28687fd0faa 0x1ffc40187f705e2 0x2d6a555c4590fde 0x111c2298b61870e) (w 0xbc455587f90676 0x17a2555c8030fee 0xfec5288b638b42 0x1d443ff82ff1602))) (q (q (w 0x1eda5b2c75b0eba 0x114c231836700d2 0xde41c5877516ca 0x10e40a54b679006) (w 0x194c17f837107f2 0x1d1c36a87670d4e 0x1d8c39586c30ec2 0x1eda5b4c7ff0bde)) (q (w 0x114c2318a6502b6 0xe2c5b28b670eea 0x1fdc17885ef16d2 0x1fec2f98a659006) (w 0x200c5a1857f1556 0x11e42234b67831a 0x2dae3fc8b698676 0x15fc55587fb16ce)))) (q (q (q (w 0x200c5a187f705e2 0x6426c4aab9012 0x1bf433084bb02fe 0xff417186b10dda) (w 0x1b0c24783750806 0x1d1c39586ef0e0a 0x1d6c3b087630eba 0xbfc3fe87d50fea)) (q (w 0x1b441fb417f870e 0xbfc24786ef0eba 0x5fc2f746d1870e 0xd1c286857f02ff) (w 0x9543ff88031686 0x114c0bf4b6788b2 0x2d9c3fc833b088e 0xbc41a3850d0afe))) (q (q (w 0x1ffc4018b430fee 0x17ba0bfcaab04aa 0x2aae4018b4316ca 0x12b45b2c15b0ee9) (w 0x1dd25b3c3790716 0x129c1cd8b6d80f6 0xdc421983f307f6 0x118c3db8b6706ea)) (q (w 0x1b543618aab08a6 0x1d843b187470e56 0xbfc4018b430bde 0x36c0a344338ffe) (w 0x1fec21982f09557 0x1fec5b587f702fe 0x20243fb82f102fe 0x10ce25984d282ff)))))) (q (q (q (q (q (w 0xcac54485290632 0x2d9e1ba8371010e 0x12ec269855f1661 0xb8c35886ed0dfa) (w 0xee41d68b670706 0x1b5438286c307f2 0x29443a3872b0b42 0x17bc1fd87610ec6)) (q (w 0x157e17f850d1602 0x12c236ac3fb07ed 0x2cc61bc838b16ca 0x1ff43ea87f50abd) (w 0x1fdc17883470afe 0x1ffc0c688031686 0xce22afc17f0be2 0x23041ba86b5008e))) (q (q (w 0x1cac35486c30e9a 0x100c1fe876305c6 0x1fd41c38b010bde 0x200c5a1850d0ffa) (w 0x121c3fd87ff05fe 0xbc41a3855f0ff2 0x5fe404817f0fee 0xbdc2afc6b105c5)) (q (w 0x12cc32e84d30dda 0x16ac2d6859702e6 0x1d2438488e50b42 0x123c2a086f50dee) (w 0xe1c27685fd0e5a 0x1ad614187968d53 0x134c2d084b30b2d 0x1d1c3a1870511ca)))) (q (q (q (w 0x17f43ad87610eba 0x16ec2cb46f589da 0x17f437a85ee8e93 0x1d8617f833e8deb) (w 0x171a5b2c2830581 0x7542a249019202 0x1d163a285c68a8b 0x1bb437e84bb067d)) (q (w 0x10241ff82e30d62 0x1f543fa82ff0dea 0xd1c286857f0ffa 0x200c40384ed0bfa) (w 0x1fdc178817f0ffe 0xcfe27c84d282ff 0x15d2358c39911dd 0x194c0a746f58a0e))) (q (q (w 0x17e454246538d4e 0x153c37a4b6788b2 0x20242fc8b5d06f2 0x2dae3fd818d02fe) (w 0x6345b583990de9 0x5fc2a787f705e2 0x201c2ff8b5c96d7 0xde452e87fb1012)) (q (w 0x1fdc0c68b6b11de 0x15d25b5c17f0a9e 0x193c0a64b6f966a 0xdd45b8c6c30e56) (w 0x1dd40838b7380f6 0xde41ae839d089e 0x1fec17f85f916de 0x12cc40485f3090e))))) (q (q (q (q (w 0x2dbe2a7833b0a52 0x1b261df86c905c5 0x5fc5b58b6f0ff1 0x1ffc0c687f705e2) (w 0x1b4622c86d082ff 0x2c9c52883fb1012 0xbbc3ff854f1006 0xb0c3f94b278b6a)) (q (w 0x2dbe21085da96d7 0x17ca372c6f70dc9 0x2942593c7fb164e 0xbbc3fb8b271486) (w 0x111a593c17f0b6a 0x148e2918a5107ca 0x17ca5bac12d08a1 0x165c59387f90a46))) (q (q (w 0x2bcc291c17f0b6a 0x175c275876095e7 0x1fdc57987fb1486 0x16d42cb84b305de) (w 0x2bc23b0c7ff02fe 0x2a8a578c8090b6a 0x200c528838707f6 0x28ba579c7ff05fe)) (q (w 0xde437b85750e12 0xfec1fb8aa30db2 0x1b6459a85d68db3 0x121c3fd82ff15e6) (w 0x17c457887610ff2 0x16d42cb84b30a46 0x148e0bf87ff031a 0x200a36ccb2f1005)))) (q (q (q (w 0x148c4fa86d11666 0x1ffa368c8090ffe 0x1b643ff47618e0e 0x230435e88e48db3) (w 0x23bc1bc8aca8d7b 0xbfc35e88030a9e 0x1fe4223832b13ea 0x148c403818d0da2)) (q (w 0x5fc1f485a10ffe 0x10344bf85c68da3 0x200c3cb82ff09da 0x24a24bfc54f162a) (w 0x1e5c3ae81630e4e 0x1b642f7840d0eb6 0x1a7a3adc8030ffe 0x1e5c3f9840d0506))) (q (q (w 0xbbc1d4816102ca 0x17ca578c4ab094e 0xbbc36887fb12fe 0x16843ff8523100e) (w 0x1b460bf83e907ce 0x1c1a396c53f0e59 0x201c383c7ff05fe 0x148c2a785970966)) (q (w 0xd0a368c5f30da2 0x25fe295852900ba 0x1cb2349c6930549 0x1aa627686a9070e) (w 0x1aa458585e31199 0x2ce425446a985fe 0x1c12254c3790716 0x1ec1ba47059396))))))) (q (q (q (q (q (q (w 0x1cac1bc87750d86 0x1d843b188ef074a 0x201c56d86c38bde 0x1aa4404472d8be2) (w 0x1ff43ea87f51006 0x1ffc2cb84b315b6 0x125447887008ec3 0x1ffc2bb84eb09a6)) (q (w 0xde41d38701843e 0x1fec4fa876111de 0x1ffc17782ff0e5a 0x12cc2f8880715b6) (w 0x201c56d86d10b2e 0x1cb60c6817f0a46 0x1b0a3b0c07b1289 0x121c4bf82ff0966))) (q (q (w 0x17c43ff88070fee 0x12cc19585288d87 0x1aa617f86a90d7a 0x17c4294832b1595) (w 0x1af425987008d7b 0x200c4778379074e 0x1f543fa82ff0d52 0x27d42f887ff0ffa)) (q (w 0x168440486c30ff6 0x201c56d86d10e5a 0x148c0c6817f05de 0x200c1c38b5c82ff) (w 0x1aa617f83708a47 0x72235ec2ff1181 0x121c2f946c38552 0x14a402e86c28da3)))) (q (q (q (w 0x26b425e859f0aaa 0x15d20bfc18d02fe 0x12cc383470189f6 0x153c40188090bee) (w 0x1b7c087843c8e5b 0x1b7e2f7875f0eaa 0x1d7e1fd82ff13cd 0x17dc396880714a2)) (q (w 0x5fc1d5858f1012 0x1cb62a788030ffe 0xf843288b25100d 0xeac3fb82ef07be) (w 0x1ffc2a785f102fe 0x63453285ba8ec7 0x1cb42cc87630a9e 0x1fdc3b183c70196))) (q (q (w 0x1cb640487f902fe 0x1b743ae87510bd1 0x1edc08786dd887a 0x1ec0a6475d9012) (w 0x233617983748ec7 0x23c6134802704cd 0xde43ff82ff0ec1 0x11e4253839b0eea)) (q (w 0x1d841fd89e68ec3 0x1cb41e082f105fe 0x1ffc0bf83ab0fee 0x153c4018b430be2) (w 0x1d8614785da8e5b 0x272e3ff8b4902fd 0xf1a260c2df0981 0xb6418543c785ba))))) (q (q (q (q (w 0xc1e16c83068617 0xd0a184c2d90611 0xb741e4434385b6 0xf2e16e83ca8793) (w 0x24121a2c2db0689 0xaec519490585b6 0x28ce16c8a7093cf 0x23920dec16d0379)) (q (w 0x131c27a48e58bfa 0x16c626585b089eb 0xce2532c6070929 0x5b40df433985a6) (w 0x13de26384f6837f 0x16ca27cc4c709f1 0x132c2d745b38996 0x8e60b782388b5f))) (q (q (w 0x151a11ac16f0469 0x13242a145478992 0xefe16a83be8a87 0x6020ddc16d0375) (w 0x5c425c418182d6 0x12de0b884b68973 0x29ca25dc1710975 0x5bc11b4a718c06)) (q (w 0xa1e3f58286846f 0x2822539c4811529 0xb4c5444a0982da 0x2a5616a8aa49513) (w 0x12552c5fb11a5 0x185c00246158c2a 0x183e30780048c2f 0x12308c6110009)))) (q (q (q (w 0x189400e40058c26 0x76313801c8c27 0x5ca027c62d009d 0x195c0b946258caa) (w 0x18b632c81728c4f 0x5ca32ac65b02e5 0x1aac17141738cba 0xb8e35782e28caf)) (q (w 0x17ba1eec6cf07b9 0x1da430445ef8ece 0x196e3b586088cb3 0x191a304c76d0c11) (w 0x1d5402746478eaa 0x18ee3a3863a809f 0x18ca309c7470c25 0x1bdc31e46338e56))) (q (q (w 0x18d635386348c7b 0x7231fc6a70c7d 0x1d3437d401d8d4e 0x198e3a686628cbb) (w 0x189a307c74f0c1d 0x1d3c32b46278e9e 0x18463a086108caf 0x1ab2316c7410c59)) (q (w 0x1c9400246a78e82 0x19563928654800b 0x1ae2171c72505c5 0x1bb430a46ab8dda) (w 0x157e376855e8c2b 0x190a315c6990c55 0x1a6433446438d32 0x1a0634c86808cd3)))))) (q (q (q (q (q (w 0x12e230bc6990c2d 0xb5c25b44b985ae 0x12ee16b84ba896f 0x12da25cc4c50971) (w 0x131425d44b7898a 0x1a6616f84be8977 0x4a356c2df0025 0x216c00946af8fba)) (q (w 0x1b3e42e80128d73 0x4a376c8690025 0x1f0400946f790ca 0x1c9643680128df7) (w 0x4a395c8610025 0x17ec15f47418efe 0x1d1e2fe8928857f 0x2d723a6c05913e5))) (q (q (w 0x2714269474f8bf2 0xbfc25983f90eab 0x201c2eb84eb12fe 0xeac39689cb0bea) (w 0x20243ff83c107be 0x6340bf82f107c6 0xffc2af47678fee 0x1dae1f987698812)) (q (w 0x272c5a186b11005 0x1ac63968767031a 0x1ac2396c0cb078d 0xc24563476796a2) (w 0xd0c17783c70012 0x1743b3848716a6 0x12f44d685550a52 0x1fdc0c6817f0d62)))) (q (q (q (w 0x1aa619886a88d63 0x1fe43b3caa71286 0x17d43ff83791002 0xfa42538809100e) (w 0x12fc2cb83e70b6a 0x20023b6c6b10fee 0x24a63ff86b10ece 0x24a456d8651100d)) (q (w 0xf841ef84a706f2 0x1fe43fb82f10eda 0x24a64d986be8edb 0x165a4d6c3790d51) (w 0x271635887f7097e 0x1db41e0847700b5 0x1db635887f705e2 0x272e08d83310881))) (q (q (w 0x12fc396c72d0b31 0x1db417786b10fee 0xa0c54949c5938a 0x246437289ca93e7) (w 0x2b2e4d98aee958f 0x1d22543c331150d 0x1db43fb84bf05de 0xe642ad4af38d62)) (q (w 0x2c5627889669617 0x114c592cafb0bd1 0x271440485a1164f 0x129c1bc8766966b) (w 0x20043fc87ff166a 0x14f428a4b358d62 0x157c54a8173066e 0x9cc0be84d105f2))))) (q (q (q (q (w 0x247412e83f7075a 0x1a3411e87ef07ea 0x17bc3f88a29161a 0x1e5c57c8aef1232) (w 0x88c59a83fb084e 0x1f543fa87fd0b3e 0xd1c3ff87f7097e 0x1ac440087f90eda)) (q (w 0x17a2579caf31012 0x72c1584b3588a6 0x2d2600680c91673 0x17ca5bbc8ed0d35) (w 0xb0a585c4a71616 0x1ca42b54b798d4a 0x187630e856a96f7 0xbbc5becb49078d))) (q (q (w 0x1ac44e28af30b26 0xeac56349c58eda 0x20043fc89c50fe2 0x201a4e2caf30d62) (w 0x29f40a54ac795b6 0x114c579c10f1566 0x15f25bfc4830f6e 0x1ec4e44b81843a)) (q (w 0x129c3ba83fb1707 0x200417f8b7f1502 0x1db41cc86b10ffe 0x17dc2fd88030fe6) (w 0x29f40a64b7f9012 0x19fe30a867e970b 0x27163fc8b7f1389 0x31c155813d025d)))) (q (q (q (w 0x187c0a540c78b3e 0xd5c06384ac825f 0x12fc1aa8447067a 0xfd2063c4790fee) (w 0x2c2a09ec5cb12fa 0x31c1d5875f08f2 0x1db44e286b10ffe 0x129c0b1842c818f)) (q (w 0x1fcc4018399095a 0xbbc40386010bfa 0x31c3b689c508f2 0xe645a188028b97) (w 0x200c5c087f28ebf 0xd6c4048b430bf6 0x2c2e2cb84470b9e 0x1dd45bfc07b029d))) (q (q (w 0x20242fd87f31502 0xeac33d86db121a 0x1d7c25383fb1616 0x12fc3ff80c70b96) (w 0x271423c86b10fee 0xcf40e540c78eda 0x20022e5c44d0562 0x43c0a5476d935a)) (q (w 0x27161f08a74935b 0x29d62cc83e30b3d 0x1fcc4f9c9f30f2d 0x201c3ba816502c2) (w 0xde403d84b11012 0x1aa41bb83e70b6a 0xeac34d89430b2e 0x271459e88ed154e))))))))) (q (q (q (q (q (q (q (q (w 0x1eda585c2ff0662 0x1fe422984831566 0xc541fb4b87890e 0xddc0408087152a) (w 0x24644a18b0d0d52 0xbc41a38b3d154e 0x12fc3ea87fd1616 0x1ffc17f83310fee)) (q (w 0x200406384870ff2 0x16d45634b0b8d62 0x165c1ef8b4a9713 0x1fdc25f82f11712) (w 0x2db25a5cb0b0d62 0x1fcc5c4c3770442 0x200c2fd89430af2 0x2e1c5a188090dc6))) (q (q (w 0x1fe419885f106c6 0xbfc3588801090e 0x2d2c3af87ff018e 0x16f43a44b8b9616) (w 0x2dc41bb4b8d85de 0x1edc03d810f171f 0x2e460b2815d0eea 0x1b5c2bd89431711)) (q (w 0x2e4425886d50b9e 0x17dc2fd88030fe6 0x165c5c688071012 0xcc42f887f7097e) (w 0x1ac440084870ff2 0x1d7c3ff80c705fe 0x2c2e5c58b0b1696 0xfe44dac9b50881)))) (q (q (q (w 0x32c5a487f10236 0xbbc58583ab078e 0x1fe419882ff1696 0x20043ff80c7090e) (w 0x1b9455940c78d62 0x15442f94b0b9232 0x2a745c4c8031697 0x20241988aa70d42)) (q (w 0x20045c5c7f90966 0x6ea5c6c477138a 0x2d2c578411d823a 0xf9c2da8807018e) (w 0x16c5c54af18b42 0x1fdc1788b8d1002 0x15d25c5c6b1018e 0x1a845534b918a96))) (q (q (w 0x2e4e4008803153a 0x2e2c2cb8b8d15e1 0x1ac43fb82f1018e 0x199c08e860a95e3) (w 0x74c1a9855f1346 0x1104022830105ea 0xdc428a851b0876 0x250c35086e506e6)) (q (w 0x1fd43fe8aa71232 0x185208ec3310faa 0xc040218b8b822a 0xdcc1b884410dfa) (w 0x4744a186e50972 0x1f543fa8aa71232 0x1334400857f0662 0x2e342538379079a))))) (q (q (q (q (w 0xeac1e083df0ff2 0x31c3fb82f115e2 0x1440a34af18d62 0x2e3645f856a80a3) (w 0x2b225cac8bf0585 0x252c259837105e6 0x2c8a5cbc9191726 0xbd449f4b998b6a)) (q (w 0x2db41b94b9b8602 0x2a725b6c379074a 0x1edc2598ab30e32 0xcc42298481138a) (w 0x1edc2318af28e33 0x200c38c8b971662 0x17c43fb82f1018e 0x2bc424387f90662))) (q (q (w 0x1eda38cc6b11002 0x2bce22984811616 0x2ac25cbc4631565 0x1fcc3cb8b9d881a) (w 0x2e5c3db815d02ae 0x1a6c3a18b6d0962 0x246447689b31296 0x2e644038af315de)) (q (w 0x1fdc17880c70e32 0x121c3fc83310be2 0x2024358880115e2 0x2bce08d82a48e33) (w 0x255c3f7823d0fe2 0x201c1118aef163a 0x290c1f3859b0f2e 0x1fe438c83df083e)))) (q (q (q (w 0x1fdc1788af1090e 0x14d43118ab28e33 0x2e2424187b708a6 0x1edc0ae88bc8c47) (w 0x26cc3938b970ad6 0x1ec1b986bf135e 0xe643ba88030a6a 0x188c25383790736)) (q (w 0x1c64063833114c2 0xb0a311c6b11002 0x2cc43db469d8d3a 0x2b2e5658b86917b) (w 0x2d52578c4631615 0x2a742b28b0b8966 0x1afc4d78a290e4e 0x56c2584b558a6a))) (q (q (w 0xdcc03d87750736 0x2bc43db8b3116aa 0x1c6406387f71596 0x200431183310be2) (w 0x2b2c4004b558d62 0x2e1e0ad8ad49597 0x2b2c2588af10f6e 0x188c5aa88030732)) (q (w 0x188e35888010e32 0x12b2565c19504d5 0x120c1cd8b5582b6 0x187630e82c2973f) (w 0x24825d0cb770589 0x2e2c37e49218756 0x12e404080870296 0x24645c989eb0c3e)))))) (q (q (q (q (q (w 0x200419887d50fea 0x1ac406384cd0afe 0x29fe53f82a69717 0x31a5d1c6170d99) (w 0x166a5d2cb8b1696 0xa9422082230756 0x2e9e3f885bb0236 0x2bbc4ab89b30566)) (q (w 0x1ec329871a9753 0x14cc25987750a2a 0x2a842ba8b530442 0xcc43fb8ba909f6) (w 0xe641778af10f6e 0x2e2c2a88ba50e32 0x2bc63588801018e 0x13ac5d4c17509cd))) (q (q (w 0x2c042e6825b05e6 0x2a5250bc7ef142e 0xfdc043808105ea 0x166a5d5c14f07ea) (w 0x10c411e8b7d0b76 0x1d0c30d8a17174e 0x23b44b489571366 0x1c6a50bc80715de)) (q (w 0x14cc259851516f2 0x2a842ba8b5303ee 0x2bc43f98a1709f6 0x15441cc8ba50662) (w 0x1fdc31183fb1716 0x200438c82ef018e 0x279c46946238d62 0x188e3118808942f)))) (q (q (q (w 0x23ca578cb7106e5 0xe2c5784b7184f6 0x6cc4b34af180f6 0x5744d687b696fb) (w 0x2e9629a8b069717 0x2ad25d3c8011006 0x7dc34e4ab589f6 0x13ec2ba857b0a66)) (q (w 0x19342068b468d3b 0x2ebe5148514975b 0xfd25d8c24b046d 0x2ed648c8bb3961a) (w 0x2dea5dbc07b0d45 0xeac1fa4b7b8a6a 0x2eee2a885749773 0x99a5dec3fb07e9))) (q (q (w 0x41c5684bbf832e 0x121c5408ad49783 0x14d430e4bc388f2 0xe6c1cc880313ce) (w 0x1876404880106f2 0xfd408383ab0895 0x246430f8b0d0296 0x129c1fd8487178b)) (q (w 0x1fcc30e848708f2 0x1ac431187f91786 0x10745cc461d8e32 0x17d440188070c47) (w 0x1fdc17888090bee 0x201a38cc0c70c3a 0x200c2fa8551156a 0x31c3588b431012))))) (q (q (q (q (w 0x2e6630e87190ebe 0x2e245e1cb430c39 0x2b6c30e4b89818e 0x12c41fd8baa95b7) (w 0x1fcc48689751716 0x14542fd871b0e2e 0x2d4c29984b31012 0x2f0c40184fb0aea)) (q (w 0x1fe41988adb100e 0x1fdc5c485f1090e 0x1ac440087d50ffa 0x1c643af8347018e) (w 0x2c9a30ecb990c3a 0x14cc4bf46b18b46 0x161c39a86c08e33 0x10fc1de8a888e37))) (q (q (w 0x153c3b6475f887a 0x17923b6c7ff0be6 0x1a941604adb8a66 0x2e664bf88009713) (w 0x161c2f284b30e31 0x1b844aa87350ea2 0xedc36f46e1887a 0xcc45d786be8dbf)) (q (w 0x200425a85350d52 0x1c663fc87f712fe 0x1b7a4aac10f15a1 0x1fe424087b708a6) (w 0x20143fb82f108ee 0x1b9438446df8c3a 0xcc417f84d30876 0x2f0e5bb82c0975f)))) (q (q (q (w 0x43c0a58a7d0879 0x2f262998578978f 0x1b72590c1f71641 0x233c16041118222) (w 0x2f2e2d18b24919f 0xb125e6c61d100a 0x103414183f51336 0x55c45f87f30f2e)) (q (w 0x25fa4cdc15b02ba 0x2f3e3fb84c10a9a 0x2b2437e82f30ed5 0x2c342c384b3096e) (w 0x133457789190e66 0x266c25585f1179e 0x2f34231845f0f6e 0x1fd43fe88090b46))) (q (q (w 0x200c21888070dbe 0x187440283b70a1a 0x2f364bb81488ed7 0x266c5e7c9550f6d) (w 0x23b4141890697a3 0x17a25e9c7f30f2e 0x253e2d18463129e 0x161c2598a1d12fd)) (q (w 0x287640484310fee 0x1d640b086a513e5 0x118c4a785e9117e 0x1ffa4a7c5a30fe6) (w 0x12d417989f39592 0xde41db811d167a 0xf3425584b10be2 0x200440286df05e2))))))) (q (q (q (q (q (q (w 0x1dac3fb861d0986 0x1dac1db8bd08ed7 0x200c30e8805100e 0xedc5d68b8a8ed7) (w 0x4a5d6c1630f2e 0xa0c5414bd18046 0x2ed61fd8bb497ab 0x18744028bd7876e)) (q (w 0x4f23b5c76b17b3 0x1c643ff413d84f6 0x2f6e17a8a888e33 0x143c5cc4bdd8602) (w 0x161c5b685330966 0x1d44399894b0bce 0x1fdc4768aef1232 0x20141db84310b46))) (q (q (w 0x157c388450f8c3a 0x2f7e20689809733 0x12ac25885f10a1d 0x2024403876b0dbe) (w 0x1dae39985868a1f 0x2c2e2c38b0b0b8d 0x2f3a287cbd90a1d 0x10343cb8bd982ae)) (q (w 0xfd45c486da97c3 0x2f643cb828317c7 0xedc5d687f317c2 0x150c2af872097b3) (w 0x2f865a587fe8e43 0x2f9630e8bd91009 0xfcc28a86a10dad 0xedc19882ff096a)))) (q (q (q (w 0x201c5f2850e97cf 0xbfc03d89a08a1f 0x103458987969343 0x112c1d58be29627) (w 0x1e5c1418ad1020e 0xea40b281610fe6 0x121c25584a71626 0xbfc4f94b138dbe)) (q (w 0x2c4c40349f385e6 0x1d8a589c50f0ff2 0x2f960838be39236 0x2f7e3cb807b17bd) (w 0x252c5b64be982c6 0x11341958b6d9232 0x129c1d2877517ca 0x1fe458984870dbe))) (q (q (w 0x2d4436c4b138a1e 0x121c40486d98b46 0x2f9624387f700b6 0x153c3684beb87f6) (w 0x2fb624387f700b6 0x192446d869b1561 0x2fb45f54bef8c9a 0x143c3fc8b1307be)) (q (w 0x201c36f87f705e2 0x1eda287c61d100a 0x4343b1494f929e 0x5743ba87b71627) (w 0x2c4c2394bf182ca 0x186433b86eb0416 0x9fc29a853b0c4e 0xb042f485e703aa))))) (q (q (q (q (w 0x24345f887f30586 0x23b42f7869b0ea2 0x168c24587d50ffa 0x446231811088e7) (w 0x259a375c4b313e5 0x15b24f9c5410a7e 0x9bc2e082cf03ee 0x171c39387430b9a)) (q (w 0xa642ed4b138e86 0x1cd45f9c5870b42 0x27e44bf89690966 0x15cc1674bf58fee) (w 0x2fd65fa82990bba 0x2fd25fbc2ff1289 0x1fe41db84b10be2 0x12ac30e8805090e))) (q (q (w 0xbc4287841d0dbe 0x9bc1604bf58fee 0x1cd450e85a10bb6 0x23b44b4869b0ea2) (w 0x2fd45fcc7f3076e 0x201424387f90be2 0x107436f84ab0c3a 0x2fd63fb82f10a1e)) (q (w 0x20245fdc5350ac9 0xbcc3ff84df09d6 0x2cf425a87271006 0xcc408e88ed16da) (w 0xedc5fa88010986 0x17c424383790ff2 0x187440284ab0962 0x143c20e86df079a)))) (q (q (q (w 0xea208ec7f705e2 0x2db625385f30a9e 0x1db435f83b70ed5 0x1ffc2eb84b50b42) (w 0x17cc1d485510ade 0x107430e8805094e 0x2f3a35fc7f705e2 0x1b7c08e8b6d02b6)) (q (w 0x143c3fb82f1083a 0x9bc549476b8ff2 0x2fe23b6c5a10bb6 0x17c42f7890d1716) (w 0xbc4287841d0ed6 0x20143fc811d0fee 0x2e5c3db476b8c3a 0x1afc48c815b0dca))) (q (q (w 0x202408e850f0dbe 0xdf446546bf9002 0x13ec4d1815b1006 0x2d4c30587b709d6) (w 0x1ffc08c8115021e 0xbfc17a8b8b0882 0x1c9c48686e50602 0x23b42f78919167a)) (q (w 0xcc435f85f1076e 0x1ff43b588010986 0xbc41e687d50fea 0x1fe408e850f0fee) (w 0x112a08ec61d100a 0x1944486814b020e 0x143c08e84870bde 0x52a08ec7f70dbe)))))) (q (q (q (q (q (w 0x16842ed4651820e 0x1b7235fc5e904de 0x1edc404810f0b46 0xedc08e84530906) (w 0x10f236ec61d100a 0x202236fc10f08c6 0x1bac1ba476b8b46 0x246439a894b0b0e)) (q (w 0x1dd403d876b12d2 0x1b7425883790736 0x47453085f1076e 0x1b7630e8805100e) (w 0x56c0ab8bdf0ee9 0x168c231875c8dd7 0x2f64403475d8f6e 0x1fe436e861d100a))) (q (q (w 0x1dae55f843a8dbb 0x2004465c5350bcd 0x2bbc4cc86d9157f 0xfec25683991006) (w 0x201408e86b10b46 0x13ac48046d98c3a 0x24062d185490aea 0x236c17f8b0b0ffd)) (q (w 0xedc4b48b3d0e6a 0xfec3fb86d90be2 0x201c30e88050b46 0x1b6636e87f91012) (w 0x2d02585c087127d 0x13d42e34b41870e 0x2db616087f289eb 0x2f3e0fb822116d5)))) (q (q (q (w 0x2f66294832b0875 0x5fc25e85550756 0x1c8e30c872297bf 0x1792573c18b15cd) (w 0xedc2c34bf58a6a 0x2ff61db83f497f3 0x150a5ffc5a30bd1 0x2c345fe45438e3e)) (q (w 0x2d865b088029803 0x15da601c2eb12fd 0x1fca602c579064a 0x155446f4c07858a) (w 0x12f46018bde91bf 0x2f7e21887f70aaa 0x2022601c2210af5 0x302629983d30bca))) (q (q (w 0x1ffa605c4bd0e91 0xc041fb4c0d9606 0x304625e8528981f 0x7dc4694c138aaa) (w 0x173412885b0982b 0xd2c1b845b18b8e 0x13fc2bd4c17869e 0x1ffc3ba8551179e)) (q (w 0x2f3e1bc85ef0d4a 0x2e44605892111bd 0x154417582ed09fa 0x25441c48bce9243) (w 0x63427e88de92a3 0x27d44a88494979f 0x20024a8c9191282 0xbcc1b48bcf0a2a))))) (q (q (q (q (w 0x157c37e84b907ee 0x1ffc3fa87fd0702 0xfda5e7c8050a66 0xf040bf4c1985ea) (w 0x23da60dc7f705e2 0x307e4018c1d870e 0x11d635386e908e9 0x1ba64fa8951183d)) (q (w 0x14a24a8c6fd096d 0xb3a610c5490676 0x11c19c4c238442 0x532612c37506e2) (w 0xd4c2a24c2786d6 0x151627685650ada 0x30a61a9834b0a29 0x306a615c6190e25))) (q (q (w 0x1d4c2f44c2d8676 0x4b41a0844e985f 0x634175854c9863 0x1382619c5551822) (w 0x24fa61ac4e90642 0xd644bf4c378102 0xac261cc4bd1822 0x3241e44c3b848e)) (q (w 0xcec5b48c3d889a 0x30fe24382ef08f2 0x1ba43fd8bed17c9 0x14fc2f34be5900e) (w 0x161c25b86fd0ed2 0x12a41b882ff07e2 0x1ff41fd840d0f2e 0x2f94254c5a30fea)))) (q (q (q (w 0x246439a89991296 0x2fb4401896915de 0x143440384470656 0x2f9637487fb090e) (w 0x1dd2358c6b1100d 0x2f543f9816517d2 0x129c1fd84250f2e 0x201c3fb8a5d1262)) (q (w 0xbb437487fb090e 0x252c25483f497ab 0x24644ba87351332 0x2f54401896915de) (w 0xf24064844d0656 0xbb43588be50756 0x1fec2438c3f0a1e 0x201c40488050dd2))) (q (q (w 0xfec48044a98a1a 0x201c2a783990dba 0x1ac637487fb023a 0x1ac4401899b0db1) (w 0xedc40386e90ff6 0x297425649018ff2 0x202453489009337 0x1fec3fc83b70dd6)) (q (w 0xfe2480c8070dd2 0x2fa625b8be585fe 0x25a44ba87350b0e 0x117c22e855f0dfa) (w 0xbac186811b0dc2 0x1fdc48085f10db2 0x1bac28687f50ffa 0x20242d181110f6e)))))))) (q (q (q (q (q (q (q (w 0x1ba43fd87f9076e 0x168c2548b27100e 0x4464038809100a 0x11cc1fd83af07e9) (w 0xbbc1cc899b094e 0x25a44ba88070fee 0x1ba43fd84870862 0xf240648bd488e7)) (q (w 0x16c17680c98756 0x20143fb84730a1e 0x1ba43fd84871002 0x11cc465880288e7) (w 0x266440388050b46 0x168c59a880115de 0x2bbc4cc8807100a 0x1fe41db89ca88e7))) (q (q (w 0x200457789b308e6 0x1fc440488050222 0xa0c58c89e68223 0x2fc43f982c10586) (w 0x29a437487fb100e 0x109435a82c088e7 0x2fc425384a98fe6 0x201c3fb899b14ba)) (q (w 0x11cc17686e90ff6 0x18742f786a5121a 0x11ce37487fb090e 0x7dc2578bf116d5) (w 0x14cc2ba8c05064e 0x1a9448689990bd6 0x121c2a785ef15de 0x187417687f714ba)))) (q (q (q (w 0x16b42d589668a1f 0x17ac2f4853d0a76 0x143c4008aef1332 0x201c3ea87f50ffa) (w 0x11cc229861d061a 0x202437487fb0222 0x2d44383450f8fe2 0x16ac2af86fd0976)) (q (w 0x26642f585e90a7e 0x200c5d3850d15de 0x121c23984530a1e 0x202440387f50ffa) (w 0x1874186857f0fe2 0x44637487fb0222 0x13f461a81970af5 0x1fe2239c54f097a))) (q (q (w 0x1ac2088c11115fa 0x1fec08e8805187e 0x14cc2be450f8dd2 0x1fcc55281f70bce) (w 0x10b42e3816309d6 0x1fdc4cd84a707f6 0xe6417788070b46 0x26644b488db023a)) (q (w 0xedc543442d95de 0x114c23c87f90d63 0x4742878801085a 0x10b640286e90ff6) (w 0x1ba43fd80c917d9 0x32617682eb100a 0x129c5d6842517a5 0xbb440387f71336))))) (q (q (q (q (w 0x143e37487fb073e 0x20142d18b350191 0x2664404842d100e 0x114c28740c995de) (w 0x3243fc83b7150e 0x20242168b331002 0x127436e40c9900a 0x1d72216c4870db2)) (q (w 0x1ba43fd88070dd6 0x2c9c258450f876e 0x10b41cf8bb50a1e 0x32424387f9076e) (w 0x202440388050b46 0x19ea064c6e90ff6 0xeac4b487ff12ea 0x2ccc5c8805b0aa2))) (q (q (w 0x1fdc25383fb064e 0x1b7630e839f05d6 0x1d24370c3ab07e5 0x24843ff84bf05fe) (w 0x1d7617687f707f6 0x2a4c3f8c5c30bd1 0x10343cb81630fe6 0xbfc3a483ab07e6)) (q (w 0x12bc5a587ff097e 0x1a944ba89990eba 0x2ccc2f7896915de 0x201c3fb86dd08a6) (w 0x18741cf82ed1012 0x1b7637487fb0192 0x266c2538b8b0951 0xe7c17688070fee)))) (q (q (q (w 0x12a637487fb0c3a 0x12143ae8b87095d 0x1a9448689750952 0x1fe459985ef12d2) (w 0xe7c17682eb0dba 0x1ba43fd80c90c3a 0x1edc23181d68953 0x1fcc5ce879702ae)) (q (w 0x1f543fa87fd1716 0x16fc56d857483af 0x1d2425984d309d6 0x114c58083f90756) (w 0x266436a81d70962 0x24344ba8a3d11b6 0x25a457788ed0d4a 0x201c3ff82ff0bde))) (q (q (w 0xe7c18682ed1012 0x1fe42f880c90c3a 0x1ba43fd84a9090e 0x13f42398b9083af) (w 0xe7c25485f103ae 0x1fec064861d05d6 0x30fc55f40c98dd2 0x201c40488050b46)) (q (w 0x143c36c41d7823a 0x1ba43fd81d70ff2 0x200c57789991012 0x2faa0ebc8050192) (w 0x129c1fd83f50756 0x2cd4175896912ea 0x20242d18aef1332 0x12a60658b4888e7)))))) (q (q (q (q (q (w 0x17cc2aa805b0792 0x168c3fb8a690eb6 0x2cd417682eb100a 0x266423983790742) (w 0x202440285a315de 0x2eb4375894e88e7 0xedc37487fb100e 0x143c59a8a688a1f)) (q (w 0x1fec0eb84730ff2 0x2bbc4cc81110dd2 0x20142d180c91006 0x2a0a0ebc8071012) (w 0x11ce1fd84250d6a 0x143e29a83a11719 0x1a944038b650fe5 0x59456a46b58bde))) (q (q (w 0x10943cb86b50db3 0x1fca35ac6e90ff6 0xe8456a46dd972a 0x29a435a86eb894e) (w 0x1ba43fd81d70c3a 0x1d6e17f83f68d6b 0x17cc5d385550ffe 0x25d440484af07f6)) (q (w 0x1ad422980c912d2 0x1da23aec6e90ff6 0x159458986fd069a 0xbfc27684bb06e2) (w 0x143446f87ff0e0e 0xc9418e86dd174e 0x1ff43ae83790742 0x23b440488070fea)))) (q (q (q (w 0x24644a585ef0d4a 0x3244018aa713e2 0x114c0eb861d0afe 0x75e37487fb0d6a) (w 0x1fcc36e8b651631 0x201c0eb86d90d6b 0x17bc35286e90ff6 0x17aa0ebc0c91006)) (q (w 0x23cc2d685ab13e6 0xfec21287970506 0x201c3ea87f50ffa 0x200c57789991012) (w 0x1ba43fd861d061a 0x1b7629a88008db3 0x1b72383c8df0ffd 0x22fc3ff856b11be))) (q (q (w 0xe84192831d0e8e 0x27ca36ec61d06f2 0x17a43a3c5ad0b56 0xde4287475d8bd6) (w 0x11cc50e84b11002 0x200c40485a3076e 0x2bbc4cc89690e6a 0x1fcc1758aa713e2)) (q (w 0x1b6422f8baa88e7 0x201436e84b107f6 0x201c3ea87fd08e6 0x25d42f7890d1012) (w 0x200c55389f112d2 0x1fe421685f10192 0x1ba43fd81d7090e 0x114c3ae44738fe6))))) (q (q (q (q (w 0x1f543fa87fd08e6 0x2bbc4cc8809100e 0x10b418680c91006 0x11ce37487fb03ae) (w 0xc744fc84df0e31 0x12cc2588379064a 0x168c1db8587176a 0x25a439a88031012)) (q (w 0x2a72287c2eb0ff2 0xee440084b31512 0xfd446f84df075a 0x1b5417f83010ffe) (w 0x1ff41fd831f064e 0x200236ac30d0faa 0xdd419882ff0e0e 0xc743ba807b06e6))) (q (q (w 0x1b661bc83a1064a 0x143c40286d50962 0x25a44ba8809100e 0x24644a58aef1452) (w 0x10b42f880c91006 0x1fec0eb84870ff2 0x4442398a5b0dd2 0x10b417682eb090e)) (q (w 0x44637487fb03ae 0x1fe40888b8b0d69 0x1a9448681d7090e 0x201c06488030bde) (w 0x14a2064c6e90ff6 0x14fc2b241118a9a 0x472216c37d03af 0x11ce253839f0732)))) (q (q (q (w 0x143e32589b30dbd 0xd6c35acc3d088d 0x1b761a2844c8dab 0x99a374c5a111e5) (w 0x1b6430e4719847a 0x46404081508db3 0x232e4df83728ebb 0xbc2480c6190e7d)) (q (w 0x153223ec47f08fa 0x2486294847f86c6 0x9bc4a7c5a10bb1 0x1a944cc82c10bd2) (w 0xde424986f90de2 0x19940de469d8d3a 0x13ec34e41bd8c5a 0x309451889a28d3b))) (q (q (w 0x100c17f834b1397 0x279e1eb83870d7a 0x11a450ecb9909ed 0x124c24a831908ca) (w 0x24644f889410aca 0x24f42f54a5b954e 0x9b249ec46d0926 0x154455a4abf8492)) (q (w 0x2ad61bc83871006 0x2a1413783fb0bb5 0x9bc1624ad58582 0x2c660cf857695fb) (w 0x16340ca82310fdd 0x12dc05a83bb133e 0x2c9e4d1865d0c16 0x30da59ac3bb07f1))))))) (q (q (q (q (q (w 0xddc1d7838106f6 0x303c59a83f306e2 0xfec24a4b4985fe 0x30941f8858696cb) (w 0x268c32e8a31096e 0x124c1fe84030bc6 0x250c4a0853f14ca 0x2a9c48c8a5b0e6a)) (q (w 0x2ae25c5c38712d2 0x41c3cb84e705e6 0x1474227829d0332 0xbb41f18b531632) (w 0x13ec5918a470bba 0x2ae62aa87fb0fee 0x10b417883cd164d 0x137c27484eb0a02))) (q (q (w 0x1f543fa87fd0fee 0x8cc56c4b27899a 0x8ce1dd858d0446 0x123a56cc4f70859) (w 0x268a5c6c46507fa 0x1854305871115b2 0x2c9c25985270466 0x20404382f305ea)) (q (w 0xcec1a083731182 0x1fd43fe832b088a 0x133428685bd0faa 0x296a119c3870aaa) (w 0x1fd43fe85290a66 0xeac5f948c18b7a 0x12cc5688107089e 0x25045c682331182)))) (q (q (q (w 0x1fcc39a894313e2 0x2e2c4b48aa71232 0x1ff455c8803070e 0x14343fd85bd0fea) (w 0x155406484cd1012 0x8ce40287f916a2 0xc7e26f831f16a5 0x17643f986a515f9)) (q (w 0x12541f382210df2 0xde41918905074e 0x14742bb857503ee 0xfec3fd80c90676) (w 0x10a421082f0874f 0x113c0838ade8843 0x147614c85d88853 0x161c53285a10fe6))) (q (q (w 0x1b4c4ba87330de6 0x201421483ab07ea 0x2daa214c4fb07f6 0x17bc0fb82210d4a) (w 0xde41c48aa10eea 0xc7c25983a70852 0x3243fd87f709f6 0x8cc1fd8c1f0aaa)) (q (w 0x8ce3fd87f916a2 0x2c2a1d3c29b059d 0xddc1fe84298102 0xe0417f8b351692) (w 0xdac0a746f386f6 0x1fd43fe86f31183 0x11a424949058faa 0x21c30886b7184a))))) (q (w 0x1fd448283750102 0xbfc59a850d0faa 0x25d44a1861f1282 0x1ffc4b48aa71232) (w 0x1fec4028233120b 0x2339012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(14,15975195640698048151559),(39,126033247002113479417102347),(40,66497229585940075653529739),(45,70730351792736862400512194),(99,8966153571445618622510),(100,136351119835182),(136,8855509141299683492042),(142,8301953677456122576942),(151,3514394),(158,38690090862199912092065817),(185,1819509228529090594),(191,8966176081197418266670),(192,1324114368627269638),(198,8966185102140568354862),(221,10994520702001000833034),(222,262473513392659557448776171530),(223,10994736881380184383498),(235,111225898334040836526440525),(281,599234011671158645121193033774),(282,11289668611578937106450),(283,34458075451054643992690706),(284,11289920815357093109778),(323,74957828291419568188260376),(351,1441220604597829680),(369,14794739153262386675778),(387,15436677319),(388,13423403142),(389,15436669062),(399,8781695141208057913538),(412,12175328519691929477130),(415,7302553858654636807934968194465862),(417,119860459298954),(418,128656552321162),(426,999919527894032538),(467,1121502421899804825),(479,12470512453668838203410),(483,119860996235410),(484,133055135768722),(485,133055538421906),(494,124523639479311455545344020),(528,1121515617918664857),(532,247613398103517356855681761295),(534,13577380167729594302541),(537,1612413468148555846),(569,596755109204251894796451315758),(570,2515266406971510306941989988876316),(574,995415927595483293),(575,16108069085),(596,1053958323832209555),(603,194620672491619),(604,194621209362531),(605,194621209395299),(608,16242229475),(634,7627077366491404415415201427030088),(635,1621361843598311496),(636,1621361844068098120),(647,1292601818639646749),(654,136905574121665),(657,72541969220344879696797742),(673,14610325769466728251436),(674,33615965075103633936962293803352315611877976113218),(675,13429788193594314162220),(687,14942313105852063088706),(727,13724918087124272185396),(728,7627107077052457967525339046019156),(729,13724936103172250435636),(741,4746633559130934264095341299482778),(759,3539072),(772,123315193419175524892934208),(773,14351864145614343323654),(774,1711502557166149740),(775,14499438098204019736582),(776,14647012050793696149510),(777,15532473782929018912775),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226665943074),(781,3449143),(782,1094498417932353582),(783,3514655),(784,3547451),(785,9187573055923462873301),(786,1747451634491162658),(787,1769969632628015138),(789,3350793),(790,1787984031137497122),(793,3481873),(794,3547409),(797,3449113),(798,3514649),(799,3547417),(801,3350811),(802,98416760938634),(803,3416349),(804,3383583),(808,2343067),(809,3547150),(810,1805998429646979106),(811,14499591248083033849922),(812,120897341779946266543521856),(813,122106267599560895718228032),(814,3187043),(815,8191345281051921670291),(817,3186987),(820,3350827),(821,4722659243236857823246),(822,2973999),(823,1400645325454360590),(824,2482190),(826,3547439),(829,188023401283666),(831,11326598117525976858630),(832,3350835),(833,3383607),(834,517946396431958054),(835,136903694680241),(837,8966176068551893532811),(838,3547447),(841,70372704010266),(843,1711498159119638620),(844,15705358563),(846,5050916750347810728217334946431041),(847,544999332492353592),(848,3481963),(849,576496490189815822),(850,3547457),(851,14647165200672710262850),(852,1504261106326790224),(853,3318091),(854,124804368777350),(855,80273610948643),(856,576523981403422811),(857,15052993570294320398402),(858,8929224051753676865738),(860,80273610948709),(862,1504264404861722698),(863,114857140314786375599358009),(865,98417969029258),(866,8781695141208057766023),(868,2312442310028077872559061452996626),(871,1035908187906162790),(872,15973753051),(874,73148756843296081651073229),(876,100954272068866185731203118),(878,70730351792736861997449354),(879,1558314196654506013),(880,188030649040966),(882,3514715),(884,1103452285570842680),(885,557140121178950016088113414190),(886,1089951383434608754),(889,56831271429370115789837598577914298402),(890,1121528814340243664),(891,1080944184179867760),(893,702641815480746012),(896,9187564047075276284112),(898,2941263),(899,73450914556247342731542574),(906,122060489121946),(908,1094477526137757862),(909,1508769654561849426),(912,2271899778577775247328590166507564),(913,1643868843061641250),(914,1116972981198831736),(916,3022976),(917,1053922586415644778),(918,9003105606939157627091),(920,3121523),(921,3416435),(922,3449203),(928,657604719695413264),(930,13023977843319485825112),(931,2535600817311215543855833514786850),(932,1117026313418997970),(934,8929296118144344219787),(935,68725987041360),(937,1715941833282650200),(938,1544791853705740358),(941,22952075352),(942,19193880587),(943,57491443542417847953801364110403911686),(944,1121530462130938039),(945,19193348113),(946,28723617905),(947,576519583088468048),(948,14942407690241203339330),(949,35063091961364546388115530),(950,11807037722236973654081),(976,684627416971264024),(1016,114852675792889121291837497),(1117,8264925050529462878257),(1118,557139516568277056614746669084),(1119,864786795631353905),(1120,19193798731),(1121,196819561537603),(1122,196819561537571),(1123,977397681399365826),(1124,9150233644884560453681),(1125,157785287901198),(1126,183631797157902),(1127,157788509052984),(1128,69518842983037269615321177),(1129,8590467120),(1130,9150666047626010296409),(1131,19193880635),(1132,1288165847501062264),(1133,3449209),(1134,1008908577555570715),(1135,1094503917638443206),(1136,3383599),(1137,1585381976390246492),(1138,13872496542763753201752),(1139,1035947773545725979),(1140,1292603468309790800),(1141,2891790),(1142,3383424),(1143,132507124990160),(1144,101167352135815),(1145,576527280542253112),(1146,2891904),(1147,70375254458448),(1148,8855473062466563088465),(1149,3481959),(1150,1914086473058533414),(1151,100617260687510),(1152,1679897640080605218),(1153,38690090808156714818789414),(1154,4766935761869209907286478244495406),(1155,226507985788984),(1156,576522881690370096),(1157,1855553421731102800),(1158,3547423),(1159,8781708627814261244046),(1160,11142297321521979711530),(1161,828762948495417479),(1162,1661854653933240334),(1163,11806492730053185962031),(1164,3506304),(1165,2351232),(1166,70372502724658),(1167,2482463),(1168,8855509141299683631306),(1169,130857723322563),(1170,157236270161934),(1171,1080955727306866742),(1172,2842959),(1173,11142315338119512449038),(1174,911162559004888571988586995760),(1175,8965991420966902775942),(1176,8302025745496863408282),(1177,2028478672963555933725056765018140),(1178,8781695141208057634991),(1179,1121523865665077401),(1180,70373106647054),(1181,86319984803898),(1182,4722929492203204640797),(1183,2028448957264014187361744988487686),(1184,3514721),(1185,3481935),(1186,70374113460238),(1187,132504104665248),(1188,8892344075504450085024),(1189,3514703),(1190,2744623),(1191,136904768422005),(1192,222108463186019),(1193,873801142584434822),(1194,8590680093),(1195,3416379),(1196,2580767),(1197,123153960140865),(1198,981864992377716826),(1199,80273610948732),(1200,864771402066083904),(1201,1008886590141939808),(1202,837749804301860922),(1203,247613398103517356856889933858),(1204,3440768),(1205,3481903),(1206,107214867234971),(1207,122060556427459),(1208,157783609983014),(1209,157783677132838),(1210,3449175),(1211,2810143),(1212,5906153498),(1213,3383639),(1214,3088727),(1215,71939794188743398680789186),(1216,5906251790),(1217,20871577670),(1218,819735405792378934),(1219,2482304),(1220,576487143736918030),(1221,1544761063621574670),(1222,2810191),(1223,22482190406),(1224,48383880904718),(1225,1040432131183337622),(1226,1117015865104736310),(1227,1121502422369616022),(1228,3416445),(1229,72846082666534654858248352),(1230,9150593972441799458873),(1231,783706608773414958),(1232,56630754623505),(1233,14315123807345938333762),(1234,136903694680231),(1235,8781708627814328426662),(1236,8781713157803979792559),(1237,28253552710),(1238,19193880605),(1239,3383631),(1240,2892111),(1241,3416411),(1242,1544784705470677018),(1243,1094503917571162290),(1244,136352327803005),(1245,1121524408642306150),(1246,869292043183980590),(1247,2744607),(1248,5369282574),(1249,136354475286653),(1250,133605831188693),(1251,1121520015226888345),(1252,5906153486),(1253,55497419007053436558229601451265015874),(1254,1044962120432017583),(1255,8781690611216728539278),(1256,8781492448434473517195),(1257,130857387450534),(1258,13208413754460270542886),(1259,8634085096041432768608),(1260,66196252509633430609363084),(1261,1008926173768187931),(1262,8781492448984833310859),(1263,26391433494542),(1264,1071962825931669646),(1265,1071962826468614286),(1266,1035930179346415643),(1267,55497560998779872190633260825059205186),(1268,8590147598),(1269,1048590),(1270,842274297670213779),(1271,1085498366644265136),(1272,3481969),(1273,2535581007852255610590876081225762),(1274,1116988371609788462),(1275,1008926173768187997),(1276,16108069073),(1277,1414189110826229786),(1278,6494024117452704669832),(1279,1085498367650693229),(1280,1085498367785369776),(1281,1085498367784984752),(1282,8486484158686758821927),(1283,247607957051759257103510880262),(1284,264949393987766175309473398790),(1285,11142315338119445266446),(1286,9150639008432972570679),(1287,13651153631026661179442),(1288,2580783),(1289,1116976274834137143),(1290,9150422825756194070571),(1291,1080959577745260609),(1292,13208332681418425950255),(1293,1071985919098314891),(1294,297137347494842347175700660290),(1295,1071985919098216587),(1296,113643749955255696299327544),(1297,130853629149326),(1298,1414193508872806426),(1299,13355929156954310008879),(1300,3416427),(1301,1071952929722867854),(1302,238048227246122),(1303,1612416766616289350),(1304,3187019),(1305,14564253830),(1306,1080943079768596527),(1307,14020102025498623565916),(1308,9150449786876590481433),(1309,111225898334040836727767088),(1310,3449191),(1311,8302030249097699066050),(1312,70125667395848190443806784),(1313,1121520016837673154),(1314,7084387452663326171179),(1315,1121529363693240532),(1316,1013431426891710658),(1317,13872528070710124806169),(1318,8634112159971199967296),(1319,136904768684149),(1320,16712106200),(1321,1914089222441615402),(1322,381132868086438622484051445136945460682762),(1323,131406874820783),(1324,2028404386284037923462672724082694),(1325,21270183530898875993115427686218072130),(1326,1085491219483205826),(1327,1094477526070509718),(1328,1013431976446238880),(1329,9150598492535645274264),(1330,1585320401054597185),(1331,1094477526070542490),(1332,1013431976714641568),(1333,8597196170325097259168),(1334,954875284208885897),(1335,12885958753),(1336,1585329197751664657),(1337,8855450587357031080093),(1338,133605831123122),(1339,8966135555399117086874),(1340,819750799357165583),(1341,1094498968359362743),(1342,2842911),(1343,32438411804686),(1344,8302034753246612430993),(1345,4722929499351238246456),(1346,70375254491224),(1347,576519582350270546),(1348,247615514018863101733507317766),(1349,1071983718934585510),(1350,3959767066),(1351,3959767069),(1352,30790016974862),(1353,175930249584696),(1354,247615513981974117185715519494),(1355,15906717917),(1356,8670992143371883397274),(1357,1085498367919587521),(1358,13356005721448725102666),(1359,9187564047074940551344),(1361,576514084523606086),(1362,8389140528),(1363,3473536),(1364,576522881959002192),(1365,544757696257672149703024853132),(1366,1013429226861772953),(1367,1085498366040080489),(1368,62480206769723252257257019832697102361),(1369,1558304301117038621),(1370,616564870247957985941967740974),(1371,19193618461),(1373,12765709902292852490266),(1374,8590319642),(1375,8929061901822569136274),(1376,111225898279994892151955529),(1377,1585337445162688604),(1378,1121498023718289454),(1379,136351119843374),(1380,130857387704518),(1381,1040432681274491015),(1382,2744448),(1383,70373710807054),(1384,1048602),(1385,1048593),(1386,96723253146667725666091073),(1387,170436717895730),(1389,14020592919508079771740),(1390,95666169454638),(1392,13577380161132188991585),(1393,123156980310062),(1394,136905574195384),(1395,127005875183766),(1396,1585337444088873033),(1397,106115221422225),(1398,12282175623),(1399,3408000),(1400,62127373238289),(1401,172629432950834),(1402,576529478290440221),(1403,70372703944730),(1404,8590680123),(1405,3121280),(1407,70377133736044),(1408,8590655558),(1409,8590778456),(1410,14563672167),(1411,70377133670492),(1412,576529479565672540),(1414,3514711),(1415,576527279736946744),(1416,6420169567918512365614),(1417,8356830649921408067518099524091984),(1418,20106703344301110340738612848971055138),(1419,8302034751047790174353),(1420,1085498367919587513),(1421,5369282577),(1422,576527276448301081),(1423,136905506881749),(1424,106113609965617),(1425,1121530463808970968),(1426,70377133736028),(1428,109413756493959),(1429,136904768684215),(1430,8302034753246813225063),(1431,4722911482203815600216),(1432,557139516568277080806150250542),(1433,16175161566),(1434,188024206442515),(1435,13208413754460270772294),(1436,8633918497494601515146),(1437,100617193570454),(1438,8590606406),(1439,14161018950),(1440,576522881220706392),(1441,95666169585710),(1442,136904768684199),(1443,28253552722),(1445,16175128798),(1446,1121527164602958040),(1447,1071984270166999223),(1448,15772475614),(1449,8781695141208057774274),(1450,8302034753246813462673),(1451,172629432950826),(1452,1121523865061335251),(1453,70375254491216),(1454,576529478290464848),(1455,119305602343004),(1456,8855220852091001733166),(1457,1711502557166149724),(1458,1585386374436757584),(1459,68725987041368),(1460,8670983146620136865997),(1462,11806780993968670179374),(1463,1121530461929537689),(1464,4722911482202137485337),(1465,43985162944529),(1466,8191340772507713495179),(1467,2629760),(1468,238052857880624),(1469,4722929494952654798896),(1470,17780452892580513814275794922415415330),(1471,2342929),(1472,1085497268139327681),(1473,5906153489),(1474,23286988814),(1475,8301818548025683869742),(1476,238052857880632),(1478,12987084357369814753360),(1479,40686628061198),(1480,8892402628897749467340),(1481,594281947437473454887581335598),(1483,1558314197728321565),(1484,13318999627365622546498),(1485,247613398103512853256054390794),(1487,1013431975707648145),(1488,70373106712624),(1489,12507189738243388162054),(1490,576529479364337756),(1492,1071984270166769703),(1493,103373709565070952723218466),(1495,32342603061383305873809490),(1496,34458075464566542386429970),(1497,28790423634),(1499,576496490189815825),(1500,22952960088),(1501,1085497268139516112),(1502,22953009234),(1503,101167352135857),(1504,1269888),(1505,8590467128),(1506,999920078253195352),(1507,50583642456093),(1508,1085498366040080493),(1509,576529479901274204),(1510,23018553358),(1511,33070288300112210881496931054993608393712823009326),(1512,873790146729861258),(1515,119305602490459),(1516,856726446979671893620418109522),(1517,247615514018863101183751503878),(1518,30226503176130749656219666),(1519,7018315433057865028904292325220398),(1520,1085489567664750638),(1521,8590147601),(1522,22952075346),(1523,4243237584543737929816),(1524,1594462291691855954),(1527,5821648315285725654097740228468761),(1530,114852675792886373922201692),(1531,70375657046030),(1532,1666395641519816795),(1533,111225898334040836727963728),(1534,188024206614616),(1535,14020102025499160502364),(1536,235852962422872),(1537,8892402627796627103889),(1539,96721149902591346109448238),(1540,940906065131744624688402948142),(1541,9150679564477508780242),(1542,1035923580397486126),(1543,22951952391),(1544,8966189606292300816586),(1545,1094504467595583690),(1546,11879317569),(1547,183624683593798),(1548,22951952457),(1549,73450914497703847856029742),(1550,70376328274008),(1552,8892402629447102718157),(1553,1085473625417711761),(1554,100957481266341228285886534),(1555,157235599204378),(1556,1630361895557636173),(1557,1625854444552159266),(1558,73450914497703298100215854),(1559,4722929496601251250264),(1560,8670960626972128403595),(1561,73451099037217022530666542),(1562,1071983720075436198),(1563,2028448957264014187361744988528646),(1564,601710798886883559748635672770),(1565,8929066404872709161106),(1567,1090000317541212365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd4110869d0fe5 0x20241bc83890af6 0x1a7606484fb08a6 0x2c8c550c3e9148d) (w 0xa646034ab989f6 0x27bc2ec81f704de 0xd8c2f282f10b42 0x153c22987f70a66)) (q (w 0xd744634ad987ca 0x2b642ba48c787ca 0x1bc43528999118e 0x2ae41fd848f0df2) (w 0x20243fb84fb0d3a 0x1a762a780c908a6 0x1bc61768505148d 0x291a55cc5490ae9))) (q (q (w 0x1a745b04ad98a02 0x2024119890508a6 0x1772119c7fb100a 0xa742ee469d833e) (w 0x200c1fd8c1c920b 0x2bf614d85dc95bf 0x154427d86f116a5 0x1fd43fe8a5a9617)) (q (w 0x112a52dc4cd0b7a 0x14d452d4b278246 0x2d2627d831e94b7 0x8a42c44b618aa2) (w 0x19a430c81bb0b52 0x1792334c7d50ffa 0x19a435984650b4e 0x2b0428b856b03a2)))) (q (q (q (w 0xe1c29a8335065e 0x1fd43fe88031726 0x23b43a88727096a 0x2bbc51489690e6a) (w 0xbfc19f46699002 0x2e2e2a88b4c96d7 0x2c344a586f306e1 0x194422746f385fe)) (q (w 0x161c1d586f30656 0x134c27585d70b42 0x1f543fa87fd05fe 0x28f448c80c90c3e) (w 0x1ffc25a89690e6a 0x2e2e0648b8b172b 0x9bc5b6c29b16d9 0x1e5c06485030bba))) (q (q (w 0x125434d87fb080e 0x130c5c58803070e 0x1bbc40287f90fee 0x1fec119880111da) (w 0x20043fd8805172a 0x2b7a5c5c7f90466 0x2b7e06487f716c2 0x30325cacb0d0eb5)) (q (w 0x1fec5c583fb15be 0x2b7e11987f70986 0x2ad45858a5b1005 0x20043fb84c30192) (w 0x1c4419f4a5b9012 0x100c1fe8ab58abe 0xbfc3798b95065e 0x12d43ea87f50ffa))))) (q (q (q (q (w 0x24644b4855d147a 0x16f452d87ff0cd2 0x202440088050192 0x8cc56f845316be) (w 0x159440142338ff6 0x1302334c4eb0a0a 0xc9452346f38aaa 0x121c5a84a5b85da)) (q (w 0x1ad256fc2330ff2 0x4741b882ed0656 0x252c2438c3f05fe 0xde456f87ff1232) (w 0x8cc3fc8487094e 0x1cbc486876295bf 0x113427581070aca 0xe6c1ab8a470eea))) (q (q (w 0xde452d811d05de 0x200429a80c9094e 0x11cc401880915be 0x1cbe11987f9090e) (w 0x1fcc55285630bd5 0x1d441c5877502ca 0x185c35d4adf91da 0xdd46128081010e)) (q (w 0x2b7c585c2ff166a 0x12bc2758803085a 0x1fd452d8a470de2 0x114c40484870faa) (w 0x2c344a588ed0e4e 0x2b643ff88051232 0x1cbc23b8479023a 0x143406482330ff2)))) (q (q (q (w 0x189433181ba9717 0x2b7c29a8668972b 0x291c37884af1006 0x2024243880114b6) (w 0x474476872708a6 0x1fe4397847708f2 0x19a65c580c90466 0x1cbe4b487350b0d)) (q (w 0xfd408383ab06a9 0x187c1fd84870296 0x1fdc5218919161a 0x8cc06486690ff2) (w 0x168456d8b188467 0x202427d8b230bba 0x202459985228cd3 0x9b256dc2330ff6))) (q (q (w 0x2bec3344b198476 0x202422c8adb0be2 0x148c06482330ff6 0x148e11987fb1012) (w 0x1fdc177869712fd 0x8cc47687510862 0x1fcc35f82c48cd3 0x15242bc81f70442)) (q (w 0x11643fb866905e2 0x23b43a8869b06f2 0xe243ba83871006 0x1bc411980c916ba) (w 0x13045ae83871006 0x32456d85f10a46 0x148e3fd82331012 0x200a334c5031655)))))) (q (q (q (q (q (w 0x141c52346979586 0x148c378811d05de 0xbbc08e46bf8192 0xbd41fc497f85da) (w 0x2fa437e855f15b7 0x2cc42b285e30b0e 0x114c22e84630f6e 0x10b41db87f50ffa)) (q (w 0x159456f84b095f7 0x1c9c299836306be 0xda41fc4adf91da 0x27ca598c3b70876) (w 0x16a4598856515b6 0x14a425985870b4e 0xcac3ea87f50ffa 0x2b7c2aa83b70876))) (q (q (w 0x2bec3728ad9023a 0x246458689690e6a 0x291c27588ed0e4e 0x202435f880312fe) (w 0x8cc28685230192 0x2f943ff411d900a 0xedc48c8b0d023a 0xfe208ec233100a)) (q (w 0x1ac44024523961a 0x202411984591002 0x2872358c11d0ff6 0x118c45e46bf8626) (w 0x16042f248bd88a6 0x1d442b288bd150e 0x20144768b930e4e 0x14d435882330662)))) (q (q (q (w 0x13ec08e88011006 0x25fc0648a4709d6 0x291a2c0c8090d62 0x28f417f84d309d6) (w 0x16043ff84b512d2 0x32408e8801100a 0x15ea08ec6b112fe 0xa4519458186f2)) (q (w 0x22f61db867a8d63 0x2b661fd8b670ff5 0x47255cca5d1571 0x476119880517ae) (w 0xc7a119c73512d1 0x2b6e3fb84bd0aaa 0x2b7e2808c2d1865 0x111a57dc3c50b3d))) (q (q (w 0x2b2a598c36306b6 0x2b6c6064acb81c2 0x309256dc3fb023a 0x153c3558803070e) (w 0x12cc25d85290dfa 0x1b5c4a188fb09a6 0x304c3ff82ff07e6 0x306c1d583470676)) (q (w 0x15fc286817f031a 0xe1c5fd418d8ff2 0xbfc370859696bb 0x200c27d87ff097e) (w 0x24643938b0d16ba 0x173c0c6880111da 0x3243fb84eb064e 0x47456c83fb0ff6))))) (q (q (q (q (w 0x2872370cadb031b 0x2d045c684691832 0x1bbc1c38b5d1606 0x246458688ed0e4e) (w 0xda460483f2943b 0x14cc5e7851508ca 0x2d941bc837b0aea 0x1ffc2a8831f0966)) (q (w 0x20241fd857f0fee 0x2874401875b1002 0x1bbc3a88b0d1452 0x2004476891915de) (w 0x1ff4404818d0dc2 0x32408e85bd0fea 0x2f7a0c6c3fb0ff6 0x2d742b288010a66))) (q (q (w 0x200c39386e5070e 0x13ac27d88ed1232 0x1fec22c811d0192 0xeac2c78bd88dc3) (w 0x15f20bfc54f02fe 0x157a2c7c379033e 0x10ec20183fd065a 0x165c37e83ab07e6)) (q (w 0x12cc2bf850d0976 0x10c00c893e943b 0xeb41dc838106f6 0x2a1c3548abb06ee) (w 0x1b944a584590662 0x5fa55dc2ff1232 0x179429986970a0a 0x2aec4008a1d0b42)))) (q (q (q (w 0x28f417f84d309ae 0x1bbc3a88b0d0dca 0x23b448c89690ffe 0x1fd43fe84eb0dc2) (w 0x1164064811d0faa 0x175c064417f8ff6 0x1d440bf8b63031a 0x20243fd845911da)) (q (w 0xbfc2198c2082ff 0x14142a787ff1836 0x1ffa219c4eb09f6 0x1adc61282ff15be) (w 0x10b45c684030d4e 0x10cc40183871682 0x3243fa87fd0a1a 0x5fc3fc88090ff6))) (q (q (w 0x23b439386ef023a 0x25a451e89191296 0x2db43cb443389d6 0xeac1f98697880e) (w 0x3242ed859704de 0xbfc08e818d0ff6 0x13ec3ff84bf16c6 0x10cc4008b5d1006)) (q (w 0x1fec06487f709d6 0x1d44393869b1012 0x10ce48c8b0d11da 0x12fe17982ff0e0d) (w 0x16842f2853f1395 0x2d045c684030bae 0x3243fa87fd070e 0x5fc404818d0ff6))))))) (q (q (q (q (q (q (w 0x252c47687510dde 0x10cc25f850d1232 0x238c2ba46e1823a 0x175c2d085e50a66) (w 0x32437088030a9e 0x1bbc404818d0ff6 0x1b8621988ed0ea2 0x32429a8a4f0bc9)) (q (w 0x23b43a88809031a 0x1b8637088010866 0x1794299858f0925 0x200c2eb85dd0b42) (w 0x1bbc3a884330dc2 0x6343fd80c911da 0x279c58144339012 0x2d744008adf0ffe))) (q (q (w 0x1fec3fa87fd0aba 0x252c47687271012 0x1fe406484331232 0x163e275811d02fe) (w 0x3242c785071005 0x1adc20186a68b1f 0x143425f8c2507ee 0x175a25fc7f50ffa)) (q (w 0x12fc40085350c1a 0x252c4768751070e 0x11a42328919161a 0x32421987fb1012) (w 0x163c0c6811d02fe 0x1a6c34b849482ff 0x177413788ed0dde 0x1fec064818d0b1e)))) (q (q (q (w 0x1ffc5e78bba831b 0xde424683f705fe 0x163c0bf8803031a 0x2c34514846508d2) (w 0x15fc48c8aef0866 0x5fe08e88090ff6 0x153c0c6c19f0af5 0x12fe39685968867)) (q (w 0x23b434d8a931589 0x108c2ed826f1012 0x32408e817f0c3a 0x163c2d08b248b1f) (w 0x2e1c258458f9012 0x47430e8423064a 0x2eda2f2c0c902fe 0x5743ba87f3117e))) (q (q (w 0x2b3436c460d82b6 0x1774137860d0962 0x114c06484230bca 0x5fc30e84630f6e) (w 0x163c40487f9023a 0x17c42198b908bcb 0x297428284730bba 0x108c175897f0fee)) (q (w 0x121c37544338c3a 0x114c21988030bca 0x47430e84230b1e 0xbc2064c0c902fe) (w 0x12d4269411d8a92 0x82c313867682ff 0x10ce19285d68417 0x1862239c47d0899))))) (q (q (q (q (w 0x41c0a6458f840e 0x157c39e85ae8bcb 0x19de48085ae8c1b 0x12fa34bc5b50b2d) (w 0x90415846d98b9e 0x1bae2af873c8dc3 0x2c9a383c4050929 0x1d1424a472d878a)) (q (w 0x1d1658687368e7b 0x146a3cbc5031209 0xedc1f947f58972 0x24062d1869e91c7) (w 0x1ad24bfc3b71301 0x1aca35aca4308f2 0x17724c0c2350d02 0xedc5e349e78532))) (q (q (w 0x15245f38800943b 0x200c3fb83fb1486 0x14cc2fa88070bee 0xbdc4d9875e949f) (w 0x1d8c5b9864b0606 0x5743db8463021e 0x17ec3f987d50ffa 0x43c578475f8192)) (q (w 0x177c2f0876a8fab 0x20141db8be7096a 0x201c1fd84230c3a 0x2e5a2efc3310bea) (w 0x1ec087876b970a 0x5940ae87750f6e 0x1ffc40085df095e 0x200c3f985510a9e)))) (q (q (q (w 0x177e06485f70bf6 0x1ff60878b851565 0x177c404480180f6 0x17cc0648ae30ff2) (w 0xfa43af84aa8bbf 0x1dd430e85d7100a 0x15bc3ff83cd083a 0x154452e83a5073e)) (q (w 0x17dc2fa8803100e 0x1d7e1bc80c90fee 0x202255dc68d04b5 0x2b8c2f985df0ebe) (w 0x1eda2efc7f90192 0x3223afc15d143a 0x13ec26f47b795ba 0xbcc17f87ff0aa2))) (q (q (w 0x130c3ba807b1392 0x187423c8a81187e 0x201c3f984231486 0x17dc2fa85fb1006) (w 0x1fec40483fb0fee 0x1ede2ef80c90f6e 0x53c32589990bd9 0x1684166857d0a66)) (q (w 0x1dd403d85d70bba 0x201c3f9850502ca 0x17dc2fa85fb1006 0x11dc23c880905e2) (w 0x1fec25384af08a6 0x177c06487f715ba 0xbfc4e042cd8f6e 0x1dd403d8be10bbf)))))) (q (q (q (q (q (w 0x17dc3fd8803074a 0xde406488090bf2 0x141c4f342cd859a 0x130c18f87fe8bdb) (w 0x141c2ba8ab9149e 0x10743fb8a430936 0x18744028b431006 0xb342f88ae30846)) (q (w 0xb3a3dbc8090192 0x1edc56347f7834e 0x121c57147b78192 0xb3406487b70ff2) (w 0x177c28187fe8f6f 0x5943ba838b00f6 0x180c3fd86050fe6 0x68c1674a1d8192))) (q (q (w 0x18143f98a1d0532 0x1fcc3db89e70192 0x177a50ec0c90c0a 0xe943ba8a4f80f6) (w 0x13ec3ff84b106f2 0x574588875e958b 0x14140638805158a 0x287440187b709f6)) (q (w 0x121c3fc85fb0fe6 0xb3406485f90ff6 0x1d7e1f485b8859b 0x31c14c8ac58bb6) (w 0x279c27d8505059a 0x17e42fd87fb0fe6 0x200c3db80c91012 0x148c38440c7943a)))) (q (q (q (w 0x3240638ac6859b 0x3261f385b8818f 0xcac35e47b78bb2 0x28762368c2e9013) (w 0x2b22563c4bb09a5 0x3140094ad9897a 0xa0c4104adb804e 0x2b7e0e182b095bb)) (q (w 0x10fa571c4bd0a61 0xe242494b118662 0x2c9e27989f2964b 0x2d0608981170c2d) (w 0x17a25a1c27f0581 0x18925b2c2c104a2 0x46430a4b6d83f2 0x12041784b85822a))) (q (q (w 0x9f41604b878906 0x2e4e0fc81729717 0x165a5cec3890eed 0x7ca5d3c3e707be) (w 0x12cc26f4bad811e 0x2ede10c81f0976b 0x28fa5ddc4bd174d 0x2ae45214a3f87ca)) (q (w 0x8640f94ab9883a 0x2f3e198851a978f 0x26d61db89b51179 0x14c4295835b0685) (w 0x26c64d8837297a7 0xb3a2d8c6eb0b61 0x2f5610d86eb852e 0x30425ebc6071231))))) (q (q (q (q (w 0xc9c1784bd98a9a 0x12f42aa8bbb063e 0x2f7e0c381ee9777 0x5325f0c06b028d) (w 0x2a842eb4be5821e 0x2fa62dc8a509543 0x245651d81b51229 0x4a51dca9d111d)) (q (w 0x90c2cf4beb8186 0x2fc629e85e697db 0x9aa5f9c1c11875 0x28441514bfb8322) (w 0x30160e485309423 0x281a336c66d0a31 0x8bc2c54c0782f6 0x3036399858a9813))) (q (q (w 0x30120f1c67503c5 0x28440f44c118a9e 0x8c01284e89423 0x30660ff82c29827) (w 0x2dd41e483e10899 0x307e0bc88849837 0xa8a557c379155d 0x27bc08e4c2d844a)) (q (w 0x1840318a06823b 0x281e067813680c7 0x14c2617c4b50b11 0x7a2619c52b06b6) (w 0xbfc1ba46718ce2 0x3106183802c987b 0x7a2621c38b0ad9 0x22c4f54987930e)))) (q (q (q (w 0x26260bc8988988b 0x1e0a60fcc1f1029 0x26c424a4c478716 0x27224d8c603070e) (w 0x2d1c3264c4985fe 0x4343e64b47829a 0x67c2ec4c4b906a 0x313e30288b2989b)) (q (w 0xdca628c5f70ac9 0xbfc1bb4c53870e 0x2b8262bc89f18ab 0x15342954ae18c06) (w 0x28b42f74c599866 0x6ec30a8666945b 0x1e3410a884c8ccf 0x24a6494837298b7))) (q (q (w 0x7c40f7805317a1 0x63c070826c97a3 0x166453a85ba98bb 0x31862a981ee98bf) (w 0x13a2631cc350611 0xbfc4234c65897a 0x31a625e84e098cf 0x31ae0cf819903dd)) (q (w 0x31b622883550689 0x7b2637c5570be5 0x1f4a638c19f0332 0x166222dc45908b6) (w 0x29742bd4c7394ae 0x31de198837098eb 0x2f4a63cc33106e5 0x15542734c7b8aae)))))))) (q (q (q (q (q (q (q (w 0x1f0c236888098fb 0x154434c445b88b6 0x12d440c4c7f8a9e 0x2c41b0806c9903) (w 0xcb454a4c838152 0x70c63d4c858666 0x243e2ab890e98f7 0x12b2643c1c30a61)) (q (w 0xbb42424c8986c2 0x116c4fb4c8b85d6 0x27de14c82ce88b7 0x31842a981c31401) (w 0x323e24383c6991b 0x7b2648c1851759 0x324e1088185011e 0x32561cd83a105e1))) (q (q (w 0x325e010802703e5 0x9ac1338beb0be2 0x326e0ce85d89933 0x326c2dc83e71349) (w 0x32762fb85e69937 0x7325dac2f31769 0x31ac64fc1f300aa 0x159a650c19f0332)) (q (w 0x5c01a4ca389da 0x28424a83750636 0x121c02d40358712 0x329603781f08637) (w 0x31d2653ca5d094d 0x259a654cca70be2 0xe8c17842f985f2 0x32b6094844a9957)))) (q (q (q (w 0x2aa2382c70509a5 0x145a554c5f70a6a 0x140c2704caf836a 0xc2400483c69963) (w 0x25364a681e69967 0x259a09ec40d0279 0x17fc45c4cb58062 0x210a65bc9c3111e)) (q (w 0x99a4adca6f12b6 0x23f45534a6f851e 0x27d43fd48fd896a 0x20e4206879a8ff7) (w 0x2084206879893eb 0x32ee14785dc9973 0x32f6202840d0f49 0x32f43d884071119))) (q (q (w 0x32fe14582ce997b 0x32c1244cc1841e 0xbfc26b4cc38b26 0xbb417783a8998b) (w 0x332619888ac998f 0x1eaa4e7c559139d 0x222a665c887080e 0x7ba666c7af080e)) (q (w 0x30c124405580aa 0x129a124c26b04ce 0x1540f94ccf86f2 0xbac556894880ab) (w 0x17641f3811c9293 0x7ca08ec5dd1402 0x2802668c1a3033a 0x177465e4cd38a0e))))) (q (q (q (q (w 0x15642f94cd587f6 0x114c225845a99af 0x336e3018acc99b3 0xce44b5804d03c9) (w 0x268c22c8a31154e 0x23d41698b8d091e 0x15b42b584c70a7e 0xdd417a87290c06)) (q (w 0xe1c3018cdb06e6 0x131c16886be891f 0xe1c5bd848e8d7f 0x28c60458150891f) (w 0x53a66dc47b1261 0xb7c2614cdd8116 0x295e16f8a568987 0x308256dc2dd15b5))) (q (q (w 0x155c4d44c218a9e 0x1c062a887009353 0xb0a66fc15f17a9 0x17d45ff4ce18bf6) (w 0x28de2fb8a3697ff 0x2d0a5efc55917bd 0x180c5614b438bea 0x338e30382c09587)) (q (w 0x183202dc96f00b5 0x180c5ae460d8996 0x2ae62a78ab896bb 0x1afa333c16d0ccd) (w 0x17f459746bf85fe 0x2a0e2fa8a82965f 0x2c9a4f9c4c913e5 0x17ec5b24b27898e)))) (q (q (q (w 0x28762fc8a1c96cb 0x301a3a3c4c90e8d 0x131c58a4c0782d6 0x1cf62ff873c962b) (w 0x2c4a35ac41d0d69 0x17d457f4b138bfa 0x2fbe3008bee99cb 0x123a558c6011561)) (q (w 0x1c04a448f8bee 0x2407340938126 0x1741a1409581ca 0x2da202ec5290a56) (w 0x180c56040e5890e 0x2b062fc8b8c81cf 0x2f62216c5f70859 0x345f94b698aaa))) (q (q (w 0x2f662aa8c38971b 0x2b6249ec5f91279 0x17ec5164ad98aaa 0x1ad624386b497e7) (w 0x151248ac5f71229 0x1f41ba45458bfa 0x2afa61cc2ff0712 0x7340f64ce7831e)) (q (w 0x33ae0cc84e699d3 0xc22676c3b10abd 0x1b1646f84bd0d8a 0x1e4246fc4b509a9) (w 0xe243b84cef8712 0x327e64f81ee99e3 0x33ce037817503e5 0x229267ac3570685)))))) (q (q (q (q (q (w 0x841354cf785fe 0x16602c8bd099f3 0xa16313868f0509 0x1a3e45284ed1171) (w 0x33ee01780770141 0x176227bcc2b09ed 0x13b445a4c2b89f6 0x13b44554cfd9142)) (q (w 0x318c2744cff913a 0x34060c1826698c7 0x232e0a483311195 0x15da681c4870899) (w 0x8f462f451f8a3e 0x317c0c586989a0b 0x15f2683c23d0e32 0xe544f94d098732))) (q (q (w 0x342e0cb8718872b 0x1e321f1c3e30b71 0x1cc42c54d0d8716 0x22cc2d188ae8e63) (w 0x14de29b893e9a1f 0x34463e8846310fd 0x2082689c3570689 0xfa45f44d158b46)) (q (w 0x346627685c89a2f 0xb7c16d82e70221 0x33c06880629a37 0x185a031c139026e) (w 0x113268ec10b0212 0x18409c4d1f8252 0x154c5db4d218096 0x348e04781f4976f)))) (q (q (q (w 0x14be29686f30a5d 0x9a2379c3fb1975 0x349611e8719004e 0x33e2693c40d17f9) (w 0xc8c2ee4cf98046 0x109c0714d29864a 0x34b611e85b89a57 0x9a2697c18f03e9)) (q (w 0x287a698c2b10182 0x2eba699c90f0aae 0x253c2c44baf876e 0x34de19584509a6b) (w 0x318a69cc19104cd 0x17d45e54d3b8316 0x34f63db8cba9797 0x83c5ef4d3f8a0e))) (q (q (w 0x350e50f80909a83 0x13625e8c12b17a1 0x3242ee4d4585fe 0xa642818d478bb2) (w 0x35060e18d409a93 0x27cc59384090b8d 0x58c1674d4b8bea 0x240a6a7c2971a9b)) (q (w 0x318a481c27b081a 0x8bc12c4d518322 0x3556119858a9aa7 0xa446abc18304d5) (w 0x356e48d89249ab3 0x8742a9818503dd 0x357e08687c29abb 0x19b60da866d1255))))) (q (q (q (q (w 0x21da5cccb9909f1 0xcc44394d61896a 0x357e08d8d5e9ac7 0x206a6b2c553018d) (w 0x23da6b3c80b036a 0x43c3dd4d698bfe 0x35b60bc89de9ad7 0x228a0f1c1e30bdd)) (q (w 0x13826b7c82102f2 0x17dc5534d718aa2 0x210c60c87829ae7 0xbfc04583769833) (w 0x35de10082c29aeb 0x15326bcc2770581 0x9440b94d7b86ca 0x140c4f34d7d8996))) (q (q (w 0x35fe04589de93cf 0x18526c0c08b1249 0x1e43514d8380fe 0xedc6044d8583fe) (w 0xbfc198889c9813 0x212a6c3c37506e6 0x32ba51aca35117e 0x9e45d04d898a6a)) (q (w 0xb7417487489b17 0x8f42cd4d8d85be 0x295c29281ca9b1f 0x17dc1c58b7a8a4b) (w 0x364e0c281f29b23 0x157a6cac6a519c5 0xa0c6714d9788ca 0x75e1c681d699c7)))) (q (q (q (w 0x1aca6ccc58f0e7d 0x16ba6cdc46908ca 0x14c26ccc2511b32 0x10545744d9d8682) (w 0x365e2348d9695d3 0x2d4a6cfc57f0491 0x13826d0c4df063a 0x9d430c4da399a2)) (q (w 0x13a40148c629b4b 0x36a60e281f09b4f 0x30d42748c130611 0x277604689dc9b57) (w 0x27ca6d6c6a10a2d 0x2a126d7c40f082a 0x241c47687510fe2 0x45c30547f191da))) (q (q (w 0x36ce21385da9b63 0x150a658c1871961 0x36b46b945438c5a 0xe942bc4db58a6a) (w 0x27fe27589fe9b6f 0x12c26dcc3570af1 0x120464a4dbb88a6 0x2ab4240c4af0956)) (q (w 0x8246214dbd973e 0x167c53a83c69b7f 0x370e1c48b5a9b83 0x7ca6e2c17504b9) (w 0x154c2f94dc780de 0x372e0ba81ec9b93 0x1a526e6c46d16b5 0x434097c2a5025e))))))) (q (q (q (q (q (q (w 0x37461378bc29b9f 0x234a6c5c6011b15 0x29f45594dd38c0e 0x37563038bc294fb) (w 0x16ca6ebc2771785 0xe9425843d387a6 0x3766243844a8b67 0x12c26edc50518e9)) (q (w 0x107c64a4ddd992a 0x34626efc4ab095a 0x255c5124d198bfa 0x37861008aa4944b) (w 0x2b562f786a515a9 0x135426c831309f1 0x27bc1b182f089ab 0x44c6d84de38af2))) (q (q (w 0x17a26f2c6251b63 0x6d45164de788b2 0x79c590825a9bd3 0x37ae52184ae9643) (w 0x12b425784831485 0x16241e9858c9bdb 0x12dc2d2858887a7 0x360a25bc6fd02e6)) (q (w 0x12e437e8d83810a 0x37c62a785789bdf 0x2d52119c2330b11 0xf946f14b55874a) (w 0x31f426184e49bc7 0x247e48f81e49be7 0x15e26fac4bd18c5 0xe746554df78432)))) (q (q (q (w 0x32ae0da82a2873b 0xa9c15180b91761 0x2b565b18ad49763 0xe041b84b638c0e) (w 0x1aec359833905ee 0x37463038dd09bf3 0x99c02a8c9717d5 0x36d26fdc19117f6)) (q (w 0x11645614dfd896a 0x23b43a88b629bff 0x1a6c32488d696c7 0x15464c4e018586) (w 0x380e25a858c9933 0xc222c0c1f70b01 0x69c5a74e058052 0x245e5bb8916969f))) (q (q (w 0x2dde476869b1aed 0x15ea391c7230a8d 0x374a1d1c4fd0746 0x28a428d44fd8402) (w 0x381e25a8dd395de 0x1864704c71309a9 0x38362438b4a9c17 0x2e4a707c11b1579)) (q (w 0x14241784e119b06 0x1a5430f8d809c27 0x38560da811b054e 0x922513c331144d) (w 0x290c2554e178306 0x377e0b08dde9c33 0x1ee208ec11d0aed 0xedc5074e1b84f2))))) (q (q (q (q (w 0x19fe33f82389c3b 0x387e45c845910fd 0x242a710c38911ed 0x824469490b8712) (w 0x334450088b11c47 0x213c712c1f10386 0x389e4ad8e21080a 0x242a714c95b1c41)) (q (w 0x5ca485c14f0c92 0xb041618271040a 0x1bbc34d84931b2e 0x38ae1c4814f0c92) (w 0x22643f5884f1172 0x1014201899510d6 0x256c713806f1c52 0x256c045890a9c4f))) (q (q (w 0x7fc03c89389217 0x242c202884f1c5b 0x242e4ad8e27018e 0x1014427807b1271) (w 0x256c48581f71c42 0x2c0c78c989217 0x38be0c180549c4f 0x38c60fa806f1271)) (q (w 0x3262719c1c1032e 0x38de4368e358306 0x38dc71cce2d018d 0x30544274e37880a) (w 0x38a4202884f1c6e 0x241a485c95b1216 0x16b411c46838d06 0x1433e89010d3e)))) (q (q (q (w 0x96402180190172 0x1a0c0a7814b04b6 0xa7c3bb8279119e 0x1e443b9877d12b6) (w 0x1d02341c4050ef6 0x1dd234fce271c5e 0x1a7e34f8775988a 0x27b44898e330e81)) (q (w 0x1dec34f877503ee 0x242c3c7868313da 0x21ac715469f92b6 0x1fea3bac7eb1132) (w 0x1bc0cf80791c4a 0x101420189950eea 0x38823bac95b1c52 0x1dd445c877d880a))) (q (q (w 0x1df4427477592b6 0x1dd634f895b0eea 0xa443ba86830f1d 0x1bc4f546838d3e) (w 0x1dd60a982b88d3f 0x2b0c45846838d06 0x1844320811e8efb 0x1a6c3248b7e8c23)) (q (w 0x210c4ad899d0582 0x31c0fb8e348c83 0x210c42c8c190586 0x190414888ed0d36) (w 0x1906341878312b6 0x168c1db873117fd 0x1a0e111823d1116 0x1902398c0050c6d)))))) (q (q (q (q (q (w 0x141c40e46418eea 0x47c32186cc8ff7 0x2f5a467c0bb077e 0x10c46783f5161a) (w 0x1fea480c14f0296 0x47a3fdc7770412 0x5cc32180038006 0xfe41688d970d66)) (q (w 0x10c4678919161a 0x1fec138814f0296 0x16842f384c903aa 0xfec20185db0bba) (w 0x11a423284591202 0x1a6c3a882c315aa 0x4001411f91da 0x365c35981730c86))) (q (q (w 0x622c846508d2 0xe16882d507f1 0x47c321c61f17ad 0x233e1b68b00823f) (w 0x23b43778495029e 0xb5c16a872e9203 0x754138814b0002 0xb0c2f387fb0992)) (q (w 0x1684476869b0ea2 0xfec20185db0bba 0x190c08f8b631202 0x7cc06340019786) (w 0x1bc0ba81df023f 0x2e433f41df83ee 0xa7c000464382de 0x256c32081530262)))) (q (q (q (w 0x19fe62280c68003 0x23fdc1c319a5 0x26ea000c641053a 0xfec2ee84eb1b7e) (w 0x250c3778c3d092a 0x53c327864913e2 0x19044ad8cef00f6 0xa7400081530f22)) (q (w 0x67413540018c82 0xa542ed85d901ee 0x141c0f78a169203 0x1774154819d0346) (w 0x54c11e89010192 0x3dc4d24901852a 0x256c480826904ce 0x60008641052a))) (q (q (w 0x472320c2ff1431 0x9c431249018a0e 0x2040438610920f 0x285e0e18d229217) (w 0x1772000c0010571 0xe045514a198a16 0x1772551c2f50806 0x2b4c3bd4ad58a0e)) (q (w 0x24fa5b1c15312b6 0x424043837b07fa 0x27ac5ad8a850216 0x1f6c4228aa315a2) (w 0x1ef42368bd7907a 0x44ad8b6310a2 0x1e0c4ad8ad28003 0x53a000c7750002))))) (q (q (q (q (w 0x1644270477580de 0x1244202878e96c7 0x33c43834b25964a 0x33bc3834c158fa2) (w 0x2c9460a846d1172 0x2bf247ac8f50e0f 0x53c0378cd116be 0x2b4c3b8491b9236)) (q (w 0x11b45698790964b 0x55433f891b164a 0x874480491b82be 0x277c0fb811c964b) (w 0x139c26f817505be 0xdd445289bb05e6 0x193c4a18cef1872 0x22cc3c88079029e))) (q (q (w 0x7c416f8d4296bf 0x141c0e1811d1aba 0x2d7c06389bd19a6 0x246c2fc86031166) (w 0x23d248dc29b02be 0x57c0aa891b196e 0xe241c3878a91eb 0x26f65bf87909237)) (q (w 0x1b7a47ac8f50001 0x2b4c3c14b5f876e 0x270c5928888982b 0x223c42c8c150bee) (w 0xb24000815f11ea 0x303432540018002 0x139a47acbe5076e 0xfa469649c38a06)))) (q (q (q (w 0x30362fb888887d3 0x17641f283270855 0x22c0f243e58bb6 0x284c56e87989833) (w 0x284c51c879c95bb 0x28e6071826a9427 0x7ca691c61f19b9 0x35761088d438306)) (q (w 0x2ff2710c3d108e9 0x1e43c74e2592ee 0x38ae0ff8b789c53 0x2b44586843507e9) (w 0x19aa719c919150a 0x1dda0ffc1ff00fa 0x2f0a71ac78f04f2 0x192466e4e3784f2))) (q (q (w 0x38f61a0852c9c77 0xe1c4254e3f8be2 0x390e03e877a9c83 0x391616d83410025) (w 0x21ea723c08b06e9 0x1c72724c7cd021e 0x119c3594e4b8c16 0x24345f2446788d6)) (q (w 0x393613785dc88d7 0x25360bc894d1879 0xfda727c18b0491 0x6d457b4e51861e) (w 0x187c0ee89249ca7 0x46c48c8aa515ee 0x132c26385c695ef 0x395e08a893e9cab))))))))) (q (q (q (q (q (q (q (q (w 0x137a72cc18b0e31 0x208a72dc2df05b2 0x46c4054e5d96ce 0x398603481469cbf) (w 0x9aa477c5f111dd 0x28544554e638336 0x38de3038e36942b 0x3112732c2d91591)) (q (w 0x1832733c0c712b6 0x19bc12e4e69862e 0x2bde2fd8af68cdf 0x34ea5bbc60516ed) (w 0x113a735c5f1097a 0x2fac1a085310b2a 0x39b62f8826b04ce 0x36aa737c17518c5))) (q (q (w 0x17c45e94dab8be2 0x39c617f8b3697a7 0x3312739c29d15a9 0x443674e7582f2) (w 0x28bc2ee4e77801e 0x386e70d87d0945f 0x39e611783b70b19 0x1f9c44a886312cd)) (q (w 0x22b422c88789cf7 0x2d4e2598b529cfb 0x398e1488e630205 0x39fe1958453089d) (w 0x24fa740c2f31381 0xe040bd8e83875e 0x23f41f98335065e 0x10146ba8c3d166a)))) (q (q (q (w 0x25d4553894305fe 0x17626bac08b12d2 0x2c0c4234e858b22 0x3a262028d689d0f) (w 0x3a2e4258843070e 0xcde08c83370881 0x972746c9db0299 0x243466e4e8f845e)) (q (w 0x3a4e086814c9d23 0x2f92235c46b0dcd 0x43453f46e78116 0x1f5619887d494ff) (w 0xe9a74ac297128d 0x2bd46784e97843a 0x2ea2678c8f719de 0x25ac67b81e909f6))) (q (q (w 0x2dcc0a682f30c9e 0x1e44677808b021a 0x3a5c0aa815f0fa6 0x32dc41d88ad036a) (w 0x399c2f8867f0bf2 0x17e44594ba9818e 0x2ea433f8e978c06 0x20d40da88a69753)) (q (w 0x22c74b89ea9d33 0x2496492883a9d37 0x274ece951ccd 0x3a6c5d48e9d0be2) (w 0x246c2494ba9818e 0x1f140458a7e9d37 0x245253fc1b502aa 0x2f543c18c4700fa))))) (q (q (q (q (w 0x222444786eb03ee 0x399c4168a7f1d2a 0x29fe5d48887018e 0x2f543c188bb1b21) (w 0x3a544448e67111e 0x45d488871cce 0x308a45dc5f114fe 0x6d45084a7f82be)) (q (w 0x17c400082ce9423 0x3a5610e828d1753 0x35ba74ec9471ccd 0xfec2028c7d15fa) (w 0x79c1ba849505e6 0x19244b589430dde 0x28943254e9f8c9e 0x14cc2b5889e944b))) (q (q (w 0xbcc0d6852d18fa 0xdcc1ba81e50656 0x252c33a89f11872 0x17c448c85ef154e) (w 0x101435f4c7d80fa 0x15ac2b6848f0a7e 0x1e443c583751582 0x31f44a5894113e2)) (q (w 0x22c74b8919154e 0x2f540d181971236 0x31c16781f71176 0x222a247ce9d1cce) (w 0x35f425984bd0b12 0x5dc30a891d18b2 0x44c15081ad035e 0x5440f281e7022e)))) (q (q (q (w 0x25a430f86750e6a 0x1f842f889190bde 0x22c4c4888510ae 0x20b440a88890bee) (w 0x7dc74e848f111e 0x399c06388bb059e 0x6bc0aa82b6835f 0x6be73382971cce)) (q (w 0x6bc10e82971751 0x164415842a19cce 0x3a5c74f448f98b2 0x7dc0d18197029e) (w 0x337c48d8297059e 0x604585f10002 0x222444785f71829 0xa8406388bb0002))) (q (q (w 0x67338cdf035e 0x9a447880df0025 0x311c2fb8bf6835f 0xa86444888f110a) (w 0x41416f813f1cd9 0x6b422983fb18b2 0x1bbc0f28493092a 0x53c327864912d6)) (q (w 0x39ac1508e971236 0x8740d081970492 0x17c40aa82cf03ee 0x337c0458aed051a) (w 0x31c45d8489056e 0x17a09fce670002 0x4b40e38e3f1af6 0x17c474a8d1b0026)))))) (q (q (q (q (q (w 0xa344f684891c8a 0x337c049813f15da 0x673388bb0002 0x23da02fc4071c65) (w 0xe1c474413f872e 0xbfc44f41a199ba 0x21fc08d883883cb 0x1ecc20c88b88543)) (q (w 0x22ee22d8a848d7f 0x1f42474c48b1979 0x11b43e6498988da 0x101c3d94ac19166) (w 0x26264c488b895db 0x2ea610d815913ed 0x65c0d187191a79 0x1b9c3e94bd58516))) (q (q (w 0xce01980f08dcf 0x2f1260ac28b128d 0x2f162038a8508a6 0x25fa2d8c3d90b61) (w 0x31f6440879100f2 0x312268dc02114bd 0x136c7424c498116 0x2496492888089b7)) (q (w 0x35ee41d811b1101 0x1cc63ec88270e61 0x22ba217c2ef085d 0xe1c5604e33870e) (w 0xa3c69e4e3f892a 0x39161c4878c9a7b 0x399e4598a83115d 0x22b271fce3f0921)))) (q (q (q (w 0x5a2735c83b036a 0x399c4584e6d8566 0x34fe1458d3e9ccf 0x2c3a508c08b1421) (w 0x13fc5004e8589da 0xe442d84e95843a 0x2a145978743071a 0x16c627688ed1ad2)) (q (w 0x3a763dd810f1055 0x310a74fc15f15d5 0x326c1244ea18e52 0x229c6878c2e9d47) (w 0x250c61e4c2f915e 0x3a9e0868ad09d4b 0x3aa655b88d70f85 0x38fa755c197059d))) (q (q (w 0x28da71fc8ed0dde 0x101450e4ead9312 0x229445087c90b46 0x3abe20387ac943b) (w 0xe5e3b883970f99 0xe5a758c4070f35 0x22ca1cbc8f715ea 0x4fe1cb8791027e)) (q (w 0x2cba1cbc4070f45 0x76451a4eb38b46 0x35f60b58d7c946b 0x24d2571c55515c5) (w 0x15441d149358ab2 0x36fe3028dbe8747 0x1b12713c5f11c4d 0xb944a446c58aaa))))) (q (q (q (q (w 0x75e2fb81d69293 0x37ea75aca5718d5 0x17f46514dfb8ab2 0x32662f88c989947) (w 0x2e5227bc4c709ed 0x13243904b9582da 0x150e26485428e43 0x36f26edc2ed1bb5)) (q (w 0x13243914dbd82a6 0x11ce38a84728e47 0x2ba252cc16f14b1 0x155c50b4ae98bfe) (w 0x379e2fc8de6942f 0x376a52dc32314b5 0x17dc5bd4ddb85ca 0x3ade02b8c1a96f7))) (q (q (w 0x30be4588c2f113d 0xf241f082ef0db9 0x238c43343e198da 0x1d6c3c346dd85a2) (w 0x32fa75cc919161a 0x14d44434cbf8436 0x16b42d583949d77 0xe562e385670ada)) (q (w 0x27a2d5c08b1391 0x333a04ec09d0b02 0xb742cb409f88a6 0x2c3c541868e8b03) (w 0x1f3c03c8be48b5b 0x22025f2c78d10fa 0x32b275ec83b11ae 0x2adc3e94ebf8756)))) (q (q (q (w 0x2ab42574ec19076 0x12ac20f899a9d87 0x3b160d18d3c883f 0xfdc5fe82ff10ed) (w 0x3b261c58c3c9d8f 0x17aa48ac38b1229 0x10345874ecb88e2 0x3b3e20687aa9d9b)) (q (w 0x228a768c20f018d 0x1bbc4d78c3d143a 0x21ca4d7c91b0926 0x26bc446888f0d06) (w 0x57c0488eb708b6 0x7b40378cf901c6 0x8ec15982a90556 0x60c124826704d6))) (q (q (w 0xa2c6228ed1018e 0x7b467c80e28d07 0x99c13582a90186 0x57415b80c70306) (w 0x311476886831a9e 0x156406346838516 0x311434189af8be6 0x287611d80128d07)) (q (w 0x146275bc4051059 0x16b467e4ed386de 0x312c0a545ad961e 0x3b5e63780c69dab) (w 0x6442ac89d31bf5 0x3b6e6e480c69db3 0x1a0e3418edd988a 0x2e0e3c88cf71705))))))) (q (q (q (q (q (q (w 0xb3a76fc7b3081a 0x33040634ee1841e 0x1a0e62286831dc7 0x3b8a772c405165d) (w 0x16b47334ee7988a 0x31c52b8c5e8b5b 0x1f22774c5f3047a 0x23dc57a88f902b2)) (q (w 0x26240ac878e91f3 0x28da4c4ca8514e2 0x27e1fd8aa9013e 0x3bae4188ab70f91) (w 0x3bb641c8ab70fa1 0x20ec4168af50f75 0x3a9c71f87c49ddf 0x16c62d8888e9c7f))) (q (q (w 0x3ae271fce3f1ddd 0x29c647686ef14e2 0x27ac75cc0991551 0x29c43c18887072a) (w 0x23142d88e3f02b2 0x28f439384ed1186 0x23b43a18e5512d2 0x2f1443d45b1997a)) (q (w 0x22cc3d6888916ce 0x229447c888494e3 0x16c44c4888c91f3 0x15fc65e8a7111f2) (w 0x53a2d8c8ed0dde 0x1de455483950132 0x3ae41ca49899066 0x2adc4f587710f96)))) (q (q (q (w 0x187c47687430e4e 0x26465143959232 0x1c9c1ca89888133 0x246430f88ed0e86) (w 0x28f427688c51186 0x27c767439592d2 0x3b0477684ed072a 0x5740b28eeb1daa)) (q (w 0x24643a8861f0b62 0x3ba40638c6f11da 0x26204fc683188a 0x221c55489eb0a6a) (w 0x13b444780998f06 0x23b439388f9027e 0x57c2028098872b 0x13b4476872702c6))) (q (q (w 0x16c6202888e8133 0x16c404c84051109 0x58c0aa815f072a 0x2224202813e8133) (w 0x58c0aa815f0132 0x22c475688aa8133 0x1d4404c888d1172 0x27c0aa816311da)) (q (w 0x335c62280c718de 0x2667738c45018e 0x26204fc53b1d95 0x80c3c340999dba) (w 0x43c465413f913e 0x1a0e34f81ec872b 0x3272465c07b0f21 0x80c48a48f993e6))))) (q (q (q (q (w 0x262608682a4922b 0x19b2538c7d51101 0x1e448a466d8662 0x327625a8e70922b) (w 0x38fe45884051111 0x1e3a756ceb71071 0x33740634eb980f6 0x36a60468da89d83)) (q (w 0x212c4288eb31099 0x1a6462f4eb3908e 0x297a345c23d0d16 0x156a47fc23d11fe) (w 0x338c3d64ecb8682 0x23b434d8c1d1096 0x2d0c2c74ce38132 0x1a6c0eb86b3154a))) (q (q (w 0x1e746b988ed13e2 0x23443d387950f3e 0x103c20a86bf11aa 0x122c04c8ce30832) (w 0x27b40cc8b1883af 0x3b2c2f9441981be 0x21ec2298125089a 0x2bd45b38a850f9a)) (q (w 0x106460e86f71166 0x2e4c46946bf83ae 0x1cba3cfca851b2e 0x114c3e6887b1d7e) (w 0x2a1457a8b67096a 0x22bc637889f114e 0x1afc60e88b31a1e 0x1f9442f89f28d7f)))) (q (q (q (w 0x1afe20286be91a3 0x22ea46acd8d0025 0x1a2c2458125025a 0x1afc20c840511aa) (w 0x158c2f346bf83ae 0x22944508aa50b46 0x1acc2c788d29177 0x230c4628b2f07b2)) (q (w 0xe4472a88bb09da 0x1d4451e827f071a 0x16b46b48a850e86 0x26475988ed12d2) (w 0x2c540ea88d28723 0x11a423285c70bce 0x2f2c3a1875104fe 0x218c3f388ed0b5a))) (q (q (w 0x22cc4578d0f113e 0x379a2d6c0991d66 0x16b23a9c4590ea6 0x11ca1c8c4050722) (w 0xc3474c8341024e 0x1cb43cf8bb10dee 0x114c3e6887b03f2 0x2d9c5528b430582)) (q (w 0x1f9c2bf8a8515ea 0x23b434d889510c6 0x31c41a85ef0c42 0x19c057434184aa) (w 0x1bdc48d8153011a 0x1f3443d81f70e5a 0x2d9c552845306f2 0xd045428d6915ea)))))) (q (q (q (q (q (w 0x26460e884b1166 0x10141c886bf03ae 0xd065bb80c683af 0x3ea1c8c2831ba9) (w 0x367207dc0d702a6 0xac2239c557038a 0x1a0a2d6c1c30476 0x7040c188d303ee)) (q (w 0x1afe01d80fa8d07 0x201a396c3ab0cf5 0x26442788b109fa 0x60c0f644fd83ae) (w 0x7dc104878f011a 0x22c404c884f11a6 0x201e27e81c103ae 0x1bbc4588dff1171))) (q (q (w 0x60c13248bb91da 0x9bc5e287b101be 0x1a6c45d887f0582 0x8ec04c884f11da) (w 0x13f40eb88070e4a 0x201e469884e89fb 0x246445dc61f11b1 0x113227ec1d709fa)) (q (w 0x13f456184531012 0x23b448c86ef1296 0x75e0eb88b11146 0x36a227ec23f15f5) (w 0x2f040eb48098aae 0x2c345fe88b683af 0x1a2c202891916ce 0x21d44298d749187)))) (q (q (q (w 0x235643c88770fbe 0x1a0e46a86830ff1 0x14cc44085a315fd 0x1a0c2a781c70a56) (w 0x1304461884110fa 0x14ae0eb80990d16 0x163418785a51301 0xedc1f980b50e5e)) (q (w 0x22dc452895f096a 0x395422a84571cfa 0x2a146b48b670dba 0x1cd446d8919161a) (w 0x169612a840512d2 0x1692341c3b71c05 0x75c599852b053e 0x14c416d80128b4b))) (q (q (w 0x72a2d6c5ad0386 0x8f41588dc91666 0x169629581d70b4a 0x257420c83910f45) (w 0x26429585a51082 0x3ab45b3883a8723 0x383c06344198916 0x38ba1c8c3910832)) (q (w 0xd641a144198426 0x14ae1418a4a86b3 0xe461c88dc903ad 0x7ba20cc5530831) (w 0x154c10985a58306 0x2d0c728879e8d17 0x23b434d840511ee 0x214c4408919161a))))) (q (q (q (q (w 0x210476d87df10ea 0xe461c8809903ae 0x2a142298bb90895 0x246458683910dbb) (w 0x38821c8cbc1080a 0x12d45e7479f85aa 0x230e1dd8e828ff3 0xac246ac19f03e5)) (q (w 0xfec66748d98382 0x111e19e84469303 0x113236ac2ef0da9 0x16a19ec33d025a) (w 0x2d3c7274447888e 0x2bee68b8a5093e7 0x16a468c53511a1 0x32d258cc2ef0782))) (q (q (w 0x34607980f501a2 0x13ec6b8819719a5 0x2e4e43282f0969f 0x2fb25dcca491631) (w 0x2f1616f82dd0022 0x22ca5f6ca131019 0x22c265ac5fd0bea 0x1e02667c5f50bee)) (q (w 0x2be4671c9eb00f6 0x35c62fb8ba49a2f 0x261a6bac21d13ed 0xe84257498782f2) (w 0x17dc2fd884a9b3b 0xa6434389f69b53 0x379e1048aa48d0f 0x22e26ffc557018d)))) (q (q (q (w 0x3aec4444cb5996a 0x383e10789f69c07 0x21ea513c535144d 0xa5c7704e21870e) (w 0x2a72728c1551c9f 0xe8458b4e558662 0x25ce4b9814a962f 0x21426cec1651b39)) (q (w 0x26e64dc88b90c02 0x1f4c4568a7d0dcd 0x11ae23586de8dcf 0x22b253ecccf1969) (w 0x1f4265ac7d31566 0x1db42f44e83935a 0xcc403e83768edb 0x2102759c8490ef6))) (q (q (w 0x32ea75dc8810bf6 0x39243b54ebf8a0e 0x3b2e03d876b914e 0x3b3e29a85f71611) (w 0x2ce20c9c1931759 0x19c0e54bad925e 0x3b5609086ac80cf 0x270e2ac81871385)) (q (w 0x3b52658c5591961 0x380c4474ed5824a 0x36a462788509c07 0x36a60e08012989f) (w 0x207276ec4531ae1 0x223a773c89f02f2 0x3062606ce97181a 0x17e46224ee98402)))))))) (q (q (q (q (q (q (q (w 0x3bb603d87789dd7 0x1ff63de87fd1091 0x24a619889290875 0x98c009802103e9) (w 0x846974eef8476 0x1c403b8a949a5f 0xcc4354837706fe 0x17e445b46a985fe)) (q (w 0x376c282869c9de3 0x3bd646a80c69de7 0x17b277bc1f1018d 0x1ede28382990f6e) (w 0x1edc42685fb116d 0x160616f85809df3 0x1a6427d818d1855 0x31fc37a8c7f0a92))) (q (q (w 0x16042cb8a5d1486 0x22943aa83f29df7 0x141c55c475599ee 0x383475d4efd8d32) (w 0x1b5c35085150662 0x3bfe4248e0d87ea 0x3bfc2fd8e0d1159 0x12f4299851d1c1b)) (q (w 0x297477e870109f6 0xeac2c083fb0966 0x1b4425f451d9df6 0x1bc3294efd8a3a) (w 0x2541fa802d0db6 0x290c19e8013034a 0x109c1fd82430332 0x90e2118307090e)))) (q (q (q (w 0xcf641185fb1019 0x194e45285fb108d 0x1b6a121c24315c9 0x33dc1f9c3f31d22) (w 0x319c1f94eff8bf6 0xa3c57243f39dfe 0x154c30e824307e6 0x12fc0658b611dfa)) (q (w 0x3bec1d5851d0b32 0x90e21183fb0b02 0x29721f9c217018d 0x17ec41f451d85be) (w 0x5e43374ae590e2 0x20943368eba96c3 0x87430e808b1092 0x7dc5a584870426))) (q (q (w 0x15d429984231402 0x154412185cf14ba 0x145c4d587168cdb 0x139c0da84b305e6) (w 0x84c0cb861d09c2 0x19b42fd88ad1076 0x14cc2118a0107f6 0x90c2e78a5d0aea)) (q (w 0x2dc504466d8aa2 0x1b6c35282bc8e2f 0xbcc19e827707ee 0x1ecc0cb84e70e32) (w 0x28040fb82bb0bf6 0x93438b42bd8aa2 0x3d40798259005e 0x157c1d88e0c849b))))) (q (q (q (q (w 0x1c5e01780310c2a 0x19412e81e10139 0x72032c0cf016e 0x194504807502ee) (w 0x5cc317871701e2 0x18d412682730c5a 0x6dc36d868d0c7e 0x1b5c35085170362)) (q (w 0x29742ba853307ee 0x12cc179880d0aa2 0x20f43ce88490ef6 0x139c38c88450fb6) (w 0x87410f861d09c2 0xaf42a88213032e 0xfec52183470cda 0x173c50085d3084e))) (q (q (w 0x396c2a884230486 0x19612185cf0aa2 0x2760bc898b07ed 0x319c3bd807d1391) (w 0x84c10e821f0c3a 0x17ec10f8b82816f 0x108c1fd8c75016e 0x2e4424d85f2816f)) (q (w 0x39da05bc0b705ce 0x7861fd800b1892 0x2e5c43b8b311701 0x26cc17f889d0f92) (w 0x164c2d5814f0c96 0x2d1a126cb830116 0x12a46e0844d020e 0x17c42be835b056e)))) (q (q (q (w 0x167c10e83ab0aa6 0x22c2f88699049a 0x18742f88a8102ba 0x33dc2d5424d8aa6) (w 0x17ec63385aa857b 0x290c4cd824d057a 0x154c30e81e114ba 0xfec03280b70be2)) (q (w 0x19612185cf0846 0x15ec24d8dc90d85 0x2b942cf8531043a 0xb7c16e800f05b6) (w 0x173c032854f1572 0x2de2f680658486 0x2b94283869d1951 0xdda032c065016e))) (q (q (w 0x2c7a05bc2ff0e0a 0x19677c8065083a 0x1bc0458175023d 0x250c47d8c3d09ae) (w 0x1ef20f0c2ff06f2 0x32d42fd88491566 0x93658f84848487 0x17c412683630de9)) (q (w 0x126424b8ef3170e 0x19477c85f1090e 0x12162f9824d95ca 0x125e4248cab1049) (w 0x1b9c04585fb0ff9 0x12142a78553018e 0x2b945c38ebb08a6 0x17ec456448580ca)))))) (q (q (q (q (q (w 0xddc75983310953 0x3374045864f1286 0x154c32980c705fe 0x56c779854f0aa2) (w 0x19425784851916 0x1b9a242cebb049a 0x13860638ebb0bf6 0x2efc6858223092d)) (q (w 0x274363833d0c42 0x138410f8e431d66 0x173c2e9857d03ee 0x154c25f80c705fe) (w 0xfec75d854f18fe 0x2e1c2f987010ca6 0x114c126841d0846 0x121452183631df2))) (q (q (w 0x31a04ec06515ca 0x784371421f857a 0x15bc2b98b330486 0x188c2eb865309d6) (w 0x128452e8b870b6a 0x3be475d809d073e 0x934572806508a6 0x7864bb83f8813b)) (q (w 0x15f2121c19f1bb5 0x153c126c19f152e 0xe7c28285dd0486 0x2b9404e8a490846) (w 0x90e2f6809d80ca 0x90c2518d750139 0x15fc3db406580ca 0x16a19ec0650487)))) (q (q (q (w 0x129c177856f16b2 0x121c4b7854f194e 0x121652484a680b7 0x318224bc49d0bb5) (w 0x30f443b44e1833a 0x2b1425345739b0e 0x18760ae82b68b57 0x188e0a588d71ad5)) (q (w 0x33dc17f86df0f91 0x18d61fc862f876e 0x143e4d683b70a1d 0x21ec3e683b708d5) (w 0xa6464d446b8bee 0x143c3e6463f83de 0xbe2287c5f710f6 0x11841ec8539049e))) (q (q (w 0x145c2c3858d07f2 0x1ccc4ba84b5087a 0x193445289b31452 0x43c4d68d490c96) (w 0x1f4c45988ad076e 0x1fb4437889b1102 0x6b40e186d10a1e 0x93e19e815d0c7e)) (q (w 0x93c45785f7116d 0x3434527424f867a 0xbe63c688af1142 0x1e4421ec07b1d91) (w 0x250c2fb816508c3 0x17dc45289bd0c9e 0x143e12781650ab2 0xe142008a3d1569))))) (q (q (q (q (w 0x27044e4864d06fe 0x1ec25a82ff029e 0x229c3d6878b113e 0xbe42878863112a) (w 0x16f412785590aae 0x93e0b1833d02ca 0x21ec5ba864508a1 0xeac354832b0b3e)) (q (w 0x25d44a183f918ae 0x2704326864f070a 0x227c03d82ff029e 0x1f9c44a88a70f16) (w 0x193c4a184608a1f 0x1e445bf88a50bee 0x15642ab850f0bee 0x5940ae85f114ae))) (q (q (w 0x2b8a230c24f067a 0x22b41958cf70386 0x43c3ea8af116e6 0x1f4c3c888810716) (w 0x26940f7450f9166 0x21ea31fc1c30592 0x17dc3e6878b1d96 0x127431f850f0c8b)) (q (w 0x93c23085f3090e 0xb2c19e816502ba 0x118667b84d2849f 0x1aca287c17513bd) (w 0x2d22208c411082e 0x31a20bcab90986 0x9bc0fb863f9bf6 0x7dc101863e8cdb)))) (q (q (q (w 0x35dc33682c08c7f 0x38145fd466d8586 0x19a414989c30846 0x124c1a9856a8d3b) (w 0xe361c686ef0e4e 0x1aa61bd84570925 0x385a371c453146d 0x247c0a746e7833e)) (q (w 0x38a382c0790deb 0x222a38bc007001a 0x2ec49f47b79c8a 0x154454f47d587a2) (w 0x14be1af852e8ffb 0x2ca02cc00d00b1 0x3e6034814701f2 0x247e2ab81c31445))) (q (q (w 0x262e0378977818e 0xa0c300c6011785 0x26f655684b09357 0x3bbc1354a2382c2) (w 0x155c0e1818304ce 0x2ace5fe8840953f 0xac255ac3ab1b1d 0x34c2578c23b0182)) (q (w 0xabc1f04b318476 0x31463642af8476 0x25f45254b478256 0x2ad24becd270b46) (w 0x263445e4ab58b42 0x64427448bd987a 0x2d660f081509693 0x10aa5bac94b1879))))))) (q (q (q (q (q (q (w 0x22c77a4b818002 0x31262f88b9180de 0x31fe037808b023d 0x17c42838c4d0af5) (w 0x32d62108e72989b 0x17c417984df18cd 0x126c0648c4c9a17 0xfe42598d0a9a1b)) (q (w 0x193439989750b0e 0x1dec03d814f0c96 0x29040cf857b074a 0xedc4288d0d0bba) (w 0x17c403285070afe 0x313c4ad84871082 0xedc2204a419372 0x161c3a283f89a1b))) (q (q (w 0x2d3427384b305e6 0x1d162ee81990be2 0x3134693c49b14a1 0x34c625a88aa989b) (w 0x2c8a6b5c07b0f15 0x2b9431a84fb1572 0x1814459809d076e 0x256c24388811372)) (q (w 0x18d255cca410bf6 0x14a42a48a43169a 0x2ae42d085870966 0x11041958331115a) (w 0x19344d9873312ea 0xedc57285f10c96 0x26e430288b3013a 0x17ec4ad84871102)))) (q (q (q (w 0x161a31ac14b1482 0x33dc39989bb16a6 0x1d8c5b9864b05fe 0x22cc1bc83a50f22) (w 0x137a55cc5fb0c0a 0xbfc67b84b31376 0x1ccc5ac858705e6 0x52c3c8864b00f6)) (q (w 0x2e1c55c84b102b6 0x15fc57285f10de2 0x1814459809d076e 0x256c24388811372) (w 0x137e31a8a410bf6 0x137c2e785d31a8d 0x22cc04e857f0b42 0x26e452085fb0c0a))) (q (q (w 0x38940a544df92b6 0x56c2d94ab987f6 0x33dc5ac807b0f22 0x2ae43788b23170e) (w 0x15fc572863509be 0x1814459809d076e 0x256c24388811372 0x22ca26fca410bf6)) (q (w 0x70c76045b3989a 0x88c25a82b1115a 0x2434399858b0b0e 0x33dc1fc86db0da6) (w 0x1d122c5c5fb114a 0x16cc2d0858b09f6 0x1814459809d076e 0x46c41d81071372))))) (q (q (q (q (w 0x256c243888109be 0x2ba2c5ca410bf6 0x1e4406380690432 0x25fc037807b0116) (w 0xfec24e849b1486 0x137c08787d30b16 0x22044dc8ae5013a 0x29042fd86051166)) (q (w 0x105a26fc95b090e 0xfec5c184fb0aa2 0x2742bf84df173e 0x313c4dc8ae51486) (w 0x14a4456458b92b6 0x13042758755096a 0x1c042ba83b7114a 0x15fc51f83631d76))) (q (q (w 0xe6421183fb013a 0x313c4dc8ae51486 0x29c0b345b392b6 0x12b4213857906ce) (w 0x2b94521839909be 0x29e4ad8c4f1372 0x22b45f386b51d75 0x229405385330a92)) (q (w 0x162c1fd809d0afe 0x26e45728a430b66 0x105a053c95b189e 0x15fc57280a709f6) (w 0x256c4dc8c4f013a 0x154c2a8821e814f 0x29e1fd8c4f014e 0x1c041fd8553043d)))) (q (q (q (w 0x290c1cc80a706b6 0x256c4dc8c4f15ca 0x114725854682cf 0x303c28a851b03a6) (w 0x1c243818b0d1452 0x1d5426980b70776 0x12d40b3857509d6 0xfec2ae809d115a)) (q (w 0xcac43787ed068e 0xd6c3808cf7114a 0x2b945218399014e 0x1164ad89b9189e) (w 0x30fc75d810f1369 0xd6c38088a5008a 0x162c3e980a70656 0xe641fd809d0afe))) (q (q (w 0x313c4dc8ae51486 0x2dfc3bd404592b6 0x24344d687bd173e 0x27426f8bfd0db6) (w 0x26e45728a4307f6 0x1142fd895b189e 0x1dec2a98df6814f 0x2724045807b0fe6)) (q (w 0x1142fd870118ce 0x26e45728a430732 0x1b544ad8c4f07f6 0x3aec524809d0afe) (w 0x290c26f8423014e 0x256c62789b915ca 0x29e2548848808b 0x17ca05bc1e7018d)))))) (q (q (q (q (w 0x1c6c63b416789be 0x168475d8379076e 0x2a842eb805b094e 0xbfc022857f09be) (w 0x29c2a88653096a 0x313c04e81670a9e 0x3aea02dc95b1372 0x129c2298a49175e)) (q (w 0x12d402d84eb0ade 0x153c3788653014e 0x2b9426f81670aa2 0x26e4627809d0afe) (w 0x20d2022c04512b6 0x74c153405b845e 0x29e56e8bec813b 0x1d020b3cc671321))) (q (q (w 0xfe210fc00f0022 0x188c4154417876e 0xd5c02e44a99d52 0x60c64c44df8a52) (w 0x243a294c29309f7 0x137418e8309004a 0x15be06f8ae689bb 0x238a2bac165059d)) (q (w 0x17042e2872f176a 0x2c344f8856d09d6 0x17c41db8919154e 0x16ce20683f48b17) (w 0x2a9c5d089f11259 0x17c46d58da28c47 0x194e2f889e08c6b 0x1b622bac21b0ae9)))) (q (q (w 0x395a35ac487083a 0x117c22e8441066e 0x2a1c18082f51366 0xcde1988b3d15de) (w 0x1b5626584c50e5d 0x1b660b681710a35 0x2cf436a82d1066d 0x2bbc51486d9076e)) (w 0x2dfc3b843378662 0xfe236cc1650dab 0x1c06220815106de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,2801731),(2,14794586003383372562438),(14,15975195640698048151559),(25,693326214350858749360329588742),(26,58492806812863093263833902528308846606),(34,1572993),(39,126033247002113479417102347),(40,66497229585940075653529739),(42,1071953480082833547),(44,8781523974182225010827),(45,8855274888140710928435),(46,8781713157805590659276),(47,70375254482969),(49,47189622319125794414170373024674619398),(50,1121528813466951794),(51,8633859946850014077069),(73,11678122127),(74,12215058583),(76,1117014766332076160),(78,1414190210337841178),(79,14020102025498220666909),(83,1116998272919207993),(91,1360182748199043086),(99,1425454),(100,16443654361),(104,3122240455364267479428002563906189049081307153),(114,1058469622188753101),(115,13577312604388663763017),(124,36558171682014199202284711022618157201),(125,55616380669045303061651592),(136,8855509141299683492042),(142,75264524673638461812965552),(143,1071953479478657070),(151,3959832602),(158,4722911482201734832153),(159,8855473062466562695215),(179,8486367013418729734158),(185,1819509228529090594),(191,13208386729564038815814),(192,1324114368627269638),(198,1085498367650955449),(201,8781690607368437637255),(208,576522881220673583),(215,7158165463548002771082),(221,10994520702001000833034),(222,262473513392659557448776171530),(223,10994736881380184383498),(235,614090803521227667738425557089),(239,130845172359183),(240,19260915782),(241,576487143736950822),(242,131956831289415),(255,576496489585786897),(261,277328793864097632646026510352),(271,107212048482320),(281,576524531696156722),(282,11289668611578937106450),(283,34458075451054643992690706),(284,11289920815357093109778),(289,136905372475507),(292,1089973376754573478),(294,8892384613398990160057),(295,75263934175141379588759681),(322,247607352773361936419642425368),(323,74957828291419568188260376),(336,1117012566838542363),(343,4908922547125553305353839227265162),(350,126452159414319),(351,1441220604597829680),(358,24092753990),(369,14794739153262386675778),(380,1090003066655211634),(387,15436677319),(388,13423403142),(389,15436669062),(397,70730462473201304657821890),(399,8781695141208057913538),(411,576529479498555483),(412,12175328519691929477130),(414,1121528813467476097),(415,7302553858654636807934968194465862),(416,11677868097),(417,119860459298954),(418,128656552321162),(426,999919527894032538),(428,121510666264714),(454,15200693639617891115056),(456,614087780911355058662230925409),(458,481935193276653582),(459,981868288160776281),(462,1085484072456175761),(465,1085494517279621265),(467,1121502421899804825),(479,12470512453668838203410),(483,119860996235410),(484,133055135768722),(485,133055538421906),(489,921139219441970303187357696050),(494,124523639479311455545344020),(496,73148646162831085275332746),(497,16443654355),(498,9187577550176569983128),(500,1103503417291497651),(505,132504104607790),(520,123314123386405014953541657),(523,188024206614598),(524,132503433502859),(527,72846082666534653650010265),(528,1121515617918664857),(532,247613398103517356855681761295),(534,1657393389933232205),(535,9150593986187239162008),(537,1121530462131069129),(542,183626025984017),(547,8634076146574324023435),(557,123159933321309),(560,13208904652867035258978),(563,123314123386407213708361757),(565,72543592659926356606214158),(569,1058470171944280203),(570,2515266406971510306941989988876316),(574,995415927595483293),(575,16108069085),(576,68010268680575800996765841),(578,68010268694098697728360642),(583,606664070348887064720000237722),(587,9187577550726460014753),(596,157244794028188),(603,67133518578307852735244229908848017442),(604,194621209362531),(605,194621209395299),(607,1099011914909565140),(608,16242229475),(609,16242262243),(618,108816532174566936611143718),(621,75264598465117808737321139),(622,71032915320553545561235631),(623,8781713157805590659281),(624,1085495615113519274),(634,7627077366491404415415201427030088),(635,36271648864101102147436578),(636,1621361844068098120),(637,8228121656369522016431),(638,1094498968963309715),(647,91812442529806),(654,1085492319867273425),(655,72846562340433964538658987),(657,28790374470),(658,131406874632330),(660,9187482958089170583727),(661,13872528070710124879897),(663,8929282592500579123370),(667,153825742750172195952898288657786420150278),(673,33853944816841031007174690),(674,4103505916690493054526937070523963172245274690),(675,13429788193594314162220),(687,14942313105852063088706),(695,127005875183763),(697,12323479010009252757518),(698,123708011643025),(704,16376553667),(709,38385981672580284458962755753580372016),(711,123616834470152191827386402),(722,1071957328440713386),(725,75264561508574317994705080),(726,4827795385798770404393713549787270),(727,13724918087124272185396),(728,123153624801369),(729,188024609194009),(741,4746633559130934264095341299482778),(751,6912868366),(754,19194404878),(758,136905372664001),(759,3539072),(768,8120705080),(772,123315193419175524892934208),(773,14351864145614343323654),(774,297140974714950986839901093940),(775,14499438098204019736582),(776,1825580289944514897476308764278790),(777,15532473782929018912775),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226665943074),(781,3449143),(782,123708011659425),(783,3514655),(784,3547451),(785,38690090848689662831632432),(786,1747451634491162658),(787,1769969632628015138),(789,3350793),(790,1787984031137497122),(791,12766182812690930163783),(793,3481873),(794,1040455773703233702),(797,3449113),(798,3514649),(799,69822624248208378479124497),(800,1612345298024587311),(801,282270278373146871828672757766),(802,72544183234974736890994813),(803,3416349),(804,3383583),(808,2343067),(809,1004408831521112206),(810,1805998429646979106),(811,14499591248083033849922),(812,120897341779946266543521856),(813,122106267599560895718228032),(814,3187043),(815,8191345281051921670291),(817,3186987),(819,163425616307353245215308726278),(820,136904701575351),(821,4722659243236857823246),(822,96722588838731329404018753),(823,2029367053930761338894),(824,25841342136334),(826,3547439),(827,297140974715023048830643175458),(829,188023401283666),(831,1425536),(832,3350835),(833,13651108587333000847410),(834,517946396431958054),(835,136903694753952),(837,132503433502890),(838,3547447),(839,1117019159747502185),(841,70372704010266),(843,1121529913046376658),(844,15705358563),(846,1121523315909255343),(847,1171584),(848,3481963),(849,576496490189815822),(850,3547457),(851,14647165200672710262850),(852,1585337444088897613),(853,3318091),(854,124804368777350),(855,80273610948643),(856,14564253847),(857,15052993570294320398402),(858,75264598438093462060130521),(860,80273610948709),(862,1504264404861722698),(863,6789108968389319221393),(865,98417969029258),(866,1094503917638443208),(868,2312442310028077872559061452996626),(871,1035908187906162790),(872,15973753051),(874,157240632934428),(876,10552551026191699771420),(878,103371348917792510858502232),(879,1558314196654506013),(880,1094477525197996179),(881,1711489362825191531),(882,3514715),(883,1089973376687415471),(884,1103452285570842680),(885,106114684551321),(886,1089951383434608754),(888,1121529364297220297),(889,1121523863517585497),(890,26391433527310),(891,1080944184179867760),(893,702641815480746012),(896,12766687287315840778266),(898,26391433527313),(899,12987624806370683912289),(906,122060489121946),(907,10201784459),(908,1094477526137757862),(912,277331515939597768003812868140),(913,37480832969660159670714402),(914,1116972981198831736),(916,3022976),(917,1053922586415644778),(918,188030649163864),(919,576524531696156754),(920,10220333918252827754502),(921,3416435),(922,3449203),(926,4464634540575601393744),(928,657604719695413264),(931,309521584144435491191459954722),(932,1117026313418997970),(934,8929296118144344219787),(935,68725987041360),(937,4722929496601251242072),(941,22952075352),(942,19193880587),(943,16443654365),(944,1121530462130938039),(945,19193348113),(946,28723617905),(947,576519583088468048),(948,14942407690241203339330),(949,4868357726706999575875812679983118),(950,940931153109909575861313175617),(954,2343055),(958,12987624852548561412188),(971,136904701575321),(975,307039356319764441215623823388),(976,684627416971264024),(987,1089994264790581329),(1002,16617236416925606785221221818539524102),(1016,4722929499350030319681),(1018,109420847483397314911485994),(1019,128106058088608),(1020,13355960682153648021546),(1021,75264524673613721593307307),(1022,1121528813870252208),(1024,481935743770664977),(1027,1116998269295067184),(1028,1058442681200550027),(1117,1932180594215043192),(1118,4243215057748501331982),(1119,864786795631353905),(1120,19193798731),(1121,2332724717515814161207132285911046),(1122,196819561537571),(1123,121510599205058),(1124,9150233644884560453681),(1125,9664692239),(1126,183631797157902),(1127,70374650421263),(1128,70726772642440921022529588),(1129,8590467120),(1130,1071958427885158542),(1131,19193880635),(1132,842270998598467723),(1133,3449209),(1134,1008908577555570715),(1135,13208386729564038815782),(1136,3383599),(1138,13872496542763753201752),(1139,1035947773545725979),(1140,136349643186265),(1141,2891790),(1142,3383424),(1143,132506990665936),(1144,101167352135815),(1145,576527280542253112),(1146,4280162589088898326542),(1147,70375254458448),(1148,7707625169460474217495540242219042),(1149,3481959),(1150,4722884455657577693222),(1151,133603213631638),(1152,9187564047072457326768),(1153,4722911475602852986905),(1154,136904768684185),(1155,117269494144199087408644130),(1156,576522881690370096),(1157,222849156487367541195838472207),(1158,3547423),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,828762948495417479),(1162,4612194984013112664081),(1163,576522879072927791),(1164,3506304),(1165,131951059804241),(1166,70372502724658),(1167,129205167054990),(1168,8855509141299683631306),(1169,130857723322563),(1170,1288149352678653966),(1171,1080955727306866742),(1172,3948017612972844777486),(1173,11142315338119512449038),(1175,8965991420966902775942),(1176,8302025745496863408282),(1177,2028478672963555933725056765018140),(1178,1044962122311065775),(1179,1121523865665077401),(1180,70373106647054),(1181,86319984803898),(1182,563009333559427101),(1183,2028448957264014187361744988487686),(1184,3514721),(1185,3481935),(1186,70374113460238),(1187,132504104665248),(1188,8892344075503443116185),(1189,3514703),(1190,3800389597394148646926),(1191,136904768422005),(1192,222108463186019),(1193,873801142584434822),(1194,8590680093),(1195,3416379),(1196,2580767),(1198,981864992377716826),(1199,80273610948732),(1200,864771402066083904),(1201,1008886590141939808),(1202,837749804301860922),(1203,247613398103517356856889933858),(1204,3440768),(1205,3481903),(1206,107214867234971),(1207,122060556427459),(1208,157783609983014),(1209,30790016876570),(1210,3449175),(1211,129205166784558),(1212,5906153498),(1213,3383639),(1214,38690238458685343916294169),(1215,63228026224654),(1216,1013431976713723985),(1217,20871577670),(1218,819735405792378934),(1219,4722830383870988599310),(1220,172627285393437),(1221,129205165998095),(1222,2810191),(1223,22482190406),(1225,1040432131183337622),(1226,1117015865104736310),(1227,1121502422369616022),(1228,3416445),(1229,72846082666534654858248352),(1230,9150593972441799458873),(1231,783706608773414958),(1232,56630754623505),(1233,14315123807345938333762),(1234,136903694680231),(1235,8781708627814328426662),(1236,1062978718233223343),(1237,8120705049),(1238,19193880605),(1239,15503966254),(1240,508960090112999438),(1241,3416411),(1243,1094503917571162290),(1245,1121524408642306150),(1246,68010194857576208979460249),(1247,2744607),(1248,5369282574),(1249,136904701427887),(1250,133605831188693),(1251,1121520015226888345),(1252,5906153486),(1253,55497419007053436558229601451265015874),(1254,1044962120432017583),(1255,1040432130981970062),(1256,8781492448434473517195),(1257,130857387450534),(1258,13208413754460270542886),(1259,8634085096041432768608),(1260,66196252509633430609363084),(1261,1008926173768187931),(1262,8781492448984833335435),(1263,26391433494542),(1265,1071962826468614286),(1266,1035930179346415643),(1267,136904701575361),(1268,8590147598),(1269,1048590),(1270,842274297670213779),(1271,1085498366644265136),(1272,3481969),(1273,8929296115395498295479),(1274,1116994972370542650),(1275,136902151110816),(1276,16108069073),(1277,1414189110826229786),(1278,6494024117452704669832),(1279,1085498363892047977),(1280,1085498367785369776),(1281,1085498367784984752),(1282,8486484158686758821927),(1283,10478164980977407041555),(1284,264949393987766175309473398790),(1285,11142315338119445266446),(1286,9150639008432972570679),(1287,13651153631026661179442),(1288,481917599077490726),(1289,1116998270905163831),(1290,9150639005139001606187),(1291,8670811983992216232071),(1292,136903694819512),(1293,1071985919098314891),(1294,7158178974346951868550),(1295,1071985919098216587),(1296,113643749955255696299327544),(1297,68010194857576208979402897),(1298,1292596318933803034),(1299,109412398870107955571154991),(1300,3416427),(1301,1071952929722867854),(1302,70372704010282),(1303,108208048306936699987705926),(1304,19193520154),(1305,14564253830),(1306,1080969473349263407),(1307,1711436585461702748),(1308,6789226069126590644358),(1309,109416051325434550532440138),(1310,3449191),(1313,1121520016837673154),(1314,7084387452663326171179),(1315,1121529363693240532),(1316,1013431426891710658),(1317,13872528070710124806169),(1318,8634112159971199967296),(1319,6912868369),(1320,16712106200),(1321,1914089222441615402),(1322,381132868086438622484051445136945460682762),(1323,16040878255),(1324,247607957310063223078939344902),(1325,136905439715529),(1326,1085491219483205826),(1327,1094477526070509718),(1328,1013431976446238880),(1329,9150598492535645274264),(1330,1585320401054597185),(1331,1094477526070542490),(1332,1013431976714641568),(1333,8597196170325097259168),(1334,954875284208885897),(1335,1121502422369714342),(1336,8043338924620746301457),(1337,8855450587357031080093),(1338,133605831123122),(1339,8966135555399117086874),(1340,819750799357165583),(1341,1094498968359362743),(1342,16644964481),(1343,1085473625417654417),(1344,8302034753246612430993),(1345,563016481593032760),(1346,70375254491224),(1347,576519582350270546),(1348,247615514018863101733507317766),(1349,1071983718934585510),(1350,3959767066),(1351,3959767069),(1352,30790016974862),(1353,175930249584696),(1354,247615513981974117185715519494),(1355,15906717917),(1356,8670992143371883397274),(1357,1085498367919587521),(1358,13356005721448725102666),(1359,71031550081334360990408842),(1360,1121529363693281496),(1361,8590729289),(1362,8389140528),(1363,3473536),(1364,563012083009781840),(1365,544757696257672149703024853132),(1366,1013429226861772953),(1367,1085498363892015185),(1368,7626978365444732941555844298317849),(1369,12618554836696934580288),(1370,1094477526070108243),(1371,19193618461),(1373,238048025960486),(1374,8590319642),(1375,8929061901822569136274),(1376,1080949679992873053),(1377,193521630584924),(1378,1121529362955043000),(1379,108211921663782136115421254),(1380,130857387704518),(1381,1040432681274515591),(1382,2744448),(1383,70373710807054),(1384,1048602),(1385,1048593),(1386,136905372663992),(1387,170436717895730),(1388,133606435250374),(1389,116009685147786),(1391,1058448728716075162),(1392,1657386792527921249),(1393,1094503917571096746),(1395,127005875183766),(1396,193522167455817),(1397,106115221422225),(1398,83571206004825),(1399,3408000),(1400,842273747041968275),(1401,172629432950834),(1402,576529478290440221),(1403,562999985562935343),(1404,8590680123),(1405,136905439813848),(1406,1121523865061171353),(1407,70377133736044),(1408,8590655558),(1409,8590778456),(1410,14563672167),(1411,70377133670492),(1412,576529479565672540),(1413,56831271429371022594851248245039448098),(1414,3514711),(1415,576527279736946744),(1416,1558304301117038618),(1417,1020120928945452853645913292880),(1418,2454431560583041301546289728946210),(1419,8302034751047320412305),(1420,8966171584196203208917),(1421,5369282577),(1422,576527276448301081),(1423,136905506881749),(1424,767614105377480493572137730062),(1426,9187564047072457400504),(1427,2535600816102142132265419658395682),(1428,109413756493959),(1429,136904768684215),(1430,8302034753246813225063),(1431,544999334170386520),(1432,842274297670353043),(1433,16175161566),(1434,188024206442515),(1435,13208413754460270772294),(1436,8633918497494601515146),(1437,100617193570454),(1438,8590606406),(1439,14161018950),(1440,15089733922307694616582),(1441,1441220608355999797),(1442,136904768684199),(1443,70730351788215666627207306),(1444,8781690634857772146863),(1445,16175128798),(1446,1121527164602958040),(1447,9187564047075142066402),(1448,15772475614),(1450,8892344075504718160017),(1451,172629432950826),(1452,45084674572302),(1453,70375254491216),(1454,13577366650333239771233),(1455,1558314198265192477),(1456,3800277004654618165262),(1457,74055672641000129959452838),(1458,14020966716625669070901),(1459,68725987041368),(1460,8966198612941531087050),(1461,891425031574052344718624047176),(1462,117269494144196338226946082),(1463,1121530461929537689),(1464,4722911482202137485337),(1466,235852157026318),(1467,7583834159),(1468,238052857880624),(1469,563012083009585200),(1470,17780452892580513814275794922415415330),(1471,2342929),(1472,8265145767050023076014),(1474,14942272563556993163270),(1475,1013431425616593053),(1476,238052857880632),(1477,1441222253865246745),(1478,8929066404873044705419),(1479,40686628061198),(1480,130854300205071),(1481,1080980472493310064),(1482,30225285546890752019488778),(1483,1558314197728321565),(1484,297139463225707137219013705794),(1485,247613398103512853256054390794),(1486,819734303528853558),(1487,1013431975707648145),(1488,70373106712624),(1489,12507189738243388162054),(1490,576529479364337756),(1491,133605831155925),(1492,136902150955153),(1493,103373709565070952723218466),(1494,601709588411321238805166506118),(1496,777460802746692388027759951914),(1497,28790423634),(1499,1085463728873414798),(1500,601709589555177022105088229570),(1501,8966176092743431454914),(1502,22953009234),(1503,101167352135857),(1504,1269888),(1505,8590467128),(1506,133603750527158),(1507,8892402596457726746766),(1508,1085498366040080493),(1509,68727597850716),(1510,23018553358),(1511,1630361895557619754),(1512,589325654546643882297691291803),(1513,8670987650769452613770),(1514,1121502422638190769),(1515,7084126238389259730973),(1516,73450951463264434129682626),(1517,247615514018863101183751503878),(1518,30226503176130749656219666),(1519,127005405601962),(1520,544755278406032920444406988938),(1521,8590147601),(1522,86447125308448151752818735),(1524,136905439772884),(1525,873796744135131270),(1527,710650429112027053534472577049),(1528,14020102025498824892461),(1529,562985691509047338),(1530,114852675792886373922201692),(1531,70375657046030),(1532,1666395641519816795),(1533,1040432681274695830),(1534,188024206614616),(1535,1711436585998639196),(1536,235852962422872),(1537,8892402627796627103889),(1538,71939757254709658328088714),(1539,2089335797133173826439968242941962),(1540,13651113095329869160503),(1541,9150679564477508780242),(1542,16107962497),(1543,22951952391),(1544,72846451619420630209118346),(1545,1071983720074961031),(1546,132504104657056),(1547,183624683593798),(1548,166029477404714),(1549,599230082477696399194557923467),(1550,70376328274008),(1551,8486511180284925698087),(1552,1085496717980950733),(1553,1085473625417711761),(1554,100957481266341228285886534),(1555,157235599204378),(1556,1630361895557636173),(1557,1121530463808970936),(1558,1414162722278776874),(1559,916150591401302634678472015922),(1560,8670960626972128403595),(1561,1071985919098724522),(1562,1071983720075436198),(1563,2028448957264014187361744988528646),(1564,1504258906900520977),(1565,8929066404872709161106),(1566,183625354706958),(1567,1090000317541212365),(1568,69520614073150672412409991),(1569,13577380161131920097297),(1570,1048623),(1571,1008885488952279121),(1572,122607962996751),(1573,1080966175620202523),(1576,13577366650333306880080),(1577,1504264404458881038),(1578,183625354657806),(1579,12323506031599903391758),(1580,1080994768225058986),(1581,8929021365024385925136),(1582,824256600088977543),(1583,136355751149746),(1584,1085464278964977830),(1585,1071983720075149446),(1586,8966189605742276296870),(1587,126456722677824),(1588,8966189605742343676070),(1589,130854300278954),(1590,8634076146023963771018),(1591,15772401839),(1592,101716571013262),(1593,9003105614084372316335),(1594,72846562326919316359364784),(1595,1504261105521393734),(1596,1504261105521393678),(1597,8670987648018593210506),(1598,8043429002661145018415),(1599,130853696225295),(1600,8486321992267675230262),(1601,53198639723788536736989320),(1602,30226503171627150095958022),(1603,8781708649256550097071),(1604,8302034753246612160653),(1605,121510666248348),(1606,8892375581457703624870),(1607,1013432525933666450),(1608,1071953480082661511),(1609,96218677125255),(1610,1013426478418247825),(1611,1071953480082710663),(1612,67404772608979124358602918),(1613,136905439510695),(1614,13208413755560453562471),(1615,8781704123664945242278),(1616,1071985366658392239),(1617,13577348635934797389872),(1618,1071953480082866191),(1619,72846082666534655126831298),(1620,596757224935116684842315038896),(1621,1414189110826254383),(1622,8191345281055680061597),(1623,13355929156955920621615),(1624,136904701657263),(1625,981901281160921287),(1626,1121528812058198169),(1627,16644833409),(1628,1116992773347287094),(1629,1121523865061171383),(1630,136354475475033),(1631,106115154313361),(1632,106115154436256),(1633,134704335896755),(1634,196819561537574),(1635,131955691233424),(1636,128651182694475),(1637,1053965468308422745),(1638,1089994265327452249),(1639,136355549028477),(1640,130857521504398),(1641,1121528814340227248),(1642,1044958271201542233),(1643,15503966383),(1644,8265141259598346535005),(1645,8302021228151058964634),(1646,2342959),(1647,12953264273),(1648,175930249584688),(1649,119856432152666),(1650,68727597858924),(1651,73146875099735434166681735),(1652,70729023428980979499384970),(1653,1071984270166769849),(1654,122407428958636501195309075),(1655,79173159493713),(1656,702640715297726552),(1657,1071953480081793039),(1658,119860794843274),(1659,15436054599),(1660,101167351849095),(1661,10035389090458142646279),(1662,9150675058121249792105),(1663,9150639029324163661929),(1664,101167352135855),(1665,1013430877135913114),(1666,1117026313418793143),(1667,9150679563924799946935),(1668,8892393620598513311920),(1669,8560307186325449662528),(1670,1558308699096301594),(1671,1090003059340124272),(1672,9150566931049000927325),(1673,128656887865482),(1674,9150404784419448447030),(1675,119856432152635),(1676,13872496542763753201720),(1677,8965959893569615552647),(1678,15089733908563463725062),(1679,8191345281055143190685),(1680,10478165006266375741451),(1681,3514415),(1682,1094477526137757831),(1683,1121530462735163601),(1684,136903225057464),(1685,9187491977930661314694),(1686,1103498469489172659),(1687,8781474434036232544391),(1688,9150638968851158327395),(1689,8670987630975357599883),(1690,111834825837838182355058738),(1691,999919527893614667),(1692,1040432681274720431),(1693,1071983720075288710),(1694,1121529363693052087),(1695,1121529364297031863),(1696,1058472918978617519),(1697,1071957328440713358),(1698,196819494387750),(1699,136905439903928),(1700,136905439895745),(1701,62476251402708055010567875212901515298),(1702,1013416031379914905),(1703,123708011577497),(1704,8781690634856765448326),(1705,1396179110363332663),(1706,576524531696025650),(1707,101167352111254),(1708,100617059246230),(1709,70374851567630),(1710,1071957328373358734),(1711,119857236893723),(1712,8486484121854260568154),(1713,1008926170479853643),(1714,16175194158),(1715,8633913996085943459883),(1716,66526963761232),(1717,131951059927055),(1718,463901001410535438),(1719,9150620988537844391975),(1720,68727060914268),(1721,28455182449),(1722,136905372475552),(1724,1441222253865263129),(1725,119859250692123),(1726,1819518574713471015),(1727,3221610534),(1728,157236270161967),(1729,14942159963120948363279),(1730,576496490189807633),(1732,109412398870107956040917039),(1733,66524816007216),(1734,16644989123),(1735,1099011913835569335),(1736,563012083009323025),(1737,1071953480082636935),(1738,238050777505848),(1739,122408351372412926619615298),(1740,19940793260981850140194676532354359330),(1741,123315045737123898500644930),(1742,8302034751047320739985),(1743,837770698042949747),(1744,8781695141208057848002),(1745,8781690634856228503694),(1746,123617129618052973334986786),(1747,1071983720075149463),(1748,7158178969948368552070),(1749,1040455773703159951),(1750,1914089222441812010),(1751,2535600816102142096239371418501154),(1752,14351864159359312551942),(1753,1121530462734844057),(1754,563012083009732650),(1755,8892402629996791070865),(1756,8892402629995449114800),(1757,1013428677374115933),(1758,8302034738949739716753),(1759,1657386792259166225),(1760,1094498968896159890),(1761,70375254491153),(1762,170435509936178),(1763,1071953480082833423),(1764,16175055023),(1765,792729753094307879),(1766,576529478290374685),(1767,3959832605),(1768,12415934529),(1769,576519582752784426),(1770,6510092344),(1771,70373106704409),(1772,1013430877135978650),(1774,68010194893609404044935313),(1775,8302034753245873905809),(1776,68727060570159),(1777,72846562277375322143342768),(1778,247607957310049708431095586822),(1779,68727060570129),(1780,576519580135342127),(1781,75263934305757315601023136),(1782,75263934305757314929655965),(1783,282281160218219465731658104847),(1784,1085497268340654256),(1785,1089998668676251814),(1786,8966189605742276034694),(1788,555396320233986056471815510634630354583562),(1790,4612203994514123972650),(1791,16040943662),(1792,576510784445046832),(1793,1080992568462647392),(1795,4722884455657577725994),(1796,123323642009942486707617830),(1797,59485386977857125842466693992000307234),(1799,136902151102624),(1800,2028404388097315963414624241598479),(1801,1085495617529675970),(1802,58829979476015),(1803,1089973376754573487),(1804,75263934305763912670789792),(1805,9150404801458388541468),(1806,13651153631026661253170),(1807,1117012562409168989),(1808,1080983763846643793),(1809,70376328011793),(1811,8228076619823022727303),(1812,1116971880478531599),(1813,1950129011758063633),(1814,70373106638865),(1815,1071957328440713355),(1816,71937543393199438946639920),(1817,1090003058870198353),(1818,9150404794861318774800),(1819,66526963572791),(1820,95666102083601),(1821,3383343),(1822,8781713157805120503947),(1823,1117024664016519257),(1824,1080969470195408960),(1827,183623811121199),(1828,1080983767806246939),(1830,136904768684089),(1831,106114617442457),(1832,106114617417881),(1833,576519580135317530),(1834,13356005721448725102683),(1836,1094501715594903735),(1837,130857454854339),(1838,819708464603004982),(1839,837769592356388891),(1840,66498483964537087903039633),(1841,972878135564640406),(1842,130857387704515),(1843,9150675063618673508408),(1844,2434178864865653283477311055216692),(1845,1053944575707963435),(1846,8265010642565104599184),(1847,1071983720074887207),(1848,1612355194636263522),(1849,136905372663961),(1850,1612345848115945519),(1852,13651108582384392953911),(1853,72539681625894416395173932),(1854,1053962166686457949),(1855,986403777450582091),(1856,13355319310),(1857,1288165843339771995),(1858,4722911480553876947000),(1859,1035933476002136128),(1860,8120967248),(1861,1080987068757123136),(1862,10552546536335631712270),(1863,1396179110363324454),(1864,3547183),(1865,157234122432526),(1866,1085498367785361601),(1867,16107184225),(1868,8855491099955487432747),(1869,12987588770975521185884),(1870,981886983817609243),(1871,106115221364881),(1872,576522881690107921),(1873,1121529360605970615),(1874,233653133770766),(1875,8590417949),(1877,106115221479584),(1878,1117015865373171770),(1879,1080947480969617497),(1880,837753100084912186),(1882,124806986326186),(1883,1008908579233275962),(1884,136349106503695),(1886,157244794028156),(1887,1121528812863496375),(1888,2343086),(1889,68010268644552503817666713),(1890,1121529361075724465),(1891,1540357531028578392),(1892,1504264404861067278),(1894,576527279736684569),(1895,563013732679901276),(1896,12953460782),(1897,13355929156954108542991),(1898,1022419930287661190),(1899,15772401710),(1900,1040432681274704047),(1901,16175054894),(1902,121504424403051),(1903,1035911486843617401),(1904,106115221545120),(1905,106115154313262),(1906,544999334170386529),(1907,8855473083357954695207),(1908,1360149214235320362),(1909,8389402671),(1910,102264245534735),(1912,133049564938337),(1915,1071953479747092526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234a381c2f31be5 0x1ac42ee4709808a 0x31ac167471b84d6 0x1d162a781c3042e) (w 0xde04780370161 0xd9401e8b871445 0x2a9a057c0af0162 0x120c730436594a6)) (q (w 0x25245c3841e8eab 0x24b622c849091c7 0x15ea4adc0451231 0x3724c8c4ff0aa2) (w 0x9418440dd87d6 0x14d42fb8afe87d7 0x2dea4dcc5a1136b 0x233427349e1870e))) (q (q (w 0x2f7c0fa81a300de 0x96a466c1870ab2 0x32c1234a3f83be 0x245e30289169483) (w 0xfaa212c425162d 0x26440f984e3063a 0xc762a984ff030e 0x13521f5c15711c5)) (q (w 0xcc41b244e384ae 0x238e0228bc286cb 0x1660f880590121 0xbc452483df0635) (w 0xff420186b294a7 0x17f451088189573 0x1d0c5584a219042 0xdf43594ab18d36)))) (q (q (q (w 0x2ff44094add8706 0x2bfe2fc8dcc95cb 0x268a1cfc39f1491 0x35aa1c7c38f0726) (w 0x694058439382ca 0x1e2c4018215059e 0xe4c037807b0116 0x2c5e1bc8393808a)) (q (w 0x2b1a591c42314f9 0x321430a83170dfa 0x2b1e1dc83310666 0x2c8e4328b231491) (w 0xda44bc83fb0d0d 0x26b432589b3087e 0x21ec2318e49008a 0x109c3434b538f9a))) (q (q (w 0x22cc2438b5296e7 0x2f6444f4b5394fa 0x1dac4e488af05fe 0x290c43d836308d6) (w 0x12b42578b2307f6 0x21943e688b316a6 0xd8e53e8379162e 0x229c36284bd0d69)) (q (w 0x10fc25c85e10a2a 0x2a544d181190cba 0x25d444f83f5075a 0xda445789b31452) (w 0x1934180830f05fe 0x53c4e4897f0c96 0x2c5c44a87e710c6 0x108c1fd848710f6))))) (q (q (q (q (w 0x1a1c4328a43068e 0x21946f688b3008a 0x222453e836306f2 0x4ce04d813286c7) (w 0x4d20bdc17b09ad 0x200a09ac0d307a2 0x229c62b81b70ab2 0x4e4231887b01ca)) (q (w 0xfec52183f50756 0x191c1bc8865094e 0x25d4030864b009e 0x53432789430c9a) (w 0x4e2027c5f10216 0x29f4459804f08a6 0x1840a6864b0c8e 0x42c58b81650f16))) (q (q (w 0x1141b1815d0f9a 0x1b4443d404f9112 0x18209cc43f00c3 0x1f34085813908c6) (w 0x13c459804502ba 0x42c0a6864b1366 0xd8c0ae87cd162e 0x2722027c889008a)) (q (w 0x4d2030c315061e 0x100407883f50136 0x1841bf855f01a6 0xaec44a88630cb6) (w 0x5743e681650f16 0x29f42de81630f5a 0x25d431d864b0c8e 0xd8c58b814d0c9a)))) (q (q (q (w 0x3c209ac889008a 0x3c209cc4a707f6 0x34c09b46b58802 0x5743e6813788de) (w 0x192c32381630f5a 0x1b460228b17029a 0x14042438a490271 0x9bc36f85dd10f6)) (q (w 0x3c407783fb07e2 0x182c067813310ca 0x268c5c7830118ae 0xde444a87e710c6) (w 0x5743e681650f16 0x191c02781630f5a 0x193431d864b1366 0x2c5c0a6864f1286))) (q (q (w 0x29f409a86d1008a 0x1841bf888906c6 0xd8c0b2878b162e 0x2862027c0451112) (w 0xdfc3c540cf8592 0x26c09d40ef82ca 0x1acc23780d30d6a 0xddc1808d1d0c12)) (q (w 0x193c323863b1286 0x1840a7864b0c9a 0xaec44a87e710c6 0x58c3d681650f16) (w 0x29f407787cd0b7a 0xd8c0ae804f162e 0x2922027c0451112 0x121c22684a3019e)))))) (q (q (q (q (q (w 0x57443281071c92 0x29f4022888906c6 0x1b22030c04f0656 0xda44bc8b590802) (w 0x1eb444a88630862 0x26e2bf830d0692 0x26a067c15d1915 0x5743e680cf140e)) (q (w 0x192c32381630f5a 0x114c0228b17029a 0x26e2118379094e 0x13ac280817f113d) (w 0x10c419c8a4706d2 0x22bc21182ed0692 0x13c0ae809b1916 0x1840a6864d147a))) (q (q (w 0x129c0228363162e 0x222453e842306f2 0x2da419f889e8137 0x22bc38786fd0976) (w 0x10041db86570abe 0xcc44bc8b59114e 0x26c243887b06d2 0x225443182eb061a)) (q (w 0x29f42de81630f5a 0x28f402783490656 0x2c5c030814d0c9a 0x26e444804506c6) (w 0x1914067c4870909 0x1bf419f84bb0a1a 0x195c2af86590e1e 0x25e41fd840105c6)))) (q (q (q (w 0x2224432889510c6 0x16f42bf80450576 0x12d419f40d3913e 0xedc32b83390e1e) (w 0x22bc4bc8b590802 0x218c1c2836901a6 0x1e2c0ae8379112a 0x16f40b187ad02ca)) (q (w 0x28f4027834914fa 0x2c5c030814d0c9a 0x26c444804506c6 0x12f473740d3913e) (w 0xbc30988af0aaa 0x2a541db876b002a 0x1f3444a87e70862 0x3bc067887a81df))) (q (q (w 0xfec20082e30cb2 0x2254431897916b2 0x11415d888910ca 0xe141b4814d0c9a) (w 0x1e2c1bc809b01a6 0x58c3d6815d02ca 0x13c1a48a7d0b7a 0x1141b18b1700c2)) (q (w 0x4dc353409b9112 0x1f3444a8863070a 0x2c5c0a6864b0c8e 0xaec35b86ab0cb6) (w 0x1eb40ae81650f16 0xd2453e85bd02c6 0x1141b18061009e 0x114c69040cf9112))))) (q (q (q (q (w 0x191c4bc83fb094e 0x21ec243814d0c96 0x1841bc833306d2 0x33c04d804f162e) (w 0x5943c5815d0f9a 0x13e444804506c6 0x18609081250ded 0x26204dc28b1931)) (q (w 0x83c04d80cf94fa 0x60c4cb88650306 0x3be471884a81a7 0x34e6ab826f01a6) (w 0x3c62ac8c13139d 0x3be145826f01dd 0x70463880530561 0x60c077826680a7))) (q (q (w 0x25a439a8c2e8267 0x156406780450aae 0x4cc11e82230be2 0x11449c884a819f) (w 0x7bc03781f7041e 0x4cc13180cf03ea 0xaa409940cf81a6 0x1a6453d40cf819e)) (q (w 0x70c38c819115b6 0x1144f541338382 0x4de19b887a826b 0x2c0c51e83fb145d) (w 0x4e617f84b512d2 0x8f438c8adb0b3d 0x295c44f8139115e 0x33c07780d30ab2)))) (q (q (q (w 0x4cc57886f68277 0x4ce07780d31a4a 0x4e444f81911b4d 0x130c06780ef01a6) (w 0x229c09d8133115e 0x2bc469786f68267 0x4ee06985570386 0x4ce09d80450265)) (q (w 0x34c4328beb1a01 0xaa40f6413b81de 0x99c171c20f02ff 0x34c09d80270042) (w 0x2bba099c13301de 0x2e5c43d413b808a 0xf8c64c87cd088e 0x4ec10782b31166))) (q (q (w 0x162439b87330dca 0x130469988a7096a 0x22bc0998865113e 0x1d7c2d082670446) (w 0x270a186c0ef0e32 0x1c5a19cc6690d62 0x1bc09a89f701ee 0x176c2ec81a303da)) (q (w 0x7040698339061a 0x60c07780cf0266 0x20e413c8824819f 0x21ec08d883481a7) (w 0x4ce1a9854281df 0xb3a09ac8fb0c81 0x2f7a186c28f17aa 0x17c471743398426))))))) (q (q (q (q (q (q (w 0xe160c1809a86ff 0x33e41bf87410022 0x17c4107828b13c6 0x154713874086ff) (w 0x70471844478be2 0x7dc2f8877b008a 0x60c133823b088e 0x16244a7878e890b)) (q (w 0x4ec5d087330506 0x27343c48787096a 0x244c0148a9f0ede 0x68c24287410016) (w 0x8ec3c6844703ee 0x99c38c826b0446 0x111e0c1877b008a 0x111c13788e30ef5))) (q (q (w 0xf3c1df437f86fe 0x16ba223c3f707f2 0x1d4458385e707b2 0xc8c056448591da) (w 0x241a056c2f114da 0x2964568891d1b62 0x4ca251c2bb008a 0xaec384413383aa)) (q (w 0x22bc03288b48b5f 0x31ea304c5f70bea 0x8440468bdf0982 0x2a42309c91f0386) (w 0x28c07f464584ee 0x7840a740a38202 0x55438c82b681ff 0x7861468cc10306)))) (q (q (q (w 0x38a146c8c71bc5 0x83c0f081ed0042 0x9ac06182b50492 0x181471141e18306) (w 0xe5460d88808caf 0xe2c32b893b0fa6 0x2fac04680570f22 0x21c4061806f0042)) (q (w 0xaac11e829f1166 0x7b42ab88ad0be2 0x8f46a381a303de 0x60c135868b03c2) (w 0xe566d980e283c3 0x25040a48e9b13b5 0x17a43ac8757121a 0x17dc66384a719b2))) (q (q (w 0x1bc067809b011a 0x15c22782e90566 0x26e0b2809280af 0x26c0a4cc0d13d5) (w 0x15c0f0409b80de 0xaac1748beb0136 0x2bec5f483e30552 0x8f469f86870346)) (q (w 0x32ec130802104c6 0x52202bc7610b42 0x98403780c9072a 0x8ec01080571a7e) (w 0x331c2d54057847a 0x11434f409b97d2 0x155c643405780ae 0x52625a82328193))))) (q (q (q (q (w 0x176a0f0cd2b1701 0xb9413081e11a5a 0x78611d801305d2 0x25a40d187351a69) (w 0x7cc3958045096a 0x1b3c0f080c90ca6 0x98411185f113a6 0x8f437686ad04c6)) (q (w 0x15c11d801305b6 0x8ce4e380e283c3 0x3114174c5f910e1 0x31121cac23312c6) (w 0x267c1ca85ab808a 0x4e21cac23b0026 0xaa40f6820f008a 0x1cac2f985590d9e))) (q (q (w 0x98c1308395121e 0x15c11d823d0dda 0x11456941e183c2 0x98c3298d5d06fe) (w 0x9842f881e119f2 0xe56022867e86ff 0x137a329ca351831 0xe5232bc5f113f2)) (q (w 0x1304088465986fe 0x34b417783430a06 0x196469f830d092e 0x8f46a384870be2) (w 0x4fc6c8465984c2 0x2274452889f0f0e 0x196e1c58a4e827f 0x1aae3c088f50ee1)))) (q (q (q (w 0x1f3435ac76b10f5 0x4fc355865b1166 0x31c04582f90b42 0xc340ae8165092e) (w 0x13a41ca84871a7e 0x8f411186590986 0x17c40f0802904c6 0x311224bc37f04c2)) (q (w 0x16ac69f8659981a 0x31c24b86ab847a 0x2bb415e437f86fe 0x275c44242bd911e) (w 0x221402f87a8892f 0xfa41f2405f90ee 0xf241ef85da87cb 0x303456843c987c6))) (q (q (w 0x8ec1e4844b020e 0x78407083e5047a 0x16aa1f1c37f04c2 0xf8e11e83e31a7e) (w 0xf964b489750db9 0x243c10782af03d9 0x33e413180c7047a 0xf8c1bf81e104c2)) (q (w 0x8f45e083e0855f 0x243c022837f0476 0x98c1f182af018e 0xabe13081e119f2) (w 0xf8e4458139110d 0x13ac2b681f702fd 0xf8c1c38c1d19aa 0x33c02f8aa713e2)))))) (q (q (q (q (q (w 0x243c2f985530ab2 0x98c02285ab018e 0x784070826119f2 0x17e11e82af06fe) (w 0x8f469f8659018d 0x78467c805f05c6 0x1e0202fc26104c6 0x25d403c8be517fa)) (q (w 0x17bc4b489eb121a 0xe4c235417f818e 0x22da157c6090bee 0x31c0bf82af18fa) (w 0x26c0b283fb094a 0x112a04dc1650566 0xaac285809b1492 0x34fc1678d3d0792))) (q (q (w 0x9840058cf905c6 0x7841bf805f0476 0x17e5ea823d04c6 0x2e1c5cf815b1c31) (w 0x8f40d18d468137 0x234c424417f84c2 0x1ca2157c0450a6a 0xabc2b342e3808a)) (q (w 0xedc43c42af808a 0xdb428c83f91152 0x7b463681ad06d6 0x2b444f581070cfe) (w 0x25a44ba813b1452 0xe4e0228565008a 0x21e41f1c2ff082d 0x41c2ac8c6d113a)))) (q (q (q (w 0x2124100814b018e 0x25d41c985351152 0xabc2f78969121a 0x200a157c2e3008a) (w 0x17c02280cf188a 0x156409c88a485c7 0x22dc42888ad0682 0x33e413182e3055e)) (q (w 0xf2402f804506fe 0x351c275823b03c2 0x17cc0bf8261047a 0x2acc426413986fe) (w 0xabe1ab852e82ff 0x4e4131890f0729 0x9840f08cf900be 0x17cc2a983948273))) (q (q (w 0x17e1bf813900be 0x1e1a09cc1c10d15 0x78602288471c5a 0x7b2171ceaf1111) (w 0x8f46a380570346 0x17c0e0826304c2 0x17c46314057818e 0xdfe161884a84c3)) (q (w 0x15a1c9c5ab00ad 0x8cc1c940578d56 0x15c11d805f000e 0x246c623888880af) (w 0x15c149826a80bf 0x8cc12f8c9a8467 0x83c2d24233847a 0x32dc154867f0be2))))) (q (q (q (q (w 0x1bc338425f8466 0x2cc403681ad015a 0x1c5c0b482e505d6 0x16d4159842b01c6) (w 0x65c6a38b2b0bb2 0x23c418680c7033a 0x60c000826902ea 0x1b6147825f14de)) (q (w 0x60c056ccb70cfd 0xa2c12f826700da 0x165c22184be80db 0x83c1c2425f938a) (w 0x385c6c68c9885cb 0x1b410781830516 0x440aa80e2870b 0xb9415b8e2704d6))) (q (q (w 0xe14147820f0306 0x2caa036c06d1982 0x67417582ef1702 0x30c59282670a9a) (w 0x42f880e30022 0x15321c2c28f00da 0x16d421582eb13de 0x67459585d91a7a)) (q (w 0x42f8838504d6 0x19621c2c28f00da 0x17c4135819d1536 0xe4e147806d018e) (w 0x441e4cb250cb1 0x17c41c2839301c6 0xa3c0368001018e 0x38c00583c881c7)))) (q (q (q (w 0xa3c03680c70be2 0x38c10e865881c7 0x2b2071c06d018e 0x1ad2056c0e300da) (w 0x38e45987cd0116 0xdd21c2c2931cb1 0x1ec3bb43938716 0xfa61958a9c8793)) (q (w 0xb3a20bc295126d 0x1592221c165042a 0x327a235c30f0626 0x1c143c8452f8306) (w 0x41c0a345a59cd6 0xa2c30e8eaa8b57 0x29bc1118dce8517 0x182630488b68cb3))) (q (q (w 0x3402355ccb70131 0x9aa35acd5700ae 0xa3c537805780ae 0xac0148a5e8d6f) (w 0x1b260118d1a8057 0x4c35682dd14f5 0x3142928a7a8da3 0x149647f800d15e2)) (q (w 0x212442381491099 0x84c18e4149808a 0x1b767098c74863b 0x31c384c5530af5) (w 0x1cde20284908e53 0x99a3a0c2190af5 0x141c384405780ae 0x62414882648e13)))))))) (q (q (q (q (q (q (q (w 0xa4c02b475781c2 0x2b402247598312 0xcf619e80448ec3 0x3a523b5c55518d1) (w 0x15640c948f18aa2 0x23d614c80448327 0x1d52483c5f91259 0x1d84622475582b6)) (q (w 0xe462ff83908ec3 0xe323a9c5f90ea5 0x345a3438d8c06 0xc7e72d831e925b) (w 0x16b249bc2991649 0x69c12645ad8aae 0x24e672d8da0849b 0x1124a7c5f512f9))) (q (q (w 0x5b40de424f849e 0x25e62fc8af4837b 0x19b20d0c6030341 0xb543ea46058c0a) (w 0x3e60a980f88cdb 0xdfa3eac2d51185 0x181c3f8437f808a 0xda61b48ac68c0f)) (q (w 0x1fc615d80450585 0x9ac27286b11655 0x1ac6281818b0526 0x230e0e1855703e1) (w 0xe424bec8f514f9 0x17f474243918b7a 0x17ee2fd8b0692ff 0x2d3a4cbc6031839)))) (q (q (q (w 0x54c057499f8aa2 0x3fe17f80fe815f 0x143a46cc12d11b1 0x371a287c08b03ee) (w 0x2b435549c783ee 0x275e0568dc88d57 0x15f24f1c5f51dbd 0xe7c54b821d0a12)) (q (w 0x17d443889ef85e2 0x26453e847908ee 0x27ba503c6ab090e 0x281c436847908ee) (w 0x1aac243809914fa 0x58c0b289e293df 0x29f459989ee93c7 0x27be35584870132))) (q (q (w 0xbfc52789811391 0x27bc5a588a300f6 0x1e3c243809914fa 0x294a4c0c6ab02ca) (w 0xbbc53484ab1666 0x26453e89811336 0x1aac243886d13de 0x2645a58a7c9303)) (q (w 0x293a503c6ab090e 0x1e4250cc4ad06f2 0x278c2568a19074a 0x260450385f5114a) (w 0x121c04c89ef14fa 0x57436c40998d56 0x26064aa87708db3 0x2f8c486810f0db1))))) (q (q (q (q (w 0x26467189810bde 0x1b66355816502ba 0x1aac4f1886d05c9 0x29f410b89910db2) (w 0xb96355849f0db2 0x1aac24f899114f9 0x87453e49818db2 0xda2503c6d913df)) (q (w 0x2e3c51e83b702f6 0x293c17f864d16b2 0x228c43f8cdd021e 0x1fac44c87d10f1e) (w 0x260427589e310d6 0x57404c8a070af6 0x127c2f88a7d02ca 0xb94063808b0d56))) (q (q (w 0x2004455417b8db2 0x1f443c7887f1a22 0x17d444042e59172 0x17d43c7436990fe) (w 0x2ccc17248018f22 0x5ec53e815d0bea 0x1aac0b286d90132 0x22e45a589e28133)) (q (w 0x1b6453e817b0132 0x22c77140998d56 0x17d441d417b8132 0x26460a42e59072) (w 0x5ec53e89ea8133 0x196c3c840998132 0x17dc301888f02ca 0x196e18682b682f7)))) (q (q (q (w 0x5ee098809902f6 0x1aae098865b0131 0xe143b585a5018d 0x352434e85030316) (w 0x1aac0b287910c7e 0xa3c4478871114a 0x5ec2fb86030132 0xe160c180c682f7)) (q (w 0x16960b28b7f0f15 0x95402b8c3d124d 0x1962301c099051e 0x250c30188350516) (w 0x1e2c03d85a50c9e 0x303474b8165009e 0x4c432d817b0132 0x17dc3e6417b8132))) (q (q (w 0xa3c755428b8fa6 0x5743e945a58132 0x30342d285f702f6 0x1f340ae8c0c8c07) (w 0x16960bd85a50c06 0x33dc301c98f1d91 0x17dc3c888a500fa 0x30f417f898e8c7f)) (q (w 0x1e2c1b1889f00fa 0xfec2c886b10c7e 0x330434385d9018e 0xb3c2458a6f0346) (w 0xa2c124815d197e 0x169435b8c0d02f6 0x227a0bdc099051e 0x10e41fa45a59606)))))) (q (q (q (q (q (w 0x1a4c4a18b0d06e6 0x39443b8d731232 0x24541c58a43113a 0x22943c3885d00fa) (w 0x32fc04c83fb1606 0x330c1118cc1018e 0x17642c886b10b4a 0x65c7628a6f0346)) (q (w 0x1a1c1fd828f059e 0x3960bd8099061a 0x20c403e82ff0c05 0x1ac42d280e50ef2) (w 0xfec53785d90b22 0x65c76281a3018e 0xb3c65f8cc10d0e 0x5ec04c828f061a))) (q (q (w 0x16960bd8ad281cb 0x16943b88ea70ef1 0x3940ae816502f6 0x34ac29285f28b4b) (w 0x6745958269093a 0x15c0c482331936 0x26414780e50b4a 0x22c0bd89ea81cb)) (q (w 0x16960c18189818e 0x624072806d18dd 0x180c1078ce88c07 0x62435b828f19f2) (w 0x1adc67446038132 0x56437d46598132 0xb3c32c893d0122 0x1cac1c38535041e)))) (q (q (q (w 0x31bc4b1895f0dee 0x29bc13580c30c06 0x3940368099051e 0x14d449e46038312) (w 0x6240c186028cb3 0x196e5668ec88c07 0x22243c1888500f6 0x28e2349c0e502f6)) (q (w 0x83c167818302aa 0xa3c45286590f92 0x180c00680070132 0x196c0bd8c45018e) (w 0x1ec0bd86931236 0x180c32d889c8c07 0x31c637807b02f6 0x15ca301c17b188a))) (q (q (w 0x2fdc44f4659959a 0x1a4c48d807b0c06 0x13ac379460382f6 0x1e2404c8aa911ee) (w 0x1e2c0bd86931236 0x31140638c6f0f22 0x394056860302f6 0xa3c2d2805682f7)) (q (w 0x2ea415b45a58132 0x5ee04c817b0b4a 0x3940c4806d19ad 0x2efc2be406d82f6) (w 0xa3c1758d290a96 0xf9c215809900da 0x3afc28380f70bb2 0xc340568b3301cb))))) (q (q (q (q (w 0xa3c036823304d2 0x2ccc03640f78132 0x5ec735867082f7 0x62607b80ad0116) (w 0xb3c03680e504d1 0x20b2072c099051e 0x39411188871422 0x3dc0ba81891dd6)) (q (w 0x2cca072c0ad02f6 0x1b20bdc06d015a 0x3960728189843a 0xc366558d230d29) (w 0x3bac41d817b115a 0x394537822301ee 0x88c186417b8132 0x26407b882d14de))) (q (q (w 0x221a072c17b01ca 0x2b40bd80e51666 0x275c06340ad80da 0x308a056c06d015a) (w 0x305403640e582ca 0x5ee056861d01ef 0x5ee0bd82330131 0x34ac15b85250af5)) (q (w 0x1b465d8d3d094a 0x62405680f702ba 0x5ec1348267004e 0x1b42838099051e) (w 0x287c48f406d8132 0x153402e409998f6 0x1e9458e888c815b 0x77c6c540f7902a)))) (q (q (q (w 0x1e6c141883882f7 0x8ce0cb8b3a8313 0xa3e004800d0121 0x43c3dc44a581b6) (w 0x169666488808a97 0x1802301c24b0c85 0x34c405469384f2 0x212c13c88b081a7)) (q (w 0x9c42c7469d903a 0x1ade13c8a928d57 0x1b6610885f11921 0x2f0a379c3fb132d) (w 0x53a37dc045133a 0x2dfc3c149159316 0x106c14089669237 0x290c2ee42818826))) (q (q (w 0x106e1c388348827 0xbc2384c2130e11 0xb4c4e549278b6a 0xd2e1b882d38696) (w 0x3a1a49ec94d113d 0xe046cd4967808a 0x18924c0c491092a 0xb0c2f58b6503aa)) (q (w 0x1240e881bc9317 0x13ea4c7c2a50546 0x4a466d44fb8426 0x275e1a989329397) (w 0x281e6f683a10135 0x36ca508c5a11d9d 0x22c4a64a19852a 0x2e844264a1f8406))))))) (q (q (q (q (q (q (w 0x28e629a8c50945f 0x3a72529c19903e5 0x337448a4a699abe 0x54630f8150922b) (w 0x29b643b8e7110fd 0x17c4037808b1ded 0x288e64a8a2294df 0x18d254dc40d1561)) (q (w 0xbcc6754a9f830e 0xde424f8e47059e 0x17c410e899109fe 0x2ac60438a949323) (w 0x2b1e3d182771081 0x180256dcd5d0ef1 0x204a0c4c8390312 0x334406346019cbe))) (q (q (w 0x7946df878695e3 0x2bc257ac2ff18ce 0x27ac66e8afb80de 0x2c1e48c861f0be2) (w 0xe5258bcc4913d5 0x2c5a591c02503e6 0x12741944b258332 0x2cc61d0803f0156)) (q (w 0x212c0228a3516f1 0x288e51187ac9677 0x2d1e5368d6110f1 0x8445374b4f90fa) (w 0x1e8a5acc0c716a7 0x114420887f0a56 0x2e06537814e8a57 0x139a015c02b0611)))) (q (q (q (w 0x62c38c8b83834e 0x1a6c4708652971f 0x9bc0d382c11662 0x288c3c548e1808a) (w 0x5444ad4a2390ca 0xcf414541518116 0x1ee403687bc9663 0x2b2a5d7c27b0506)) (q (w 0x100c2334bb5852a 0x13625dfc49314ca 0x1e4a26cc30502fa 0xc443594baf975e) (w 0x1bc62bf86f09783 0xd261a483510a29 0x78c34d8257057d 0xafe0da88ed1bd2))) (q (q (w 0x2f5641984b51061 0x24425eccc811035 0x319c5674be5836a 0x15546324be7808a) (w 0x2fde4978ade97db 0x2f9a609c4251491 0x2f9e42088490662 0x2f3c0248303127d)) (q (w 0xd2418783bd0766 0x2a1c25a8b1106ee 0x1a844a1833118f2 0xd2648c86e5154e) (w 0x211c406838b143d 0x350a1dec77b1096 0x14d4452493f8aa6 0x305628c8e07143f))))) (q (q (q (q (w 0x222444384971475 0x306671587869477 0x131443a8bf9112d 0x38743c84bf98996) (w 0x9aa60dc7810f1e 0x2ff443f426b834e 0x308e0048ce6983b 0x29ec6e080c511fd)) (q (w 0x17e44564c2f847a 0x31266a585e6988f 0x17ea626c08f018d 0x313e5528b5b0ac6) (w 0x23e2628c55f096d 0x38461148f984fe 0x2c9c12584b69847 0x365c2f385350a82))) (q (q (w 0x1f1c59785c709e6 0x11942d187bf0f6a 0x1cd447687510e86 0x1ee225bc5fd12d2) (w 0x1ef42a0806d1b4a 0x10546cd88f90bce 0x1f1c4768751096e 0x168c2fe87bf0f6a)) (q (w 0x2a0c3e8441588ca 0x1f143e88415080a 0x12de5e587d0882b 0x388c3de4415882a) (w 0x17f40b081630ee2 0x319622f86b298af 0x2cf41798ac90c5d 0x1f0c1db872f0966)))) (q (q (q (w 0x246437285f1090e 0x2c9a317c7d10bfa 0x30fc13f87c308ba 0xfec5568a830b8e) (w 0x179c3e5862f0956 0x1efc3da87c1136a 0x1d443a184530afe 0x12dc62b85fd11da)) (q (w 0x18be3e885a3082a 0x1f2c22e8c3f0f85 0x1efc3da8535164e 0x2a0c2e382750bce) (w 0x1f0425583fb155a 0x1d443a184530afe 0x168c62b85fd11da 0x254213ac06d0f72))) (q (q (w 0xfe4397876905fe 0x117c19b83b717fa 0x1ef413a84870f86 0x168c3df87c70c5e) (w 0x246458684b7082a 0x1e4a13ac7d10bfa 0x9d45d78a83081a 0x9e412c42758fa2)) (q (w 0x24ac4888dee882b 0x261c25c44b7836a 0x18940b9865d1b06 0x6d46c484b703fa) (w 0x1e241048848896f 0x141c0c685dc8bfb 0x18be2ac8b48831b 0x1bc0f5870306e9)))))) (q (q (q (q (q (w 0x1c0e10788c283d7 0x5b40b88bcf0fc9 0x121639f84849257 0x145c5f9858f0b06) (w 0x35cc3508535185a 0x2d264da85ef0c42 0x2a4a242c58f0909 0x2ebe2f786a504e2)) (q (w 0x2d242c18e690acd 0x27c4616851717e6 0x17bc3108d730d42 0x17ec1a789b507b2) (w 0xc5c5be45838a6a 0x2dec2b3834f0b06 0x26d41ec8d7313e2 0xfda2b3c5350bf6))) (q (q (w 0x21ac35983130632 0x333c48c8b0d1132 0x17ec4da83d90aba 0x12d427b45838a6a) (w 0x1a842c182e11852 0x12142c785fb1ae6 0x81c2ae8ccf0a6a 0x2aa2170c8990fd6)) (q (w 0x159c2c782e115ba 0x333c44c886b0fd6 0x17ec4da83d90aba 0x2ebc41c88ab0a6a) (w 0x36c2170c55d199e 0x159e0a7814b00e6 0x15842b18daf0e79 0x3441ea80f28ac7)))) (q (q (q (w 0x31e40fb8a6e81a3 0x117458843d596f6 0x12e437e855f170a 0x219c3f4830105fe) (w 0xee42144583912e 0x160c59e8377075a 0x6b41ea837d0706 0x1fa419883651caa)) (q (w 0x252c29a889710ce 0x2a9c35089190dca 0x10a645b88af0c12 0x160e22e83ad150d) (w 0x316239ecb8b1bc9 0x2012588c1c30aae 0x121c0004805988a 0x12ac5408a429693))) (q (q (w 0x3bc4304888a9503 0x107a402c80516fb 0x107e24389491492 0x1a94161c2c31099) (w 0x1eba4a4c0450bde 0x50c0824baf9bae 0x316608a8ad098af 0x31a617f840507ed)) (q (w 0x171618c85c51731 0x2b7a5cccc6f1009 0x154c5e34c7d97d6 0x9c010890e978f) (w 0x1bf417b84b88043 0x1dc30586151346 0x31dc3c683cd00e2 0xde41d28a5d18f2))))) (q (q (q (q (w 0x21a444b88670fd2 0x1c64ac8e92804f 0x1de0fb82170585 0x2012161c38715fd) (w 0xa54134407780ee 0xbde1dc870084d3 0x14cc29d802711dd 0x22a42148365179e)) (q (w 0x22dc40281ad0386 0x2df455386a11286 0x21f408d8837022a 0x7dc5c04027890e) (w 0x9c159884d11a6 0x43c08d87cf106e 0x121c48c861f10fa 0x9e5be8ad116fa))) (q (q (w 0x9c4458ef115a1 0x222c778869e8773 0x326c45a4429804e 0x7cc0ba825b04f2) (w 0x25a430d85f1100a 0x54c375884d0852 0x1c06013888b1de2 0x10a43808d5d103d)) (q (w 0x2f0a214c5f1100a 0x2134013888b1de2 0x10a413781530dd6 0x3bc459244298f1a) (w 0x972380c0271116 0x6ac13881750c86 0x2c1c30d8b89010e 0x207c4b485ef13d6)))) (q (q (q (w 0x1b6401d86ed13da 0x27740858ef110ce 0x337c42685f1100a 0x222c1dc810d106e) (w 0x10a43e78701004e 0x3bc456943b98f1a 0xee61dc80271116 0x177457e826f145d)) (q (w 0x316c03d80348853 0x18ac21488b50c46 0x15b427583190d66 0x201444b8867071a) (w 0x1bbc31881f701d6 0x2a9c4a188ed0e4e 0x2d6c47b83d707f6 0xd6013888b1de2))) (q (q (w 0x1a6c01a8077115d 0x222c77883b911da 0x9c3db4035804e 0xe3410c8e32871b) (w 0x9c44583b9100a 0x233c4f54035806a 0x222c7788ccd11ee 0x147a013c035004e)) (q (w 0x17c418e833909fe 0x316430b40358426 0x250c63c8081010e 0x250c63b8bc1154e) (w 0x9c5cc438d954e 0x26d41288bc28773 0x26e42eb42518b1e 0x2aa447b84eb07f6))))))))) (q (q (q (q (q (q (q (q (w 0x10a677888a9116e 0x10a445a85bf1369 0x23dc45488b71552 0x10a60138b991de2) (w 0x154c28fc0270be5 0x163e457856d900a 0x335c40244298852 0x372471945bf804e)) (q (w 0x10a62148027100a 0x175e0c781910721 0x362a311c2bb11c5 0x2132315c279147e) (w 0x20140fb85af041e 0x16fc52788a08ddb 0x10a444581650f1a 0x2c14450470186f2))) (q (q (w 0x15da3dbcb7d0b7e 0x28dc45785530fee 0x1edc2558453152e 0x22dc5be88ed0ea2) (w 0x222c01388050e02 0x1bb637688a90852 0xf3429e82790ced 0x2d942f485eb1786)) (q (w 0x12ac530845305e2 0x9c43488970fd2 0x213445484291116 0x11447687510d36) (w 0x19dc1fd875a8cef 0x246458685bf1142 0x19de45b86ed008a 0x1c060b08d790f5d)))) (q (q (q (w 0x23b434d84291116 0x20de569878c8eb7 0x11442686770eb6 0x1dc5e446778dda) (w 0x154c22988b70bd6 0x1de15d8045100a 0x9dc45a84270f5d 0x10a44458ba11b16)) (q (w 0x2cb2376c2bb008a 0x23b434d875100ee 0x228401382bb008a 0x10a444586770b7e) (w 0x1e343048ad280ef 0x21a414684ad02ca 0x154c214888b004e 0x201403b884d042e))) (q (q (w 0x2a5c25346098cee 0x213410b85790c12 0x9c402855300ee 0x1de33b84291116) (w 0x114c45b8b7d1749 0x222c01384a70c13 0x22bc33b88a90852 0x1824454475b80ee)) (q (w 0xbe2304c077115e 0x12b403b85bf02ca 0x10a444586770c12 0x1c043c642f9804e) (w 0x23b4376869b0412 0x12b417c8045109a 0x222c013875b0c12 0x1dc45786770852))))) (q (q (q (q (w 0x9c2128bae80ef 0xbe603b84291116 0x163c17c8e230f19 0x154c10b86dc85f3) (w 0x20da212c2ed05d6 0x25fc1fd858f9b3a 0x10a4445802704f6 0x213403b85bf1142)) (q (w 0x58c761460985f2 0xbe42c7884c8cef 0x9c214888b00ee 0x22bc30488b48b1f) (w 0x19dc3d78805084a 0x1dc17582f9109a 0x21a401384291116 0x1824521858e8c13))) (q (q (w 0x10a4445807705d6 0x296c67e458f90d2 0x22bc2c783791552 0x201443488b7084a) (w 0x22a42df84291116 0x2df417c884d00ee 0x88c56f40778772 0xee613d897e85f3)) (q (w 0x1dc40f806d1291 0x163e37184a6884b 0x163a304c47b0955 0x22dc214888b004e) (w 0x11447687510f6e 0x207c036856d115e 0x147c2ab88a900ee 0x11c451b458f900a)))) (q (q (q (w 0x29cc27787cf0d66 0xde464a8aa9079a 0x1e3445482510b1e 0x109428f82090aae) (w 0x15b445788ed0ea2 0x11442688b70f6e 0x228403b881f00da 0x9c214888b0b7e)) (q (w 0x219c44b8869100a 0x17045e140278fd2 0x34e203bc2bb008a 0x67c0f744259d6a) (w 0x10a60e181910ab2 0xe2c5bf89bf1199 0x33e4009808d0ef6 0x243c41f823b0852))) (q (q (w 0x70c19c884b0322 0x286c4b0433980da 0x2b7c21280c11a5e 0x1b40e183391326) (w 0x13ac0f543398ab2 0x46c5e641eb9886 0x273a0bfc84102fe 0x109603680450d3e)) (q (w 0x121c42188eb0e6d 0x213c227845108a6 0x11463182930a4e 0x3140c88d390ab2) (w 0x10940e289610182 0x213a060c06d1326 0x10a6036840d0526 0x30421489b702fd)))))) (q (q (q (q (q (w 0x31469c8339104a 0x7144b080df0f3a 0x1bc0368993084a 0x34e42ac819111aa) (w 0xa4c766884e8183 0x2fb46f9879d09d6 0x9bc060802901c2 0x1b402289931a72)) (q (w 0x6b451640c18322 0x11455f89611a5e 0x88c41285590322 0x5fe03683390182) (w 0x273403782f31391 0x92411981a703e6 0xce42ac81910186 0x1c5c0bf40c18182))) (q (q (w 0xce40c880c1157e 0x2b341c940c181d6 0x1034334884e82ff 0x30603680c107f6) (w 0x1b43f983390dcd 0x8cc1488ed88467 0x1b43f980c10f3a 0x68c0d38ed88183)) (q (w 0x1fcc06081910ed6 0x15646a840c180da 0x130c2ac89f28467 0xaa403687f30182) (w 0x264c0148d508493 0x30426182490c5e 0xa603687f30ab2 0x30426180f10465)))) (q (q (q (w 0xa603687f30052 0x273401284190121 0x3c603687f3034e 0x1fcc07882131db1) (w 0x1b2429740f180da 0x15640c8805512c2 0x1b401480c10fe6 0x1142758ea08467)) (q (w 0x5fa124c77b1096 0x7dc12489cd05e6 0x3c442587f3008a 0xa3c119806d0ef6) (w 0xbcc022817e81e3 0x1dec42581a3139a 0x15640c880f103e6 0x7cc109806d0fe6))) (q (q (w 0x1fcc2ac819101e2 0x1ec3bd40f180da 0x1fca078c06d01e2 0x5fe078806d0422) (w 0x213c6c7840d0dd1 0x37c3ce82931942 0x258411f8993018a 0x3b6402a819304de)) (q (w 0x30401480f102fe 0x1143f981910ab2 0x15546fa40c180da 0xcac371844c818b) (w 0xed42c640f1953a 0x1c7c30586a70456 0x15842a387230e3a 0xc4c023801b03aa))))) (q (q (q (q (w 0x19d446f81e903c6 0x1ccc55388fb0bde 0x12d46e9834d15de 0x8ae1fd8b7082ff) (w 0xeac6ec845317fd 0x2c340a585b3020e 0x17bc48c8751121a 0x1b4115881311da)) (q (w 0x8ce2d189b48457 0x9262a982171401 0x2f0a19ccacd18ed 0xed63ce8045014e) (w 0x1d44043860b1315 0x17bc47689eb0d4a 0x109625a8e548833 0x10a622a84571345))) (q (q (w 0x8bc112822d096d 0x2a9c6f486750d42 0x17e43d944558bde 0xb7c16d80c888af) (w 0x147e2ff8494896f 0xedc3d1840d10fd 0x96a297c3f707f2 0xcf4455456d9306)) (q (w 0x221c45388ad0bea 0x17dc456458f988e 0x17e4735458f8b1e 0x16fe2c781b5105a) (w 0x1f401383b71251 0x21c42fa886c8b83 0x19a612682ce8bff 0x12840228a7d043a)))) (q (q (q (w 0x1a9e6ba80448cef 0x17dc4328a4901c5 0x11415986770846 0x1e445248a708dbb) (w 0x86c36e88711166 0xb3c15986a70516 0x19dc21180450b1e 0x1b7416380448dbb)) (q (w 0x2a5c2be897c8dc7 0x128436e85d50dc6 0x1f445e44a18cee 0x228a2eac379114a) (w 0x17542fa8e29117a 0x200418d802706d2 0xde41d283df174e 0x17c4256899b14c6))) (q (q (w 0xa5c0d386991402 0x29f42ff88f1043a 0x1a2218dc04507f6 0x1f449e4135826a) (w 0x18fc1b1881d0f16 0xc6a2eac04500da 0x128602284a10532 0xec41b9898d07e9)) (q (w 0x28242b4855f0a26 0xc413984f702e6 0x1c9c67d80a114aa 0xd1c71d86310c72) (w 0x1e44209807d0716 0x21bc43888230f66 0x11403685f71136 0x16f40db81b102da))))))) (q (q (q (q (q (q (w 0x11bc1d883dc89ef 0x282407680311cf6 0x6c43188cfb0142 0x9cc03e8863112a) (w 0xd1c71d863914aa 0x20743d683630f16 0x22cc5c9889510c6 0x13342ec85a109ee)) (q (w 0xa2c0d1821b0baa 0xfec24581b702da 0x109c0fb804500da 0x163c6ba841d0846) (w 0x11425082b3059e 0x11425082cf13de 0xda44e285c081db 0xe7c52e84531002))) (q (q (w 0x12bc2558379074a 0xb3c0d38a010be2 0x23c410e85ff0d32 0x3b42c780451aea) (w 0x29f43438044836f 0x1e442fb878a86c7 0x208c2fb881c873f 0xd8a1d8c04500da)) (q (w 0x1c2a076c0ed036e 0xbc26c8305003a 0x394504877900ea 0x97413782730462) (w 0x20bc022813504b6 0x760bc81b5104e 0x12c403e83791299 0x29fc0fb8ac50ef2)))) (q (q (q (w 0x1e6c1d3829b084e 0x1942bf8045003a 0x2f540da883105ca 0x1942bf84c3133e) (w 0x39ac17285f7106a 0x11403680ed1ace 0x32da00ec58f036a 0x7600e8c0d0d4e)) (q (w 0xbe43885f710c9 0x1d644a85f71135 0x5cc504803119d9 0x1eb402782730142) (w 0x35b2018c1b102da 0x1e445988a50406 0x13c527889e8143 0x122c4f380a10bee))) (q (q (w 0x30340b283b1073e 0x39ea072c045003a 0x282411c82fb075e 0x195433e81b5017a) (w 0xc2076c16d0362 0x3b412e817703b6 0x5b43d680d104e6 0x140c27b40318362)) (q (w 0x17dc10180a1099a 0xfdc1fa83470062 0xc07283fb1486 0x18ec30d89750c66) (w 0xb240a7864d0c9e 0xe7c017807500f2 0x122c2c783b11662 0x30340b2815d02c6))))) (q (q (q (q (w 0xc653e801d008a 0x6d42df833d05c9 0x2292068c0310b1e 0xcf44788d6f0bea) (w 0x96c0bc82b302d2 0x114068803100da 0x53c326861b012e 0x396075801d00f2)) (q (w 0x35bc12e822318bd 0x186c03688f10d32 0xc403c814f0c9a 0x12d426a40ed808a) (w 0x1140368d6f1146 0x1574076802711e2 0x1e40a7864d147a 0x1c4c022803104f6))) (q (q (w 0x163c0d882730c32 0x2292072c16d01ca 0x39b2076c8850bf2 0xc400e80e5067a) (w 0x3ac04b804501a2 0x3962fa889a81a3 0x4d644d85f91105 0x3440728899067a)) (q (w 0x2d2c60f40d18062 0x396022806d04b6 0x88c1fd872d0b3d 0x221460f825d0bda) (w 0x186c0368b4b0d32 0xcf40ec800112ea 0x189a0b4c0450062 0x135412e870f0496)))) (q (q (q (w 0x267c4428497183e 0x3940b480270986 0x76403687a50002 0x15742c781b102da) (w 0x4d42de8a3d0c36 0x3960228031067a 0x45a58c391149 0xcf407285f908ae)) (q (w 0x1ec2072c03103b2 0x32dc0b187b30bea 0x3440728169808a 0x53c326864f1286) (w 0x3b2068c01d00f2 0x114018817911e2 0x19e41068d7e81cb 0x96c12e824b0c5a))) (q (q (w 0x5b402282bb01ca 0x4d42ae858f0362 0x39630d803101a2 0x396072864d19b9) (w 0x3940b2833d1001 0xc400e804501a2 0x20842fa8822803b 0x114036833d01a3)) (q (w 0x20542fc882281cb 0x11403680e5026b 0x4d200ec031003a 0x2a42018c04500da) (w 0x2a44068413580f2 0x594036880100f2 0x4d41cf41b7808a 0x5940db833d0762)))))) (q (q (q (q (q (w 0x17dc44f4135808a 0x7c18441b7914a 0x140c21184e50356 0x1144be84db13ce) (w 0x88c337817514fa 0x1146a4808b0762 0x740ec855b14fa 0x1c141cf401f8be6)) (q (w 0x7c0fb821b0357 0x176200fc01d008a 0xb1c0d18d4916c6 0x12744f341db808a) (w 0x5d40db81db13ee 0xec4045866f16c2 0x11400f85f114fa 0xcf400fc223003a))) (q (q (w 0x1e46b7867083b7 0x5a4072880104f6 0x1140368165026a 0x11403680d081cb) (w 0x9bc0458a9081a3 0x11406880e5059e 0x1144788223003a 0x11410e81db003e)) (q (w 0x17e441d401f803e 0x2d8407640e5905a 0x88c00e804511e2 0x3034045801f0062) (w 0x23c4022401f803e 0x5e40458670826b 0xc409a80ed02d3 0x317c0134135803a)))) (q (q (q (w 0x5e403c867083b7 0x4d419e80d11002 0x17d4451420d803a 0x9ce4788239914a) (w 0x834139833d0269 0xc6c258420d808a 0xb3c6ba8135049a 0x8341d2804502ca)) (q (w 0x4d6022821d026a 0x83645685f51155 0x52a126c59f004d 0x2dd43394273944a) (w 0xb265dc8026858f 0xbee45685f7114d 0x18a182c01d0ce1 0x3a0427240638bc2))) (q (q (w 0x7428b84b30a06 0x6dc0ba82fb14fa 0x13c51483b102f2 0x172a18dc1351d2e) (w 0x290c08380e31492 0xa2c4f380630846 0x7c0ec80450566 0x1d40178a7d0be2)) (q (w 0x5e40db817702d6 0x218c1cf8c0d0762 0x7e09a88b30f5a 0x8bc32e804b0fe9) (w 0xa9c151862514b2 0x14f400f8835185a 0x7443188b30636 0x5dc0b582fb00ea))))) (q (q (q (q (w 0x191c09a83b102f2 0xa8a00fca2912ae 0x80c37a406394b2 0x4d41cf801d003e) (w 0x7c3258cdc803f 0x5944be8aea803f 0x1120bbcc0d008a 0x17dc43d42fb8436)) (q (w 0x59417d89f68637 0x303453e8045003e 0x2b1200fc305026a 0x176c2558a61124e) (w 0x109c2ee8a6b0be2 0x303400f81630536 0x4d40228a7d005e 0xe7a00fc08b0be2))) (q (q (w 0x396c42e407980f2 0x121c10180e28537 0x7c00e85f30e0a 0x30340b2815d073e) (w 0x11200fc135008a 0x4d4071ca7d13ee 0x5dc0d5401f803e 0x7c0fb8135003a)) (q (w 0x20d42fb883a803b 0x4d6353802e803f 0x17520d5c31b1101 0x86c0d183fb0ed6) (w 0xb3c0fb81970d0e 0xb3473a420392fa 0xb361d884eb05fe 0x1b6c3468e4d04b5)))) (q (q (q (w 0x5e416682ff07f2 0x5dc2ea42cd8762 0x96c13782cf03ee 0xfec5fe86db0d1a) (w 0x122c0db8179059a 0x11401383b70762 0x5de0d580451a92 0x5dc00e82030089)) (q (w 0x3a9436b41778916 0xbfc1cf83f700fa 0x12b454083fb06f2 0x27020d5c0450956) (w 0xe7c1bc82ff00fa 0x11e42118d9d1bd6 0x2d440db81ab1492 0x740228177090e))) (q (q (w 0x7203ec6a7026a 0x1341b9413596a2 0x135425d822f037e 0x186433286ff0e26) (w 0x97412d824b0c5a 0x7ec30d8a3d1286 0x193432787e7009e 0x53c2fb89df0ce2)) (q (w 0x1e40db80a102f2 0x742868075073e 0x59419e8135009f 0x1f424585bd008a) (w 0x1e611482a480eb 0x1d619e80750761 0x12741d889e7009d 0x1f40b2833d00ea)))))))) (q (q (q (q (q (q (w 0x13e24580450b7a 0x193c4a1899114f9 0x1d6022808b029e 0x35bc4d085c512e5) (w 0x1b7c21f83ad065a 0x22643e88d11021e 0x344022806d1172 0x8e453e855d06d2)) (q (w 0x1d411c8e7513c6 0x26cc4ba8a3d0006 0x53c400864b0c9a 0x344022816502ba) (w 0xe027808b090e 0x1ecc13d840d0ad9 0x7dc55740758bea 0x23ec0f38c3d1cea))) (q (q (w 0x1b6c36b86751286 0x1c3427c407d82f2 0x39d42bf84bb0cba 0x102c748870b0c82) (w 0x1d43d8807d07ee 0x74286817905fe 0x22c53e855d01a2 0x114363899080eb)) (q (w 0x1a3459040a194fa 0x28409ac0450cea 0x3702050c08b01a2 0x1c0048bd30d86) (w 0x12f40508175018a 0x121c0ec80750472 0x13c001801d0be2 0xbcc4ba852e80eb)))) (q (q (q (w 0x13fc4c88df30d82 0x9c53e8045090e 0x5e411c817500ea 0x8e2050c04f01a2) (w 0x1b6c1fc82ff1322 0xedc05081350d8e 0x22c0018075004e 0x121c53e80d106d2)) (q (w 0x2eca001c04f008a 0xc59940758756 0xe027801d14fa 0x114001821d1a9d) (w 0xc0b18b7314fa 0x1f41fb4003808a 0xba442c404f85fe 0x141c47a85dc80fb))) (q (q (w 0x173c10e811c8143 0x742a780a10ba6 0x286001804500fa 0x742a7808b009d) (w 0x23d461580ed0062 0x176c1fd80030142 0xc60680a111ea 0x3b44001c003196e)) (q (w 0x88c639401d808a 0x6e419a851a809f 0x11430e8cb68143 0x46c66d836881db) (w 0x31ac0d682a7020e 0x154c2ff82cf056e 0x31c53e8217196e 0x3b417280450006))))) (q (q (q (q (w 0x2802076c64b12ae 0x85c3a281358fee 0x29f42a9804502ef 0x9720d5c003018e) (w 0x5d4011805905f2 0x92464688c30386 0x193430d85530bfe 0xc0638a7d042e)) (q (w 0x3b40d5816501a2 0x76a011ccb7008a 0x13ac3268a3d11be 0x1a6410682a90472) (w 0x11410b84e10386 0x13fc0768003018e 0x340a02cca7d0046 0x2f3c19583691492))) (q (q (w 0x3462ff8cb70a36 0x15e41b48a971a05 0xddc1bc832b0662 0x16406884d11636) (w 0x193c4a1864b1452 0x32dc0d581651002 0x334403782390a12 0x83415681ad0aa6)) (q (w 0x85c27f84e10386 0x31c011804514fa 0x2002011c0ed0006 0x32dc221805996fe) (w 0x8c0228003018e 0x15ec1d2805881a3 0x32dc01180d1034e 0x29f42a98045042e)))) (q (q (q (w 0x9a011c003018e 0xa6408e40598b32 0x85c2a9802309c2 0x1f40228003018e) (w 0x38c068c023067a 0x3b612782b681c7 0x5740118003018e 0x344606804501c6)) (q (w 0x11400180c7041e 0xc77080c681a3 0x3b2071c97d008a 0x303401180e302ba) (w 0x38e0228003018e 0x11407185ed0045 0x53c679868481c7 0x8bc15186950c3e))) (q (q (w 0x11410b80d1035a 0xc400180c70aa6 0x342018c023067a 0x154c02282170ff6) (w 0x3b60118003018e 0x19403e88f51201 0x7a032c0230afe 0x574127828b151e)) (q (w 0x6b400180c7059e 0x8c606804501a2 0x19403ec97d003f 0x174c027825880cb) (w 0x1b6c346801f04de 0xbc1d882ff07ee 0x1942ac8553036e 0x8c00180c7003a)))))) (q (q (q (q (w 0x39200ec0e307f6 0x8c19e80ed0062 0x83c03e801d004e 0xe0228003018e) (w 0x250c0f5401d9606 0xe2c0a7864f13e2 0x7dc03781391162 0x7e001808d0f1e)) (q (w 0x7bc0fb820f100d 0x25c45bf40238006 0x5d40cb89dd0f1e 0x88c53388210046) (w 0xdf455840238562 0x2cf44f5802f8706 0x1fac44c887f0ece 0xc600182ff1156))) (q (q (w 0x29dc0018b3f0e91 0x10445182ff0062 0x22c42ab8a570be2 0x27aa011c0230aa6) (w 0xc60018c931d72 0x318404788c91161 0x24ba020c1f703da 0x21b415880230062)) (q (w 0x63c02088d28047 0x91c001806d109e 0x3292018c0090046 0x178c45883490426) (w 0x1fac44c886b084a 0x88c4b487350b12 0x1a8425a83310a2a 0x228a020c003154e)))) (q (q (w 0x1cd401180270d06 0x116001822312d2 0x23a40fa80a30121 0x2c04137817507f6) (w 0x223417f825911fa 0x21fc63685f1090e 0x9c45188ab008a 0x21b45f582230046)) (w 0x8ec41080bf0196 0x17bc34680310e4a 0x318006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(1,129),(2,14794586003383372562438),(14,843864),(15,41210976784441297948478849349420408952),(16,1058448728514551943),(17,614091710215434748327718240376),(19,1982578),(20,1089998115698114606),(21,1094484673970004151),(23,279804675381667572573282623498),(24,41210814522688588508961734684639838328),(25,693326214350858749360329588742),(26,1085496718316527791),(27,62870636662092568835793031),(32,337599656149430206454244947950481777156187),(40,66497229585940075653529739),(41,842274847090663563),(42,1071953480082833547),(43,1121499123901980838),(44,134155586650226),(45,8855274888140710928435),(46,8781713157805590659276),(47,131956428898385),(48,8855279414832968810608),(49,6368924223503934576338667418238982),(51,8633859946850014077069),(54,1581239),(56,173177041035278),(58,28791431256),(59,66528306077761),(60,1414193508872790042),(73,11678122127),(74,12215058583),(76,8781708649257623838895),(77,75263934305752916883120273),(78,1414190210337841178),(79,14020102025498220666909),(80,1630361895557357579),(83,1116998272919207993),(86,8855509141299683606732),(87,4807488211954425060980375900266638),(91,1360182748199043086),(96,127005874454574),(98,1094503917570801798),(99,1425454),(100,1058470170803527855),(103,1080966727188471920),(105,9150449853955188408377),(110,121506505072786),(115,13577312604388663763017),(119,1080983769819512859),(120,7708211985079540732558256110395490),(123,74961665777190734366769202),(124,4462667441652123926058495919726737),(125,55616380669045303061651592),(127,6912884750),(136,8855509141299683492042),(143,1071953479478657070),(151,3959832602),(153,33853944816850376856051746),(154,8892402628895131959456),(155,72543592533823367345471595),(156,1085470326815842443),(157,3408064),(158,4722911482201734832153),(159,8855491124146891178031),(164,73148646198845036336513074),(168,12885286938),(179,8486367013418729734158),(180,56628540203050),(185,1819509228529090594),(187,8892402606354740928672),(189,8781195150378477608975),(191,11693395901397533929811390012770551132068507861026),(192,1324114368627269638),(196,1116994972370346042),(198,1121528814340079824),(201,1040428282691068039),(208,62128917250095),(215,7158165463548002771082),(221,10994520702001000833034),(222,32040223802814887383883786),(235,614090803521227667738425557089),(237,136354609905778),(239,130845172359183),(240,1035933477075992623),(241,576487143736950822),(242,131956831289415),(255,576496489585786897),(261,277328793864097632646026510352),(271,107212048482320),(277,37388939142218296740517042130258706457),(281,563016481593237611),(282,11289668611578937106450),(283,34458075451054643992690706),(289,136905372475507),(294,124258908258418),(296,8295822478326691569802760092524578),(303,1099011914909606109),(304,1040455773703159942),(308,1121496924475826326),(309,128105386918038),(313,63225878470682),(314,9150287690829002579996),(320,2454419176951112886146214660423705),(322,247607352773361936419642425368),(323,74957828291419568188260376),(326,8892402621749917139120),(327,9866182799),(333,130857454559334),(336,1117012566838542363),(343,1090000316467355818),(350,1035951069799088175),(351,316950432936816305724792897583),(353,68727060832285),(355,166582924476430),(356,579423948654252065700714135666),(361,55497419007054343473973257905394745414),(368,614088988508747883508341940279),(369,1080987066072694873),(379,12766687287315840319507),(387,15436677319),(388,13423403142),(389,15436669062),(390,58827831918639),(398,132506655146159),(399,1071984270166999257),(411,576529479498555483),(412,576519582283071558),(415,7302553858654636807934968194465862),(416,11677868097),(417,119860459298954),(418,128656552321162),(421,6774587281134563412350251209130054),(426,999919527894032538),(428,121510666264714),(434,576520133112717354),(447,1441283835039711280),(450,12282290222),(454,21269818398001758898567354588487761954),(455,117269494288329120636485649),(456,8486502173637977514081),(457,1504264402646474766),(458,1573038),(459,981868288160776281),(462,1085484072456175761),(465,1085494517279621265),(467,1121502421899804825),(474,1116998272919207960),(476,4464621029226359218201),(478,72544035543942850553577519),(479,12470512453668838203410),(483,119860996235410),(484,100065222246415),(485,133055538421906),(489,921139219441970303187357696050),(490,827011350129533536353362075728),(496,73148646162831085275332746),(497,188024206712923),(498,8191340741716421124184),(500,13356357008817132494946),(501,8892344075502973329561),(505,132504104607790),(520,123314123386405014953541657),(521,9187523507529656582328),(522,1396182409300860978),(523,1121523865665069209),(524,2596457944503775147882576687022090),(525,1080966171660525626),(527,8892344073853705912473),(528,1121515617918664857),(530,109412398879118454434881627),(532,117269494288334069109948482),(534,1657393389933232205),(535,9150593986187239162008),(537,1121530462131069129),(542,183626025984017),(545,1013416031379906705),(547,12619095225769587687442),(554,21270183513565901759080624585122897954),(557,123159933321309),(560,13208904652867035258978),(563,123314123386407213708361757),(565,13577380161132188737607),(569,1058470171944280203),(570,2515266406971510306941989988876316),(574,995415927595483293),(575,16108069085),(576,68010268680575800996765841),(578,174245343485126069527058789795625162907682),(583,606664070348887064720000237722),(587,8634112177563386011744),(593,2028404388097574244851604672036870),(594,954846693886656655),(596,157244794028188),(603,129205704024239),(604,194621209362531),(605,194621209395299),(607,1099011914909565140),(608,16242229475),(609,16242262243),(618,108816532174566936611143718),(622,71032915320553545561235631),(623,8781713157805590659281),(625,7302553858654636807933865931235379),(634,7627077366491404415415201427030088),(637,8892335052909884924079),(638,1094498968963309715),(647,11879637039),(654,1085492319867273425),(655,1585333595798175824),(657,28790374470),(658,1094506113641406611),(660,9187482958089170583727),(661,113648177610725984444514394),(663,12618689958981890105414),(667,153825742750172195952898288657786420150278),(673,33853944816841031007174690),(674,4103505916690493054526937070523963172245274690),(675,13429788193594314162220),(677,819740900195745819),(687,14942313105852063088706),(689,20771641892937597656682713504979230754),(691,14352854955127302537233),(695,127005875183763),(697,12323479010009252757518),(698,123708011643025),(704,16376553667),(705,576529478961553493),(709,38385981672580284458962755753580372016),(722,128657491198027),(725,8117288054694178029595),(726,581900129672843494267743715462),(727,532528),(728,123153624801369),(729,188024609194009),(747,8191178623677325320289),(751,6912868366),(754,19194404878),(759,3539072),(765,68726725247041),(766,8633940996796946661425),(768,981886985562406939),(769,282270278373169389826809610246),(770,11806956645352945360961),(771,563016480385105985),(772,8302034752697594544285),(773,14351864145614343323654),(774,297140974714950986839901093940),(775,14499438098204019736582),(776,1825580289944514897476308764278790),(777,8929282597447173267601),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226665943074),(781,3449143),(783,3514655),(784,3547451),(785,532536),(786,1747451634491162658),(787,1769969632628015138),(789,11438053248936052187151),(791,1040455772025577647),(794,1040455773703233702),(798,3514649),(801,282270278373146871828672757766),(802,292764215704494094),(804,3383583),(808,2343067),(809,11142914389993918423082),(810,1805998429646979106),(811,8855495625552797843665),(812,8634112174265723387918),(813,576522881622745102),(815,8191345281051921670291),(817,3186987),(819,163425616307353245215308726278),(820,72846414703417783657824416),(821,4722659243236857823246),(822,2028471242300489109506482273075206),(826,3547439),(829,188023401283666),(831,1425536),(832,3350835),(835,136903694753952),(837,132503433502890),(838,3547447),(839,1117019159747502185),(841,8120705079),(843,1121529913046376658),(844,15705358563),(846,9150666030035837517881),(847,1171584),(848,3481963),(849,576496490189815822),(850,3547457),(852,1585337444088897613),(853,1012669107979486758199131250722),(854,124804368777350),(855,80273610948643),(856,136904701657271),(857,15052993570294320398402),(858,1121499123901980847),(859,1441220608355999799),(860,80273610948709),(862,1504264404861722698),(863,6789108968389319221393),(866,1094503917638443208),(868,1094477526070321287),(871,1035908187906162790),(872,8965959893568273334406),(874,157240632934428),(876,122607291736199),(880,1094477525197996179),(882,3514715),(885,106114684551321),(888,1121528812863561843),(889,14563549281),(891,1080944184179867760),(893,9150593972441799458881),(897,1058452027854938254),(899,12987624806370683912289),(900,136905372598447),(906,122060489121946),(908,1094477526137757862),(909,9187523493234663153830),(912,277331515939597768003812868140),(914,1116972981198831736),(916,1085495067505197102),(917,1053922586415644778),(919,576524531696156754),(920,10220333918252827754502),(921,3416435),(922,3449203),(923,1585337445699559516),(926,435582699335138179984660153732138539360262),(928,8892402627796626956433),(931,309521584144435491191459954722),(934,8929296118144344219787),(935,68725987041360),(937,563013731606028376),(938,8301958157414907936913),(939,100617260572807),(940,136901748514951),(942,19193880587),(943,16443654365),(944,123160269086767),(945,19193348113),(946,28723617905),(947,576519583088468048),(948,14942407690241203339330),(949,1094503917638443174),(950,940931153109909575861313175617),(954,2343055),(958,12987624852548561412188),(971,136904701575321),(975,307039356319764441215623823388),(976,684627416971264024),(1002,284756435243629658348332335110),(1016,21475369008),(1020,13355960682153648021546),(1022,1121528813870252208),(1028,1058442681200550027),(1117,1932180594215043192),(1119,864786795631353905),(1120,19193798731),(1121,1058448728581857422),(1122,196819561537571),(1123,121510599205058),(1125,9664692239),(1128,70726772642440921022529588),(1129,8590467120),(1130,1071958427885158542),(1131,19193880635),(1132,986391134678147211),(1133,3449209),(1134,1008908577555570715),(1135,13208386729564038815782),(1136,2676395715010211258718557995100313625167257642),(1138,13872496542763753201752),(1139,1035947773545725979),(1142,3383424),(1145,576527280542253112),(1147,70375254458448),(1148,517249969361719402061063636216117371281442),(1149,3481959),(1150,4722884455657577693222),(1151,133603213631638),(1153,4722911475602852986905),(1154,136904768684185),(1155,1585335794821455960),(1156,576522881690370096),(1157,222849156487367541195838472207),(1158,3547423),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,828762948495417479),(1162,19195060411),(1163,62126769504303),(1164,3506304),(1165,157245196337248),(1166,70372502724658),(1167,129205167054990),(1168,8855509141299683631306),(1169,130857723322563),(1170,1288149352678653966),(1173,199027308847139),(1174,8634076146022420242579),(1175,8965991420966902775942),(1176,8302025745496863408282),(1177,2028478672963555933725056765018140),(1178,1044962122311065775),(1179,1121528814339899585),(1180,1071984270166999249),(1181,86319984803898),(1183,1085468127322824846),(1184,3514721),(1185,3481935),(1186,70374113460238),(1187,132504104665248),(1189,3514703),(1191,4612231017210325696537),(1192,222108463186019),(1193,873801142584434822),(1194,8590680093),(1195,3416379),(1197,3506368),(1198,981864992377716826),(1199,80273610948732),(1200,864771402066083904),(1201,1008886590141939808),(1202,837749804301860922),(1203,126456722817088),(1204,3440768),(1205,3481903),(1206,107214867234971),(1207,122060556427459),(1210,3449175),(1211,129205166784558),(1212,68725987016733),(1213,3383639),(1216,1010265462251925879490217705538),(1218,819735405792378934),(1219,4722830383870988599310),(1220,172627285393437),(1221,7870515857365493512158595632341026),(1223,777458384895053156020363075630),(1225,1040432131183337622),(1226,1117015865104736310),(1227,7584096344),(1228,3416445),(1230,9150593972441799458873),(1231,1121528814071767266),(1233,14315123807345938333762),(1234,136903694680231),(1235,8781708627814328426662),(1236,1062978718233223343),(1237,8120705049),(1238,19193880605),(1239,15503966254),(1240,508960090112999438),(1241,3416411),(1242,68727262290027),(1245,1121524408642306150),(1246,68010194857576208979460249),(1248,5369282574),(1249,136904701427887),(1250,133605831188693),(1251,1071952929722081295),(1252,5906153486),(1253,8302021228152870928541),(1255,1040432130981970062),(1256,8781492448434473517195),(1257,130857387450534),(1258,13208413754460270542886),(1259,2211030263823540322784191168659484),(1260,66196252509633430609363084),(1261,1008926173768187931),(1262,8781492448984833335435),(1264,563012083009724464),(1266,1035930179346415643),(1268,8590147598),(1269,1048590),(1270,842274297670213779),(1272,3481969),(1273,8929296115395498295479),(1274,1116994972370542650),(1276,16108069073),(1277,1414189110826229786),(1278,6494024117452704669832),(1279,1085498363892047977),(1280,1085498367785369776),(1281,1085498367784984752),(1282,8486484158686758821927),(1283,75263934305749616066535569),(1284,264949393987766175309473398790),(1285,11142315338119445266446),(1286,9150639008432972570679),(1287,13651153631026661179442),(1288,1103450635766685788),(1289,1116998270905163831),(1290,9150639005139001606187),(1291,8670811983992216232071),(1292,1121530462734835865),(1293,1071985919098314891),(1294,7158178974346951868550),(1295,1035890044017926246),(1296,931005871429744064899861381174),(1297,594279229051858122553564528656),(1299,109412398870107955571154991),(1300,3416427),(1301,1071952929722867854),(1304,19193520154),(1305,14564253830),(1306,1080969473349263407),(1307,1711436585461702748),(1308,13577366650333239771216),(1309,896341132625904374340834295882),(1310,3449191),(1311,11438053213201253146639),(1312,133055068422323),(1313,1121520016837673154),(1314,7084387452663326171179),(1315,1121529363693240532),(1316,1013431426891710658),(1317,13872528070710124806169),(1318,8634112159971199967296),(1320,16712106200),(1321,1071958427952341134),(1323,16040878255),(1324,247607957310063223078939344902),(1325,136905439715529),(1326,1085491219483205826),(1327,1094477526070509718),(1330,1585320401054597185),(1331,1094477526070542490),(1332,119859250954267),(1334,108208011476517639720550490),(1335,122607359049743),(1338,133605831123122),(1339,8966135555399117086874),(1340,819750799357165583),(1341,1094498968359362743),(1343,1085473625417654417),(1345,563016481593032760),(1346,70375254491224),(1347,576519582350270546),(1348,247615514018863101733507317766),(1349,1071983718934585510),(1350,3959767066),(1353,175930249584696),(1354,247615513981974117185715519494),(1356,8670992143371883397274),(1357,124528251822921401642786841),(1358,13356005721448725102666),(1359,127008761438383),(1360,1121529363693281496),(1361,8590729289),(1362,8389140528),(1363,3473536),(1364,563012083009781840),(1365,544757696257672149703024853132),(1366,1013429226861772953),(1369,12618554836696934580288),(1370,1094477526070108243),(1371,19193618461),(1372,15052993577442018426946),(1373,238048025960486),(1374,8590319642),(1376,1080949679992873053),(1377,193521630584924),(1378,1121529362955043000),(1379,8043645190834743615543),(1380,130857387704518),(1381,1040432681274515591),(1382,2744448),(1383,70373710807054),(1384,1048602),(1385,1048593),(1386,136905372663992),(1387,170436717895730),(1388,133606435250374),(1389,71937949280120804454383632),(1390,15053052125886106181698),(1391,1058448728716075162),(1392,1657386792527921249),(1393,1094503917571096746),(1394,12618554831199376441398),(1395,127005875183766),(1396,193522167455817),(1398,83571206004825),(1399,3408000),(1400,130857521233966),(1401,172629432950834),(1402,111230030877634741733752903),(1403,562999985562935343),(1404,8590680123),(1405,130857520447503),(1407,68725986951197),(1408,8590655558),(1411,15638192256),(1412,576529479565672540),(1413,56831271429371022594851248245039448098),(1414,3514711),(1415,576527279736946744),(1416,1080993118353318063),(1417,1020120928945452853645913292880),(1418,2454431560583041301546289728946210),(1419,122607962996864),(1420,8966171584196203208917),(1422,576527276448301081),(1423,136905506881749),(1425,8781546500976522084487),(1427,2535600816102142132265419658395682),(1428,109413756493959),(1429,136904768684215),(1431,544999334170386520),(1433,16175161566),(1434,188024206442515),(1435,13208413754460270772294),(1436,8633918497494601515146),(1437,15975961337305821478959),(1438,8590606406),(1440,15089733922307694616582),(1441,1441220608355999797),(1442,136904768684199),(1443,886440030163260558101455970394),(1444,122610244763801),(1445,16175128798),(1446,1121527164602958040),(1447,886440030458426484283300257882),(1448,15772475614),(1449,1004398935580745743),(1450,8892344075504718160017),(1451,172629432950826),(1452,1004396185123143695),(1453,70375254491216),(1454,13577366650333239771233),(1455,1558314198265192477),(1458,14020966716625669070901),(1459,68725987041368),(1460,8966198612941531087050),(1461,891425031574052344718624047176),(1462,117269494144196338226946082),(1463,1121530461929537689),(1464,4722911482202137485337),(1467,7583834159),(1468,238052857880624),(1469,563012083009585200),(1471,2342929),(1472,157245129490602),(1473,1071983718196256934),(1474,14942272563556993163270),(1475,1013431425616593053),(1476,238052857880632),(1477,1441222253865246745),(1478,8929066404873044705419),(1479,8966189603541038358711),(1480,130854300205071),(1481,1080980472493310064),(1482,30225285546890752019488778),(1483,1558314197728321565),(1485,247613398103512853256054390794),(1486,819734303528853558),(1487,1013431975707648145),(1488,70373106712624),(1489,12507189738243388162054),(1491,133605831155925),(1492,136902150955153),(1493,103373709565070952723218466),(1494,601709588411321238805166506118),(1496,777460802746692388027759951914),(1497,28790423634),(1498,1121523313090437255),(1499,1085463728873414798),(1501,8966176092743431454914),(1502,22953009234),(1503,8276094666766854454060031758835741),(1506,133603750527158),(1507,1085463728604979342),(1509,68727597850716),(1511,1630361895557619754),(1512,589325654546643882297691291803),(1514,8634112156672665083962),(1515,7084126238389259730973),(1516,8634112154473641828406),(1517,247615514018863101183751503878),(1518,30226503176130749656219666),(1519,127005405601962),(1520,544755278406032920444406988938),(1521,8590147601),(1522,91277847448039477437923375),(1523,8634112174270018224142),(1524,136905439772884),(1525,873796744135131270),(1527,710650429112027053534472577049),(1528,14020102025498824892461),(1529,562985691509047338),(1530,114852675792886373922201692),(1531,601709890642776143012215996550),(1532,203425893269605),(1533,1040432681274695830),(1534,188024206614616),(1535,1711436585998639196),(1536,235852962422872),(1537,8892402627796627103889),(1538,71939757254709658328088714),(1539,2089335797133173826439968242941962),(1540,13651113095329869160503),(1541,9150679564477508780242),(1543,22951952391),(1544,72846451619420630209118346),(1545,68010268703107545310634129),(1546,896338106400127619160892588074),(1547,183624683593798),(1548,130874706124146236486852655),(1549,111834788881277649919819792),(1550,12618689958979742621784),(1552,1085496717980950733),(1553,8929061901823173140615),(1554,100957481266341228285886534),(1555,157235599204378),(1556,1630361895557636173),(1557,1121530463808970936),(1558,1414162722278776874),(1559,1094498968896233655),(1560,8670960626972128403595),(1561,1071985919098724522),(1562,1071983720075436198),(1563,2028448957264014187361744988528646),(1565,8929066404872709161106),(1566,183625354706958),(1567,1090000317541212365),(1568,69520614073150672412409991),(1570,1048623),(1572,517291674032086306361877238482668764954658),(1573,1080966175620202523),(1574,79724190687278),(1575,4722929494951983808577),(1576,33798574714909144209789510966561735517053030596642),(1577,1504264404458881038),(1578,183625354657806),(1579,547234786147519752868272906376),(1580,8590680083),(1582,824256600088977543),(1585,1071983720075149446),(1586,1010196854678500961020067512386),(1587,126456722677824),(1588,188024609366113),(1589,130854300278954),(1590,8634076146023963771018),(1591,15772401839),(1592,101716571013262),(1593,9003105614084372316335),(1594,72846562326919316359364784),(1596,1504261105521393678),(1597,8670987648018593210506),(1598,581890458266250536892253683846),(1599,130853696225295),(1601,53198639723788536736989320),(1602,30226503171627150095958022),(1604,8302034753246612160653),(1606,8892375581457703624870),(1607,1013432525933666450),(1609,96218677125255),(1610,1013426478418247825),(1611,1071953480082710663),(1612,67404772608979124358602918),(1614,13208413755560453562471),(1615,8781704123664945242278),(1617,13577348635934797389872),(1619,72846082666534655126831298),(1620,596757224935116684842315038896),(1622,8191345281055680061597),(1623,13355929156955920621615),(1624,136904701657263),(1625,981901281160921287),(1626,1121528812058198169),(1628,1116992773347287094),(1630,136354475475033),(1634,196819561537574),(1635,131955691233424),(1637,1053965468308422745),(1640,130857521504398),(1641,1121528814340227248),(1642,1044958271201542233),(1643,15503966383),(1645,8302021228151058964634),(1646,2342959),(1647,12953264273),(1648,175930249584688),(1650,68727597858924),(1655,79173159493713),(1656,702640715297726552),(1658,119860794843274),(1659,15436054599),(1660,101167351849095),(1663,9150639029324163661929),(1665,1013430877135913114),(1666,1117026313418793143),(1667,9150679563924799946935),(1668,8892393620598513311920),(1669,8560307186325449662528),(1670,1558308699096301594),(1671,1090003059340124272),(1673,128656887865482),(1674,9150404784419448447030),(1675,119856432152635),(1676,13872496542763753201720),(1678,15089733908563463725062),(1679,8191345281055143190685),(1682,1094477526137757831),(1683,1121530462735163601),(1684,136903225057464),(1687,8781474434036232544391),(1688,9150638968851158327395),(1691,999919527893614667),(1692,1040432681274720431),(1693,1071983720075288710),(1696,1058472918978617519),(1698,196819494387750),(1701,62476251402708055010567875212901515298),(1702,1013416031379914905),(1703,123708011577497),(1705,1396179110363332663),(1706,576524531696025650),(1708,100617059246230),(1709,70374851567630),(1710,1071957328373358734),(1711,119857236893723),(1712,8486484121854260568154),(1713,1008926170479853643),(1714,16175194158),(1716,66526963761232),(1720,68727060914268),(1721,28455182449),(1722,136905372475552),(1724,1441222253865263129),(1725,119859250692123),(1726,1819518574713471015),(1728,157236270161967),(1729,14942159963120948363279),(1730,576496490189807633),(1733,66524816007216),(1734,16644989123),(1735,1099011913835569335),(1737,1071953480082636935),(1738,238050777505848),(1739,122408351372412926619615298),(1740,19940793260981850140194676532354359330),(1741,123315045737123898500644930),(1742,8302034751047320739985),(1743,837770698042949747),(1745,8781690634856228503694),(1748,7158178969948368552070),(1749,1040455773703159951),(1750,1914089222441812010),(1752,14351864159359312551942),(1753,1121530462734844057),(1754,563012083009732650),(1755,8892402629996791070865),(1756,8892402629995449114800),(1757,1013428677374115933),(1758,8302034738949739716753),(1760,1094498968896159890),(1761,70375254491153),(1762,170435509936178),(1764,16175055023),(1765,792729753094307879),(1767,3959832605),(1768,12415934529),(1769,576519582752784426),(1770,6510092344),(1772,1013430877135978650),(1774,68010194893609404044935313),(1775,8302034753245873905809),(1776,68727060570159),(1779,68727060570129),(1784,1085497268340654256),(1785,1089998668676251814),(1788,555396320233986056471815510634630354583562),(1790,4612203994514123972650),(1791,16040943662),(1792,576510784445046832),(1793,1080992568462647392),(1795,4722884455657577725994),(1796,123323642009942486707617830),(1797,59485386977857125842466693992000307234),(1799,136902151102624),(1800,2028404388097315963414624241598479),(1802,58829979476015),(1803,1089973376754573487),(1805,9150404801458388541468),(1807,1117012562409168989),(1808,1080983763846643793),(1814,70373106638865),(1818,9150404794861318774800),(1819,66526963572791),(1820,95666102083601),(1822,8781713157805120503947),(1823,1117024664016519257),(1824,1080969470195408960),(1827,183623811121199),(1828,1080983767806246939),(1831,106114617442457),(1832,106114617417881),(1833,576519580135317530),(1834,13356005721448725102683),(1837,130857454854339),(1838,819708464603004982),(1841,972878135564640406),(1842,130857387704515),(1843,9150675063618673508408),(1845,1053944575707963435),(1849,136905372663961),(1852,13651108582384392953911),(1853,72539681625894416395173932),(1854,1053962166686457949),(1855,986403777450582091),(1857,1288165843339771995),(1860,8120967248),(1861,1080987068757123136),(1862,10552546536335631712270),(1863,1396179110363324454),(1865,157234122432526),(1868,8855491099955487432747),(1871,106115221364881),(1873,1121529360605970615),(1875,8590417949),(1878,1117015865373171770),(1879,1080947480969617497),(1880,837753100084912186),(1882,124806986326186),(1883,1008908579233275962),(1884,136349106503695),(1886,157244794028156),(1888,2343086),(1891,1540357531028578392),(1895,563013732679901276),(1896,12953460782),(1897,13355929156954108542991),(1898,1022419930287661190),(1899,15772401710),(1900,1040432681274704047),(1901,16175054894),(1902,121504424403051),(1904,106115221545120),(1906,544999334170386529),(1907,8855473083357954695207),(1908,1360149214235320362),(1910,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac48f806f18a9 0x24644a580310192 0xc01184c11146 0x10942a988b08063) (w 0xc55386a10082 0x1162ab80988083 0x21fc45c80411156 0x8c45180270982)) (q (w 0x28dc73f8a9c8083 0x13c09c88b0809f 0x1a842c683ab1172 0x23b455387350ea2) (w 0x11cc45584b512d2 0x88c0188b8d0082 0x8c26080271146 0x2f8a011c2b10006))) (q (q (w 0x2fec12340318006 0xac4048828f0042 0x1dac2ab8c6b123e 0x2f7c10881870346) (w 0x2e32020c1c30046 0x68c3b58041003e 0x8c48f8bdf030e 0xc4f4401f8386)) (q (w 0x13e001869e8083 0x212a032c6e1004d 0x1f642888490466 0x26600188d31095) (w 0x12c42298a1104bd 0x12cc0d683d506f2 0x250c29a8e5506ca 0x28e0018aa70d42)))) (q (q (q (w 0x210405fc00312a9 0xc56840d1890e 0x3960018bd681c7 0x21c68e8aa308cd) (w 0x20f43ed8ad10006 0xc4f58003108a 0x34442187bd01ca 0x33442ee40d18f7a)) (q (w 0xbd422340e5853a 0x347423786cd0d66 0x25a44ba80870832 0x27ac00181090216) (w 0x1f7c42988750afe 0xc4f540ed8006 0xe3418a86b28217 0x1f2c05f8878823b))) (q (q (w 0x38c04f80ec8273 0x1d4424380bf1102 0x2eaa04fc00311da 0x187c4b48975023a) (w 0x262a05fc0031232 0x185c30580bf08be 0x45408c810b010e 0x1f0c3e980e30b06)) (q (w 0x27c3da87bf0f8e 0x23b43a8869b0272 0x27e001848701a2 0x274205fc0031579) (w 0xb7c32b40d18be2 0xe9452885b5192a 0x23604680c681db 0x252c61e8c19108d))))) (q (q (q (q (w 0x22c00189190bde 0x126c7398cc6823b 0x6ae12d83c88273 0x6de0d1849b1209) (w 0x16e40ce87190569 0x127c0db83a70272 0x4e620b82951432 0x3a464b811d018d)) (q (w 0x6a4082810301ae 0xe9c1bc85f10572 0x126c2ee849f036e 0x40e24d87970272) (w 0x476063808b1289 0x139c179802503e6 0x40a09cc0030be2 0xec0824103853a))) (q (q (w 0x2fa452883ed053a 0x6de081849f0936 0x31c0dcc0031889 0x3b40518860837f) (w 0x3254511885510e2 0x12642438db30b6a 0xe6c04b80eb093e 0x126c0db8103074a)) (q (w 0xc4844103853a 0x7ae24d8b1e836f 0x21842e887670535 0x7ac64a88550b02) (w 0xc1bc84870be2 0x3b624d848701da 0x31c0d688e10779 0xbc4035890f0dc2)))) (q (q (q (w 0xa3c090830b1952 0x12640048011001a 0x1dac15c819f0936 0x14744fc406b8332) (w 0xaac1568dc10a5a 0x121c2f88cf517c2 0x123a0f5c49f0932 0x3c0e381251952)) (q (w 0x7d624d84990be2 0x2cac03580db03d5 0xae408182b503ea 0x3b40cf849f0d0e) (w 0x126c69385b50ba2 0x22c16381e080d7 0x26a40d680c70ca6 0x1ac1cc835f0a5a))) (q (q (w 0x1dac15a81f519ea 0x1a1c0cc819f0572 0x17c469385b50ba2 0x126c24f8379090e) (w 0x12940a3406b81da 0x17c40e582ad03e6 0x310206dc499093e 0x4845d641398272)) (q (w 0x31ac04981390026 0x6940cc837901b6 0x17c40cf81a70572 0xd8417382eb012a) (w 0x340928aaa8127 0x127c24c83610126 0x2e442b940938572 0xea454589191296)))))) (q (q (q (q (q (w 0x2cac50085b50126 0x69c0cc819f14a2 0x127c1bc85f10d0e 0x1ac07681030936) (w 0xad2035c003090e 0x126c24f806b0d0e 0x331c646867e80d7 0x69c0cc819f148e)) (q (w 0xc15a806b0936 0x36e70780c68127 0x24c076c49f0372 0x40e00189188127) (w 0xbcc18481930239 0x47600184c11be6 0x24644a58c7f0ae5 0x67c08e80ad169a))) (q (q (w 0xe941cd81a70332 0x17c40358a5b0126 0xc24d8379090e 0x229c09b88b280d7) (w 0x126c56a40938006 0x67402b411d80d6 0x12cc32b41258bba 0xedc19b872f1092)) (q (w 0x176c2d088511082 0x9c08e849b00d6 0x15ca09bc003090e 0x17c40f9806f1b56) (w 0x31c26f819d090e 0x15940fb82010a66 0x13ac1bc85f1036e 0x4dc24d806b0bba)))) (q (q (q (w 0x24644a588ed0e4e 0x24a09bc003090e 0x9c08e81370cae 0x140c2604137890e) (w 0x126c03585dd026e 0x4e60ea8542826f 0x126c24f8687026d 0xdd47238afa826f)) (q (w 0x2464393894b15ea 0x13ac1bc85f111da 0x1ac2ee850301da 0x3b6001811d0936) (w 0x21c44918aa90e55 0x2e4c005800f0022 0xde42f8839b192a 0x16d42ee84eb1a52))) (q (q (w 0x126c03585db026e 0x1ae076811d13f2 0x345a076c00315a5 0x4de243811d8006) (w 0xc09b8ad30ef1 0x1e0446b8778826f 0x85c09a41a781da 0x5de2f88176826b)) (q (w 0x17c413c817b0355 0xc4b4861b0eee 0x6ae051802682f7 0xc24f849b066e) (w 0x784381878883c3 0x5ec3bd81770f16 0x127c037808b018e 0x1e44035878f026e))))) (q (q (q (q (w 0xfd20bbc4870f02 0x10e408a8a8907fe 0xdcc4f482f50602 0x25d44a5817706ea) (w 0x1e3c1bc89691232 0x1e043b9878500d6 0xc5698003090e 0x5ee56c802682ef)) (q (w 0x1d2c2d98ab51495 0x253c0138b890db6 0x1f320f5c0030506 0x1b415c41f584ea) (w 0x37c1e541fb82ee 0x3642db83ef1cc6 0x127c24d8499090e 0x38e2101c17700d6))) (q (q (w 0x3c3bf886118f6 0x7ec1018a5d0a3a 0x9c19b8487026e 0x2b4c3c441fb8006) (w 0x98c545420d8006 0xabc1d4874d0562 0x2b9c07086ad038e 0x83432b84c10ade)) (q (w 0x17c419b81fb13f2 0x9c2438177026e 0x162c5d041fb8006 0xc32d8209114a) (w 0x43c10187d2841b 0x8344598a5d0062 0x21c445c879100f6 0x1ac1bc802703f6)))) (q (q (q (w 0x3b540288a668063 0x398c07080df0d5a 0x126c24c8a5d01b2 0xae40358d8d093e) (w 0x4dc2438c2f00da 0x323c6c7405182ee 0x331c47f80df0b76 0x5dc09b806b00a2)) (q (w 0xc4076878080a3 0xea2018c051090e 0x342c1af83250ae2 0x252c259837509be) (w 0xde42f889190e5e 0x168c2438841076e 0x1b4428806b109e 0xcdc424800302ee))) (q (q (w 0x1dec420885100f6 0x121c02880270062 0xc6001817700da 0x10340b38c450181) (w 0x1dec427879d00f6 0x130a028c00300da 0x9ac49a84e709ba 0x64409b85f114be)) (q (w 0x7ac3b7416782ee 0x4dc076878f0f22 0xde4035817700a2 0xa3c4ae41378062) (w 0x59c02a81f3192e 0x31c0fb88770322 0x27246c286a305fe 0x1e8c206828300f6))))))) (q (q (q (q (q (q (w 0x14409b887f0f02 0xde424385f10062 0xc6001817700d6 0x1bf430a8b8505ed) (w 0x29bc0d683650976 0xb5c0b88081010e 0x195c32c40518006 0xc41d28379090e)) (q (w 0x1d9c45341378006 0x7dc2b58657113e 0x1c9c1bc848700a2 0x187c4b4897511da) (w 0xe9448c81370dca 0x227a028c0030062 0xde43b388a50146 0xc41d2849f0936))) (q (q (w 0x33fc45341678006 0x137c299805083d7 0x24e40b381eb00a3 0x1ac24385f109d6) (w 0x7ee2bf8031074a 0x15fc24385f100a1 0x28f40ef84d680a3 0x22744b481b705fe)) (q (w 0x59c0288659114e 0xe941bc84870be2 0x14600181fb0062 0x18d4063808b1381) (w 0x24e4564819d05e6 0x1461bc85f100a2 0x59e554865710f1 0x21ec440837909d6)))) (q (q (q (w 0x7ee2438031074a 0x24e443b84ed02cd 0x21fc440887b03f6 0xde424385f100a2) (w 0x14601883a500d6 0xc41d284870cad 0x7ac662889c82cf 0xc1988c148407)) (q (w 0x80c0ef81b6841b 0x4dc5a7820d03d6 0x28f403583790be2 0x24c55386a112d2) (w 0xc41d2802702ce 0x19a101c003090e 0x2a44fe8c830c6a 0x67418480250346))) (q (q (w 0x80c49c8ac90352 0xe8424f85f1035a 0xdd2012c1670062 0x2b2417981a314de) (w 0x19e1bc85f11272 0x15ac0db851119fd 0x4dc1018a6f03ee 0x59c049802500ce)) (q (w 0x23b448c87271296 0xde42438051004e 0xc01883a500d6 0xedc2d1872e804b) (w 0x105440d40518006 0x21e45798833185e 0x2c7466f87aa80cf 0x19c424806d1036))))) (q (q (q (q (w 0x1440138a750446 0x22ac4568861192a 0x94018806b10f2 0x17bc31089690c36) (w 0x2d62033c003090e 0x31e45e7808b035a 0x1a84012803106f2 0xc0b38067154e)) (q (w 0x7ec49c8a6c80cf 0x25a451e806710f6 0xe9403584870be2 0x2b3400180250062) (w 0xd3458440258006 0x185c35d8c25182e 0xdc41ba8047010e 0x11e00189191296))) (q (q (w 0xfc4541824b1891 0x1cbc2c483bb008e 0x29b425e80270b46 0x1d0c3a88a3d0e6a) (w 0x220443d88ed12d2 0x12cc43f88530fbe 0x9416f8c95079a 0xde40358031074a)) (q (w 0x19e001850d090e 0xc22f853f1611 0x2a5404083728153 0x4de18082f5190a) (w 0x59e08c83330881 0x17aa0fdc11505ed 0x185c359845f0a7e 0x7ec54483730102)))) (q (q (q (w 0x12f444f87e31122 0x187c4a586e5004e 0x2464028875112ea 0xb4425988ed12d2) (w 0xc18082f505fe 0x185c632843a8407 0x1b940fd81671512 0x25a448c89750c3e)) (q (w 0x228c25e8027076e 0xc0410188990fd6 0xc16882ff05ea 0x1ac5ab883882cf) (w 0x20d459b88308407 0x9c25e8b57041b 0x28f4310820300a2 0x26a425989690bde))) (q (q (w 0x31c4fc852d035a 0x59c1b8832b1c8e 0xb7c64a83cd00ce 0x1ac01883a5004a) (w 0x59e00185f106f2 0x88c101c2911a71 0x12f401384b30b1a 0x2f74723421d804a)) (q (w 0x3434411821d018e 0x12cc41d8d7b1cf2 0xc416f8c95079a 0x1fb444d848706f2) (w 0x9425e8027076e 0x391c5ee8372843b 0x184c10e42398116 0x9c1db85b30f66)))))) (q (q (q (q (q (w 0x31c45c8735097a 0x59c44d87ed0472 0x25d430f86e503f6 0x1ac48c894b12d2) (w 0x32541e68067090e 0xde4018802505be 0x118445240678006 0x59c45980670d1e)) (q (w 0x252c4b48a3d0966 0xc41d280251232 0x2e3a033c00300d6 0xc41d085f10056) (w 0xae01286990986 0x9bc13c84431091 0x542048a8882cf 0xbcc18483711602))) (q (q (w 0x10243a3421d8006 0x13ac2b285c9161e 0x96c0ba821d09ce 0x7ec11c80c702ce) (w 0x25d430f894b0dca 0x217c39387430c36 0x246445587e51126 0x78440d88ed12d2)) (q (w 0xb7c64a83cd0742 0x17c41bc806b0062 0xc01280670d32 0xc57c883280d7) (w 0x126c035802b0146 0x9403384c3093e 0x7dc0d68b808057 0x2dec30f86a10a2e)))) (q (q (q (w 0x21e448c8aa70a6a 0xde401284b30056 0xae0018067090e 0xdcc0fd853b186d) (w 0x1a8417a83010a2a 0x25d430f894b0dca 0x246455383390662 0x1f9c44a88a712d2)) (q (w 0x12cc015887b10c6 0x9416f8c95079a 0x121c1bc8031074a 0x14da015c00300ce) (w 0x31e40fd85150102 0x1b9435082f50602 0xce44ba861f1296 0x16944b48919154e))) (q (q (w 0x21bc44088b3115a 0x19c015889b0fda 0xb7c64a83cd0966 0xde401883a5004a) (w 0x263a012c003090e 0x13ea015c22f04e2 0xc6e140318522 0x1ae2cb802680cf)) (q (w 0x9a051c59b004d 0x12f401341678b3a 0x876497802683c3 0x9a11cc57f0985) (w 0x1654013423b8b22 0x92600182c4848f 0x1242127c0030929 0xc2e6425f8006))))) (q (q (q (q (w 0x9d600185c684d7 0x9a145c0030b91 0xf14013429b8782 0xb162c98026855f) (w 0x179a163c0030ad5 0xc24942cd8006 0xb9600185e885af 0x91211ec23d004d)) (q (w 0x16d401342458afe 0x906120802685cf 0xb0211fc23f004d 0x15fc26042c18006) (w 0xbde2bf8a4685d3 0x9a17cc0031509 0x29dc01342fb94f6 0xc56001891c860b))) (q (q (w 0x2c7218dca5f004d 0xc58043258006 0xcce6058026865b 0x23b219ec0031679) (w 0xc47943498006 0xd8e00184f486c3 0x25a21b4c0030bdd 0xc57743758006)) (q (w 0xe660018aa6871b 0x4f21cdc003150d 0x2714013413d8006 0xe8625f8026873f) (w 0x9a1d6c57f187d 0xc5c543b1974e 0xf062bf8ac4877b 0x23da1e2c0030cd5)))) (q (q (q (w 0x2da401343cb8006 0xf562bf8b8c879b 0x1d7a1eec57f1541 0xc47e43ed8afe) (w 0x1056001872e87df 0x9a20bcc73004d 0x1b1401344199a0a 0x10fe0018b5a8873)) (q (w 0x9a220c57f1a1d 0x1c6401344479a4a 0x1186683802688af 0x240a233cd8d004d) (w 0x363c013446f8006 0x12460018d78891f 0x3802249c003159d 0x370401344958006))) (q (q (w 0x126e57180268933 0x78a24fc0031c0d 0xc57c41e38006 0x7fe00181fe8943) (w 0x1c1a252c0031545 0x15fc73344bd8006 0x13062bf8ea2897f 0x75a261c57f1c2d)) (q (w 0x13f401341d78006 0x13662bf89f289a3 0x9a26dc003130d 0x2f1401344dd9632) (w 0x138600186a889bf 0x37ca272c00316f1 0x299c01344f58afe 0xf862bf83e089ef)))))))) (q (q (q (q (q (q (q (w 0xcda27cc0031741 0xc6e943378006 0xd96001836489f7 0x1d9a27ec0031d4d) (w 0xc39b45098006 0xf9600183e48a23 0x11aa0a4c57f0291 0x1b44013446b8006)) (q (w 0x147647f80268a27 0x33c2296c57f1875 0x149401345378006 0x156e0018d548a4b) (w 0x2fc22b2c6c9004d 0x1a5c01345698006 0x15b600186588ad7 0x2c1a2b7c003162d))) (q (q (w 0xc5fa45718006 0x15e60018b708ae7 0x356a07bc00301ed 0xc4c045818006) (w 0x163e0018bbe8b17 0x38b22c8c0031315 0xc72945938006 0x165e5dd80268b2b)) (q (w 0x2fe22ccc003189d 0x15fc611459b8afe 0x167e5fb80268b3b 0x29022d2c0030e79) (w 0xc15f45b58afe 0x12160018484857f 0x160a2dbcc2f004d 0xc62c45838006)))) (q (q (q (w 0x94600182508b73 0x9a014c57f0051 0xc0bf40c5818a 0x8ae001822a82ff) (w 0x1db219cc0030671 0xc22a457f8006 0x9e04f80268007 0x1dea04fc8bf016d)) (q (w 0x304c6ef40b79c6a 0x12ac0bb84b088ab 0x16fe0a989d882ef 0x170642387f91081) (w 0x1d4209ac5530269 0x167a2e2c2e50692 0x167e0e184b70a5a 0x188a145c5a30515))) (q (q (w 0x168417245c784ee 0x172e2ac8da28b93 0x17360e2823918c5 0x17461cc84b51b59) (w 0x1a841b28d610a2d 0xfbc41845d38732 0x2c3408145d59066 0x203411781488bc3)) (q (w 0x20d44cb882c8bc7 0x20744cb88148bcf 0x17ae29982cc8bd3 0xbe22f6c6f31029) (w 0xfec4bc45ef87f6 0xbac21745f58f72 0x17de00e8818885f 0x204c2fccc010205))))) (q (q (q (q (w 0x184e08380e28bff 0x11e41fa83ab1bb2 0x2ff440988111486 0x11e61fd8103161a) (w 0xfec23c89791029 0x207223cc8230f72 0x7dc2b085331a12 0x18762758aa5059a)) (q (w 0x107c40d82331039 0x2ffc2318813075a 0x187440681631022 0x17d441143ad955a) (w 0x1e6411580a6883f 0x11e44108a831a2a 0x2c3420f881517fa 0xeb41fd88230206))) (q (q (w 0x345413a841f102a 0x1d0c3a884791042 0x20443dc88230692 0x24cc5e5422b87f6) (w 0xc4c5fe83f5075e 0x205c556834707ee 0x8ac0988811101e 0x9d40818b0d0916)) (q (w 0xfec2d183490e86 0x2ffc4eb82cc8627 0x29e40a743ad8b46 0x574167821b041e) (w 0x9bc30f8313014e 0xfec2de8a830206 0x2dfc3bb43138456 0x2ff440984870136)))) (q (q (q (w 0x108c081861f161a 0xfec40883131042 0xf9204dc8230456 0x4a404d881507f6) (w 0x397440943138456 0x26c40a83fb0626 0x26c2f788148627 0x15041148c50883f)) (q (w 0x2c9c597823309e6 0x205c1668947103a 0x9d4137880f0fae 0x3454541846908ca) (w 0xfec406841f1046 0x1d0c410809b102a 0xdd439a83490ea2 0xfec04d85e8883f))) (q (q (w 0x9d42d188228847 0xd241fd87431042 0x18646cd882288c7 0x205440787d7102e) (w 0x7e439444798136 0x108c23c87f103ee 0xc5c03b836104fe 0xbe41bc846309d6)) (q (w 0x1a6c377841f14ca 0x20541fd88210692 0x1de189880b0136 0x101c32486ef049d) (w 0x315c258431399ba 0x1d54556441f955a 0x3640a18ddc8847 0x1a405289bc81b3)))))) (q (q (q (q (q (w 0x107a052c03d170e 0x2ac0588069033e 0x36407e40ab8076 0x28a06cc069155a) (w 0xeac03540fd8446 0x203405382c08287 0x107e46b880b0566 0x1a6c160446381d6)) (q (w 0xec211810488f3 0xdc4a9898501ae 0x17c40ad881113ba 0x2a32279c211004a) (w 0x2bcc08d823703a2 0x9bc279880b154a 0x208440b8b430c46 0x2c340fd83690c42))) (q (q (w 0x187c23187990dca 0x208c1a4869b0206 0x2032279c4871026 0x118c3cc84f31c9e) (w 0xd2434d81030c3e 0x13ce0ad84871026 0x187c2798cdd0fdd 0x51405944f38206)) (q (w 0x56c2588b87007e 0x13e201fc811004a 0x84401f40b384de 0x64c51989c2807f) (w 0xfec00e88190422 0x1fba01fc4f3007e 0x44201fc03f0372 0xf74378850105d2)))) (q (q (q (w 0x4445e588208223 0x120c372843b0656 0x206c0818453170e 0x26c19b83b70962) (w 0x121c4118813007e 0x56c40885f1004a 0x4460ad8480807f 0x40c34d861f08c5)) (q (w 0x1e6465688130692 0x56c5038dbd118e 0xfc0888c9507be 0x2c4c05341459022) (w 0x208440c8a2109da 0x2b220c9c3490e86 0x31c17984b30ab2 0xf7651383391caa))) (q (q (w 0x206c1ee82c91025 0x35cc35081930b2e 0x207404d88111046 0xe9464a81451016) (w 0x32e45cf83790646 0x4440ad8a071b7a 0x107a0a2c811007e 0x40c30f83490d36)) (q (w 0x514256847b1026 0xfc4088dbd140e 0x3b43bb403f82b6 0x81c11b403f807e) (w 0x26743118842828b 0x34e06986228327 0xf4a11bc3b70ab5 0x186439d871309c6))))) (q (q (q (q (w 0x2092164c2710caa 0x7dc2d743238c46 0x133c27a884687bb 0x252c275809f0726) (w 0xda408181b70cea 0xe2c3f9855d146a 0x168407e409f8ef6 0x6de388836281fb)) (q (w 0x236c13a83170abe 0xdd41e5834f08ca 0x267c4108d1505f2 0xfec4078817099a) (w 0x8e440e809b102a 0xfec1bc83ca862f 0x17da1b1c09b102a 0x13e440643df87f6))) (q (q (w 0x30ac0fb822104de 0xbc41f383df0ffa 0xe1c40e881106c6 0xfec1e583890eee) (w 0x20321efc09b102a 0x1ff460181f70fe2 0x17dc1a4869b0aa2 0x20743bb83df064e)) (q (w 0xf2c1b183870712 0xc9e04d881507f6 0xd8e1d783d90829 0x205c6cb8d15036d) (w 0xe044118821101e 0xdd41e5832711b6 0x205426683fb05f2 0x20742fb855d0136)))) (q (q (q (w 0x26c40a83fb132e 0x8ac0a98076836f 0x2e740db809b085e 0xfec21783cb0002) (w 0x1de0db809b102a 0x2f62193c09b0bd9 0x6dc2598c21062e 0x26c40a8b671026)) (q (w 0xc9c40e83fb1046 0xc5c5b5881887bf 0xdd451e80770b7a 0xe046cb871107be) (w 0xbe440b83cb064e 0x208c04d881507f6 0x15241b34077901e 0x1ddc03480770676))) (q (q (w 0xde4193881d0712 0xbe41e5881308a6 0x205411583fb16ce 0x1de41181b70136) (w 0xdc09181271309 0x1ddc10c815301f2 0x114c4cb8389103a 0xfec1e5837905f2)) (q (w 0xbac21580770456 0x26c40a81b705de 0xe4a01bc3fb0bfe 0x168c09e407785e6) (w 0x26ec3a088b28137 0xc7207cc37919de 0x4a01ac0350472 0x17e2091c9d30b9a))))))) (q (q (q (q (q (q (w 0x3ac42f3412787f6 0x1d84060413d905a 0x70c11c8daa836f 0x7be2f881ef03e6) (w 0x20543cc84070bd1 0xc5e70f888c8457 0x213a18ec2790581 0x140417b432780fa)) (q (w 0xfec13a42f785da 0xd9e13786228677 0x25ba1c9c3fb0659 0x18221efc96d08f6) (w 0x17841fa43e782b6 0x10ae2d888b8883f 0x10be4218e89109d 0x2dea133c26f04cd))) (q (q (w 0x118e0fb821500be 0x1bc1598c831235 0x8bc41680530216 0xda407b890d0446) (w 0xa5c0d2819f1c1e 0x76a029c06d102a 0x42c03781f314ae 0x383c03680f70446)) (q (w 0x14c0cc8297033e 0x187c3ba40539dc2 0x154c500810319a2 0xabc0b340f7842e) (w 0x6b41548da91bfa 0x42c03781f11b26 0x26d46b885a108b6 0x222442c82b3111e)))) (q (q (q (w 0x221434c888701ee 0x7ca0b3c0530596 0x59c0a7806f030e 0x222423181030c3e) (w 0x59e07b888f110e 0x4343e281591235 0x20b408180e30c3e 0x223a0b3c05302ce)) (q (w 0x1d442f8849701e2 0x15641c68a290692 0x221c07b888902ce 0x276c36589ad077e) (w 0x41c0ac80050f8a 0x187c3c18081010e 0x42c07183cf0176 0x7419e876501da))) (q (q (w 0x156444282ff111e 0x14c07b888902ce 0xefa029c8570fc2 0xcf41e780bb1746) (w 0x10c04382ff003a 0x3662078c10b01c6 0x35c431185af07b2 0xac67040f7936a)) (q (w 0xb4419e41599526 0x84c0f9416785aa 0xb4675a84188597 0x243412489c7029d) (w 0x4ac00942498d4a 0x63c23984b70b5a 0xb562aa8ac88257 0x341e38b4d0665))))) (q (q (q (q (w 0x30cc2cb849b0686 0x5ec16c81e10aaa 0xd0c0038308877f 0x5ec2aa8c330936) (w 0xd0e0f083bf05da 0x1ac19985cf0871 0xefe0bd81e11966 0xefc0f085551699)) (q (w 0xefc6598332877f 0x155402e82eb0667 0x1721dfc17b03c2 0x7842aa83bf05de) (w 0xbb427f843880bb 0x17429082ef079a 0xccc0bd42ed8686 0x65c63a433385da))) (q (q (w 0xbac61a8321079a 0x5ec16c81e10aaa 0xbb41a1805d0a42 0x2fc063405d8666) (w 0x5ee223875905a2 0x4a40908ed50931 0x486083817b047a 0x33420bdc0cf1069)) (q (w 0xb462f885dd0eea 0x7417989c310ed 0x31c16883fb07ee 0x187c1ba89750372) (w 0x92406342d18206 0xa640cc8841122e 0x17c41b482d104de 0x96c021860285a3)))) (q (q (q (w 0x1a340a5814f04ba 0x269a176c167121a 0xf742bd43218be2 0xd0e28385f10667) (w 0x21cc00083970795 0x21041a18379004a 0x17c4168887b126e 0x365437c434390aa)) (q (w 0x1e8c5638407049e 0x941af8873196a 0x1c242bb881306f2 0x21041a182130a52) (w 0xb4443d89370a0e 0x2e1a168c8550be2 0x109c2ee84b10a16 0x7ca1a1c29d0572))) (q (q (w 0x6ac430435f968a 0xb7c4328871015a 0x55c25883430906 0x17740d18d4d0572) (w 0x12240128427031a 0x2b616885f1053a 0x1ffa0d5c5710bb9 0x79417f89170492)) (q (w 0x9341d5833d18ce 0x66401f82590446 0x1a6415c826f0526 0x17c41ba861b06d2) (w 0xdb40548136853b 0xfdc448889f114a 0x25d400e810b07ea 0x16841cc894306ea)))))) (q (q (q (q (q (w 0x6ac1fd83b10742 0xe34514892b053a 0x2eaa054c2d10d32 0x226c5d541379126) (w 0x2f7c66e8802853b 0x2f3c0d6829d153a 0x187c49581370662 0xdd40818a2912ea)) (q (w 0x1c6c2734137871a 0x140c2f882930316 0xd1c25981368317 0x6ac20983fb063e) (w 0x140c2f88e5b19a6 0xa760cc856e826f 0x334c16880a9026e 0x12740d541378be2))) (q (q (w 0x4de09b8299059e 0x383c00e813f018d 0x12741fd80a90436 0x4dc0cf81a30bba) (w 0x139c179832c8153 0xfec0cb85f10152 0x4dc0cf81a30bba 0x35d410983948153)) (q (w 0x68c2ee849d0152 0x319a054c137033e 0xdd44ba83f70b5e 0x67c0d185dd07f6) (w 0x4de054805d03ee 0x6941948b230615 0x2e1c28585dd0332 0x12c4241854d1246)))) (q (q (q (w 0x4fe01285f1031a 0x74037891f1061 0x6e4063810b0942 0x4dc15c813f07f6) (w 0x4de16880a900ba 0x12742b8829d0bb9 0x26941904137826e 0x383c0ae849d056e)) (q (w 0x4dc0df8299041e 0x4de24480a98152 0x1bc1798cd109cd 0x24344bd814f07ee) (w 0x61c2f886f90dde 0x6362438c6e827f 0x212c40e86b71161 0x20c30541979166))) (q (q (w 0x9d2041c1670112 0x22627884d30622 0x5ac0b88d450fc5 0x53c03780e4834b) (w 0xda448680e58be2 0x86e24581ab8002 0x59c3eb80f11031 0x86e1fd821a853b)) (q (w 0xb3e1b4890d0da9 0xb3c55b8b7f0ef1 0x93a167c369121a 0x29bc74942d1880e) (w 0x2a3430f81f7035a 0xc2e08681030b5e 0x17c463d8a1b07a9 0x10a41888338863f))))) (q (q (q (q (w 0x2292194c167091a 0x227443b8343866e 0x4961498124872f 0x247a1d8c1671735) (w 0x3a4a1dfc14f00de 0x264546861f03ba 0x2663e688350206 0xb020eec48708a9)) (q (w 0xf1e35286211762 0xf363098eaf07c9 0xe3e0b38567071d 0xf4058819f0209) (w 0x35c1c7878b02a6 0xff40378c4b08fa 0x42c071861f06f2 0x1f9c081843f05f2))) (q (q (w 0x108441a8453112a 0xd5422588890022 0x22241e682af0c26 0x26642e480a28163) (w 0x2adc6e7864b0446 0x2c423d87cd1166 0xabc309844b08a6 0x184c1f240b1906a)) (q (w 0xe3e71f8889033f 0x11ec1e6cc4b01c5 0xabc309844b071e 0x2a6412640b18162) (w 0x2c40088009043a 0x3430982af08a2 0xabc309800d18da 0x149c28d88a68163)))) (q (q (q (w 0xb94229844f0656 0xd241cc87510d42 0x19445981ad0966 0x28c2d08613049a) (w 0x44004800d043a 0x14444584065855e 0xe3e22984871112 0xc241e7c9c3018d)) (q (w 0xd1428d82eb1d32 0x1714229844f0656 0x184c00680091166 0x28c2d084b300ca) (w 0x1a6445383990d42 0x16ea175c2af049a 0xbbe006834505de 0xbac177838f089d))) (q (q (w 0xd2437780a30c26 0x22c2175c0b1055e 0x40c586888918d2 0x1c446cb82e485df) (w 0x22cc0238381067e 0x227c0f282ef0b7a 0x23ec175850d03c2 0x16841a483990ea2)) (q (w 0x2d412680a30966 0xabc21888950fce 0x59c05884871112 0x318c078889e808f) (w 0xdd430d825d02ea 0x10c411d81670fce 0x2411180b10be2 0x28e023823f103a))))))))) (q (q (q (q (q (q (q (q (w 0x8ee00e8503113d 0x9bc2ed85d907f6 0x207411180a3062a 0x1f32051c047047e) (w 0x1a7455b8b491ca2 0xc9418a861f0f5a 0x28c458881d0206 0x2c40238223047e)) (q (w 0x22ca023c065106a 0x222415987cd12f2 0x11c34e8245090e 0xc542438e3f04aa) (w 0xfec11d80658446 0xc5413785db0bb2 0xf2a032c22300ca 0xb8c051c32d06da))) (q (q (w 0x2d22058c8890216 0x19440e80b11ab2 0x340088beb090e 0x1b415a40658012) (w 0x8fe6e787cc8477 0x91611d8245008d 0x1852171c69d097d 0x96412e8d7d02fa)) (q (w 0x31bc0df42eb82ce 0x32c0068c6d05df 0x38fa032c0650c26 0x1082184c3fb14a2) (w 0x51c08282e300d2 0x35c0a9826f019e 0x2c46ea803b1692 0x2b0402f82b31096)))) (q (q (q (w 0x4417c83cb08a6 0x184c2438889008e 0x78a01dc4870612 0xe644b58a0b1c22) (w 0xd1c359410582ce 0x242c1a28d1d07fa 0x129422780870146 0x22241f6814f0296)) (q (w 0x2b7c63684870076 0x40c30f81b9018e 0x22543f380b5001a 0x184c14f80470862) (w 0x61c515403b82ce 0x31c037878b0ab2 0x187c0dc810b16fe 0xeac1fc81e50206))) (q (q (w 0xee0818b0d0076 0x42c03d8b530f15 0xfb422581b9018e 0xec06580650552) (w 0x91401dc0470c26 0x32e25a88a680cb 0x54e036803b0569 0x2f82052c0a501b1)) (q (w 0x11ec0a380a51912 0x3400880d702ae 0x184c11f847b0cbe 0x1e2a06cc03b106a) (w 0x187c4588b7f140e 0x20741178103064a 0x1e2c03d8644828f 0x51c0ae815b1096))))) (q (q (q (q (w 0x1eb41e6881d045e 0x54c40e822f01b2 0x11c01d88350022 0xbfc60b843e81b3) (w 0x198455c818106f6 0x21c05186150c2e 0x6e4071810b022e 0x51e0b381031296)) (q (w 0xdd430d81e384ba 0x222444a87e7016a 0xec41a822f01b2 0xa4407d423f808e) (w 0x37c0638b3b007a 0x9a40eb403d80da 0x1a42df40fb9326 0x31c01e82f11676))) (q (q (w 0x35c06680fb0786 0x1b406f8369079a 0x2224058823f103a 0x184c008800901b2) (w 0x78a01ec0650076 0x186c0a9881d045e 0xf4243888906ea 0x20d444a87e7016a)) (q (w 0x212a01ec0470076 0x20d2023c2b30b8e 0x21ec02380658942 0x3b43c54047807a) (w 0x11c3d68dbd00d3 0x14942f940478022 0x1e2c03d85808163 0x21ec0588064816b)))) (q (q (q (w 0x11e023881d007a 0xf4032c0ef01c5 0x12c41d883928163 0x336229845d08be) (w 0x1eb4056831d1161 0x194159884b0b8e 0x11c40e83490d36 0x33c0df4047807a)) (q (w 0xf40238065015b 0x2b605680b0808f 0x110441a87331811 0xfd445880610da6) (w 0x241fd84270846 0x4406b80ad103a 0xf443d8047076e 0xbdc02888b080c3))) (q (q (w 0xd6449084b305d2 0x24c03084b1170e 0x21ec00685f1004a 0x22cc0ab8047007a) (w 0x1a40088dbd0022 0x21ec093804680c3 0xbdc17440b1807a 0xd6404d89211162)) (q (w 0x24c25888b3170e 0x2c408885f1004a 0x21ec0068011076e 0x2b440e8047007a) (w 0x3603480610f5a 0x36006815b00d1 0xf40068e4901c5 0x11e0b38a08801b)))))) (q (q (q (q (q (w 0x12030c1670ed1 0x59c30a400582ce 0x26e0b3861680d3 0x11d2056c1670a89) (w 0x59c4d140b182ce 0x3b60b386b281b3 0x183a07dc1670c15 0x59c306412782ce)) (q (w 0x78e0b38b0a82a7 0x2e1211fc1671265 0x59c5a0424582ce 0xb8e0b3866684d3) (w 0x2c5217bc167180d 0x59c390430982ce 0xd160b38d4a864b 0x37e21a3c1671b35))) (q (q (w 0x59c6c1435982ce 0xf0e0b38a58871f 0x18421ecc1671b61 0x59c32143ed82ce) (w 0x10860b3890a8827 0x128a208c1670821 0x59c55c442382ce 0x11060b38adc8873)) (q (w 0x162a140c1670501 0x59c2c7444782ce 0x116e0b388f888ab 0x158a22ec1670b49) (w 0x59c2b3446382ce 0xe0b3800288eb 0x18a0bfc16702fd 0x59c214406382ce)))) (q (q (q (w 0xeb60b383ac8853 0xda2078c16701e1 0x20740638ee71576 0x48609084f682cf) (w 0x3f61b080fd0629 0x120641282731019 0x1b4428830b0fa5 0xdec3cf867a8907)) (q (w 0xbe474489750702 0x16c4241813106ea 0x121c447889b0862 0x100c1fe80b08703) (w 0x250c21f8a65182e 0x2c61a486ef0732 0x53c4bd836d07ed 0xde445c8bef1536))) (q (q (w 0x7407c81be86db 0x17c41c388b306da 0x1ecc576806d10a2 0x2434051814e8907) (w 0x2bb42418a650df2 0x139a241c06d10a2 0x22cc4dd87fd0a1e 0xaf41bc82f305fe)) (q (w 0x2bb418989c90342 0x31c000808b0f66 0xb4215ec88f0be2 0x13342f880f9027e) (w 0x74452413f932e 0x4fe3d98aed027e 0x1236452821b0039 0x223c15e8797027d))))) (q (q (q (q (w 0x265c07c83ca8937 0x1234266849b07f6 0x223c2f882bd027e 0xdb445940f9890e) (w 0x43d983130342 0x223c21585f1018e 0x6862158996827f 0xaf6243888f01f2)) (q (w 0x4fc4478d590905 0x121c07c806d10a2 0x37c4ee80128627 0xe0418989131076) (w 0x15ec275826b04de 0x147c1bc8cef0432 0x17c443886ef0e86 0x214409f84831172))) (q (q (w 0x223c07c842b00da 0x229415e88b3090e 0x86402a43138692 0x3845bf895f0f22) (w 0x33bc28f436d81be 0x192402a86ef0432 0x37c070836d12be 0x1546e88bfa80ab)) (q (w 0xaf445983130322 0x1b4428813f0906 0x10ac45c888f0be2 0x208a02ac48701f2) (w 0x3e445c888f1c6e 0x29fa09fc055090e 0x223c1e58cef052e 0x24343ba8bc6857b)))) (q (q (q (w 0x9ac237874b02ea 0xde4677857b09d6 0xaf43d9827b0796 0x17c409f8851042e) (w 0x3e421588b9111e 0x15602a8823090e 0x15409fc9971165 0x3e4215888f037e)) (q (w 0x74c1714055890e 0xcc45e7851501f3 0x9ae08380be83a7 0xe2404b88cb0bbd) (w 0x40c2c28bb2812f 0xaf613d8579062a 0x6c187834f0cd9 0x52c16882f90086))) (q (q (w 0x187c1a486ef029e 0xb460818b0d07ea 0x1262051c0a30215 0x98e0ba826307de) (w 0x211c425843d0ef5 0xc4e250887e85f3 0x2ce21a7c11b017d 0x10ea1b6c23d00ba)) (q (w 0x2f6c1c0c3b108be 0xedc559833d0802 0x28c4083811906da 0x1f6c11d8015000e) (w 0x1b940fd81d9108a 0x2104081861f161a 0x1b40608851090e 0x168c111823686db))))))) (q (q (q (q (q (q (w 0x384427826d0636 0x21041b6879d176a 0x8ec243806d10a2 0x8e42744237832a) (w 0x6545fd8b290042 0x31c0f781f70166 0x65411d85f10372 0x17c446a4021846e)) (q (w 0x8ec0ca84570aca 0x17409081cb0042 0x1c03680210572 0x2d1a010c23b090e) (w 0x31c14f817b07c6 0x40c58683970372 0x1a642db839911f6 0x8ec3ac84870042))) (q (q (w 0x6560478bc68167 0x7be0c785f10595 0x7bc67c82131405 0x6e406385f10166) (w 0x243c17485648167 0x31c0c780b318f6 0x121c11d80210372 0x155c2f98021800e)) (q (w 0xbfc59a84208167 0x312c04c418f87c6 0x19ec2d081428133 0x124152414391ca) (w 0x291442441ef8546 0x8de07d86248427 0x72a11dc26b0e29 0x1ab416a8e650ab2)))) (q (q (q (w 0x9320e5c01305b2 0x4c35682dd0552 0x5fe0bf85d084d7 0x72c36781ad02d1) (w 0x3ba437b4169818e 0x9b603689610a9e 0x146c198823b10a9 0x17c4136872b096a)) (q (w 0x1b3c1cc86a112d6 0x9ac06381691022 0x5a60d680130396 0x1cac37b8dfd10e1) (w 0x9ac0b484b70aa6 0x72c3678013035a 0x5a42ab81cc82d3 0x73a0b4c1690392))) (q (q (w 0x101c4e441c9980a 0x258c00087a105fe 0x40c17f8522839b 0x121c4ae81cf876e) (w 0x17cc0e586cf039a 0x736063808b02d2 0x144c4c281ad09b5 0x4c16d81690392)) (q (w 0x72c36781cd0d5a 0x5a6063808b018e 0x7264b2811b1519 0x1a843fc88610386) (w 0x5a400981ad0732 0x7364ae81cb0d9e 0x25740d6826b0391 0x294c22141c9839a))))) (q (q (q (q (w 0x184c63641cd842a 0x127a11dc2dd090e 0x114c21f80f106d6 0x258c0718107089e) (w 0xb6c16e86af0476 0x12dc39581ad0862 0x72c36781690392 0xdec21f41698026)) (q (w 0x113c00e84530872 0x2cd404d80e3020e 0xb7435c86af01e2 0x204043843105b6) (w 0x40c58680130392 0x72e0e586cf05fe 0x216424383df0e29 0x4c0e481690396))) (q (q (w 0x5a6081861f029e 0x38f20e4c2ff0925 0x16c40e41c5838a 0x72e0c8826080b7) (w 0x8ee420811b1049 0x6c18880fb0851 0x45421b837106e6 0x77c12e42618eba)) (q (w 0xda4346822f0b5e 0x9b66c5877a84d7 0x22e20fac1f50fa5 0x7b406342a585c2) (w 0xb2e2d182cc83db 0x29a16ac61901d9 0x93a170c2830182 0xd1c21c83f7061e)))) (q (q (q (w 0x3b840df430f88d2 0x1f2c0aa8311852e 0x1e2218dc8ad08da 0xc6e18d806719be) (w 0xcb21b6c08704d1 0x224c3f28ccb05a2 0xb4618d87ab0916 0xc6e00c801b07dd)) (q (w 0x126024804b09f5 0x1bc66a819911a9 0x6e40858571018e 0x20c5b643718be2) (w 0xc4e20683128107 0x27d418984a10f45 0x10ea1b9c371090e 0xdbc0ad83df819a))) (q (q (w 0x1fac7418eb903f6 0x2c3430f887f1172 0x2542215c1030dca 0x91402883e3066e) (w 0x10343ca87a30f66 0x10c1f8801b0856 0x166c08580e30a5e 0x40c1c68b0d0e66)) (q (w 0x1461b88487004a 0x1bc2f884a115b5 0x3374063810b00f6 0x36ea1f8c1030c3e) (w 0xfc43c0857f02b6 0x42c254823b00f6 0x187c03680250296 0xd243a8869b0206)))))) (q (q (q (q (q (w 0x1441fd8ebd090e 0xdc424381030c3e 0x49602883fb024a 0xcf43ec8a890701) (w 0x2c341db84a103f6 0x187c0a580430dca 0xe0608580870206 0x56c13783c10961)) (q (w 0xe0441587811aa6 0x42c254807b007e 0x1a34081861f004a 0xe34399859b06d2) (w 0x1441fd8ebd090e 0xdc424381030c3e 0x49609284010816 0xbcc67b81b9079d))) (q (q (w 0x24544e1889c8703 0x33741f18337018e 0xbcc0818b0d0c3e 0xcf41c083b7067a) (w 0x8441af4381876e 0x2dfc06387810ae2 0x42c037838119ba 0x121c081861f0be2)) (q (w 0xdc402883fb024a 0x31c48f87aa80a3 0x337419b879b00de 0x1e8c3d988d70216) (w 0x121c081861f00a2 0x14ec1b2405186e2 0x3ec45581ad01b2 0x3ae404383bf16a6)))) (q (q (q (w 0x42c30f8119018e 0x40c07185b90372 0x22e444c87eb06e6 0x1034205840110fe) (w 0x21da092c371090e 0xe063ef835f81e2 0xdc409284870151 0x15ec3d6412580a2)) (q (w 0x170c22d81f70ae2 0x1b43ce86230b5e 0x1ecc3ca80250be2 0xd243a883ff0812) (w 0xf061b881250f62 0x5d405382490f39 0x21c06382ed0566 0x26b40a781b90f26))) (q (q (w 0xa7c30f83c11972 0x17c41b9810306d2 0x49424387a300a2 0xdc424380a906e2) (w 0xaf4572405180a2 0x4960818b0d183a 0x319a1b8c0a31119 0xcb41b889ab036e)) (q (w 0x41c00f437380da 0xf0666e814b018e 0x20521b9c05106e5 0xdcc1b882bd0146) (w 0x3c445142bd80a2 0x40c03a80fc86e3 0x3f602880a280eb 0x223413dc27b00e9))))) (q (q (q (q (w 0xaf402880fd102a 0xf0441c42bd86e6 0x307436d890d11ae 0x168c295437390fe) (w 0xd2403688810e86 0xdcc092c1250bf2 0xdce02882bd090e 0x259a1e0c01d1145)) (q (w 0x121c02e806d1356 0x17402885f700a2 0xdcc02e83c1090e 0xfc602882bd090e) (w 0xdcc02e827b0781 0xaf4243805107e2 0x22ac19b88b886e7 0x121c09283f190fe))) (q (q (w 0x49602882bd06e6 0x31c0fb81911931 0x20e21ffce15092a 0x21fc23383ff08c2) (w 0x121c1b388211156 0x284c3114367909e 0xf04092884f06ce 0xd9e02882bd06e6)) (q (w 0x9bc12d81751705 0xbcc5bf878f0aea 0xda4196861f0d1a 0xd9c03688210206) (w 0x14415e85f10782 0x259c0dc82e086cf 0x123c39842e18506 0x94c1ed83ab01aa)))) (q (q (q (w 0x3cc1fb83f5002e 0x2c3402185a101ea 0xd8425085b90c7a 0x4c408180e30216) (w 0x5c4d58840802f 0xfa00bc027090e 0xd9c170801700ea 0xaf4092802700a2)) (q (w 0x152c071401786e6 0x9ec013c03f1026 0x1441b38125090e 0x5e15e801700da) (w 0x743d485f900b9 0x5c02884890f46 0x121c07e87a480bb 0xcca02ec01700ba))) (q (q (w 0x1d0c1bc827509d6 0x1eb42f883491ad2 0x1ec402885a3132e 0x28c3d240758f4a) (w 0xcdc3d140f3890e 0x5c02e87ab090e 0x5c3ce87b300ea 0x128425c81d280eb)) (q (w 0xe3451485b9003a 0x2c34607861f0eba 0x16bc37f8b6d0206 0x303c5a180fb0136) (w 0x187c586869b0eba 0x1e8c2dc81030692 0x14407e87a5090e 0x1eac3d887950f4e)))))))) (q (q (q (q (q (q (w 0x5c3d980750f3a 0x3cc3d1405d80ba 0x43c159879280eb 0x5c25080e30f36) (w 0x5c028807500ba 0x18a406a8032802f 0xbd418583bd0c6e 0x20b4002812716fe)) (q (w 0xebc05187e11086 0x6c02183f50776 0x18f430f8b0d0d36 0xd2419680e30216) (w 0x367a002c0510206 0x9bc063819100ae 0x1a6c1608cdd1d8e 0x40c1a4861f161a))) (q (q (w 0x1442fc80171082 0x1d6411c81ca8067 0x31c00e891f110a 0x42c051806f0116) (w 0x1440198487000a 0x2b1c23c4005802e 0xce42088130692 0x1a6c42184911029)) (q (w 0x17624383490146 0x1442fc80050066 0xce14d856a800b 0x5a03ac03f0571) (w 0x28c44240d5826e 0x1440c580f3803a 0x1406a8487002e 0x17400280d481eb)))) (q (q (q (w 0xf3a002c05101ea 0x14419681b905e6 0x144079405d802e 0xa64221405d80ba) (w 0x6e45bf80c70f02 0x1442fc8369121a 0x1402e8487002e 0x5c02e84870152)) (q (w 0x3561688886800b 0x121c3d180510bf1 0x5c054800500ba 0x4a002c05d090e) (w 0x1bc13780d113da 0x142f8814f0492 0x2fec06f8122802f 0x1bc13789cf1596))) (q (q (w 0x142f8814f0492 0x40db80518322 0x61c2e5405d800a 0x9ac75683bf0472) (w 0x1bc2f88405109e 0xda402e8995029e 0x1400081030c3e 0x210c51f84f88153)) (q (w 0xda434685f1133a 0x346081861f029e 0xda402e89950152 0xb02054c1030c3e) (w 0xefc324869b133a 0x187c02e836881eb 0x34440a405d8206 0x2a402e80a301a3))))) (q (q (q (q (w 0x604034866080bb 0x1741fd87968153 0x237443940fd800a 0x49617989c28247) (w 0x1740028001065a 0xac6a9405d81fa 0x141488d9e81fb 0x188407e8ce0824f)) (q (w 0x49a0c5c6a50d1a 0x24448741278306 0x70c0958d591a5e 0x11cc00285f1024e) (w 0x247c147852c8307 0x6460e180c9088a 0x4c0e5c0df1ab1 0x5a42984013800a))) (q (q (w 0x4c124c01105b6 0x11cc00285f10b3a 0x94e4ca801c8027 0x3ae413dc40501e5) (w 0xb0602e82bd8216 0x441681830321 0x3420c1c489000a 0x40c1829f0026)) (q (w 0xb0424482e9000a 0x3adc00e401380ba 0x1afa0c1c8311072 0xae42cf80c30332) (w 0x2f44047812b15be 0x70c25b88c30642 0x86423980050be2 0x9240188004811f)))) (q (q (q (w 0x11cc00285f10b3a 0x3a3c12988188063 0x1bc3468bc702ea 0x14000810b06d2) (w 0x23c018818300ba 0x17417484890026 0x31f2018c0050002 0x4ac6ac8445142e)) (q (w 0x11cc00284b70192 0xba400280010306 0x26c401d408f8912 0x247c296840500de) (w 0x3241958445003e 0x1400081830386 0xc4047848905d2 0x20b200fc05d0026))) (q (q (w 0x23c00f884301ea 0x4c02e80050002 0xbfc60b81e28027 0x228c00fcac3070e) (w 0x1bda01dc4051c7e 0xec4cb408f807a 0x40c586894b034a 0x10c4061c375147a)) (q (w 0x258a047c489011e 0x14342ce808f0396 0x4174848908e6 0x7444f408f800a) (w 0x252c0d280c30076 0xdd451e8103161a 0x1bbc04780d10077 0xc4009829f0692)))))) (q (q (q (q (w 0x1224218850d00ba 0xc65bf87868027 0x211c40c826b029d 0x23e081861f0be2) (w 0x922061ccb50009 0x30a064c5f10016 0x11cc06480131842 0xba424480050002)) (q (w 0xa5426140c380ba 0x100c16940c9800a 0xbfc561838707fa 0x20c441785e70d7a) (w 0xac2d740f5906a 0x225402d881d04b2 0x23c0d2801f1096 0x1bbc002800103b2))) (q (q (w 0x40c586894b0692 0xda4346838d12ae 0x3d402e8375147a 0xd2437784310a1a) (w 0x30c06481031296 0x402e84890026 0x3f42d7402b800a 0x210c441882d102a)) (q (w 0xda4346838d12ae 0x14340ec80c90056 0x2c4400280010026 0xba400280010186) (w 0x49c000401380ba 0x4b4011402b800a 0x1ad2047c7250382 0x1224202808f052a)))) (w 0x356406f80e101e6 0x47c0050002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160269013145),(1,309519165923802806174831992866),(2,1826968),(6,131956496031856),(9,1058469072701227123),(11,71950266593185113322097256689113808961),(14,843864),(15,58492969225599454308442043683881828386),(16,123710024900743),(17,74961887160650264221007992),(18,15101321425),(19,123709689348150),(20,1040432126954569774),(21,1008928924561236083),(23,279804675381667572573282623498),(24,157245598990438),(25,1121520566727778418),(26,1085494518756008051),(27,119309226369078),(29,7140022271288909225866984858329178),(30,131956093378672),(31,123707273224246),(32,213006),(34,1058470171877269679),(35,32342455257719094366060550),(36,58830448975883),(39,143),(40,1072142520740641929436408471617),(41,1053965471060451424),(42,14967070844),(43,1121499123901980838),(44,134155586650226),(45,8855274924974552252467),(46,1040454674191745139),(47,131956428898385),(48,1824024376250146892),(49,777456569993672701235324600326),(50,131956026589296),(51,6510313489),(52,1823976541990764550),(53,134155586912370),(54,1581239),(56,173177041035278),(58,123707944517686),(59,1504311684532150286),(60,1414193508872790042),(62,8855491103254626852928),(65,247607654820326878592253444111),(68,113652235457531251960594505),(70,79724190720046),(71,8486511202831022088289),(73,1080992568060043376),(74,12215058583),(75,68176633929745),(76,8855301948774091194415),(77,1841990940500246534),(78,1414190210337841178),(79,4016392523092514450817533532962830),(80,1630361895557357579),(81,794712),(82,557131656484337686070839877773),(83,1116998272919207993),(84,30829305676286903606919174),(85,557135888979098447283307552910),(86,500916249596007452945182747866694723174472),(87,4807488211954425060980375900266638),(88,307039356467338392155630084124),(89,1058469619772547207),(90,1080943082923057211),(91,9150449851753615007760),(95,385050),(96,127005874454574),(98,1058472917166243954),(99,1425454),(101,8855491060922825105507),(102,37388756518826913665820099265398194186),(103,1080966727188471920),(104,9150593989484901482592),(105,9150449853955188465722),(106,128657894416490),(108,1747451636638908488),(109,136902150979630),(110,121506505072786),(113,26),(114,10552659129079122223257),(115,13577312604388663763017),(118,1837523629186318408),(119,1080983769819512859),(120,62679075733538),(121,15436873816),(123,309521281802300121994276380706),(124,32945368614000418885812230),(125,1751918947952836614),(127,6912884750),(129,428),(130,17780452845533653648742641614165655570),(133,14),(136,8302034751046850683025),(142,14630912059),(143,1071953479478657070),(144,842273747042017394),(145,1008926175781453851),(146,136904701239367),(147,1004404983767359603),(151,3959832602),(153,33853944816850376856051746),(154,1085496166010183840),(155,136904164720754),(156,33853944816841031007215650),(157,3408064),(158,1080987068354723898),(159,131949717626968),(161,931034281038656337069954883672),(162,2312474499490712734590396061327378),(163,3689785696343975804946),(164,70730646814484620961644594),(168,12885286938),(169,36272091640008665385730100),(172,53175488817531951890484530488921219118),(179,8855473083362115977272),(180,94018043199622),(185,1819509228529090594),(187,8302025743846790660240),(189,1080964527627829306),(191,20605366676720917908702815054700265506),(192,1324114368627269638),(193,1117019166458986554),(196,1116994972370346042),(197,8782592878151523112697800610471982),(198,129207717552303),(199,846785747288804535275905835023),(200,4766925873161594501204917351481459),(201,1117015865776586848),(202,1085463728604979335),(203,11807033231835982643312),(207,122060488319064),(208,1117015861212618849),(210,24026857507),(211,157244794028176),(213,1121519467484610713),(215,7158165463548002771082),(219,1040454674191671360),(220,47),(221,10994520702001000833034),(222,32040223802814887383883786),(223,174),(226,8781713157805120544907),(228,6912819214),(230,8781663595116522250382),(231,7718363227),(233,7342497225312351914061631659786246),(235,74962256289212361784475745),(237,136354609905778),(238,1013430325701976209),(239,130845172359183),(240,129208120270962),(242,131956831289415),(245,9150666053128802877545),(246,792727004046802990),(247,172627285393419),(250,1117024659453141020),(253,1558433506752421907),(255,35737282363409),(257,1040432131183337625),(261,277328793864097632646026510352),(262,886437612163849164542370693178),(265,8633941019883402027051),(269,1121518913030201433),(270,7158178972145177116786),(271,107212048482320),(277,1080987068086288438),(281,563016481593237611),(282,11289668611578937106450),(283,30225064149926471671037958),(284,15705333875),(285,981890284365807643),(286,102816619585650),(287,247617025508246573941046968348),(288,102816350888050),(289,136905372475507),(290,1824007879146037254),(291,124808731189362),(294,124258908258418),(295,193520556769360),(296,1012672735236750122827624357922),(303,193520556802136),(304,55501069840784209811181177627587395611),(305,4584364367596924081625653805113414),(307,100617260679225),(308,1842004685469474822),(310,7084198309174954033168),(313,63225878470682),(314,1693419988130267224),(317,126458870571105),(320,299611715936415142285970522137),(322,247607352773361936419642425368),(323,74957828291419568188260376),(325,13872514559911175979064),(326,8892402621749917139120),(327,9866182799),(333,120410819158130),(334,1035927977504489526),(336,1117012566838542363),(338,74962034730069013874352183),(343,120410684416114),(350,1117019166458642529),(351,37782879758955350617096239),(353,68727060832285),(354,134704335839346),(355,1657386792527724592),(356,276899572657911084732245871725231149004965029429477410),(357,1711436585998639212),(358,208915598835820),(359,12483526800),(362,30226244885683270161104930),(363,193520556802128),(369,17531121683048928624328710),(370,208915598835804),(371,136905641074802),(372,15436898419),(373,6287836686233079832536956499279882),(374,15975393810079520440326),(375,1925342),(379,255045873156951779398740230154),(380,12323506031605272674368),(381,1017928977057505394),(386,8338928240844812271730),(387,15436677319),(388,299613227610234533879222730786),(390,58827831918639),(391,123323421648819866093494365),(392,12953321625),(393,1117012560328482841),(394,3758546994),(395,1117015867520909405),(397,517972787932028935),(398,175929981149239),(399,581900131001166700160738517107),(400,8670974120176542671014),(401,105565598990392),(402,33853944816845430664527916),(403,9150666053126252814400),(404,117269752556264099083411545),(406,720966),(411,68727195131995),(412,58829979648070),(413,1693472765024043112),(414,671814),(415,7302553858654636807934968194465862),(416,11677868097),(417,1035891143395295323),(418,7626495532557135621407211329585186),(419,15053106169082507141192),(420,413),(421,6774587281134563412350251209130054),(423,6107389999),(426,999919527894032538),(428,67797402372312751034157166825516400650),(431,1035947768713789474),(433,63228496027733),(434,59380809293866),(436,432),(438,1842004685469474831),(440,9150620954452581629986),(442,420),(447,1441283835039711280),(448,126458467860570),(450,12282290222),(454,416),(455,1823983689890152463),(456,8486502173637977514081),(457,1777734),(458,1573038),(459,1053968771272564838),(460,424),(461,58830046847058),(462,1085484072456175761),(463,124259646742642),(464,1099002568523808882),(465,1085494517279621265),(467,1121502421899804825),(470,63140865400600210235890985673886859292),(472,30226244885682719197118474),(474,1116998272919207960),(476,4464621029226359218201),(478,175926222954521),(479,157245934887087),(481,30225322453892447099502598),(482,292760367212609550),(483,1072090532096639916151027367978),(484,100065222246415),(485,6510280784),(486,131953878859888),(489,921139219441970303187357696050),(490,6899902034917157068915),(492,1751932692922064902),(494,1450049),(495,3858335208039200033562429585593861982363205642),(496,70730351788197524349730931),(497,188024206712923),(498,999919524135051352),(499,8302034752697594519697),(500,13356357008817132494946),(501,8892344075502973329561),(502,222846737750257574251306500102),(503,517972787932479526),(504,1117021365079048307),(505,132504104607790),(520,15052993577442018426905),(521,34456525915544701768908806),(522,63779392733266),(523,9003087574945777442930),(524,1117016964952678514),(525,1080966171660525626),(527,720978),(528,27202970916779489044348943),(529,247607655078608315572683882502),(530,109412398879118454434881627),(532,14315123814493904920648),(534,1657393389933232205),(535,1117015865775751232),(537,1121530462131069129),(540,1837523630058840140),(542,183626025984017),(543,6510313552),(544,1837530777085706321),(545,1013416031379906705),(547,15054128499942016950360),(554,123323420558933361764605981),(558,6490618680823613094433599166554118),(561,2535600817008984088950525611352098),(563,16644595826),(565,1657386792527667271),(569,1058470171944280203),(570,1752057489169596433),(574,995415927595483293),(575,16108069085),(576,7084387493898434904090),(578,20771621605576233810990790559838642210),(584,175926222970905),(585,4966629390),(587,8634112177563386011744),(588,1017933374499733618),(592,745531),(596,157244794028188),(603,129205704024239),(604,194621209362531),(605,194621209395299),(606,1585403418746421345),(608,1121498574146166899),(609,837770698043023475),(616,1017933924591100018),(618,108816532174566936611143718),(620,8781690634856966840435),(621,463901001343385614),(622,8634076146574324047986),(623,107214867447922),(624,193520556793933),(626,29058670640),(635,842273747041992818),(637,58830449360938),(638,483357),(644,58830785044560),(648,193522167455836),(649,6899906522572792053874),(654,102816619348082),(662,6899902032168378056819),(667,85771571437656),(673,33853944816841031007174690),(675,13429788193594314162220),(692,1711436585663029293),(694,1053968771272278030),(696,1908959),(697,14020088509751939129436),(703,114859759901112008570536001),(705,68726658130005),(712,960756330244797695202607767586),(713,4362461201),(714,58827831894042),(716,563012082338594881),(717,203424281813093),(725,8117288054694178029595),(727,532528),(729,188024609194009),(730,116010692010099),(731,1017933375104016498),(732,745491),(736,896338109720888330699430953002),(739,4362526745),(740,208923651973212),(744,517973337956999210),(745,8486484121854327742506),(746,70730646787462470421659686),(747,8191178623677325320289),(753,579425458704555253046377447483),(754,19194404878),(756,1080987068085764150),(757,208923115102324),(765,68726725247041),(766,8633940996796946661425),(768,981886985562406939),(770,11806956645352945360961),(771,563016480385105985),(777,155),(780,1842027226665943074),(781,3449143),(783,3514655),(784,3547451),(785,532536),(786,1747451634491162658),(787,1769969632628015138),(789,11438053248936052187151),(791,1040455772025577647),(808,2343067),(809,11142914389993918423082),(810,1805998429646979106),(817,3186987),(820,72846414703417783657824416),(826,3547439),(829,188023401283666),(832,3350835),(837,132503433502890),(838,3547447),(841,8120705079),(844,15705358563),(848,3481963),(850,3547457),(853,1012669107979486758199131250722),(856,136904701657271),(859,1441220608355999799),(862,1504264404861722698),(876,122607291736199),(882,3514715),(885,106114684551321),(891,1080944184179867760),(893,9150593972441799458881),(897,1058452027854938254),(914,1116972981198831736),(921,3416435),(922,3449203),(935,68725987041360),(937,563013731606028376),(939,100617260572807),(942,19193880587),(945,19193348113),(946,28723617905),(954,2343055),(958,12987624852548561412188),(971,136904701575321),(1002,284756435243629658348332335110),(1016,21475369008),(1020,13355960682153648021546),(1022,1121528813870252208),(1028,1058442681200550027),(1117,1932180594215043192),(1120,19193798731),(1122,196819561537571),(1125,9664692239),(1128,70726772642440921022529588),(1131,19193880635),(1132,986391134678147211),(1135,13208386729564038815782),(1138,13872496542763753201752),(1139,1035947773545725979),(1149,3481959),(1154,136904768684185),(1155,1585335794821455960),(1158,3547423),(1160,11142297321521979711530),(1170,1288149352678653966),(1173,199027308847139),(1174,8634076146022420242579),(1176,8302025745496863408282),(1181,86319984803898),(1183,1085468127322824846),(1184,3514721),(1185,3481935),(1189,3514703),(1195,3416379),(1197,3506368),(1201,1008886590141939808),(1203,126456722817088),(1205,3481903),(1207,122060556427459),(1211,129205166784558),(1220,172627285393437),(1223,777458384895053156020363075630),(1226,1117015865104736310),(1227,7584096344),(1228,3416445),(1238,19193880605),(1239,15503966254),(1241,3416411),(1242,68727262290027),(1249,136904701427887),(1253,8302021228152870928541),(1258,13208413754460270542886),(1264,563012083009724464),(1266,1035930179346415643),(1272,3481969),(1274,1116994972370542650),(1277,1414189110826229786),(1279,1085498363892047977),(1280,1085498367785369776),(1282,8486484158686758821927),(1283,75263934305749616066535569),(1286,9150639008432972570679),(1287,13651153631026661179442),(1290,9150639005139001606187),(1293,1071985919098314891),(1294,7158178974346951868550),(1295,1035890044017926246),(1300,3416427),(1306,1080969473349263407),(1307,1711436585461702748),(1308,13577366650333239771216),(1309,896341132625904374340834295882),(1310,3449191),(1313,1121520016837673154),(1316,1013431426891710658),(1318,8634112159971199967296),(1320,16712106200),(1323,16040878255),(1332,119859250954267),(1353,175930249584696),(1354,247615513981974117185715519494),(1358,13356005721448725102666),(1359,127008761438383),(1362,8389140528),(1364,563012083009781840),(1371,19193618461),(1376,1080949679992873053),(1377,193521630584924),(1387,170436717895730),(1391,1058448728716075162),(1392,1657386792527921249),(1396,193522167455817),(1400,130857521233966),(1403,562999985562935343),(1407,68725986951197),(1414,3514711),(1416,1080993118353318063),(1431,544999334170386520),(1433,16175161566),(1434,188024206442515),(1437,15975961337305821478959),(1441,1441220608355999797),(1443,886440030163260558101455970394),(1445,16175128798),(1448,15772475614),(1449,1004398935580745743),(1450,8892344075504718160017),(1454,13577366650333239771233),(1455,1558314198265192477),(1458,14020966716625669070901),(1463,1121530461929537689),(1467,7583834159),(1471,2342929),(1482,30225285546890752019488778),(1483,1558314197728321565),(1492,136902150955153),(1497,28790423634),(1499,1085463728873414798),(1502,22953009234),(1507,1085463728604979342),(1509,68727597850716),(1512,589325654546643882297691291803),(1514,8634112156672665083962),(1516,8634112154473641828406),(1522,91277847448039477437923375),(1523,8634112174270018224142),(1529,562985691509047338),(1535,1711436585998639196),(1544,72846451619420630209118346),(1547,183624683593798),(1549,111834788881277649919819792),(1555,157235599204378),(1556,1630361895557636173),(1558,1414162722278776874),(1560,8670960626972128403595),(1566,183625354706958),(1574,79724190687278),(1577,1504264404458881038),(1582,824256600088977543),(1587,126456722677824),(1589,130854300278954),(1590,8634076146023963771018),(1591,15772401839),(1592,101716571013262),(1596,1504261105521393678),(1597,8670987648018593210506),(1601,53198639723788536736989320),(1609,96218677125255),(1610,1013426478418247825),(1614,13208413755560453562471),(1615,8781704123664945242278),(1617,13577348635934797389872),(1619,72846082666534655126831298),(1623,13355929156955920621615),(1624,136904701657263),(1628,1116992773347287094),(1630,136354475475033),(1635,131955691233424),(1640,130857521504398),(1641,1121528814340227248),(1643,15503966383),(1645,8302021228151058964634),(1646,2342959),(1647,12953264273),(1650,68727597858924),(1659,15436054599),(1665,1013430877135913114),(1673,128656887865482),(1674,9150404784419448447030),(1676,13872496542763753201720),(1679,8191345281055143190685),(1684,136903225057464),(1688,9150638968851158327395),(1691,999919527893614667),(1693,1071983720075288710),(1696,1058472918978617519),(1703,123708011577497),(1705,1396179110363332663),(1708,100617059246230),(1710,1071957328373358734),(1711,119857236893723),(1713,1008926170479853643),(1714,16175194158),(1720,68727060914268),(1721,28455182449),(1725,119859250692123),(1726,1819518574713471015),(1728,157236270161967),(1733,66524816007216),(1742,8302034751047320739985),(1748,7158178969948368552070),(1753,1121530462734844057),(1754,563012083009732650),(1755,8892402629996791070865),(1756,8892402629995449114800),(1758,8302034738949739716753),(1762,170435509936178),(1764,16175055023),(1765,792729753094307879),(1772,1013430877135978650),(1776,68727060570159),(1779,68727060570129),(1784,1085497268340654256),(1790,4612203994514123972650),(1791,16040943662),(1793,1080992568462647392),(1796,123323642009942486707617830),(1797,59485386977857125842466693992000307234),(1805,9150404801458388541468),(1808,1080983763846643793),(1824,1080969470195408960),(1828,1080983767806246939),(1831,106114617442457),(1832,106114617417881),(1837,130857454854339),(1845,1053944575707963435),(1849,136905372663961),(1853,72539681625894416395173932),(1854,1053962166686457949),(1860,8120967248),(1861,1080987068757123136),(1862,10552546536335631712270),(1863,1396179110363324454),(1865,157234122432526),(1868,8855491099955487432747),(1871,106115221364881),(1878,1117015865373171770),(1884,136349106503695),(1886,157244794028156),(1888,2343086),(1895,563013732679901276),(1896,12953460782),(1897,13355929156954108542991),(1899,15772401710),(1900,1040432681274704047),(1901,16175054894),(1902,121504424403051),(1906,544999334170386529),(1907,8855473083357954695207),(1910,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1400080e1002d 0x140008d5910b2 0x5d417f83ee8187 0x40c1b4861f0186) (w 0x23c4218887110a 0xae009805d0056 0x23e1f78175178d 0x13c45582ff057a)) (q (w 0x39cc00280011146 0x3cc00283fb080a 0x39ca061c01300ba 0x14068801d07f6) (w 0x17406188850056 0x3264cb889e8187 0x134c07d84c701b1 0xcd461e84b5010e))) (q (q (w 0xe1c00f8c17166a 0x69456182ff0d7a 0x228c2b8890481c3 0x3ec38640f5800a) (w 0x53c19f817d0102 0x225440e84b507de 0xbfc0708b35114e 0x10141fe840301ea)) (q (w 0x187c1a486ef07f6 0x10c40818b0d1296 0xdd451e81a50912 0x17401580130186) (w 0x12015c05d01e6 0x396081861f01ca 0x223407ac32d07f6 0x140008c9d05fe)))) (q (q (q (w 0x4c4438375147a 0x30c444805d110a 0x2d40bd40138056 0x187c028402b90f6) (w 0x764014810306d2 0x1dc04f4029837e 0x252c59d84e50ef6 0x28d40f381750206)) (q (w 0x1461b48675018e 0xba409384870089 0xa60df80130052 0x4c01085f11a75) (w 0x1e02022c0290472 0x2dfc43c806f011e 0xe5c17f83e30216 0x2c3430f802900bb))) (q (q (w 0x4c24380450206 0x1de081861f1d82 0xf8c5a382950981 0x28f40818b0d000a) (w 0x1141cb809306ea 0x1dc0148013090e 0x37c1318016811f 0xf8c6ac885510f2)) (q (w 0x187c1b48239000a 0x210417f8103161a 0x40c586802107c6 0x121c0148045072e) (w 0x2f9a00bc08f0026 0x5c063808b16ee 0xa403b80450126 0x36da00bc013090e))))) (q (q (q (q (w 0x1de44148219015e 0x8ec6bd806f0316 0x42c2548b7f0c02 0x9400285f101c6) (w 0x166c081861f06d2 0x4c243838d0e66 0x3b02010c1d9002e 0xa6081861f006a)) (q (w 0x255c1a4869b02b1 0x18ac0a74035871a 0x187c2f8882310a2 0x1161b4868d0206) (w 0x8203bc3e31101 0x5c0098487063e 0x174286802905d2 0x2c3430f8cdd018e))) (q (q (w 0xa400984870206 0xa61df8ebc8043 0xfc4098b5f0f71 0x3341b7843a80bb) (w 0x1f641db81fb067a 0x29a401a81571056 0x52c1df80810476 0x1434014805d029e)) (q (w 0x1b945868025000a 0x31c1c687330b36 0x121c081861f19ba 0xfc2014c013002e) (w 0x337406380451962 0x5c24381030c3e 0x5e01482390026 0x1f2c1b7815707bd)))) (q (q (q (w 0x24ac19b81fb067a 0x9400283b7135a 0x166c51486e5161a 0x53c040838d0e66) (w 0x11624381030c3e 0xcf451c83190fa9 0xdbc1b5832f07ee 0x14d45a981ad0a32)) (q (w 0x1143ef88790f02 0x53c5bf8081010e 0x28a458683490e4e 0x31c1c687330b36) (w 0x24c081861f19ba 0x8400984870052 0x1dc00b83428043 0xa40108881115a))) (q (q (w 0x4c2438103161a 0x5e4ca85e88027 0x860028cdf059d 0x394400240298026) (w 0x1146a08028808b 0x58c72740298026 0x2a7a022c013000a 0xa60df80290472)) (q (w 0x8202eccdf0009 0x1400080131ca2 0x14c12182bc80ef 0xba4036805d0322) (w 0x1dc24480050002 0xaf202ec0130052 0xfec14b8e9f01ca 0x174588805301e6)))))) (q (q (q (q (q (w 0x4c002800100ee 0x6fc022802905d2 0x223c07b88868027 0xa63f088831112) (w 0x327a022c05f0795 0x61c10886d9018a 0x1400080130be2 0x17e20280a280bb)) (q (w 0x40c30f814f1d72 0x23e720842e80ef 0x152049c9b50bf9 0xa4476c81f7154a) (w 0x140008489036e 0x15403b80d080ab 0xbcc1c9405580ba 0x402a89c30f2e))) (q (q (w 0x3c44424055800a 0x1fac1b8405d8fc2 0x10c4009805f00ef 0x3ca04fc0550912) (w 0x1da057c0050436 0x17205ac0f3080a 0x4c02a8431013e 0x154057409f8912)) (q (w 0x10c4009805d013e 0x144a02ac0550912 0x37c28e409f8026 0x8f446c8c5d013e) (w 0x122400280010026 0x213c0ef87f0813f 0x21c4ca840505da 0x4c2f8810b0146)))) (q (q (q (w 0x27c1b486a5053e 0x15404f80d100aa 0x27e0d5800480ab 0x402a812501e9) (w 0x15405780c3800a 0x10c400980c300ba 0x8601080558912 0x410a815f0dd5)) (q (w 0x27a057c055000a 0x27e029853707f6 0x1540028e510001 0xa3408040218042) (w 0x91c61880dd08fe 0x2440748473038a 0x2f440c2819b15be 0xacc107828f0642))) (q (q (w 0x17c40e1870318d6 0x15403684890026 0x8405780050002 0x250415984bc8187) (w 0x119c06180530206 0x2bc00280010026 0x30a062c0550042 0x840028001096e)) (q (w 0x2bc06282b3013e 0x15400280010042 0x860fc83c68003 0x12ec0a180610df9) (w 0x1bfa02ac42d0966 0x210204fc4bb0136 0x187c25440af9b02 0x58c18840c38206))))) (q (q (q (q (w 0xad4062c001000a 0x1411e8202819b 0x9b475c40d18026 0x7cc05581f716fe) (w 0x334409b81871cb6 0x40c085861f00de 0x942f880d100ea 0x1415c8157019a)) (q (w 0xe540098001090e 0x71c14881ae81a3 0x8f409082df0d32 0x121c00980050b6e) (w 0x2dfc05b40dd8002 0x2ac0ed8223062a 0x187c03783bf0d32 0x55c01281030216))) (q (q (w 0xae406e8075000a 0x423380d1019a 0x109c07240138026 0xe5400080050026) (w 0x46454a4001818a 0x4e21e8770800b 0x2d2a012c4fd0f71 0x463740758002)) (q (w 0x2de0008dc88157 0x459940c5818e 0x20b47568906819b 0x21fc349881281a3) (w 0x21ec42a860481bb 0x38a072c3690d4a 0x1d403240e98476 0x3d60008b5080cb)))) (q (q (q (w 0x38c08d88290c09 0x39403283690d4a 0xc74405406580ea 0x12841b486a51072) (w 0x39403280dc81cb 0xb5a032c0e900ca 0x111a06ec37b08d2 0x37413e86190822)) (q (w 0x3f6114828701cb 0x4065528d8b1045 0x17ca090c0ab018d 0x37421c41258002) (w 0x38c04386ef04d2 0x49e08580a30692 0x81c04080870845 0x2142095c5af0216))) (q (q (w 0x1df2096c45317fe 0xc7441141378a22 0x5662ac84d88287 0x285404582010789) (w 0x20720afc0c71162 0x13245704163863a 0x754192417b898e 0x103c223418588ca)) (q (w 0x61e06e8ae901da 0x1fb20c5c1b30545 0x57a0c8c16f17e6 0x407a807519ae) (w 0xb941a8815282bf 0xd243a8843f0bf6 0x54c2b486188333 0xff40cc8469061e))))))) (q (q (q (q (q (q (w 0x41c13883e50806 0x188c3778751161a 0x41a4810301c6 0x22c03889fa82a7) (w 0x1f1408680b7018e 0x6660008cd680e3 0x31a02fc05f02bd 0x22245bb815f8332)) (q (w 0x67a02fc07500be 0x1d4047419b8002 0x38a02fc05f1086 0x31a047c10b06da) (w 0x67e037808b127e 0x6fa0d5cb771069 0x56607a823902b2 0x6be0008dc9037d))) (q (q (w 0x7e444a8e99078d 0x31c0d585af0402 0x3d41b481af0332 0x3020dbc15904aa) (w 0x2a920dbc1b70372 0x22544598e990042 0x34a010c369106a 0x386c31140d3836e)) (q (w 0x188c55b8e1a838b 0xa920e3c1030c3e 0x34c0e3803f0d26 0x1d41a4869b032e) (w 0x34e0db805f01ea 0x34c03a80f5064d 0x209455b87bc832f 0x340c25c83e8836f)))) (q (q (q (w 0x38c04781070dfe 0x21440db81cb88f6 0x28a403a884b032e 0x2124081813b0c3e) (w 0x133406987db104a 0x17e02f80f500ca 0x31a032c60101c5 0x22ec08140d39b96)) (q (w 0x228c3f5801e832f 0x252c1a486ef1162 0xea0f1c103161a 0xee02f83490dde) (w 0x2b0c574840f0159 0x2b60bd8387132e 0x49a0c1c05f0305 0xb320f3c7eb1132))) (q (q (w 0x79c45c42038272 0x9a404e861883cf 0x168c0c38b43059a 0x27644887e3114a) (w 0x175c0ca80970f21 0x72204bc0010722 0x31c608808b0656 0x27400382e9012e)) (q (w 0xda43108391002a 0xd2434d86ef0ea2 0x614166409d8002 0x168c06e8aa505ca) (w 0x15742868ae9013a 0x79c1a487510dde 0x20840dc8034813b 0x4e20c2c8991172))))) (q (q (q (q (w 0x3745a182cd0fae 0x4040a185a30d6e 0x15740c1809d030a 0xd243a886ef0d36) (w 0xb3204ec05f0a1a 0x2a945a182e50266 0x1f84446888f0b46 0xd2434d8751013a)) (q (w 0x2b204ec55d0a1a 0x22cc1a486ef0e4e 0x2b628688a51172 0x22c42cc845903c5) (w 0x21dc597887a8203 0x4042d184050ea6 0x10c401d410180be 0x27402f80ad0202))) (q (q (w 0x9fc1a2403b8a1a 0x2f2c311874307ae 0x168c5978ce50692 0x22344428889111e) (w 0x17c04e803b0fc2 0x27634081868077 0x2f404e831d0469 0x250439a8b430b12)) (q (w 0x40c20a83750d4a 0x20ec5ea83690b46 0x229204ec82f1072 0x7e42a34097812e) (w 0x2fc1ec85af0e3a 0x39ac65784fb069a 0xe4400a8097018e 0x22b425a87ed0aba)))) (q (q (q (w 0x409d8a29114a 0x22e41b486a50286 0x25e02f803b013a 0x22642b480fd0b11) (w 0x14f428b40ad8fd6 0x16a414340fd8366 0x1fac44c80ad01ca 0x8a417b8104815b)) (q (w 0x165418681170226 0x1fac44c80c7142a 0x95405640e59156 0x2b631183750e6a) (w 0x40631284750415 0x764056882104e2 0x1d4451480fd01ca 0x2a94311861f1282))) (q (q (w 0x40c1a484b50276 0x22643f588a31156 0xec04e80970aba 0x9fc10140ad80be) (w 0x181c311875108d2 0x4163f28349154a 0x42a985d7193d 0x44c0b782368267)) (q (w 0x31c2ca830d022e 0x13240ea81050266 0x1d440fb827f059a 0x541a48aa50c46) (w 0x4ce000855d0722 0x205c3eb808905a9 0x9fc2b48bd91032 0x28f4234846504f2)))))) (q (q (q (q (q (w 0x188c08287430ea2 0x168c1a483750c0e 0x25c05685a30266 0x17c01d809d0aba) (w 0x2760d088b2812f 0x94429a80e7068d 0x228c45588b1146e 0x1d4439388990fd6)) (q (w 0x1f9423140ad8692 0x12d40444105914e 0x414119889f1cf6 0xb34234846503aa) (w 0x2b42d18b430c0e 0x1d4451e809d154a 0xd241ba869b0e86 0x25e01d805f012e))) (q (q (w 0x15a461483d105a9 0x28a45e58b430112 0x1a6c3a18751147a 0xd241ba813b082a) (w 0x2234442888f0b46 0x125c44387e11106 0xee02f803b012e 0x25e0d981d50a2d)) (q (w 0x43e483eb0f51 0x2d52056c85d013b 0x13f43e941058002 0x188c14187b307d6) (w 0x22e401d883b10e2 0x36f40fa41338002 0x82427e87b30f22 0xec31185af0506)))) (q (q (q (w 0x22cc438883b1172 0x402099c0010266 0x46c57b82a703a2 0xda431081030c3e) (w 0xd2434d83bd154a 0x164c10281008307 0x21fc23d81050f1e 0xfac3d883bd0306)) (q (w 0x20e455284fd0fa2 0x157444c87eb10da 0x40c30f83490d36 0x11c409c41838002) (w 0x1eec2d78bcb059a 0x20a43ec818907d6 0x2d0c2d187510aba 0x1a6c01d850d0306))) (q (q (w 0x4e600081330692 0x15dc2a184eb1189 0x14cc0ea8353015a 0xb340fb84fd0506) (w 0x4e45528a931796 0x28f40c185a31686 0xd241ba869b0ea2 0xec2ae813300be)) (q (w 0x40209cc54f0a1a 0x1e4143410184fa 0x71c3e88255021a 0x76408087b107d6) (w 0x1884514809701ca 0xda409d86230c3e 0x22ac5528103096a 0x1fac43688a31072))))) (q (q (q (q (w 0x4cc01d805f1132 0x1e600081390aba 0x19f4166853d0ca9 0x1f644178279046a) (w 0x2d0c2c480bd0c46 0x105434d87510e6a 0x20cc5ea834906ea 0x13ac19d40978b46)) (q (w 0x2f6000857d094e 0x67c7498c3d0159 0x252c30f805f038e 0x30f2072c3790206) (w 0x4c401f80ad033e 0x14cc05e837901ca 0x9e41418453059a 0x1d0c3a8894b03ee))) (q (q (w 0x40c55286231796 0x1e404b85a30692 0x4cc02f803b0272 0x1174043810a80f3) (w 0x20e43f588990296 0x16aa04bc3490d36 0x2d94052812f08a6 0xa1c06f80d70452)) (q (w 0x202439280970f62 0x7d4410815b0166 0x226428684fd006a 0x1e3c6f080c710da) (w 0xd243a8869b1bce 0x2a94103862303ee 0x134a04bc8b11072 0x169c07684ef08d6)))) (q (q (q (w 0x35c44da82511852 0x25c4558535096a 0x187c4f888fb0d42 0x22c43b28d73154a) (w 0x25e44c87eb1146 0x15840b9806104e9 0x754264889f0fc6 0x2963f3854280c3)) (q (w 0x239446283d70689 0x1d0c03080a509da 0x188c13f8375147a 0xb340ea8bcb06a6) (w 0x25c2d183490ea2 0xf4473d4061954a 0x227c25a84150112 0xd4c0ea80610a6a))) (q (q (w 0x1d4451e827f059a 0x2a943118bcb0e86 0x25c2d1834906ea 0x4cc02f80790076) (w 0x61a030c8510077 0x209442287db011e 0xd243778061109e 0x1d4416540798076)) (q (w 0x16cc3ce40978692 0x1ef46ec81570756 0x8ec086812d1262 0x213c412883f020e) (w 0x40c58683490ea2 0x8642f58df0814b 0x1d8c063877b074a 0x210c052814d0116)))))))) (q (q (q (q (q (q (q (w 0x213c03085a300f2 0x40c30f83490ea2 0x3b9442540798076 0x1842d1805f108e) (w 0xa12052c03b109e 0xa04507822f0452 0x376429f85410756 0x41c11d812d0596)) (q (w 0x1d4441288450fb6 0x210c1ba87350692 0x2cbc68c80a501c6 0x168c42380791096) (w 0xd243a1884f00c2 0xc2203cc05f0076 0x101412f827508ca 0x211c3ed80970a76))) (q (q (w 0x168c2b487430dde 0x209411483490ea2 0x2f2c1e883ac812f 0x3572052c11b021a) (w 0x1d8c063877b0aa6 0x2940a6806f0116 0x22442485e3012e 0x211c1ba8a3d0e86)) (q (w 0x1e40a48a4d082a 0x1841a487510b46 0x187c4228825109e 0xc9c02f803b0206) (w 0x2b0a01dc03b00f2 0x2212030c38704c2 0x1fb40784079813a 0x35ec044c431114a)))) (q (q (q (w 0x25e071803b00be 0x16bc04082070845 0x29605f8120813b 0x3b5a059c0bf1dad) (w 0x13b402a40bd8356 0xbfc0d780ef041a 0x1d0c393882f1062 0x28f40818b0d0692)) (q (w 0x46c1af405586ea 0xec28681a500aa 0x65c02f8375147a 0x20d202ac0a5012e) (w 0x26c4fa844107d6 0x160c0e48087003a 0x20bc41485090662 0x408a81190fb2))) (q (q (w 0x344071882b14d2 0x1bbc418882b1066 0x46c1c040a58692 0xec02f80a501c6) (w 0x164202ac055012e 0x10c407840a588a6 0x1f6401d805501a3 0x1da06bc05f1062)) (q (w 0x2d444240778862 0xdd451e81a501e2 0x51444f40b58862 0x33744488079131e) (w 0x1884081861f01e2 0xdd451e81a506d2 0x132c26482cc80f3 0x1e612a807881bf))))) (q (q (q (q (w 0x3c44f281cb113d 0xdd451e81a50862 0x6e40638dc900f2 0x2a94089810d0862) (w 0xa0c13f813b1452 0x2d4000848b0c46 0xec233805f00ee 0x38c04b80d700aa)) (q (w 0x42c05c842080f3 0x17c03b40b5862a 0xf9203bc03b00aa 0x1adc01f86fb132a) (w 0x41c08681c500ee 0x1e406b83490d36 0x38c000809700aa 0x1e622985c880ef))) (q (q (w 0x10c442387db01e1 0xec03b8055012f 0x6e44d7403b80be 0x21c0a740558002) (w 0x1de0e7883080bf 0x48205cc0010179 0x3ea05cc0b9069e 0xca418185b90eba)) (q (w 0xf2c19c843f0c3e 0x20c420d88330206 0x128405ec82f0fb2 0x2e60d780550172) (w 0x2c3451e840301c1 0xdd437783d71296 0xd241e5843f0206 0x2e443b8e2110f6)))) (q (q (q (w 0xe0206bc1af00aa 0x2e602a80d70172 0x405c81230165 0x48c0a88eda8167) (w 0xdf454a40d78002 0x20401740e58706 0xbfc0e48509067a 0x221c6b180d71112)) (q (w 0x1f8444188730166 0xbe02a80b9110a 0xfda03bc0771055 0x17c04d82ff0872) (w 0x2c342dc84e10eba 0xd2408186ef0c3e 0x128441787d91062 0x2ac0df40b38702))) (q (q (w 0x225409388b28173 0x18bc1a040d78fce 0x4560f086b08203 0x31c5bb8021018d) (w 0x1d408a82550332 0x2292010c1590076 0x28f40d28891024e 0x10e400e412386ea)) (q (w 0x4be14984c2825b 0x4b4098837b0161 0x4ce17f8895079a 0xe1c0bd84550161) (w 0xd2439386ef0266 0x37c09640b185fe 0x20404d80b101ba 0xbfc59a810b010e)))))) (q (q (q (q (q (w 0x2c341a487510dde 0x4bc06340b18206 0x2c444f8b77025b 0x6bc1ba8a3d034a) (w 0x8401784310076 0x6940788830825f 0x227a099c375147a 0xdd451e81a501e2)) (q (w 0x4cc07881228273 0x10c41ba8a3d034a 0x86017812f0042 0x221c091c1b50789) (w 0x31c045820101ea 0x20b4000888919ae 0x42a097c02100ea 0x2ccc44383ef03be))) (q (q (w 0x6fc00088850aa6 0x221417f888f154a 0xd8c277823e828b 0x28ec51b84d3065e) (w 0x4340558887092e 0x2ddc063888f01c6 0x28a417f81451112 0x1d441ba813b147a)) (q (w 0x10c409788850692 0x84441882d005e 0xe7423e84dc825f 0x7dc3c187fd0746) (w 0x22c0da83c503fe 0x221c05b80c700e2 0x1c60008859022a 0x48a05bc0f7111d)))) (q (q (q (w 0x664063808b0402 0x1c44448115110e 0x1f840684071905a 0x4bc0388123910a) (w 0x86010803b005e 0x1152038c0b501c5 0x63c04d87d506f6 0x100c59a833d0102)) (q (w 0xbfc0a7814b00be 0x20bc3ec883101e6 0x2c3430f83490dde 0x13141e940b58206) (w 0x44c138873f028e 0x52c7478259011e 0x186c081861f045e 0x22b2097c3750e6a))) (q (q (w 0x49a0a2c893006a 0xd243a8812f01be 0x51e0938822825f 0x28f40d2812f102e) (w 0x16f403a80b506ea 0x8aa0a8c0210076 0x4f201bc0370f2e 0xec05183fb0f2e)) (q (w 0x3a3c0b5812e8147 0x186c01b80a3025f 0x8401d85bd06ea 0x1f5c058403782a2) (w 0x186c05a812f1032 0xec2de803706ea 0x544010802f0862 0x7440898236806f))))) (q (q (q (q (w 0x2fcc13981ef04e2 0x225445985af1526 0x18841a4869b0fce 0x40c30f805f06d2) (w 0x36d43f640a3845e 0x2c60b681710fca 0x205c40587d7028d 0x1c43558438816b)) (q (w 0x20d416180dd0b5e 0x1bbc41787d91076 0x5b40c840718692 0x1c406b817b013a) (w 0xd24393810b010e 0x10c403a80b50336 0xa72038c021005e 0x9bc221412f8862))) (q (q (w 0xdd430d811d1aa6 0x2a60b580a8827b 0x51e2558d9d1491 0x51a0acc15d19b5) (w 0x38820a3c00102ca 0x1e020b6c24f120e 0x60e46b84a91752 0x66a0c2c053018d)) (q (w 0x2a412e4187880a 0x2dba054c22f0226 0x634063418985ce 0x646117830c831b) (w 0x65e03686010b29 0x20520ccca0504b9 0x22920cdc06d016a 0x226a001c8910006)))) (q (q (q (w 0x7f412e83c301be 0x2c40018be502f2 0x101c1444003822e 0xf940c38c2d0d22) (w 0x1f9c4448167071e 0x6d403682bb0006 0x186c1a4875101aa 0xda4310867506ea)) (q (w 0x2140a58113020e 0x31c081861f029e 0x7f41e140038002 0x154001819a82cf) (w 0x31c0cb80d48007 0x2140b341978006 0x5e426d887504ba 0x46c08b80ef17ca))) (q (q (w 0xdd430d81b511ce 0x65c2ca83690cea 0xc06380d500aa 0xc05a80528007) (w 0x6cc2e840b580da 0x12d42c48d7d0a72 0x97400c80690152 0x764058810b1aa6)) (q (w 0x45c1ba87350c36 0x16220b3c22f0226 0x22cc25a80fd05d6 0x8bc0b3889f0fce) (w 0x28a41ba87350c36 0x44c08b8055071a 0x55410783a68227 0x1544f287a91146))))))) (q (q (q (q (q (q (w 0x46c05880f082ab 0xf94203815501ae 0x14c06a8113030e 0x408380b50006) (w 0x1bbc1a38ac281af 0xa82089c8750692 0x1cc00d818313aa 0x44c134817d0216)) (q (w 0x35ec3ef853501ce 0x46c06b88e701de 0x1c9c001805301aa 0x28f4081861f0692) (w 0x52c02a80b506ea 0xe05581030c3e 0x5f4085801b13a9 0x6fa00dc375147a))) (q (q (w 0x46c0cc40038006 0xdd430d80c700da 0x27a029c22f00aa 0x3724001407382e2) (w 0x27fc2e840038002 0xe00181be813f 0x13ec28a823101f1 0x11341d5832b0b1a)) (q (w 0x2b0c41584530896 0x1bbc416880b017a 0x28a41ba87350692 0xc6c5ea8835071a) (w 0x20c4419806d0216 0x12400080550006 0xc02a883317aa 0x4ca024c10703b2)))) (q (q (q (w 0x1f64417899700c2 0x252c30f83490dde 0x124030c8350206 0x52c0018055105a) (w 0x5fa024c1030c3e 0x89c02340ab9bfa 0x42c12e80850462 0x175405583750c36)) (q (w 0x5e441987d9105e 0x154418806d1016 0x1fc1258412808f 0x42c12e825b010a) (w 0x5e4023807f81c6 0x202c4188049018e 0x15403683750c36 0x1fa023c003106a))) (q (q (w 0x186c405883102f2 0x154036800306ea 0x237a024c047018a 0x7c40ba81ad013e) (w 0x31c2a9821703e6 0x124085806f0116 0xdd451e88331062 0xe02380550006)) (q (w 0x2040a6804b18a5 0x41778002808f 0x1de42ab81cc8007 0x6e45bf806f018e) (w 0xc081861f0216 0x1e8c18983b88093 0x128407788e70542 0x6e40c6404b81c6))))) (q (q (q (q (w 0x4f4029407f8006 0xc03680e30c02 0x3c2029c04900fe 0x38c25088e70fbe) (w 0x12403f805300aa 0x38c08381588093 0x20e2029c2b70006 0x20c441a879b0772)) (q (w 0x281c08883fb0096 0xfc0ae80531b7a 0x402a800300da 0x40c30f8053034e) (w 0x412025c0530186 0x5741d282210cd2 0x42c08e8eec80ff 0x14c001804900fe))) (q (q (w 0x12602980c30096 0x21543e0847b0891 0xb74083811b021a 0x20a4071800105b6) (w 0xe00180490097 0x2b0c17f817b0695 0x12620183fd070e 0xc5c202816d027d)) (q (w 0x34dc27d4053826e 0xdd439a858d0756 0x4257407f8002 0x27e00084a6810b) (w 0x1132055c0010955 0x422840b58002 0x30e000896e817b 0xc1206bc00106a9)))) (q (q (q (w 0x465340f98002 0x4360008c6c820b 0xe42088c0011b79 0x40eb41138002) (w 0x4ce0008d1e823b 0x24b209bc00107c1 0x41f5413d8002 0x5360008a06827f)) (q (w 0xf9a0aac0010bad 0xe2c19c40018002 0x22cc3c88cf71102 0x59e0e180c682b3) (w 0x31a0b6c1c1018d 0x295c06341718422 0x60e1ea80c682ff 0x31a0c3cc71018d))) (q (q (w 0x31ec063418d9926 0x66662e80c6832f 0x31a0cdc417018d 0x1a2c063419f976e) (w 0x33e06780c68343 0x31a0d3c8d9018d 0x2c4406341af8886 0x8e01180c68367)) (q (w 0x31a0dac4b7018d 0x36a4063415582aa 0x4d609a80c6837f 0x31a028c1d900a1) (w 0x654063402b8056 0xe601c8c82818f 0x9720cac0030075 0x211c0e0c22f02f2)))))) (q (q (q (q (q (w 0xda43468003104a 0x132c26285888387 0x70e5bb81c2838b 0x70c773805b04b9) (w 0x16e1b4868d04aa 0xc41280371059 0x119404783588387 0x37456180470e9e)) (q (w 0x212c42881c79c82 0xc3ed88471086 0x24341a486ef0a1a 0x714081894b06d2) (w 0x70c11783750e6a 0xd401b888e839b 0xdd439a81c5039a 0x70c117850d0006))) (q (q (w 0x56c0a641c38372 0x26243de82f9039b 0x2094117883f0386 0x214442587651296) (w 0x65400183690c42 0x8240b08778839f 0x5862e385af0f36 0x42407d80a51261)) (q (w 0x1dc021818f020e 0x17c0b0814f0296 0x187c586869b0ea2 0x20ec41a87650692) (w 0x1f6441788291062 0x22ca03bc1cf0386 0xd43f680a58256 0x8bc1ba8735038a)))) (q (q (q (w 0xd60e7850d00ee 0xd203bc14d0ef1 0x1840a540358372 0x20ec41a87650c3e) (w 0x71a030c035105a 0x40c377890d1296 0x212c428834906d2 0x1f6c42288471086)) (q (w 0x265a084c50d0006 0x223c45288b30092 0xd2439386ef0a1a 0x53621881031296) (w 0xd243a880df0255 0x23c0398e088257 0x45c095889f00be 0xdd451e890d01c6))) (q (q (w 0x263c116825702de 0x2a941b4862104e2 0x1d4406f869b1526 0x14340a680738692) (w 0x6542de8003005e 0x6e40308109006a 0x1f6401a80d080c3 0x2dfc03b41099062)) (q (w 0x20d408481610952 0x95426f8003104a 0xda44868061006a 0xc04b4061832a) (w 0x1fb444d80a480ef 0x16f4286807700e6 0x1de0308035032a 0x25e00188d71081))))) (q (q (q (q (w 0x22cc492805f0139 0x25c03987ed1136 0x243401a85bd0a1a 0x1dc030819506d2) (w 0x54441240358372 0x2142030c003105a 0x1ce3ed8843024e 0xd2434d84910f65)) (q (w 0xd6066803480ef 0x69427e80f10159 0xd204bc375147a 0x3a2c427403581ea) (w 0x12d407e83d2813b 0x2a413887390846 0x52c12c83d9022e 0x28a41b4868d121a))) (q (q (w 0x1cd411781c5071a 0x81c5ca40a586ea 0x13419185af04e2 0x20d441d8dfd153a) (w 0x20c45ea8833104a 0xe345148003105e 0x32c44f404d806a 0x11042778aa88153)) (q (w 0x169c197808f01da 0x212452685e3153a 0x1f6c42388511096 0x7141c68a2904aa) (w 0x2b61ba8735045e 0x53c74780190149 0xda4346890d0162 0x28c2de80ad028a)))) (q (q (q (w 0xd400180ad032a 0x1094424404d809a 0x211c428884b1082 0xeec0be82368147) (w 0x2842c685a907de 0x29342f18c6701fa 0x1f6c42388511092 0x7141c68a2904aa)) (q (w 0x2861ba8735045e 0x1360af805b0099 0xc41281911091 0x6ac02dc035009a) (w 0xc3445340a5809a 0x134052822f16ee 0x3da026c05b006a 0x20cc02681950b7a))) (q (q (w 0x209401a87d9105e 0x16e41d88350006 0x3b2052c00300e1 0x37404784650632) (w 0x16c4cb8ac316ba 0x212442588450fb6 0x1c9c377884310a2 0x2b600180350692)) (q (w 0x1340018089005d 0xbf426b40cb815a 0x23442b0889d02fa 0x3dc23281bd00c6) (w 0x2c42cc8207090a 0xdd451e83690c42 0x9c43a880df154a 0x18e1a4869b1526))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c453815301dd 0x37c071811700c6 0x16f402d804d0196 0xd243a880ad032a) (w 0xa405680a5006a 0x6542de8035009a 0x2ddc0564029815a 0x20c0f440638052)) (q (w 0x19d4112822d04ae 0x1f9c1b48bf30c46 0x229c74c82bf112a 0x2b402d80631166) (w 0x6da014c0350052 0x18e0018369121a 0x41c66d815b05f1 0x18c25080e31082))) (q (q (w 0x252c41f802900b6 0x2102041c0030206 0x16c03184a10396 0x2144424884b0fb6) (w 0xe345148029009a 0x20c2668003006a 0x11ec2bf8ebc80c7 0x55c088817708a6)) (q (w 0x1ed407b4083884e 0x1f4c3e587cd0f8e 0x95402584fd0106 0x18c014805b009a) (w 0x1d4434d81950b7a 0xd41b4890d0692 0x1eb43ca80f68053 0x1dc2e380df0f56)))) (q (q (q (w 0x16f41a487510052 0xd40268063032a 0x6c40fc89108053 0x12d40c582c88097) (w 0x71451e83690c42 0x1361ba8735045e 0x16e1b4868d0381 0x8bc02d830d1139)) (q (w 0x186030802880b7 0x1363f6804d1149 0x13455281f719a5 0x7bc05d8068809b) (w 0x1f6c11782550902 0x1c3c26a817d0006 0x3f42c681730c4e 0x211c52688510b52))) (q (q (w 0x15743ed88490292 0x28a451e83690c42 0x8bc0e285bd071a 0x65403083750e6a) (w 0x18e00180350052 0x514026c04d0c45 0x15746b2806100c6 0x6542de80350052)) (q (w 0x188c1388e0a80c3 0x2f5441881790096 0x1f644178833104a 0x19d4014855d0006) (w 0xd41ba8a3d06d2 0x6542de806100b6 0x284412404b806a 0xb3a030c0350006))))) (q (q (q (q (w 0x1eec5cb882b03ba 0x188c13b879b027e 0x40c37280290096 0xd4419882900c2) (w 0x16f4026404b9076 0xa46b2855d032a 0xd40258061028a 0xd402d804a809b)) (q (w 0x344059404b809a 0x20b441887d90096 0x16e0018322809b 0x36cc0c480790209) (w 0x9bc13b879b084e 0x1d44025803b00b6 0xc41288290692 0x13602680291076))) (q (q (w 0x134001884500e5 0x223c04480b280b7 0xd6c6dc40618096 0x114c28280b505e2) (w 0x3cc1fd857f0bba 0x1a64001802f01f2 0x12c0148d650ea2 0x41c1378aa503ee)) (q (w 0xd2434d8a9301c6 0x54c42a4063806a 0x18c3ee885910c2 0x18406f80e30236) (w 0xd41a487510096 0x13402d81950b7a 0x211c06880e8806b 0x16e02580030fb6)))) (q (q (q (w 0x171c02580970051 0x16c02680e30236 0xa403a81b9006a 0x22b42fe8aa48053) (w 0x12e0018212806b 0xc40680371029 0x1c409740378052 0xc4068815005e)) (q (w 0x39c070402f8052 0xf5c42885350e9e 0x10fc4a58b0d147a 0xf2c377872706ea) (w 0x30442383490206 0xc72088491096 0xdc00188430372 0xc01b80210172))) (q (q (w 0xc640478346806f 0x20944cb843f1552 0x212442588450fb6 0x8442888431c82) (w 0xdc01780030172 0x202c01f80248043 0x2dfc3c440258052 0x1ef41fd8000805f)) (q (w 0x209417c8ab7003a 0x4b401240018006 0x3c200ec1950042 0xe6447d8431034a) (w 0x3dc4524025803a 0x16f444887e3108e 0x48444e80030076 0x10c409c801d004a)))))) (q (q (q (q (q (w 0xa40324025803a 0xc0744037804a 0x243401284a88077 0x3dc430404d86d2) (w 0x1340e6885b10e2 0xe6447d85bd034a 0x940ca81210076 0x3da02dc021003a)) (q (w 0x2c40ac8de70f0a 0xc01d805b006a 0x65409085bd004a 0x734026401d803a) (w 0x65400e88650056 0x7601b80250042 0x20740018b771019 0x3a4c3de40258052))) (q (q (w 0xae00188250116 0x840018001108d 0xd651a85ae8003 0x740108003039a) (w 0xdc5bb8098806f 0x40c4a1861f0002 0x7400181950732 0xc05788248003)) (q (w 0x740018034806f 0x7346af80be806b 0xdc0d58021006a 0x40ca81030c3e) (w 0x2ddc4324001803a 0x740018001107e 0x9400ec15f0003 0x14408a804a804b)))) (q (q (q (w 0x22c01581cd0ca6 0x187c01280010042 0xe644b5800312b6 0x745bb801d032a) (w 0x2640e68b3a804b 0x65401283690006 0x219200ec021003a 0xb64408883f0202)) (q (w 0xc000801d05be 0x55406340018052 0x606280008007 0x2001c0030225) (w 0xe2474440018372 0x864558789003b 0x2012c29f0001 0x37f445c40298566))) (q (q (w 0x2834145402b9146 0x206c45588ad03d6 0x13ea01ac3490e86 0x22c201bcaff1182) (w 0x380c2e8402b8056 0x50c03e403b910a 0xab405a404b8466 0x12d422984fb0656)) (q (w 0xd2437788a51586 0x1f22026c001035a 0x134028cdfd0586 0xdc3e6404d835a) (w 0xa402688b30152 0x3541b4890d035a 0x2d201bc121030a 0x114c27d832b0c26))))) (q (q (q (q (w 0x1bbc4528ac3096a 0x146028804d8692 0xac40c185b50219 0x186309805b8002) (w 0x221a01bc121006e 0x59c000403b8076 0x19610e800080c7 0x2034c1290001)) (q (w 0xac400040718556 0x1d601281ba80e7 0x203bc23d0001 0x904000407982da) (w 0x20e154800080fb 0x24ea044c2ad0001 0xbec000408b804a 0x25e0c18000811f))) (q (q (w 0x204cc02505c5 0x941f640a1832e 0x2b620c8000814b 0x2057c1330001) (w 0x4f400040b189ee 0x2d606780008167 0x205cc1a70001 0x144c000405780ae)) (q (w 0x2fe29680008177 0x2060c9cb0001 0x16dc00040c78366 0x8e01180008197) (w 0x2067c1b50001 0x287400040d1837e 0x64bb800081ab 0x2272012c02503a5)))) (q (q (q (w 0x221c45387e5003e 0x250c1a486ef0862 0x4840818b0d0732 0xcac22980ae803f) (w 0x13429a85191586 0x1a841a486ef00a2 0x294613404d8732 0x1fc2298231087e)) (q (w 0x10c40988069015e 0xcac1b4890d00be 0x82a028c4fb066a 0x2b041bf8b6500ce) (w 0x2a42e8853d00a2 0x2254425889f1166 0x1a6c026881d0fce 0x7c01d83490ea2))) (q (q (w 0x7e0d680370242 0x74416385af1c81 0x2641a487270a72 0x48400f8060806f) (w 0x194157824c803f 0x3ae407f403b81a2 0x126024889c809b 0x33dc02485351da5)) (q (w 0x4341d5833d03ca 0x52c0a780f3020e 0xd2439386ef0862 0x1a844a18369121a) (w 0x3dc40d40498732 0x1f5c40b881d1046 0x1240914051901a 0x7c0908079035a))))))) (q (q (q (q (q (q (w 0x18603780d28093 0xc7404e827b0309 0x19441a4869b0046 0x5e1b48017121a) (w 0x24340a7806104b9 0xb0c3dc40618d1a 0x3b44030881d1046 0x212a032c2230052)) (q (w 0x1fc4045884913c2 0x142033c1f70572 0x88c032806700c2 0x1a6c32885bd00e6) (w 0x1741b4890d0692 0x48402480170862 0x1e409b4017803e 0x7e044811d0012))) (q (q (w 0xe1c0cc8cbd0795 0x47400f80770093 0x3274442401f816a 0xe6447d8051910e) (w 0xeac2d987a480bb 0x134404780bb0332 0x40c586805d00ee 0x48434c801f111a)) (q (w 0x7e03c8017016a 0x1d5c0c68cbd0089 0x1c409b4045823a 0x4740038009008a) (w 0x114028888c808b 0x11605a839911f6 0x12605a80490239 0x258c33d81991979)))) (q (q (q (w 0x40c5868049110a 0x134404780b90756 0x1a6400f804500ee 0x15a00fc121002e) (w 0x7c022c293070a 0x6140c94017802e 0x208c68a8586803f 0x34c4451404997b2)) (q (w 0x5e062801680a3 0x7d2025c04b02c5 0x20c0ed40578052 0x20c2dd819a80bb) (w 0x1bbc0294065824a 0x3a32029c0170692 0x4421806f0052 0x223440a801f063a))) (q (q (w 0x14c1b486a5121a 0x1fe443d4001802e 0x286c050401f913e 0x25c05040539bfe) (w 0x24ac130405380a6 0x24341c389971586 0x252c1a486ef06d2 0x5ec1cc86a10206)) (q (w 0x92033c3490e4e 0x11c02f80698b72 0x220445288ad096a 0x243417480c71166) (w 0x1a84081894b06d2 0x198c03a40718732 0x119407381d101b2 0x11c6fe853513c2))))) (q (q (q (q (w 0x21dc43c80dd1586 0xda4486887510f6 0x252c1a487270dde 0xdac21d40758206) (w 0x1d3c22c83b7029e 0x2434372807100ea 0xba406383690206 0x116454a839a80e3)) (q (w 0x22cc453805f09c2 0xe0403387e7112a 0x53c07980430806 0xd2448686ef0296) (w 0x5c038812106d2 0x9424b80b68087 0x1a843ae805f0b72 0xda41cc8843121a))) (q (q (w 0x16f40908887030a 0x1f8444188890002 0x600b804310e6 0x2021c2e900a5) (w 0xfcc6694001818a 0x23ec5a340539aca 0xda02fc0b50732 0x1b43fc80470b72)) (q (w 0x40c4a58369121a 0x5405a83990d42 0x10140644037823a 0x11c0344037806e) (w 0xda4486803700a2 0xe6435081031296 0x17c08e8015016a 0xdc73e8ac2806f)))) (q (q (q (w 0xde05a83490dde 0xe6a00ec01d0f01 0x3ec07684290766 0x1d7457485b90136) (w 0x8400e892b09c2 0x1bbc1b4890d0b36 0x1cd41cc86a10692 0x44c001801506ea)) (q (w 0x1fe40d681a08007 0x1a84451887f1156 0x5c01b80030732 0x124a001c1210002) (w 0x1d7401280870606 0x221c24b8d630b72 0x1a84001888510e6 0x4841b48399121a))) (q (q (w 0x48434c80cb002e 0x40228001002e 0x3ae464e87888003 0x51c0a78031087a) (w 0x23ec081894b0c3e 0xc7401540038732 0xf40018327006a 0xfd41fd8049018a)) (q (w 0xeac34d8b0d0e6a 0x4341a4810306ea 0x25c0d6806301a2 0x48402d40038002) (w 0x12c19340038006 0x1e2c1198790802b 0xe200bc02f0f1e 0x5e5bf801702ca)))))) (q (q (q (q (q (w 0x2405f8063026d 0x3762001c0970006 0xea00ec4770536 0x32e41fa402180f2) (w 0x40c1b48b0d00c2 0x961118ed11a9e 0x1a6401080730756 0xae00080030242)) (q (w 0x3040ab80a70629 0x88c01582b9007e 0x48434c802100e6 0x16ec03580010006) (w 0x48434c8001003a 0xfec5d9402b8006 0x344c04f40318206 0x9e463340379a06))) (q (q (w 0x42c1e48259067a 0x228a01cc3690d1a 0x19201cc039009a 0xe0018001003a) (w 0xed200ec02500e5 0x2c340ee83f5081a 0x88c00e81030072 0xeac001802300e6)) (q (w 0x4840158007021a 0x170442440038002 0x22046fe8878800f 0x43c02b401d90ee) (w 0x74081861f0296 0x10c0d680d1001a 0x287a012c0030002 0xd42e9802b8ff2)))) (q (q (q (w 0x6b4006801d004a 0x402183990d42 0x2bc2012c0d10006 0xfcc0b28a010122) (w 0x47a01ccd65026a 0x13c6b28a01033a 0xe400383dd0077 0x1a8403c81ad004a)) (q (w 0xc00080430732 0x7600e887a804b 0x1e40218029002d 0x1dd476881030c3e) (w 0x7a00bc1030c3e 0x5c01a85d30056 0xe6435081ad003a 0xfcc01d40178086))) (q (q (w 0x1a842d78006803f 0x7dc01d40298732 0x9400b801f0052 0x40018043035a) (w 0x88c12e83c8802f 0x6bc0ba80730216 0xda4346818703da 0x5c00fc04f1da2)) (q (w 0x5401a40258002 0x10c1a4869b004a 0x31400b80230006 0x56031869900ba) (w 0x206c3dc8b971045 0x16e40e88098802f 0x6c29a83651946 0x211c42888490eba))))) (q (q (q (q (w 0x1c9c34d831d1082 0x6e081861f0692 0x5e409803f002d 0x1b9400b806106d1) (w 0x9603982230206 0x94768801b1095 0x1a6c0008017063a 0x48408186e50692)) (q (w 0x31400a80230006 0x1e246fe87868007 0xa00ac8cb0f16 0x2dfc00a40038c26) (w 0x14c06d81650216 0x40d681030c3e 0x48402d81210006 0x1f246fe87ca802b))) (q (q (w 0x38c724810f0fa6 0x36c0ae8053003a 0x7c0018001035a 0x560008121002a) (w 0x79467b89b5005d 0x594081833d0c3e 0x93402c85a10756 0x48406280db0106)) (q (w 0x7b200dc12502fe 0x42c03783c91b8a 0x88c00fc3690d1a 0x3b4414c81af00e6) (w 0x400180150036 0x28dc44e40158c26 0xfe40068cf705fe 0x5409d8999026e)))) (q (q (q (w 0xeac5de803708a6 0x25c0818b0d021a 0x31400082e9018e 0xd0c44e401b8c26) (w 0x18200ec01d07c6 0xda4039822307ba 0x26cc00b801d035a 0x28a40518103161a)) (q (w 0x54021813b0002 0x5e06286130036 0x2e41d482c50865 0x3764681803706ae) (w 0x6e0928dff018a 0x6c00ec47b0571 0x4940bf8033192a 0x6c00e809e8037))) (q (q (w 0x40018017002a 0x35c1d580308037 0x4001801b1486 0xb9c528401b8c26) (w 0x24c2d7401d992a 0x3419e8c6719ee 0x3612684990756 0x342009c0131c91)) (q (w 0x68c04a801f005a 0x34a40d48157060e 0x177433081810026 0x5ac00c826f048a) (w 0x1f412e825902ea 0xe842d0800d0446 0x2ac04f801d198e 0xda4346894b00de)))))))) (q (q (q (q (q (w 0x40c30f8381135a 0x37fc08580e3004e 0x314092817f0036 0x40018015002e) (w 0x88c56b8d288027 0x741ae800d0752 0xe842d083690d1a 0x15cc3e5400d873e)) (q (w 0x2140a08e490fa6 0xe7c1d085a1001a 0xe044d6801308a6 0x40c4cc861f004e) (w 0x31400a80e30276 0x6c0928dff02fe 0x360008003002e 0x96476782770f55))) (q (q (w 0x9c1c08223086a 0x79467b824d01c6 0x1a345de83f70756 0xda42d08967161a) (w 0x107421383a10206 0x5fc00d800d07f6 0x5c06281251bfe 0xe0008003002a)) (q (w 0xa1c3c882330f11 0x992006c0eb03ba 0x354311826f070a 0xc9c03c80d10166) (w 0x1a64010800300da 0x4dc05640138242 0xc03c80130012 0x1eaa004c1210d32)))) (q (q (q (w 0x82400687b30466 0x16bc141827f040e 0x2c401183270c46 0x1b412a80010012) (w 0x600180b50242 0x1a8400382670c45 0x20c1c280cb0732 0x484001869900da)) (q (w 0x15b2003c1ad0002 0x352004c07b0716 0xe140f68c4d011a 0x88c0048c1b02e2) (w 0x2c41ba873500e6 0x2d40908001000e 0x31400180450006 0x60dc815f0c26))) (q (q (w 0xb7400040038016 0x260078000800f 0x2005c0110001 0x1f74000400d85b6) (w 0x4642d8000801f 0x24001800b02d1 0xe6c1eb841e8027 0xdf418083b1000a)) (q (w 0x31e41bb81190706 0x7ec4a583310082 0x40c3728b0d0c3e 0x21c2002c011001e) (w 0x33c43080c31dba 0x39419e40158002 0x20404382ff0a12 0x21540678861000a))))) (q (q (w 0x40078011002a 0x15442e86f70372 0xc004800b0002 0x1ec0cf821e800b) (w 0xc000800500de 0x179405e40038026 0x2172003c007001a 0x215419881c902be)) (w 0xc081861f000e 0x1406688610372 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4029,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1191,(R u43 Z2227 43),(R u63 Z3271 63)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4132 u126 126),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1410,Z2368,Z3561⟩,⟨Z615,(R u43 (R u39 Z1764 39) 43),Z2681,Z3784⟩,⟨(R Z940 u20 20),(R u39 Z2016 39),Z2920,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,Z2265,Z3339⟩,⟨⟨(R Z378 u16 16),Z4155,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1464,Z2472,Z3617⟩,⟨Z650,(R u98 Z1828 98),Z2736,Z3816⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2055,Z2965,Z3927⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,Z1280,(R (R Z2302 u47 47) u61 61),Z3445⟩,⟨(R u65 Z443 65),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2538 u81 81) u114 114),Z3683⟩,⟨(R u94 Z713 94),Z1898,Z2768,Z3854⟩,⟨Z1063,Z2096,Z3086,Z3948⟩⟩,⟨⟨⟨Z249,Z4094,Z249,Z249⟩,Z1370,Z2338,Z3505⟩,⟨Z546,(R u34 Z1719 34),(R Z2642 u123 123),Z3737⟩,⟨Z821,(R u98 Z1944 98),Z2872,Z3883⟩,⟨Z1141,(R u98 Z2148 98),Z3191,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,(R u43 Z2231 43),Z3290⟩,⟨⟨(R u39 Z319 39),Z4137,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1420 u20 20),(R (R (R Z2430 u79 79) u103 103) u107 107),Z3577⟩,⟨(R u15 Z619 15),(R (R Z1794 u103 103) u107 107),(R u84 Z2692 84),Z3791⟩,⟨(R u84 Z951 84),(R u39 Z2020 39),(R (R Z2934 u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2269,Z3352⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,(R u94 Z1478 94),Z2483,Z3632⟩,⟨Z654,Z1850,(R Z2747 u125 125),Z3829⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2060 u103 103),Z2972,Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1286 u81 81) u90 90),Z2324,Z3460⟩,⟨(R u65 Z450 65),(R u94 Z1644 94),(R u34 (R u18 Z2560 18) 34),Z3697⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R u34 Z1906 34),Z2782,Z3863⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2114 u107 107),(R Z3093 u59 59),Z3955⟩⟩,⟨⟨⟨Z288,Z4098,Z288,Z288⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3525⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1732 98),(R Z2646 u123 123),Z3745⟩,⟨(R Z825 u79 79),(R u39 Z1959 39),(R Z2882 u55 55),Z3890⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),(R (R Z3200 u30 30) u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1214 84),Z2236,Z3321⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4141,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u84 Z1428 84),(R (R Z2458 u16 16) u47 47),Z3586⟩,⟨Z628,(R u34 Z1801 34),Z2707,Z3799⟩,⟨Z961,Z2028,Z2947,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,Z1251,Z2276,Z3392⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,(R (R Z1499 u95 95) u125 125),(R Z2487 u128 128),Z3639⟩,⟨Z671,(R u39 Z1866 39),(R Z2752 u125 125),Z3833⟩,⟨Z1027,(R u43 Z2068 43),Z2990,Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4078 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),(R Z2328 u125 125),Z3465⟩,⟨Z471,(R u34 (R u1 Z1663 1) 34),Z2610,Z3716⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u34 Z1917 34),(R u127 Z2837 127),Z3873⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3112,Z3959⟩⟩,⟨⟨⟨(R u39 Z304 39),(R Z4102 u126 126),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1395,Z2349,Z3540⟩,⟨(R (R Z587 u11 11) u16 16),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2655,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2897,Z3896⟩,⟨(R Z1179 u95 95),(R u43 Z2172 43),(R u127 Z3260 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1218,Z2242,Z3328⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,(R u84 Z1438 84),Z2463,Z3613⟩,⟨(R u15 Z633 15),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3806⟩,⟨(R u84 (R u82 Z998 82) 84),Z2051,(R (R Z2960 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4063,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1260,Z2294,Z3432⟩,⟨⟨(R u1 Z423 1),(R Z4167 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u126 126),Z2512,Z3668⟩,⟨(R (R Z695 u16 16) u30 30),Z1877,Z2757,Z3842⟩,⟨Z1043,(R u43 Z2077 43),(R (R (R Z3016 u90 90) u114 114) u126 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4086,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2332,Z3491⟩,⟨Z498,(R u98 (R u65 Z1689 65) 98),(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨Z817,(R u98 Z1936 98),(R u127 Z2850 127),Z3879⟩,⟨Z1129,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4128,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1401,Z2357,Z3547⟩,⟨Z606,(R u43 Z1754 43),(R Z2673 u20 20),Z3764⟩,⟨Z935,Z2011,(R Z2909 u128 128),Z3902⟩,⟨Z1184,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R u63 Z3267 63),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1192,(R u43 Z2228 43),(R u63 Z3272 63)⟩,⟨⟨(R u39 Z316 39),Z4133,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1413,Z2370,Z3572⟩,⟨Z616,(R u39 Z1765 39),(R u84 Z2682 84),Z3786⟩,⟨(R u84 Z948 84),(R u39 Z2017 39),Z2921,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4049 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2266,Z3341⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2474,Z3618⟩,⟨Z651,(R u98 Z1836 98),Z2738,Z3817⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2056,Z2966,Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1282 u81 81) u90 90),Z2303,Z3449⟩,⟨(R u65 Z446 65),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2539 u81 81) u114 114),Z3684⟩,⟨Z715,(R Z1900 u103 103),Z2776,Z3858⟩,⟨Z1064,Z2097,Z3087,Z3951⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,Z1381,Z2339,Z3517⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R Z1729 u2 2) 34),Z2643,Z3738⟩,⟨Z822,(R u98 Z1948 98),Z2875,Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3194,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1205 u20 20),(R u43 Z2232 43),Z3317⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4138,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u84 Z1425 84),Z2435,Z3578⟩,⟨(R u15 Z620 15),(R (R Z1798 u103 103) u107 107),(R u84 Z2693 84),Z3792⟩,⟨(R u84 Z952 84),(R u39 Z2021 39),(R (R Z2935 u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1245,(R Z2271 u107 107),Z3359⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,(R u94 Z1479 94),(R Z2484 u128 128),Z3633⟩,⟨Z663,Z1852,(R Z2748 u125 125),Z3830⟩,⟨(R u84 Z1021 84),Z2064,Z2977,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4075,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),(R Z2325 u125 125),Z3462⟩,⟨(R u65 Z452 65),(R u94 Z1646 94),(R u34 (R u18 Z2561 18) 34),Z3703⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u34 Z1910 34),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3864⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2116 u107 107),(R Z3094 u59 59),Z3956⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4099,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R (R Z1392 u95 95) u123 123),Z2344,Z3536⟩,⟨Z565,(R u98 Z1735 98),Z2647,Z3749⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1962 39),(R Z2883 u55 55),Z3891⟩,⟨Z1161,(R u98 Z2161 98),(R (R Z3201 u30 30) u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4040,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u84 Z1215 84),Z2239,Z3323⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4143,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u84 Z1429 84),(R (R Z2459 u16 16) u47 47),Z3591⟩,⟨(R u15 Z630 15),(R u34 Z1802 34),Z2710,Z3800⟩,⟨Z962,Z2029,Z2948,Z3918⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4060,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,Z1254,Z2281,Z3395⟩,⟨⟨Z405,(R Z4164 u126 126),Z405,Z405⟩,(R u94 Z1529 94),Z2488,Z3641⟩,⟨(R (R Z692 u16 16) u30 30),(R u39 Z1867 39),Z2753,Z3835⟩,⟨Z1032,Z2070,Z2991,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4083,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1308 18),Z2329,Z3467⟩,⟨Z472,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3718⟩,⟨Z814,(R u34 Z1922 34),(R u127 Z2841 127),Z3874⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3113,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1397,Z2351,Z3542⟩,⟨(R (R Z588 u11 11) u16 16),Z1746,Z2664,Z3760⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2904,Z3898⟩,⟨(R Z1180 u95 95),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u84 Z1225 84),Z2243,Z3333⟩,⟨⟨Z366,(R Z4151 u126 126),Z366,Z366⟩,Z1439,Z2466,Z3614⟩,⟨(R u15 Z634 15),(R u34 Z1814 34),(R (R Z2726 u55 55) u61 61),Z3809⟩,⟨(R u84 (R u82 Z999 82) 84),Z2052,(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4064 u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1273,(R (R Z2297 u47 47) u61 61),Z3434⟩,⟨(R u1 Z424 1),Z1606,Z2513,Z3670⟩,⟨(R (R Z697 u16 16) u30 30),Z1886,Z2761,Z3847⟩,⟨Z1044,(R u43 Z2080 43),(R (R (R Z3017 u90 90) u114 114) u126 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4089,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2333,Z3493⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1692 65) 98),Z2621,Z3724⟩,⟨Z818,(R u98 Z1937 98),(R Z2855 u103 103),Z3880⟩,⟨Z1130,(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128),Z3987⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4129,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1404,Z2359,Z3553⟩,⟨Z612,(R u43 Z1755 43),Z2678,Z3765⟩,⟨Z936,(R u39 Z2013 39),(R Z2910 u128 128),Z3903⟩,⟨Z1185,Z2223,(R u63 Z3268 63),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4031,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1196,(R u43 Z2229 43),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z317 15),Z4135,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1415 u20 20),(R Z2380 u126 126),Z3574⟩,⟨Z617,(R u43 Z1766 43),Z2690,Z3787⟩,⟨(R u84 Z949 84),(R u39 Z2018 39),Z2922,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,Z2267,Z3343⟩,⟨⟨Z392,(R Z4157 u126 126),Z392,Z392⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2479,Z3619⟩,⟨Z652,(R u98 Z1837 98),Z2739,Z3823⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2057,Z2969,Z3931⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4071,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1283 u81 81) u90 90),Z2317,Z3451⟩,⟨(R u65 Z447 65),(R (R Z1631 u16 16) u31 31),(R u34 (R u18 Z2551 18) 34),Z3686⟩,⟨(R u94 Z717 94),(R Z1901 u103 103),Z2778,Z3860⟩,⟨Z1065,Z2109,Z3091,Z3952⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4096,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1388 u95 95),Z2341,Z3521⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1730 98),(R Z2644 u123 123),Z3739⟩,⟨Z823,(R u98 Z1950 98),(R Z2880 u55 55),Z3885⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),(R Z3198 u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1208 u20 20),(R u43 Z2233 43),Z3318⟩,⟨⟨Z329,Z4139,Z329,Z329⟩,Z1426,Z2446,Z3579⟩,⟨(R u15 Z621 15),Z1799,Z2700,Z3793⟩,⟨(R u84 Z953 84),Z2025,(R (R Z2938 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,Z1247,(R Z2273 u107 107),Z3363⟩,⟨⟨Z402,(R Z4161 u126 126),Z402,Z402⟩,(R u94 Z1481 94),(R Z2485 u128 128),Z3635⟩,⟨Z664,(R u39 Z1854 39),(R Z2750 u125 125),Z3831⟩,⟨Z1023,(R u43 Z2065 43),Z2978,Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1296 18),(R Z2326 u125 125),Z3463⟩,⟨Z455,Z1649,Z2594,Z3706⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1911 34),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3866⟩,⟨(R (R Z1074 u81 81) u86 86),Z2117,(R Z3096 u59 59),Z3957⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4100,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R (R Z1393 u95 95) u123 123),Z2345,Z3538⟩,⟨Z579,(R u98 Z1736 98),Z2652,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1965 39),(R Z2884 u55 55),Z3892⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),(R (R Z3202 u30 30) u61 61),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,Z1216,Z2240,Z3325⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4145,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1430,(R (R Z2460 u16 16) u47 47),Z3595⟩,⟨(R u15 Z631 15),(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3803⟩,⟨Z963,Z2030,Z2958,Z3920⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4061,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1256,Z2283,Z3399⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u126 126),Z2499,Z3661⟩,⟨(R Z693 u16 16),(R u39 Z1868 39),Z2755,Z3837⟩,⟨Z1038,Z2074,Z2994,Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1341,Z2330,Z3488⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3719⟩,⟨Z815,(R u34 Z1924 34),(R u127 Z2843 127),Z3875⟩,⟨(R u18 Z1089 18),(R u34 Z2126 34),Z3117,Z3981⟩⟩,⟨⟨⟨Z306,Z4125,Z306,Z306⟩,Z1398,Z2354,Z3543⟩,⟨(R (R Z590 u11 11) u16 16),(R u43 (R u39 Z1751 39) 43),(R Z2670 u20 20),Z3762⟩,⟨Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2906 u128 128),Z3900⟩,⟨(R Z1181 u95 95),(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),(R u63 Z3265 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z4046,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u84 Z1226 84),Z2261,Z3335⟩,⟨⟨(R Z374 u16 16),Z4153,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u84 Z1440 84),Z2468,Z3615⟩,⟨Z637,(R u98 Z1826 98),Z2732,Z3810⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2053,(R Z2963 u125 125),Z3925⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,Z1274,(R (R Z2299 u47 47) u61 61),Z3437⟩,⟨(R u1 Z426 1),(R (R (R Z1627 u16 16) u30 30) u31 31),Z2525,Z3680⟩,⟨(R u94 Z700 94),Z1887,Z2762,Z3848⟩,⟨Z1046,Z2083,Z3071,Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2335,Z3495⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1694 65) 98),Z2636,Z3733⟩,⟨Z819,(R u98 Z1942 98),Z2859,Z3881⟩,⟨Z1132,Z2140,(R (R Z3122 u123 123) u128 128),Z3990⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4130,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1406,Z2362,Z3559⟩,⟨Z613,Z1756,Z2679,Z3773⟩,⟨Z937,(R u39 Z2014 39),(R Z2911 u128 128),Z3904⟩,⟨Z1186,(R u43 Z2224 43),(R u63 Z3269 63),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1197,(R u43 Z2230 43),(R u63 Z3274 63)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4136,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R Z1418 u20 20),(R u127 Z2411 127),Z3575⟩,⟨Z618,(R (R Z1793 u103 103) u107 107),(R u84 Z2691 84),Z3789⟩,⟨(R u84 Z950 84),(R u39 Z2019 39),(R (R Z2933 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1239,Z2268,Z3349⟩,⟨⟨Z393,Z4158,Z393,Z393⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2482 u128 128),Z3620⟩,⟨Z653,(R u98 Z1839 98),Z2745,Z3826⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2059 u103 103),Z2971,Z3932⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1285 u81 81) u90 90),(R Z2323 u125 125),Z3452⟩,⟨(R u65 Z449 65),(R u94 Z1643 94),(R u34 (R u18 Z2557 18) 34),Z3688⟩,⟨Z719,Z1905,Z2779,Z3861⟩,⟨Z1069,(R Z2112 u107 107),(R Z3092 u59 59),Z3953⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,(R (R Z1389 u95 95) u123 123),Z2342,Z3524⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1731 98),(R Z2645 u123 123),Z3741⟩,⟨(R Z824 u79 79),Z1955,(R Z2881 u55 55),Z3886⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),(R (R Z3199 u30 30) u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1213 84),Z2235,Z3319⟩,⟨⟨Z332,(R Z4140 u126 126),Z332,Z332⟩,Z1427,(R Z2456 u47 47),Z3582⟩,⟨(R u15 Z622 15),(R u34 Z1800 34),Z2706,Z3794⟩,⟨Z960,Z2026,Z2946,Z3916⟩⟩,⟨⟨⟨Z146,Z4057,Z146,Z146⟩,Z1248,Z2275,Z3375⟩,⟨⟨Z403,Z4162,Z403,Z403⟩,Z1490,(R Z2486 u128 128),Z3637⟩,⟨(R Z665 u79 79),(R u39 Z1855 39),(R Z2751 u125 125),Z3832⟩,⟨Z1025,(R u43 Z2067 43),Z2989,Z3937⟩⟩,⟨⟨⟨Z218,Z4077,Z218,Z218⟩,(R u18 Z1297 18),(R Z2327 u125 125),Z3464⟩,⟨Z460,(R (R Z1657 u95 95) u128 128),Z2604,Z3707⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),(R u127 Z2834 127),Z3868⟩,⟨(R Z1075 u81 81),(R u34 Z2119 34),Z3111,Z3958⟩⟩,⟨⟨⟨Z300,(R Z4101 u126 126),Z300,Z300⟩,Z1394,Z2348,Z3539⟩,⟨(R (R Z586 u11 11) u16 16),(R u98 Z1739 98),Z2653,Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1971 39),Z2891,Z3895⟩,⟨(R Z1177 u95 95),Z2166,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,Z2241,Z3327⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,(R u84 Z1437 84),Z2462,Z3596⟩,⟨(R u15 Z632 15),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3805⟩,⟨(R u84 (R u82 Z997 82) 84),Z2031,(R (R Z2959 u123 123) u125 125),Z3922⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z1259,Z2285,Z3417⟩,⟨⟨(R u1 Z414 1),(R Z4166 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126),Z2511,Z3665⟩,⟨(R (R Z694 u16 16) u30 30),Z1872,Z2756,Z3840⟩,⟨Z1039,(R u43 Z2076 43),(R (R (R Z3013 u90 90) u114 114) u126 126),Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1343,Z2331,Z3489⟩,⟨Z486,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3721⟩,⟨Z816,(R u98 Z1932 98),(R u127 Z2847 127),Z3878⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),(R (R Z3118 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4127,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1400,Z2356,Z3546⟩,⟨Z598,(R u39 Z1752 39),(R Z2671 u20 20),Z3763⟩,⟨Z934,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z2907 u128 128),Z3901⟩,⟨Z1182,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),(R u63 Z3266 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1227 84),Z2262,Z3337⟩,⟨⟨(R Z375 u16 16),Z4154,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1447,Z2470,Z3616⟩,⟨Z643,(R u98 Z1827 98),Z2733,Z3813⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2054,(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4066,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1277,(R (R Z2300 u47 47) u61 61),Z3439⟩,⟨(R u65 Z440 65),(R (R Z1628 u30 30) u31 31),(R (R Z2537 u81 81) u114 114),Z3682⟩,⟨(R u94 Z703 94),Z1888,Z2767,Z3849⟩,⟨Z1048,Z2089,Z3085,Z3947⟩⟩,⟨⟨⟨Z244,Z4093,Z244,Z244⟩,Z1369,Z2337,Z3496⟩,⟨Z541,(R u98 (R u65 Z1695 65) 98),(R Z2641 u123 123),Z3735⟩,⟨Z820,(R u98 Z1943 98),Z2871,Z3882⟩,⟨Z1135,(R u98 Z2145 98),Z3188,Z3997⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4131,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1407,Z2364,Z3560⟩,⟨Z614,(R u43 (R u39 Z1763 39) 43),(R u84 Z2680 84),Z3774⟩,⟨(R Z938 u20 20),(R u39 Z2015 39),Z2912,Z3905⟩,⟨Z1190,(R u43 Z2226 43),(R u63 Z3270 63),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
