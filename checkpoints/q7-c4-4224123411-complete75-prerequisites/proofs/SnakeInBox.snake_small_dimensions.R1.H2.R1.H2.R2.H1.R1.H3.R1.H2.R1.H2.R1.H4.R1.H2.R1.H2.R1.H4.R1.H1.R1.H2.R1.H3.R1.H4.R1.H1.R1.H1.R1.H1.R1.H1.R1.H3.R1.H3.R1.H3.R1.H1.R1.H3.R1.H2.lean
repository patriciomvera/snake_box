import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2082117 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288703019) (lf 48934106587207) (lf 15369207836)) (node (lf 11879587977) (lf 7852204085) (lf 106993846205060452603936802) (lf 15704342595)) (node (lf 6789122479188201341064) (lf 499757) (lf 15638077617) (lf 6789122479188201341064)) (node (lf 1482921) (lf 6241787981) (lf 3162411) (lf 1482921))) (node (node (lf 10134610055) (lf 1433647) (lf 1777753) (lf 11677319203)) (node (lf 10403094675) (lf 30790016974886) (lf 57181517660230) (lf 15705350250)) (node (lf 50031738740763) (lf 811075) (lf 134156727894226) (lf 50031738740763)) (node (lf 100616656707719) (lf 5033746447) (lf 3342661) (lf 100616656707719))) (node (node (lf 5033385995) (lf 11879702701) (lf 51133398212635) (lf 16241279011)) (node (lf 1237015) (lf 3825639449) (lf 15638257865) (lf 1237015)) (node (lf 121506840682651) (lf 127008023060679) (lf 16443580601) (lf 121506840682651)) (node (lf 3288670217) (lf 63227757748243) (lf 3309933) (lf 3288670217))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 761933) (lf 12214640694)) (node (lf 118207768879239) (lf 32989308665882) (lf 130307900137643) (lf 118207768879239)) (node (lf 352291) (lf 14027399305) (lf 3227907) (lf 352291)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 119856968712216) (lf 90067113590792198824411146)))) (node (node (node (lf 1204363) (lf 7315267629) (lf 48384350765078) (lf 1335326)) (node (lf 936836692953890952) (lf 12685058227) (lf 1053968771944571042) (lf 15369683030)) (node (lf 7969822190145161576584) (lf 103916332548268) (lf 15570960560) (lf 7969822190145161576584)) (node (lf 1876149) (lf 14832738507) (lf 3178801) (lf 1876149))) (node (node (lf 13355901063) (lf 26391433527334) (lf 5973385241) (lf 12482723875)) (node (lf 14161207443) (lf 101717107957927) (lf 128108608643239) (lf 133056342933606)) (node (lf 102814874558611) (lf 1876169) (lf 1099011914909499570) (lf 102814874558611)) (node (lf 127005875364007) (lf 4966629390) (lf 3162451) (lf 127005875364007))) (node (node (lf 13624254603) (lf 1450159) (lf 14832853195) (lf 11677491246)) (node (lf 47830836387863) (lf 12416639157) (lf 15638012073) (lf 47830836387863)) (node (lf 8117288054694580748428) (lf 126458200129735) (lf 16376332472) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 102158438020455122562727954) (lf 3252619) (lf 12416589993))) (node (node (lf 3154239499) (lf 133602810945683) (lf 121510666338508) (lf 133053121708086)) (node (lf 819738705199775878) (lf 103366643826858) (lf 129207784521898) (lf 819738705199775878)) (node (lf 1400995) (lf 1663051) (lf 3350935) (lf 1400995)) (node (lf 129204361732267) (lf 7852499029) (lf 128653061865496) (lf 129204361732267)))) (node (node (node (lf 1105927) (lf 11611234445) (lf 119311441748167) (lf 548894)) (node (lf 936845490254872712) (lf 16443187381) (lf 860261) (lf 14630559834)) (node (lf 17044376608779) (lf 4094107697) (lf 64329148555315) (lf 17044376608779)) (node (lf 56628540153895) (lf 15906513101) (lf 3309875) (lf 56628540153895))) (node (node (lf 11342651529) (lf 96768768688294) (lf 119311441764505) (lf 14362632278)) (node (lf 10182981059645553156114) (lf 101167352135846) (lf 127558852821158) (lf 10182981059645553156114)) (node (lf 120409073885339) (lf 125358554317000) (lf 7852679221) (lf 120409073885339)) (node (lf 8486322024707362447522) (lf 1712333) (lf 3318163) (lf 8486322024707362447522))) (node (node (lf 11476885643) (lf 32439284441139) (lf 990912328639266970) (lf 15369355310)) (node (lf 47832446984211) (lf 12416622745) (lf 59930565173291) (lf 47832446984211)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 7852630077) (lf 8117414157133615890572)) (node (lf 8560118009301034123400) (lf 133605092909203) (lf 10200793112) (lf 8560118009301034123400))) (node (node (lf 3154370575) (lf 133603213598867) (lf 1786070) (lf 12483076154)) (node (lf 252215324504653832) (lf 1548349) (lf 13429720636300764741676) (lf 252215324504653832)) (node (lf 434221) (lf 99740291233316286277107722) (lf 3326235) (lf 434221)) (node (lf 102816082649227) (lf 14832836821) (lf 10940022812) (lf 102816082649227)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 14430134471) (lf 1875998)) (node (lf 5570224147) (lf 31339772796967) (lf 1908965) (lf 133055537627226)) (node (lf 32437673615379) (lf 458800) (lf 63228495937586) (lf 32437673615379)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 3178821) (lf 88859811084653856798556166))) (node (node (lf 1138699) (lf 1450033) (lf 14564368537) (lf 15435874339)) (node (lf 117110136316053) (lf 1515577) (lf 1621353596925313064) (lf 117110136316053)) (node (lf 1286173) (lf 6912925767) (lf 134706483601589) (lf 1286173)) (node (lf 3288670247) (lf 63227757764691) (lf 3309929) (lf 3288670247))) (node (node (lf 11610988683) (lf 92484965266054652776169490) (lf 761947) (lf 102266795671606)) (node (lf 47832446984199) (lf 33539064487979) (lf 59380809154602) (lf 47832446984199)) (node (lf 2080555022) (lf 14564270279) (lf 7785381948) (lf 2080555022)) (node (lf 32438747488267) (lf 1089990970819895442) (lf 100065759117336) (lf 32438747488267))) (node (node (lf 9597722761) (lf 1482805) (lf 753744) (lf 133053390143546)) (node (lf 119307817394325) (lf 499771) (lf 15906480301) (lf 119307817394325)) (node (lf 1384611) (lf 128656552321162) (lf 3260709) (lf 1384611)) (node (lf 6862972516324592599178) (lf 14832803989) (lf 10469531676) (lf 6862972516324592599178))))) (node (node (node (node (lf 1138823) (lf 4094009387) (lf 48934106488855) (lf 126454307012636)) (node (lf 14027071625) (lf 4094074901) (lf 106994141352965631956762658) (lf 16241279043)) (node (lf 7969714099905612644488) (lf 499741) (lf 15839592656) (lf 7969714099905612644488)) (node (lf 1876137) (lf 7315529805) (lf 3244331) (lf 1876137))) (node (node (lf 11208351879) (lf 26941189349391) (lf 5973401685) (lf 11678277678)) (node (lf 12013707411) (lf 30790016974870) (lf 57181517660198) (lf 16241279077)) (node (lf 85231410240267290920763402) (lf 11953940565911115726914) (lf 134156727894194) (lf 85231410240267290920763402)) (node (lf 127005875314855) (lf 5369315398) (lf 3342663) (lf 127005875314855))) (node (node (lf 5033517067) (lf 11879702701) (lf 50583642456138) (lf 16241680498)) (node (lf 17044108140563) (lf 3825541145) (lf 15638257833) (lf 17044108140563)) (node (lf 86322065875085) (lf 118210990497927) (lf 16443449529) (lf 86322065875085)) (node (lf 11879653543) (lf 63228026183699) (lf 3285391) (lf 11879653543))) (node (node (lf 1171471) (lf 133602945179827) (lf 761885) (lf 15369420854)) (node (lf 118209782161559) (lf 32989308600346) (lf 129758144512202) (lf 118209782161559)) (node (lf 417827) (lf 15638143177) (lf 3260675) (lf 417827)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 10201374744) (lf 90068884478223274941366282)))) (node (node (node (lf 1335435) (lf 7315365933) (lf 48384350666774) (lf 11677319198)) (node (lf 936845489046913160) (lf 12148170901) (lf 1089997568963535010) (lf 126458199326806)) (node (lf 7969822190145161560200) (lf 103916332548252) (lf 129757943038128) (lf 7969822190145161560200)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3211569) (lf 1026919682631073954))) (node (node (lf 13356032135) (lf 26391433527310) (lf 5973286937) (lf 12483584058)) (node (lf 12013756563) (lf 101717107957911) (lf 128108608413863) (lf 133056611369066)) (node (lf 120407060603027) (lf 1745101) (lf 133605831098546) (lf 120407060603027)) (node (lf 127005338427527) (lf 1712209) (lf 3277139) (lf 127005338427527))) (node (node (lf 10403045515) (lf 1450157) (lf 14698569931) (lf 117659421818926)) (node (lf 47832447000599) (lf 101717107875993) (lf 15638012073) (lf 47832447000599)) (node (lf 8117414157133615939732) (lf 117661167575174) (lf 15571026104) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 133605092925651) (lf 3187075) (lf 15637815465))) (node (node (lf 25840603750407) (lf 102816619585683) (lf 121510666338460) (lf 12482797626)) (node (lf 963870385950048390) (lf 103366643826842) (lf 1941613) (lf 963870385950048390)) (node (lf 1466531) (lf 6107537483) (lf 3178773) (lf 1466531)) (node (lf 102815948431499) (lf 14564368595) (lf 133051108442136) (lf 102815948431499)))) (node (node (node (lf 1006706695) (lf 15906218155) (lf 119311441748119) (lf 14362001438)) (node (lf 1204243) (lf 16443220149) (lf 893029) (lf 15369715802)) (node (lf 32437673631771) (lf 4026990640) (lf 63779392733266) (lf 32437673631771)) (node (lf 30239724199943) (lf 14027432077) (lf 3326259) (lf 30239724199943))) (node (node (lf 13490135177) (lf 96768768688270) (lf 14564384969) (lf 14630469667)) (node (lf 86321931657363) (lf 101167352135830) (lf 127558852591782) (lf 86321931657363)) (node (lf 120409073868947) (lf 1630279) (lf 13724904574675183108148) (lf 120409073868947)) (node (lf 8486285992611741450374) (lf 1712329) (lf 3162467) (lf 8486285992611741450374))) (node (node (lf 13624369291) (lf 32439284424723) (lf 1810525) (lf 126455514972206)) (node (lf 30238650327047) (lf 12416524441) (lf 58830516477995) (lf 30238650327047)) (node (lf 17044242358287) (lf 7047028807) (lf 7852499005) (lf 17044242358287)) (node (lf 1400875) (lf 133605361344659) (lf 10200834072) (lf 1400875))) (node (node (lf 11745222795) (lf 6863008549520194945170) (lf 6241853521) (lf 15369453626)) (node (lf 396347555212083220) (lf 4094124085) (lf 15906726093) (lf 396347555212083220)) (node (lf 827437) (lf 129207314784459) (lf 3178789) (lf 827437)) (node (lf 129205167055019) (lf 16443449557) (lf 95667980976156) (lf 129205167055019)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 14430134423) (lf 15435874334)) (node (lf 3422773267) (lf 31339772796951) (lf 1941733) (lf 15435874405)) (node (lf 50029859659795) (lf 581699) (lf 134706483716307) (lf 50029859659795)) (node (lf 100617059377319) (lf 5436432455) (lf 3195205) (lf 100617059377319))) (node (node (lf 1812062219) (lf 3288719405) (lf 14564270233) (lf 15436374118)) (node (lf 810733705035423890) (lf 3825655861) (lf 1908967) (lf 810733705035423890)) (node (lf 51131384569883) (lf 5839052807) (lf 16443416757) (lf 51131384569883)) (node (lf 3825541159) (lf 63228026200147) (lf 3342697) (lf 3825541159))) (node (node (lf 95118293049483) (lf 92487031301390908245950482) (lf 6241869853) (lf 12214362166)) (node (lf 100615582834835) (lf 33539064487963) (lf 58830449360938) (lf 100615582834835)) (node (lf 10805813401) (lf 15638012103) (lf 7248511036) (lf 10805813401)) (node (lf 58827831894059) (lf 1089990970954113170) (lf 102264782405656) (lf 58827831894059))) (node (node (lf 10805698697) (lf 4094074931) (lf 720976) (lf 14362001475)) (node (lf 119307280490633) (lf 4094124061) (lf 1067481769849749676) (lf 119307280490633)) (node (lf 1417379) (lf 1679437) (lf 3309861) (lf 1417379)) (node (lf 8633859947400709554314) (lf 16443416725) (lf 117658213859356) (lf 8633859947400709554314))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 47834326425623) (lf 133051376877596)) (node (lf 14027202721) (lf 7852236853) (lf 106994141370980030466244642) (lf 119861129461846)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 15839592624) (lf 7969822190145161576596)) (node (lf 1482925) (lf 5436448781) (lf 3309867) (lf 1482925))) (node (node (lf 13355835527) (lf 26941189316623) (lf 5973401673) (lf 12214255651)) (node (lf 10403111059) (lf 30790016876566) (lf 57181517430822) (lf 16242221170)) (node (lf 85232590831888008332066826) (lf 1679561) (lf 134156727763122) (lf 85232590831888008332066826)) (node (lf 127004935774343) (lf 5369315342) (lf 3244363) (lf 127004935774343))) (node (node (lf 10403029131) (lf 11879702697) (lf 50583642456090) (lf 100067235512366)) (node (lf 17044108140551) (lf 11511025036863824265240) (lf 1908937) (lf 17044108140551)) (node (lf 121508719763613) (lf 127007083520135) (lf 16376463576) (lf 121508719763613)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 3178869) (lf 12416524455))) (node (node (lf 25840603750411) (lf 102816485367955) (lf 121510733455517) (lf 126456051843126)) (node (lf 118209782145171) (lf 32438948806682) (lf 129758144512170) (lf 118209782145171)) (node (lf 811043) (lf 15638012041) (lf 3293443) (lf 811043)) (node (lf 102816082665643) (lf 7852466261) (lf 15369175064) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 47834259308566) (lf 12214255646)) (node (lf 936845490254889100) (lf 16443154611) (lf 1089999767986790562) (lf 128657222615126)) (node (lf 1269787) (lf 103916332482716) (lf 1990771) (lf 1269787)) (node (lf 1368103) (lf 13758980237) (lf 3309873) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 26391433494542) (lf 12691760790363645214744) (lf 1335363)) (node (lf 14161240211) (lf 101717107859607) (lf 127008828350631) (lf 14161240211)) (node (lf 102814874558603) (lf 1876173) (lf 2007157) (lf 102814874558603)) (node (lf 127005875298439) (lf 663629) (lf 3342675) (lf 127005875298439))) (node (node (lf 11476787339) (lf 1450153) (lf 14698569883) (lf 119858445107246)) (node (lf 30238650327059) (lf 12416639145) (lf 1925227) (lf 30238650327059)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 134155989614776) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 133605361361107) (lf 3219847) (lf 15637881001))) (node (node (lf 2080497671) (lf 133603213631667) (lf 121510666272924) (lf 117660227125306)) (node (lf 1253401) (lf 103366643761306) (lf 7315742797) (lf 1253401)) (node (lf 1859747) (lf 7181393995) (lf 3162395) (lf 1859747)) (node (lf 129205167038635) (lf 14832804051) (lf 10469228572) (lf 129205167038635)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 14564384967) (lf 14630469662)) (node (lf 1812111379) (lf 16443154581) (lf 958565) (lf 126458467762266)) (node (lf 50029859676187) (lf 491576) (lf 63779392733234) (lf 50029859676187)) (node (lf 56628540203047) (lf 15906611405) (lf 3326265) (lf 56628540203047))) (node (node (lf 13490266249) (lf 96768768655502) (lf 119311441666201) (lf 14631067738)) (node (lf 99516339658901) (lf 101167352037526) (lf 127008761233574) (lf 99516339658901)) (node (lf 120409073868939) (lf 5839069255) (lf 16443662549) (lf 120409073868939)) (node (lf 8486322021408760414342) (lf 1728595) (lf 3309923) (lf 8486322021408760414342))) (node (node (lf 13624500363) (lf 63225878470707) (lf 6241869909) (lf 128654538260526)) (node (lf 47830836371463) (lf 833265998702641304) (lf 59380809351242) (lf 47830836371463)) (node (lf 2080587798) (lf 5973352521) (lf 7785513052) (lf 2080587798)) (node (lf 32438747504683) (lf 981902380739747986) (lf 10939990040) (lf 32438747504683))) (node (node (lf 11745222791) (lf 8929043885775664726162) (lf 6174736464) (lf 126456320278586)) (node (lf 396347555212083208) (lf 4094124077) (lf 15906726061) (lf 396347555212083208)) (node (lf 827445) (lf 129207314768011) (lf 3195173) (lf 827445)) (node (lf 129204361715851) (lf 14564368533) (lf 100066027552796) (lf 129204361715851)))) (node (node (node (lf 9597689991) (lf 15906218125) (lf 14430036119) (lf 15704342558)) (node (lf 5570256915) (lf 31339772698647) (lf 2007269) (lf 15436914790)) (node (lf 32437673615371) (lf 614467) (lf 134706483716275) (lf 32437673615371)) (node (lf 96218610196615) (lf 5436432399) (lf 3260741) (lf 96218610196615))) (node (node (lf 5033287691) (lf 3288719401) (lf 977398781112287384) (lf 15704342563)) (node (lf 954862087250813074) (lf 3825655849) (lf 15638257865) (lf 954862087250813074)) (node (lf 414364153013288980) (lf 6912794631) (lf 1103514964915290292) (lf 414364153013288980)) (node (lf 7046766631) (lf 63228026216531) (lf 3178861) (lf 7046766631))) (node (node (lf 11611119757) (lf 92487031319405306755432466) (lf 6241869853) (lf 117659958689846)) (node (lf 118207768879251) (lf 33539064422427) (lf 130307900334283) (lf 118207768879251)) (node (lf 10805805208) (lf 14564335817) (lf 3162371) (lf 10805805208)) (node (lf 58827026554891) (lf 1744981) (lf 10201096216) (lf 58827026554891))) (node (node (lf 14027071631) (lf 4094107701) (lf 1859683) (lf 14630469699)) (node (lf 119309428007061) (lf 4094074909) (lf 15906709713) (lf 119309428007061)) (node (lf 1482915) (lf 5436448843) (lf 3326245) (lf 1482915)) (node (lf 8633913990596238000266) (lf 9003002018649834406036) (lf 119857237147676) (lf 8633913990596238000266))))) (node (node (node (node (lf 1335431) (lf 3288702989) (lf 48384350765126) (lf 286750)) (node (lf 792721504878035080) (lf 12416622771) (lf 133606435250403) (lf 14362124374)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 15839396016) (lf 7969822186296669536392)) (node (lf 1876141) (lf 14027432139) (lf 3326251) (lf 1876141))) (node (node (lf 11208417415) (lf 216198623455920142) (lf 5973401625) (lf 12215148598)) (node (lf 12013723795) (lf 30239925518358) (lf 56631426072614) (lf 128658296356966)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 1099011914909499570) (lf 85232590957988797898440714)) (node (lf 100617059360903) (lf 5369282574) (lf 3342667) (lf 100617059360903))) (node (node (lf 11476770955) (lf 11879702697) (lf 50583642390554) (lf 102266258800686)) (node (lf 30238650343447) (lf 101717107974297) (lf 1908905) (lf 30238650343447)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 16376463544) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 3309941) (lf 15637749927))) (node (node (lf 2080497675) (lf 133603213615283) (lf 121510733389981) (lf 128655075131446)) (node (lf 118209782145159) (lf 102816351084699) (lf 129758144315562) (lf 118209782145159)) (node (lf 1368227) (lf 8560262142083443769480) (lf 3326211) (lf 1368227)) (node (lf 96218878664843) (lf 5973385237) (lf 126454038577176) (lf 96218878664843)))) (node (node (node (lf 89070240874630) (lf 12684992683) (lf 14564384979) (lf 12482723870)) (node (lf 936845490254889096) (lf 12685090997) (lf 827491) (lf 133055269191766)) (node (lf 17044376608787) (lf 103915929829532) (lf 64329148555347) (lf 17044376608787)) (node (lf 56628003282983) (lf 14832771277) (lf 3277107) (lf 56628003282983))) (node (node (lf 10268778631) (lf 25841342136334) (lf 14564384981) (lf 14362001443)) (node (lf 14161436819) (lf 100617327796375) (lf 127558852821190) (lf 14161436819)) (node (lf 120407060603019) (lf 1876181) (lf 7852679253) (lf 120407060603019)) (node (lf 6715398561535624495238) (lf 663625) (lf 3211609) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 1466419) (lf 14698504347) (lf 11677769774)) (node (lf 47830836371475) (lf 12416639129) (lf 59930565173323) (lf 47830836371475)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 7852630109) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 133605361377491) (lf 85772107743256) (lf 15637749897))) (node (node (lf 3154239495) (lf 133602945163411) (lf 1794263) (lf 119859250413626)) (node (lf 48932092846103) (lf 102816283967642) (lf 7315742765) (lf 48932092846103)) (node (lf 827433) (lf 6107521035) (lf 3244315) (lf 827433)) (node (lf 129204227498123) (lf 16443416787) (lf 10469269532) (lf 129204227498123)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 14564384919) (lf 827422)) (node (lf 1812127763) (lf 1499191) (lf 1876195) (lf 128657491050586)) (node (lf 50031738724379) (lf 491568) (lf 63779392602162) (lf 50031738724379)) (node (lf 56628003266567) (lf 14832738445) (lf 3350935) (lf 56628003266567))) (node (node (lf 900812294652502150) (lf 96218677297294) (lf 14564384921) (lf 827427)) (node (lf 117108525703317) (lf 100617260679318) (lf 1908841) (lf 117108525703317)) (node (lf 981870491076804746) (lf 6912811079) (lf 16443662517) (lf 981870491076804746)) (node (lf 1384489) (lf 50033618231379) (lf 3342691) (lf 1384489))) (node (node (lf 10537246859) (lf 63225610002451) (lf 6241869901) (lf 133052584837166)) (node (lf 47832447049751) (lf 1531963) (lf 59380809351210) (lf 47832447049751)) (node (lf 2080587790) (lf 14027399367) (lf 7785513020) (lf 2080587790)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 95667712540696) (lf 58827831877675))) (node (node (lf 95667109314694) (lf 8929061900174174208146) (lf 753752) (lf 128655343566906)) (node (lf 88520954929289) (lf 4094124061) (lf 130307900154029) (lf 88520954929289)) (node (lf 10773348927599370633250) (lf 119860459298954) (lf 3227941) (lf 10773348927599370633250)) (node (lf 129205167022219) (lf 16443482325) (lf 102265050841116) (lf 129205167022219)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 972895731106496662) (lf 16241279006)) (node (lf 5570453523) (lf 30239992635415) (lf 1892455) (lf 15704342629)) (node (lf 50029859659787) (lf 680003) (lf 134706483585203) (lf 50029859659787)) (node (lf 127005338443943) (lf 5436399631) (lf 3293509) (lf 127005338443943))) (node (node (lf 2885902347) (lf 1369121227842879528) (lf 1794139) (lf 15704809578)) (node (lf 954862087519248530) (lf 3825655833) (lf 15638257833) (lf 954862087519248530)) (node (lf 414364153013288972) (lf 98531217821732469624815622) (lf 16443580633) (lf 414364153013288972)) (node (lf 3825606697) (lf 50033618214931) (lf 3244397) (lf 3825606697))) (node (node (lf 13758603405) (lf 102816619602099) (lf 761941) (lf 119858981978166)) (node (lf 100615582834823) (lf 32989308665898) (lf 130307900334251) (lf 100615582834823)) (node (lf 319523) (lf 15638077641) (lf 3187075) (lf 319523)) (node (lf 58827831861259) (lf 5973385299) (lf 117657945423896) (lf 58827831861259))) (node (node (lf 14027202701) (lf 3825639445) (lf 63229100089443) (lf 15435874371)) (node (lf 101715631349897) (lf 499765) (lf 15906709681) (lf 101715631349897)) (node (lf 1417385) (lf 6241755211) (lf 3309863) (lf 1417385)) (node (lf 1417261) (lf 1761367) (lf 10469810204) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab618d83210941 0x552357c35d0661 0x121c25746b18242 0x10d621a83308d67) (w 0x1aba35ac2b90565 0x74c17646b7870e 0x37c0d382b48d73 0x1af609081568d77)) (q (w 0x1afe0b58271001d 0xd32360c2f90625 0x90c28246c386ae 0x1b1e02784e68d8b) (w 0x9ca364c0c702b1 0xbe418a46cb850e 0x1b3e21b854a8d9b 0x3a368c631001d))) (q (q (w 0x18ac00746358c6a 0x10d621884348c57 0x3a369c1a90461 0x79c11946278c4e) (w 0x1b5e0d482b68dab 0x62a36cc4370a91 0x18c40c546db838e 0x166419146318d12)) (q (w 0x5dc2b4857c8dbb 0xc8c13f85a10ad3 0x127429b86da84ff 0x15f60b385490a96) (w 0x1b6e175805105d1 0x139236fc1f309cd 0x12ec34546e1890e 0x1b9618183168dc7)))) (q (q (q (w 0x3a373c3030be5 0x11fc30e46e98c46 0x2fa376c61f0dd7 0x119c0a446ef8516) (w 0x125c24e85208de3 0x1b0e36185088de7 0x180a0d9c1670365 0x1bd633a861b0226)) (q (w 0x1bde24c849d0a8d 0x1be606d826b0565 0x1bee1ae83630a11 0x1bf6107821b09cd) (w 0x11e023804d010d 0xbaa37fc49b09f5 0x1572380c287051e 0x42b987038b96))) (q (q (w 0x1574000470582ee 0x14b42ab455d8abe 0x1c1e10681fc8abf 0x1ae20d8c1670361) (w 0x65411746b985e2 0x5b424b848a8e13 0x14402984e88917 0x74c27584e48e17)) (q (w 0x13c274470d8aae 0x854119470f809a 0x9541704711841e 0x1c561f783d68e27) (w 0x16a238bc4eb0a05 0x1c662cc85a98b96 0x14f238dc3f10661 0x1c762a2854b0522))))) (q (q (q (q (w 0x16622eac5d5001d 0x166619180010e06 0x94612882530e09 0x1c720bcc179001d) (w 0xada381c545093a 0x125c244471f84da 0x60c01a83308913 0x1c861ac834a806b)) (q (w 0x11ae235832b08d9 0x1522236c3f70a41 0x552391c545039a 0x3240aa4725821a) (w 0x1ca6136852a8e4f 0x110a395c2610565 0xef4222472d88b2 0xdac1b785988e5f))) (q (q (w 0x1cc6181831486df 0x142227dc39509f5 0x48422347338976 0x140c10b84fa8e6b) (w 0xdb426d44fb8a12 0x1ce627c83308e6f 0xba239dc6fb0a0a 0xda39ec28d0526)) (q (w 0x76048808d003a 0x55a39fc459088d 0x9b4291474180e2 0x1d16154854a8e87) (w 0x15523a3c4f50315 0x1d1a3a4c52d08b2 0x1d2e2a48723050e 0x14923a6c0d70815)))) (q (q (q (w 0x1d3e29a842f0e96 0x12c23a8c0d702a9 0x11da3a9c1a3097e 0x10fc238475588b2) (w 0x1d6622984768eaf 0x11da3adc3390815 0xd3420f475d88c6 0x1d8629a85208ebf)) (q (w 0x434393476389ba 0x1d5c32684510c16 0x10e41f885d70c96 0x14d43a785250e96) (w 0xad23a5c6510c46 0xc8a3a7c1a10596 0x1d8c3a545a18b42 0x1d1e39187468e97))) (q (q (w 0x5623abc0c70545 0xeac23c476380c6 0x1d9e27e85448ecb 0xe8a3b4c1f70d7d) (w 0x10843aa476b8756 0x1d9e29a87668edb 0x15523b7c2870a91 0xa415a47718a5a)) (q (w 0x9c0d947738056 0x12823bac2b10566 0x13cc1984777896e 0x1d2e328874b0ef3) (w 0x1d523bdc2f905bd 0x1d1c16885d7084e 0x192c32886230a92 0x1df619c84068e8f)))))) (q (q (q (q (q (w 0xf2c1f583ef0e8d 0x1d2c32884f30662 0x1dfe1da872c8e8f 0x1d1c32683cd0ef1) (w 0xad23a3c74b0ca2 0x2a4159474b8392 0x12c40e2854a8f03 0x98c29147838986)) (q (w 0xda422147858a6e 0x12c4015834a8f0f 0x15123c5c4af0f13 0x150c159478d8976) (w 0x1e4622c84788f1f 0x14923c9c52d0ab1 0x12823cac53704c6 0xbe4171479788fa))) (q (q (w 0x167e2cf83228f33 0x12e23cdc3b10a0d 0x6f625084a7037a 0x62a3cec42108ed) (w 0x140c28384c70496 0x14923cfc6510c46 0xeac3cf85370ede 0x1d1c3aa84210f22)) (q (w 0xec43bb85028edf 0x11f4237864b0672 0xc8a3cfc37309c6 0x1e7c32647198e32) (w 0x1d1c32883310ede 0x324305479f8ca6 0x1e8e1d587908f43 0x10e42eb80c90815)))) (q (q (q (w 0x35c15147a58842 0x1e943bb85448f4f 0x11bc325860b0672 0x148423e876f0c9a) (w 0x1dbe3cf86530a6a 0x1394271805506ed 0x1e961d5847a8f3f 0x191a3d4c3390745)) (q (w 0x130c0c581ed0ef6 0x93c0e986510c46 0x9bc0d747ab851a 0xac20a800f0f06) (w 0x1eac25784b10f16 0x1b8429580550a42 0x1d1c24384e30c46 0x12ec28146238ede))) (q (q (w 0x1eae15f83188edf 0x1eb615980270561 0x1bba3d7c05306ed 0x5b424446ef8146) (w 0x9de0b582768913 0x14f20d7c167035d 0x5b4246453d893a 0x9d60b58274891b)) (q (w 0x7f20fcc16903f1 0x5a40fd41fd82d2 0x6d60b381b483f7 0x1b2a139c16b04e5) (w 0x5a438346cb82d6 0x78e0b081e28e0f 0xdc219fc31b067d 0x124425c4371863a))))) (q (q (q (q (w 0x12e624a85328923 0x96a12ec16304b9 0x58c12c425b82c6 0x13c624984f084b3) (w 0xf121e4c31f0791 0xc7c1e343c5863e 0x7860b081e0878f 0x120a0ccc15f0331)) (q (w 0x594240448382ca 0x12160b284848903 0xdba299c0df0e9d 0x1594000436f863a) (w 0x159e2b380008acb 0x22b0c5610001 0x15cc0bb40018ac6 0x15ce2ba81768ac7))) (q (q (w 0x5da2bac57702ed 0x15ec0bb45778af2 0x15e62cd832282ef 0x16ca191c59d0645) (w 0x172c2b6457b8b96 0x16062e585808adb 0x15e22b9c5cd0ae5 0x17242b045798b9a)) (q (w 0x15d62e485748ac3 0x15da000c5c30001 0x170c19145778b86 0x15962d885648647) (w 0x15c22cdc5b10b3d 0x165c2c345718b2e 0x164e2cb85928b0f 0x159a2cac5970b29)))) (q (q (q (w 0x59c00745678b2e 0x5f60be800e82cf 0x3a0b6c16d001d 0x5ac007416982d2) (w 0x5ee0bd800e82d7 0x3a2cbc62d001d 0x18ec007459d8c12 0x16c6321800e8b3f)) (q (w 0x3a2d9c5f1001d 0x1c0c5400f8c7e 0x2e005818a800f 0x120a006c00d0315) (w 0xc84240418b8642 0x120e19084848903 0x12020c5c48f0315 0x123c2414481891e))) (q (q (w 0x121624b848c8907 0x1ea2246c1ad04e5 0x1c0b545c386da 0xe5428345c98016) (w 0x173602881fa8b97 0xbbc175820f03f5 0x16420fdc009015a 0xfb423645f18aca)) (q (w 0x148c1f7852a88db 0x142410b86fe8c13 0x33c2b3462d8a06 0x15a231dc15901aa) (w 0x11742ad463f8602 0x14d43c6464385f6 0xcec19a85988e9f 0x2a605483d48f53))))))) (q (q (q (q (q (q (w 0xc623d8c0af07a9 0x159c2d647b38472 0x3400386e88f6b 0x12a415846e98016) (w 0x12ec27d47b78a8e 0x1ad612786b489f7 0x12ec2848239062d 0x1eee1e1836e8f73)) (q (w 0x15523dec445088e 0xdb422147bf89d6 0x1f0e01181668f83 0x1f16278859b0b81) (w 0x14123e3c4bb0f15 0x14b42a447c989ea 0x45422e84448f97 0x1ba632886e888bb))) (q (q (w 0x11d21e3c719078d 0x1f3620384430736 0x1f323e7c06d0b31 0x1e1c27147cd877a) (w 0x188c24383b50f0f 0x1f4e12586e88fa3 0x15542ac820b09e1 0x55c00a87bc8fab)) (q (w 0x16fe2df84f08f7b 0x1f5e1a084bd095d 0x11123ecc28d05d5 0x1ef435847db876a) (w 0xc943cf47bd8242 0x1f7e1d883308fbb 0x1f86283835f0a09 0x10fc24387dd0fa1)))) (q (q (q (w 0x13ac1f085548fa3 0x102c00a83a887c3 0x121c271433b8676 0x1e863d085d68fbb) (w 0x1f8e1c0837f0745 0xe8c01e80150acd 0x2641e44015874e 0x16b23f2c4070816)) (q (w 0x102c04c83c9002a 0x12f43594099880e 0x135432a47e78e8e 0x1f94199839b0fce) (w 0x1b742da85a90316 0x192432783af0b36 0x1f9e32b84eb0ca6 0x1f921bcc38b06f1))) (q (q (w 0xf3431147198e32 0xf123f4c6510662 0x27e28a8513013e 0x1fae279837309c5) (w 0xe9c1d1803d06e1 0x166c2e087d4807b 0x4d41ba84508b83 0x12d41ad84b08fab)) (q (w 0x1fbe03385988fdb 0x121c3ee83890f3d 0xbb414482748fe3 0x4b417647f385de) (w 0x1fde17c83168feb 0x1fe61bb800907a9 0x7ea3fdc3b5080d 0x12f431641fb815e))))) (q (q (q (q (w 0x9b415847fd864a 0x119c23283308fff 0x1ee63b287b89003 0x11e22a7c54f09a9) (w 0xac0d7480388c6 0x9da402c4b1095e 0x201e15b82b5050e 0xae4404c4210a91)) (q (w 0xc62405c31508ee 0x7243e9480d8572 0x1032407c5050fa7 0xcc2408c3c1019e) (w 0xeb43f74813898a 0xe8c1d483b9075e 0xce419d8811080e 0x10cc21783308677))) (q (q (w 0x1fbe210847a8867 0x1c9e08687270bad 0x1374374845105a6 0xfbc3c5880f09ea) (w 0x1c742a5853b064e 0x192c32884bb0f1a 0x117c2118474902b 0x11bc40a860a902f)) (q (w 0xd643c548158c9a 0x1e942814819895e 0xcc240dc42109ba 0x114240ec43b0872) (w 0x1c9e1f584390e4e 0x151c159828d0a79 0x35c2eb8645059e 0x114240fc0c10192)))) (q (q (q (w 0xed420448218e4a 0x192c393881f1042 0x206c25d842108de 0x205423784bb1032) (w 0x1f3a393c60b0c9a 0xcec1d4842300ce 0xeb41d783391022 0x18ec2d383708677)) (q (w 0xcec1ce81570082 0x1884324864f075a 0x1934237864b099a 0x1f3e23084788677) (w 0x1b42b085a5007a 0x192419d83a700ce 0xce440884cd0c42 0x194c326846f0c96))) (q (q (w 0x182c32b8727007b 0x11943ce871c8677 0x114c32887b90dce 0xe3c35745a58976) (w 0x131438e46af87e2 0x169401e46e7864e 0x193430586570676 0xae43d987e0807b)) (q (w 0x1b9c237878a8677 0x20622d2c6510976 0x12142d284bb08de 0xba416c86468b4b) (w 0x84c26b85570436 0x203c12784eb0dfe 0xcac29d852d0a2a 0x195c38e85450a96)))))) (q (q (q (q (q (w 0x192a16cc6510caa 0x12dc250833908de 0x1694329847f05b2 0x155216cc6550cae) (w 0x153c04f47278a5e 0x16a40de83390736 0x117c2cd86dd0b72 0x11ec23b83af075a)) (q (w 0x194c16c842108fe 0x195c324864f0b4a 0xf601e86550c9a 0xba417680ab04e9) (w 0x158c2c081e0813f 0xb663df880e83c3 0x153e2a5852d0a76 0x194425d878d0e3a))) (q (q (w 0x144c296878c8b03 0x16d41de849f0902 0x1924327836b0b36 0x151425b84a48b4b) (w 0x15541b7852d0036 0x138c20684eb012e 0x1694329848b0672 0x108c3968369088a)) (q (w 0x193c1de87cd084a 0x116426686570c42 0x11642c0436f807a 0x12ac20f4581807a) (w 0x152c2a482b507de 0x15222d2c2cf01c6 0x97c17547bf8592 0x31c39247cd860a)))) (q (q (q (w 0xb24143864505d6 0x1c8c21682f10dd2 0x16bc323855b0a92 0x1ef427584f50a5a) (w 0xf743cf85c10af2 0x1884324864f0656 0x195c01e84cd087e 0xae43e585c08c8f)) (q (w 0xda439683190776 0x13cc28384e30472 0x19443aa86470662 0x116426686490c9e) (w 0x195c1d683af0756 0x122c373803d0f22 0x19441b7860b0b02 0x1606166854a86df))) (q (q (w 0x16622e0c47d09c9 0xcf419b803f09da 0x11fc25084db09aa 0xf0c39f84bb0ca6) (w 0x192432787c10776 0x19541b686570c42 0x191e25b803d08b2 0x194438e854f0a89)) (q (w 0xdbc323803d08b2 0x153e1dd87ba86df 0xf601e876d06dd 0x1c821b7c3ab0a11) (w 0x105425746478052 0x206420886228e3b 0x1046359848706b2 0x141a390c78f0a45))))) (q (q (q (q (w 0x14dc3df47258756 0x1eee12585068f1f 0x7b417447bd8756 0x1e0c40247bf84da) (w 0x20561e9852a901f 0x11ea3fec35d0ff9 0xb3c2eb881b884e 0x2086237864c903f)) (q (w 0x1df432948238eda 0x1fa41da83730fba 0x209632686230e8e 0x122419c87fb0a41) (w 0x14fc41284bb0ca6 0xf43b6842106c6 0x1e823fdc8230c96 0x102c1da86230876))) (q (q (w 0x14923d0c421080e 0x1e82412c53704ce 0xf420886530672 0x10463fd88230c96) (w 0x117c1cd83e1080d 0x140c27587e709aa 0x11f43f783ab075a 0x108428686531032)) (q (w 0x2621f0c6550c96 0x117c38c4099902e 0x2641d783ad08ee 0x1fec20883e10672) (w 0x193c3b688230c96 0xf428686210c92 0xeac38b40998842 0xf8622c84750aaa)))) (q (q (q (w 0x26425d878d0a5a 0xebc1a883a28823 0x1cfc1ef809d078e 0xdb43e084ed0e2f) (w 0x155427587d10caa 0x1924327878d0a5a 0x116404c803d0a1a 0xed429044118822)) (q (w 0x1e8632a84890f82 0x11f4250839b08f1 0xed4221836909c6 0x13143d086230e8e) (w 0x10443298459007a 0x146c3c3439b896e 0x1f02208c623076a 0x104432a836d0e2e))) (q (q (w 0x13ac262833106f6 0xe6c29685350aaa 0x1434324864f0ca2 0xe6e3aa8459007a) (w 0xf422c833b0821 0xf7c1a883c68677 0x142a1e3c4750746 0x2741e383ab0fa6)) (q (w 0xdb43e084ed0e7e 0x1554275833b0caa 0x15142a5852d0a6e 0x1434324864f0736) (w 0xe6e22c8099007a 0x1094211836b0b35 0x16d41da84070886 0x143426684830a42)))))))) (q (q (q (q (q (q (q (w 0x5c2cc436b88fa 0xefc1d783ad0076 0x170c39f83a9076e 0xce422c836d0f82) (w 0x13ac2628410876f 0x19541b5852d0aaa 0xce425084a5076e 0x193c25b84bb0ca6)) (q (w 0x116401e86210c92 0xede04c854486d7 0x13ac04c833b0a95 0xdac1db852d0aaa) (w 0x10043b5433b88b2 0x155427583e10a06 0x19541b687c108b2 0x11641db852d0676))) (q (q (w 0x208419dc39b06d6 0xce43cb87ea86d7 0x12ec26286530fd2 0xcec326839b896e) (w 0xede1b5864b007a 0x6442b482ff0629 0x16842eb82cf0c8a 0x108c213837b03fe)) (q (w 0x101c19886e9084a 0xae41da83cd050e 0x19442a485210a46 0x26431086490c9e) (w 0xce401e833b0c9a 0x133c3de83a2877f 0x14dc2aa86e909d6 0x128425283bf0a5a)))) (q (q (q (w 0x131432984890672 0xedc32a84bb098e 0xdac325803d096e 0x14b429b82d886d7) (w 0xf41b585450a96 0xec41cc42d98132 0x17cc03083a306d2 0x14dc37484f908c6)) (q (w 0x12941df85350662 0xe6c24484b70672 0x192c26384bb0ca6 0x193416c845308de) (w 0x1944262803d0676 0xebc239871886d7 0x12ec329833906d6 0x117c28686490c9e))) (q (q (w 0xb64237864b08c2 0xdae01e833b0c9a 0xa8415280d104b9 0xbe417f85690372) (w 0x1ba40ff8319062a 0x16842eb859305a6 0x191423d8425084e 0x1884324864f103e)) (q (w 0xae42a285370a1a 0x11bc325836b0a96 0x193416c845f08c2 0x26601e833b0132) (w 0x1f9419c87e70a05 0xebc23983230b56 0x192c1b580990756 0xb6422f846108de))))) (q (q (q (q (w 0x193428686490c9e 0x21a01ec03d0676 0x92c282409980ba 0x1ec429140d189ea) (w 0x9b43ba42d98a42 0xcee10981f88647 0xdae11f85730b15 0x6ca1ccc3ef0661)) (q (w 0x1eea1cdc4c70976 0xb3c40743b789ea 0xa4c17543bf8a96 0x5621f0c28d078f) (w 0x171c25c440181ae 0xe2438d44118b36 0xa141f284108887 0x11d61e58760850b))) (q (q (w 0xa162ad82850aa9 0x1492241c1c90a11 0x163c12c44cf84d2 0xefe25d83be84b3) (w 0x152a28dc3eb07b1 0x162e261857385a6 0xbaa2c7c3bd0811 0x93c15845938d7e)) (q (w 0x170e1f9853c8b6b 0x1f2c2ac45c78a8e 0x8d40d584888baf 0x7c417645f383e6) (w 0xe141f3827e8c43 0x4fc09e81bf040e 0x4fe0e9822a827b 0x8ca103c48709d1)))) (q (q (q (w 0x4742b3427f83a6 0xa042ac43858232 0x158a140c2ff062a 0x15921f3c23b047a) (w 0xc52311c11b023e 0x193e17986458582 0x194611d823d02ed 0x194e176828905dd)) (q (w 0x198c006800b0c4d 0x9242844655800e 0xfcc1f585208dd3 0x1c6603a82348e2f) (w 0x1c5a38dc2490465 0x140411a4747890e 0x90c11947878952 0x1e861f583d48f2f))) (q (q (w 0x1c1e11a8707046d 0x2a23d8c19f0961 0xe2c1bb40a987d6 0x19523ddc4e909ca) (w 0x2840a846558cc6 0x71c0da47bd829a 0x1f4e1b183308fa3 0x1f9e13385370a45)) (q (w 0xba23f4c19f0461 0x55a3fdc2ed0156 0xbec2f64817822a 0x854144830e85f7) (w 0x2086053816a903f 0x14ac290828d04e5 0x209e10187049047 0xad2414c1f10fe5)))))) (q (q (q (q (q (w 0x59c11b482b8352 0x84c282482d82d2 0x12d40e381ae905f 0xcec2714831895e) (w 0x63c382433b89d2 0x12dc251418f832e 0x20ce12a82a0832f 0x20d6190848f0e09)) (q (w 0x8a416f818d0b69 0x20de25d84b08b6b 0x6ca3bcc6fb0ef1 0x1f4c2a348398956) (w 0x1f4e13986cb0312 0x20ee272838b09d1 0x56241ec339074d 0x524187483f80e2))) (q (q (w 0x210e03886129083 0x132c37d81c90a8d 0x7b424d85c90662 0x1f4c27184e90fce) (w 0x103c16c87eb0896 0x148c29080af0e2e 0x211627a84e48fa7 0x13a43d7c7af05d9)) (q (w 0xcc41e684e50436 0xa1c2e481ed1076 0x2bc2a486cb0e46 0x1f4c2a284990a46) (w 0xd2c41848478a42 0xb62424c3770006 0x1eba16cc5210896 0x211c19382d9079e)))) (q (q (q (w 0x20ec27484e50436 0xa1c2e486cb03da 0x151424c87230a92 0x148c29080af0fa6) (w 0x1b2e025808a85b3 0x16c23d7c3390751 0x1f4e352800b000e 0x19cc00580070c55)) (q (w 0x5a40b38230908f 0x2a425c00b000e 0x1864003484d8c32 0x213c426859c909f) (w 0x8c402587c2909b 0x3442347c38466 0x213e3fd87c2908f 0xbb2425c00d1095))) (q (q (w 0x21460f2884f909e 0x2132429c6191096 0x1f0a426c619001a 0xe4437f48558486) (w 0x1bfe28285090723 0x215e177820f05d5 0xba242cc7ed0695 0x714118428f851e)) (q (w 0x1c44176485b8392 0xa1c147485d83ca 0x217e14382b6851f 0xe8a430c45b0bed) (w 0xdb41d2486386da 0x219e0d382b690cb 0x21a622c84630bf9 0x402435c47f0cc9))))) (q (q (q (q (w 0x1cc119486d8062 0x1eea438c1f110df 0x7cc274487383e6 0xca424c878a90eb) (w 0x21e60ce871890ef 0x21ee03a80730b39 0x21f601080270469 0x208243fc2131099)) (q (w 0x208615a82b110fa 0x21f612382431099 0x85c0bf818510a5 0x7a442248538436) (w 0x1cf402882ea9103 0x8c2441c28d0526 0x7f2442c213042e 0x2132443c235009a))) (q (q (w 0x1412444c24b049a 0x105c15a488b8976 0x223e1b68614911b 0x111a294c5290c3d) (w 0xecc198489186da 0x225622c86149127 0x225e1b183590d65 0x67c13980090675)) (q (w 0x14dc3b4884d0346 0xcee24385210a56 0xf5217dc14f05f5 0x16721a5c34b000a) (w 0xd2a1eac34707a2 0x16721a5c33106e6 0x1fe63fc83d306ea 0x84c44cc7831099)))) (q (q (q (w 0xd143fc87dd09d2 0x14d4243832506b2 0x130c43f489b8a6e 0xd2c3c5883b0fba) (w 0x18641ea889b0662 0xd2e29b8535090e 0x130c258802b0675 0x121c3ee8213109a)) (q (w 0xac137859c8677 0x1dba015c4b1100a 0x20ec19d83870716 0x14dc29a86190662) (w 0x114c17d433b890e 0x87410d85550aae 0xac0f484e509d6 0x183c44c848702fe))) (q (q (w 0x167435f80ab0146 0xcec1ac84c1068a 0x14b429b834b0a56 0xd143e3402b890e) (w 0x148c1ea80af0b3a 0xae243802b0a42 0x121c01581ef1089 0x121c1318753109a)) (q (w 0x203c429884c85f7 0xcc41ac84c10f06 0x9cc3b484e51076 0x121c30c85350a6e) (w 0xbec01580090006 0xbee24382fb05b2 0x20ec19883410ff1 0xac001861909d2))))))) (q (q (q (q (q (q (w 0x121c17d86090a56 0xcc437d87828677 0x130c25881c309e6 0x1540f787dd109a) (w 0x148c30485370676 0x121c30c802b05f6 0x13cc25e83308057 0x2134131860905f7)) (q (w 0x7d40f787dd1062 0x71c30c800300aa 0xac3598487096a 0x2bc0d5859c8677) (w 0x1f9c290852303f2 0xbea1a2c5370683 0x84c42683410a72 0x121c25a81c70c32))) (q (q (w 0xd0619d802b0d66 0xd121a5c72d0c29 0xac24384b5030a 0x12342ce43458676) (w 0xd2a1c5c0af06b3 0x1824260833106e6 0xcec30c83b50716 0x7b41a087dd06d2)) (q (w 0x12d40e38345109a 0xd0601586b3090e 0xd64002826f1061 0xd04295434b896a) (w 0x21340f481ed0696 0x12d40e3833b068a 0xcee01586b3090e 0x16740248053029d)))) (q (q (q (w 0x190c2f688490356 0x183c1e583cd0c2a 0x99c144828b0a42 0x11b4304853904c6) (w 0x12f442282fb109a 0x1acc25a81c70c32 0x13ac274883b0056 0xd06243833b09ca)) (q (w 0xbec42682690c11 0x12d40e38619108a 0xcec272802b0d66 0x152a015c341090e) (w 0x61418642698842 0x11fc25342fb8616 0x147c05782768617 0xa34158430d851a))) (q (q (w 0xd061b2808a8677 0x17aa1a2c4270bd1 0x134118434b884e 0xac4053827686b3) (w 0xd6411a438b856a 0x151c1f9877886b3 0x8d21eac54b0dfe 0x1bfa246c1cb038e)) (q (w 0x10f42a24539898e 0xca424e832f0932 0x190e29d83308c13 0xcc23a9c0b50215) (w 0xb443a9476980be 0xcac21e4779903a 0x104c05447f9864a 0x104e00685c88153))))) (q (q (q (q (w 0x1b9a2e4c0e710cd 0x59441a43298652 0x104624a84108dcf 0x1de229cc17f0a71) (w 0x61c39d47798312 0x169621785a48e77 0x20a20c7c15f031d 0x19cc423480f8012)) (q (w 0x201e0d388069053 0x1ace35984870f11 0x7f23c4c47f0945 0x20c611883590426) (w 0xdda41ac3390949 0x126c3cf4847870e 0x214e24b8849865a 0x219e24c849b0a09))) (q (q (w 0x1f0a43fc0210569 0x69c0b3489980a2 0x151c14682b29137 0x20b6006882c913b) (w 0x213a42cc8590969 0x29409b489f83e6 0x228e0f482309143 0xbaa1b2c365006d)) (q (w 0x173417540a5814a 0x229607182b28b9b 0x1ffa453c4df0a09 0x5b2454c3230386) (w 0x125c003800b001a 0x22b612f84129157 0x782457c00d02cd 0x10e0b080430406)))) (q (q (q (w 0x1fec1768053026d 0xf3e1e7852083c3 0x22c6088810f0acd 0x22b2459c0c50acd) (w 0x22d617782ed060e 0xaca45bc26d05d1 0x1ffe13687ff004e 0x9c0d088ad0565)) (q (w 0x22ee09885ec9173 0x21fa45ec0df020d 0xd742a5487f8046 0x97c29e435d86be) (w 0x12c388435f84da 0x69c11b453d85de 0x21be124886e917f 0x8d229ec53d05d1))) (q (q (w 0x39415948c18492 0x1f0e09987c29187 0x151c2e1c5c30a95 0x231e12a82a2918b) (w 0xa440e282ad05a9 0x10742a5878d0966 0x22aa156c4bb082e 0x1522464c2c9059a)) (q (w 0x342ea48cb85aa 0x179400385e50016 0x2c003800e8bcb 0xad2007c6a1001a) (w 0x5a2350c2cb0336 0xac2466c00d000e 0x44c2fe48cf84c2 0x234e0ab86bd11a3)))))) (q (q (q (q (q (w 0x1a52402c4bb1009 0x48446848d588fe 0x35c06385de91a3 0x45c09085ec91af) (w 0x236608a85f6822f 0x235c2ec80c90cb9 0x34003859e91af 0x1f4a34ec69d0016)) (q (w 0x93c3ba47d3801a 0x237603883a891b7 0x8a246fc0d70549 0xafc18a48e183a6) (w 0x25c12982a691c7 0xb8401f81e291cb 0x3840b441e385be 0x2940b348e781ba))) (q (q (w 0xacc01382931106 0x9e14682910562 0x2022052c2550ef5 0x118c2ac84770a5a) (w 0x127424c854491d3 0x23b6136852491d7 0x166a477c19d0469 0xbfc31f48f188be)) (q (w 0x23ce43f86d08c7f 0x168247ac21b109d 0x13a247bc46108be 0x118447848f986ea) (w 0x23ee131863091e3 0x23f60d680df0569 0xf5a47fc50d0715 0x12fc3d843d7816e)))) (q (q (q (w 0x99613282ea9203 0x1b4229ec1f10a79 0x15c0a349038252 0x241e0fa8232920b) (w 0x6a4410c3591041 0x242e23185fa9213 0x243643f81a70469 0xc542828299032d)) (q (w 0x1a2c3fb877b0472 0x148c23e84df090e 0x1a3432e81d305f2 0x243e08e855c832f) (w 0x1a3a488c4bb0a8d 0x1b438240a5814a 0xb8c0ac8209023a 0x1fdc129829b0aae))) (q (q (w 0x18bc343867b0ef6 0x1b34489c2bb05f2 0x14dc31881b703a6 0x7a432e81970a5a) (w 0x15d42df41978d1a 0x19740cb80a48b7f 0x1bfa052c61303a6 0x1b8c0cbc88b0426)) (q (w 0xb443184915893e 0x90c3fe83eb087a 0x2454488878d048e 0x14942668489099a) (w 0x29633680a50a46 0xbe418a82bd1225 0x91c12186308ffb 0x74c3fe865c9227))))) (q (q (q (q (w 0x29433686130a5a 0x9540e9877a814b 0x19b432e80a50d1e 0x139c1b98684814b) (w 0x108440e84f30eaa 0xe1c28349158d12 0xcc427a824309ce 0x14d426384c50c62)) (q (w 0x24542a4854b0a6e 0x1b3415c82bf0bbe 0xb6248ac68d0d12 0x1b8424384eb0abe) (w 0x245648a865c8abf 0x245e279837309cd 0x8042ba858303c5 0x18bc343877b0fee))) (q (q (w 0x1b3415e82bb05f2 0x245432e868f04aa 0x75c1b545758442 0x18bc34387fd0fee) (w 0xaec291852d0442 0x197424486cd057a 0x1ba22c1c613099a 0x244c44547fd8976)) (q (w 0x14b429b855709d6 0xeac23d84210f1a 0x15d42c182f90ffa 0x14bc2d583c48b07) (w 0x48428a85190aee 0x1dec17081d70232 0x5c0ac457785f2 0x46437380d3054e)))) (q (q (q (w 0xb842bb81df03ae 0xbe431786870ef6 0x1b3415e82bb04aa 0x2942ba85830d1e) (w 0x296309866d0cba 0x75e170829b02a9 0x55c171806304fd 0x9fe031823483bf)) (q (w 0x1572171c3850b41 0x1d3c198457581a6 0x1ccc1d883b3103a 0xaf415d836a8aef) (w 0x1fdc3bd83150402 0x88432e862f0d0e 0x19b4052824f05f2 0x80601187d0814b))) (q (q (w 0x152a2c1c0630465 0xb4c31845ab903a 0x24563b285068fa3 0x157403580d302b1) (w 0x75c1f38119023a 0x1fda0ebc315062e 0xaec18a49198472 0xfcc39d41d783ae)) (q (w 0x222c48883d50a96 0x246e34586890dc6 0x18bc343867b03ad 0x184c17c864b0cba) (w 0x1242052c0a50cda 0x124625184a706a6 0x94e12988e505c1 0x1dec36082990451))))))))) (q (q (q (q (q (q (q (q (w 0x8bc0a982a691cb 0x243e08c890e923b 0x3342ba491f8ac6 0x248622c85588aeb) (w 0x1592491c1db05bd 0x9ca035c06b00ca 0x235c3094925815e 0x24a6366866c924f)) (q (w 0x5540ac806d0709 0x24b624388589257 0xcc431883cd0f29 0x13d427984c7098a) (w 0x24be34485070a12 0xdcc498c1e909cd 0x131c27e83310c62 0x1e3c2a4854b0a6a))) (q (q (w 0xeac3f7835d0d12 0x24a415c80a5125e 0x24ce33687f70472 0x15242be85350e71) (w 0x148c27c88fa8afb 0x15f438b853f0662 0x141c2848831098a 0x15222bec0a50d12)) (q (w 0xcc438bc5350e2e 0x12242be835d0762 0x246c24f89330a72 0x1fdc11c82b90d12) (w 0x10b22bec9290cda 0x11c2216c5790b5e 0x85c27345798afa 0xae418a457d841a)))) (q (q (q (w 0x142427c88128b5f 0xec444947398a0e 0x1c5c418c7391027 0x127c24487850c62) (w 0x246433647179236 0x19b417c85ae9127 0x14d43f7854891f7 0x23ec1ae83b10662)) (q (w 0x1a14344892f0756 0x15e432580710d7a 0x224c33680a50c26 0x1b3415c87168af3) (w 0x29434485790a72 0x18c22bcc8930cda 0x202a38bc24d0496 0xebc1d147938f26))) (q (q (w 0x169c2d08371066e 0x93c0b881e286e3 0x30406282b3058a 0x161c2ca892b070a) (w 0x1e4c230845f06e2 0x246c0ef811d0242 0xc543fb82b9037e 0x1a1c33d84cd0492)) (q (w 0x19b417c82970c5e 0x16e20b8c0a50c96 0x128c248835311e2 0x23ca0efc47f0616) (w 0x8d41c58359119e 0x246c3c981df031a 0xc543fb82b9037e 0x19ec0b8868d1126))))) (q (q (q (q (w 0x1a3c33682f90d0e 0x184c052864b0af2 0xb7c298870c82e3 0xacc1b8824f0ad2) (w 0x5640ab80c1023a 0x18bc343867b00e2 0x117c33684cd014a 0x8ec3c9845908c2)) (q (w 0x122c18a87f7037e 0x224c47d891b093e 0x15e4347866d05f2 0x248a0efc61302e2) (w 0x246c24f82c591b6 0x23ec3fb82390a72 0x1a3411080a505f2 0x5c60ef81710cda))) (q (q (w 0x14220efc18d0949 0x152a16fc4bd0766 0xd4e16784c10876 0xe2a1b8c0710d79) (w 0x30415a443b8336 0x2d418444bd831a 0xf561ea85048af3 0x41a12ec5f104b9)) (q (w 0x79437f4587803e 0xc5c35c822a8b2b 0x74c0c682268b4f 0x43406082ed056a) (w 0xc5c0ab815905e2 0x17c60f887f4844f 0xada35cc2b90f65 0x34003800b02ce)))) (q (q (q (w 0x83c187470d915a 0x8d23fac2eb05de 0x15bc09348938ec6 0x1c420048cf8ac2) (w 0x166c1c1855a91b7 0x562479c2bb0ca2 0x246e15988fb8182 0x89a494c10d0e81)) (q (w 0x1594328422780e2 0x86c10982ec9257 0x24ce2638654925f 0xf2409385710b59) (w 0xc7c2064127813a 0x8d401e45718636 0x8e4031818d044a 0x58c04d825c844b))) (q (q (w 0x97626385088137 0x1ffc22c872f0c3d 0x4b4098859d0c2a 0x1bba397c6f9021a) (w 0x24d62a481070a6a 0x55423180d70be9 0x13de27b84e6926f 0x194249cc0c102a9)) (q (w 0xc0c3c9493b8576 0x24dc3a885f5127b 0x8e449983d4926f 0x250626383d4927f) (w 0x43449b4943849a 0x118c3c9493782b6 0x251e2f689458606 0xc5a49bc15b126e)))))) (q (q (q (q (q (w 0xf403583151276 0xc3c20080630e22 0x17fc2fc82ed05e2 0x7c42d9493b8bde) (w 0x1ac008803d1293 0x17e42b181770aba 0xbfc035c5ef0bfe 0x1e4c0db84010602)) (q (w 0x1aa4a5c6f70826 0xa8c0ac82bd0576 0x9c449d894b03fe 0x1ae06b824f04ce) (w 0x14dc49dc79d0a91 0x47c08d806a9297 0x1ae4a587f50bfa 0x1aa4a6c2bb0ac5))) (q (q (w 0x1ae3a88869127a 0x145c12783c70fe9 0x163c21085490a5a 0x24f430285fd077a) (w 0x1ae434806b01ae 0x104c2d9824511dd 0x1c401e885d03e2 0xbc4176840100c6)) (q (w 0x9c449e87930dee 0x233a2c7c94b0fea 0x5644a5c06700da 0xb5c3fa82750126) (w 0x253e2f785f901ae 0x202a4a8c28d1275 0x254417582f10526 0x163c49e8751129e)))) (q (q (q (w 0x23bc2d9458f887e 0x104c176824503e2 0x1c401e885d061e 0x1fd4138840100c6) (w 0xed4210840891df 0x23bc29b88250a92 0x180a477c0d70dee 0xce423e818d096a)) (q (w 0x204428c82a70666 0x5644a5809d04ae 0xb5c477860502aa 0x17bc2fc843f01ae) (w 0x24dc035858f08c6 0x25142fa406b82b6 0x1ae0ad806b0667 0x17d22c7c24f0f4d))) (q (q (w 0xb443fa858f0e62 0x24dc0ad806b0572 0x163e49e85ec80d7 0x17b2408c06b02b6) (w 0x1ac40888ef88c6 0x854445406b82b6 0x109420548118436 0xdcc40e4335866a)) (q (w 0x1aec3a0803c926f 0x4d44a286f90b66 0x43416783ff08e2 0x1aec4a4493d928e) (w 0xbc45e49498df2 0x15241af83fb02d6 0x8ba45ec2cf0df2 0x17b40388159097a))))) (q (q (q (q (w 0xbb40e98949007a 0x1c6a25ec2f10606 0x16cc4a4c07303e2 0x16ce16786f90d76) (w 0x233c0c6803f045d 0x30406a80cf056a 0xf4038815902ae 0x23bc2fc85ef0b66)) (q (w 0x11c421f879308c6 0xb3c16b83ff097a 0x92c41844bd927a 0x56c25e806a8b67) (w 0x12f60f684f680d7 0xe9a441c8830015 0x24f623d81590806 0xbaa4a7c83f0079))) (q (q (w 0xd7a4a8c1450282 0x7943cb495387ee 0xd061ae834092ab 0x18324abc8d7107d) (w 0x1d40b5495980e2 0x257631988ce92b7 0xffc46b80cb0ba1 0x152c1f9835e8197)) (q (w 0x20fa1f9c4bb1222 0x66c11a495f8192 0x2c4664961848a 0x258e1688548919b) (w 0x2596006800b026d 0x104a4b3c1950459 0x1c324b4c24b049a 0x1c3615982cb058e)))) (q (q (q (w 0xc2e0ca83390615 0x14122e6c5cd05d1 0x1f4a4b5c4c7049a 0x12dc13447d38d4a) (w 0xdbe25b836e92db 0xde602a84e106f1 0x2c270c1670561 0x1c448d496f800e)) (q (w 0x14d404088309237 0xba43fd8275126a 0x15240ad8187030a 0x107c1a0834c926b) (w 0x4dc00281fb00ee 0x24d4028820d0422 0x12ec367843702b6 0xfec05f41fb8d9e))) (q (q (w 0x20c28340a18142 0x7ec10a821b020e 0x56c21b85490142 0x14d42d940bf830a) (w 0x15240c3818504ea 0x24d61b6873e83f7 0x1b6c10a87650115 0x4dc02c804b03f6)) (q (w 0x56c05f80dd01ee 0x147427440bf886e 0xba43fd81e104ea 0x20c040850681ef) (w 0x14c09b80dd020e 0x7b407b86fd0436 0x2fc0c2815b0142 0x11c443484370a92))))))) (q (q (q (q (q (q (w 0x1d04309408182b6 0x1ac086808108de 0x1c440b4081807a 0x2fe1fd86ee8143) (w 0x20c08380dd03f5 0x152405f824b0a0e 0x20e238815b086e 0x118c3b287170a0d)) (q (w 0x24bc041846f0bf6 0x1ac040815b0fea 0x1cc42fd4081830a 0x22c02581368107) (w 0x141c109821d0ff6 0x11e417882390756 0x1c9207bc3150632 0x24bc18c84790472))) (q (q (w 0x21a4041846f01ee 0x3fc0ad808308de 0x20603580810572 0xbba07bc3050fb1) (w 0x1d7a07fc413119a 0x4dc00280dd015a 0x78620987f4815b 0x12ec44180ad07c2)) (q (w 0x1b3c2a484c7098a 0x782056c43711d6 0x2b416882d312ca 0x2b6238843711d6) (w 0x1f420f0c30311d1 0x11bc2fd81e105a2 0x2040ad80ad815a 0x1f04340408180d6)))) (q (q (q (w 0x6ca0f0c31f0cfa 0x10dc2d280b70b0e 0x1b3c07182b5038e 0x25142fd41fb859e) (w 0x1ae035815b0b0f 0x1f4625583d9083d 0x41c01781b30b4a 0x152415a81c7017e)) (q (w 0x10dc07186cf04da 0x56c035846f114a 0x1ae04082cf0df2 0x17da040c8ad0e19) (w 0x23bc3c945a5928a 0xccc17c88db0fb3 0x56c2d247f58b4a 0xb8c0ab45a580d6))) (q (q (w 0x117c23080d5075e 0xbe43c98159127a 0x44c2fc85ff0bde 0x56c171c07102ae) (w 0x16940358171007a 0x56c17c87d88bdf 0xf9a2d2c5a50bde 0x8aa2f7c157121e)) (q (w 0x17da16ec15705ba 0x234a050c66f0142 0xf4050846f00e2 0x56c2d2846f00d6) (w 0x17b422d858e80d7 0x1ac0ad846f0c2a 0x12ec2a5406b8b4a 0x163e16888aa8143))))) (q (q (q (q (w 0x17322d2c0f70a91 0xe5c40e45cd84ce 0x3dc0a581470a92 0x3de05a82d1060a) (w 0x240a1cbc1eb05d9 0x1409b45ff825a 0xfd437747fb8006 0x37c3d681090202)) (q (w 0x83404343f5805e 0x21fc00388b500ba 0x1bbe3e6802f0a66 0xc1c1768211028d) (w 0x220e18383968423 0x834400835d0121 0xc1c02e82ed029a 0x1bdc098802f000e))) (q (q (w 0x2cc46d862691d3 0x23a407f82111106 0x3da07fc6f70262 0x1bdc49f48ef8dee) (w 0x240c09f82ec9207 0xbc44818316827f 0x3fc0bf8401027e 0x3fe098807111de)) (q (w 0x84444180b302f5 0x4c407b863111d2 0x8e44a0413f8dee 0x4fc2d3817f0dee) (w 0x4c401e807101fe 0x2dc106883081ff 0x4fe183821105da 0x236c32a48e9830e)))) (q (q (q (w 0x18c2474c8e911df 0xb4c4748689027e 0x4c401e80ff0e02 0x4fe178831481ff) (w 0x3fe238806b01fd 0x22f403b80fb010d 0x1741088883041a 0x1bdc37788b5115a)) (q (w 0x131c2e340fb859e 0x89c11c8047117a 0xb3c48d826d05da 0xf5c22842278062) (w 0x13c1ae88011082 0x5e402b80870122 0x1f3417883170472 0x1bbc48d826d0df2))) (q (q (w 0x5fc16786f70262 0x246c07d82270062 0x4c43e6803d059e 0x3ee31f88f6809f) (w 0x3fa113c3ab1279 0x13e238806b009e 0x13c01e88db0665 0x4442ba815881ff)) (q (w 0xaf415d85630e82 0x17ec05681ff0106 0x19ec343862f0cba 0x13c01e807101fe) (w 0x3fe1468412815b 0x1602199c10d02ad 0xc402381cb0b8e 0xb3c37b81eb0016)))))) (q (q (q (q (q (w 0x854113850687af 0xf5c176830f0436 0x97c13686f902d6 0x1c41fa83331236) (w 0x13c01e806b059e 0x24a401e40ad815a 0x13c0568586844f 0xcc3218548809f)) (q (w 0x3aa056c779103a 0x161e08480890042 0x207419884c50a95 0x190e263854a8b8f) (w 0x161a377c8db0cc5 0x200440e803306ba 0x2dc418435d88ce 0xd740a68149042a))) (q (q (w 0x152a1aec05d08e2 0x207410a88010682 0x1dc37881470292 0xd7400280090166) (w 0x53203bc05d08e2 0x4fe15c805d027e 0x1dc09f84650b65 0x1de01e86ef08e2)) (q (w 0x4fe0a685790291 0xc240a580b70b8d 0xd0609f805f015a 0xd0423384650b8d) (w 0xb4416988ee8683 0x1bbc11380770682 0x5c4238803d00d6 0x104c3ba4077809e)))) (q (q (q (w 0xb3c37b83530996 0x2dc1fb814a844f 0x152c2a482270662 0x1bdc056881d0612) (w 0x2dc0a44227859e 0x2d4080434188ca 0x37c299802f000e 0xd76209896e86a7)) (q (w 0xcc401988fb0211 0x1c416786f7103a 0x8544184465807a 0x1194233814d0997) (w 0xb3c37b83330682 0x119602e803d00e2 0x4ac270c16b09c1 0x119c09f4533825e))) (q (q (w 0xd4c299822700be 0x11c416786f708ca 0x1de027806b00ee 0x13c0b887f50079) (w 0x14d41c5413f80ee 0x10e42a585490736 0xb3c37b81851062 0x1dd4146880a86a7)) (q (w 0xf5426384bb1052 0x118c18b823906a6 0xb3c37b85f70606 0xb3c1fa803d05c6) (w 0x5c40358077027e 0x4342d3404f809e 0x1de01e807102ae 0xe940ca834f067d))))) (q (q (q (q (w 0x74c020822f0752 0x18fc176895d0b46 0xb5c1ff82f10606 0x11bc33e86330d22) (w 0xfc4ae413f821a 0xa6c14e8463123a 0x55c09f83150f26 0xb5c0ac80cd01a6)) (q (w 0x197c237867d00e2 0x4fe01e804f08de 0xb8e34d867f1255 0xb8c24a86ad031d) (w 0x1ccc27584b70aaa 0x57c00d85070a12 0x46c17681d3045e 0xbfc0ab810d023e))) (q (q (w 0x1e443c983ab05e2 0x116411d823902b2 0x11041d242e380e2 0xb8c09f433f88f2) (w 0x1de01e8077047a 0x9b41fd87d10365 0x42408281c7003e 0xacc37c86cf0a92)) (q (w 0x1dc07182cf056a 0x13c237806b086e 0xb7406985ee80ef 0xf41798071107e) (w 0x19f431986910cde 0x19bc01e81d708de 0x11bc33e86330d22 0x107a09fc46f0cbe)))) (q (q (q (w 0xc340e3801f1072 0x22942a482b50212 0x38c0ebc2cf0d9e 0x155209fc437027e) (w 0xf7c3e0830109e2 0x16f422a847707ca 0xeb41d785750dba 0x19ac3388659023e)) (q (w 0xdc40ab833f0c52 0x1dc09f8071107e 0xb7601e806b009e 0x47c15d857507cd) (w 0x18a433586710cb2 0xc5c18a837102ae 0x4fc16e8071107e 0xf4035804f00ee))) (q (q (w 0x38c21b81d6827f 0x13c035813f03af 0x1eb40b4404f80ee 0xf5203bc2e90db6) (w 0xb3c47e84bb06a6 0x17402f8226827f 0x15241af88a4844f 0x7ee21b82cf03f6)) (q (w 0xb7625d8819077d 0x2224269876b0a11 0x1f9c11484a7096e 0x12240ca8339094a) (w 0x1732171c61d0c36 0xb8c2bb88890496 0x113c27442e38c32 0x129c0e9847d05da)))))))) (q (q (q (q (q (q (q (w 0x186c0ca83390452 0x186a171c2e30056 0x1874242830b05ba 0x21b216ec61f0c26) (w 0x2cc053800d05a6 0xbac176827503da 0x17b207bc13101ee 0xb8c16e80f70dca)) (q (w 0xb76309860d0c32 0x183a171c2d307a9 0x13c305847105ba 0x15bc09142dd80d6) (w 0x1f0439f809d0ac2 0x48e1b684590dca 0xf5c2ce41dd83ba 0x8a40c682b501be))) (q (q (w 0x17b439782ed03a6 0x1dc136825f0dca 0xc3616786f90c26 0x1c3406f80db0b39) (w 0x22dc3df826d03ee 0x13c186860a867f 0x1bc116430d80d6 0x8aa1c5c22903ba)) (q (w 0xc34307439b8076 0x1cfa16ec04f05ba 0x64c0ee81230736 0x1844303836d0716) (w 0x1874306846f0c2a 0x128c0e985c08247 0x186a0c9c1950452 0x155427581930976)))) (q (q (q (w 0x1b3c2a484b70a5a 0x64e21b846f112a 0xac15081950c35 0x7b4174809f049e) (w 0xae416882d3109a 0x11120c9c60d0326 0x48a0eec4470a9e 0x2292091c60f0326)) (q (w 0x7ec2a48105017e 0x2fe0718437059e 0x182c16e860f0246 0x1d9a091c06b009e) (w 0x20c428485050872 0x1f9c252884d096e 0x186c24481950672 0x186a0c9c6190aee))) (q (q (w 0x187c242830b100a 0x187411c85390326 0x21320c9c6130c1a 0x12dc3f380d105c6) (w 0xce425384a508fa 0x1864015861b032a 0xac07b89468057 0x190a015c60d0c32)) (q (w 0x14dc2a440f785a6 0x13cc3cd41fb85a2 0x182c015847085bb 0x64c027861300d6) (w 0x183c11c804f0c16 0x1422015c04f0246 0x20d2171c2390eca 0xce4253430b832a))))) (q (q (q (q (w 0xb8e22c82e2861b 0xce41c5c7770a95 0x20c430d84390dda 0x1dc13688ad07e6) (w 0x184c16785390df2 0x22f21cdc2390c32 0x1dc4a987150faa 0xb3c40e86f90a92)) (q (w 0xe6c19f82dd08e2 0x1de11c860f0c32 0x171c2a483fb0209 0x48a19fc2cf103a) (w 0xae015804f00ee 0x74c26c84eb1229 0x8e439f810d05da 0x225430a861d06da))) (q (q (w 0x14b44b1407788de 0x13ac27a8555109a 0x654251847d0f3e 0x12dc25d84c70c36) (w 0xb7421a82e30737 0x186411c889500ee 0x2fc306846f0c2a 0x182c091802b0c1e)) (q (w 0x14e2015c06b009e 0xc1c182884d1112 0x213203bc6e50bda 0xc1440e80bf81ee) (w 0x1b942f682dd060e 0x17b203bc0770c32 0x1dc44486e5060a 0xc144264077809e)))) (q (q (q (w 0x3dc3ec8123860e 0xb7430c82f1103a 0x8e4027860b0326 0xac027860f00ee) (w 0x64e182863080ef 0x10dc3ec87230245 0x11bc30a89210a5a 0x1dc307804f05e2)) (q (w 0x1f6203bc02b009e 0xac21dfc2f1060e 0x151c21c81c306be 0x1bdc26380f707aa) (w 0xac1df8123059e 0x2022091c04f00ee 0x17b4187875d004e 0x1dc16783bf0246))) (q (q (w 0x13c307804f0056 0x12944b6840a8057 0x158c2ae80d90032 0x1b040ec82bd0576) (w 0x184430389670452 0xbe40ca82530c2e 0x2741de812480ef 0x120412a87130a32)) (q (w 0x157c2bd856d0c3e 0xaec30d861d0ac6 0x74c0ec81db057a 0x181c47286c100ee) (w 0x1de17c860d0c2e 0x2dc0a8880108e1 0x8e402e8831064e 0x54206cc6190d82)))))) (q (q (q (q (q (w 0x20c402e8453016e 0xae403b82390f26 0xb5c0b881ff01b2 0x36609c82f90c32) (w 0x183447281d500ed 0x12ec185861a80ef 0x1dc11c83d5096e 0x1de09c860d0c32)) (q (w 0x1dc16882d31099 0xb5c0b880d900ef 0x13c30582f90fb2 0x250a06cc02b00d6) (w 0x24dc27341238dee 0x156c29684eb0a92 0x1f2a092c6f70ab2 0x13ac2798557103a))) (q (q (w 0x89c0a641d58dee 0x114c0ea84e7089e 0x74c0ed861d024a 0x1f6416782d70b6a) (w 0x13c305802b05f2 0x14e4162412580d6 0xd4c42641d98c3a 0x25ac19f80ad01be)) (q (w 0x4fc0ec81d505ba 0xbe43ec81250472 0x36416786f708e2 0x13c305802b05ae) (w 0x12dc18540d980d6 0x86c40885050c36 0x5c417d8077042a 0x171a03bc60d05ae)))) (q (q (q (w 0x113c1b982270682 0x76c30e81d509ce 0x186416b85b503a6 0xac027806b0c16) (w 0xd4c1844125859e 0xb7419f80ad01be 0x49411c813f03b2 0x186403b82cf08e2)) (q (w 0xbc4035804f0c16 0x36401582d705f6 0x2b622c869680ef 0x36629089250a45) (w 0x143c127847d0a51 0x1f0449184db076a 0x49629681db06da 0x11bc0eb839b0c19))) (q (q (w 0x141c1d88619086a 0x13ac16b823905c6 0x2484092861d0ab6 0x11bc30a889505f2) (w 0x1b0415c86d8824b 0xbe4490852d024a 0x182c03b846f0c2a 0xae015806b009e)) (q (w 0x1142027c21b09c9 0xee42cc406b876a 0x49610688cc80ef 0x6543c4413f8396) (w 0x75e006835c83ab 0x23320ecc0710c1d 0x76e45587bb1092 0xac43d680db02cd))))) (q (q (q (q (w 0x1b6c09b42278566 0x1c743c1413785d6 0x2c003863484a7 0x1f72162c693001a) (w 0x242a103c2070426 0x179a171c86908de 0x116439a42fb884e 0xc2e09084448613)) (q (w 0x194117803f02ad 0x2c00388ae80cb 0xcfe430866e845f 0x17dc1a9c1150cdd) (w 0xd7e06d872a86bb 0x19b21cdc1f709c1 0x17ea1dcc5db084e 0xda1dec5cf084e))) (q (q (w 0xd86043808d06c2 0x32a0e7c1cf06c9 0x4b444140cb852e 0x94e261825286cb) (w 0x1f121dfc2c91139 0x124c2df43d78926 0x48e0bf812287e7 0x1ce2128c16304a1)) (q (w 0x61c41843f5830e 0xf5643383d487f7 0x23321fdc24b07f5 0xce430d44458426) (w 0xac40e1877488cb 0x340b3885888cf 0x5aa240c0070016 0x412c416b84d6)))) (q (q (q (w 0x9660f482328003 0x8c221dc1810875 0x234430a4493910e 0x9ac46144d3822e) (w 0x143e0f288cc89e3 0x1782294c073120d 0x9ac0b445338eaa 0x402135c2ed05d6)) (q (w 0x23e2080c0b302b6 0x9bc40a454f83ea 0xb8406086b48abf 0xb122b0c155062a) (w 0x66c118456d8486 0x1884135456f848e 0x15e60ad81048aef 0xd9a2bdc0af0f01))) (q (q (w 0x11a201ac4c9006a 0xcc3ef458788da 0x1cc0238341011a 0xd06124886f00ae) (w 0x143a03bc3c100ed 0x143e11a82370392 0x168e17c83030bed 0x14aa2d3c1f105dd)) (q (w 0x140a2d9c26f07a2 0xd322dac4990936 0x22ec175435b86b6 0x249a2dec2f10606) (w 0xb5437b40cb8196 0x20622dfc1890306 0x45c22345c18976 0x10843ac411786da))))))) (q (q (q (q (q (q (w 0xc9419384688b8f 0x16d62da84fa8b9b 0x16d41c7874f08d1 0x121c1ca85868b6b) (w 0xa0420845878fe2 0x11e41f283ad075e 0x21321f2c9210eaa 0x142428384c709ea)) (q (w 0xc5415c85d68bdf 0x93412582c48baf 0x172e1c785ca8c17 0x114c2ebc2f90bad) (w 0xe242be85ca8c33 0x14053875e8c43 0x19b626385808c87 0x11e2356c2cf1149))) (q (q (w 0x171c30c46b588a6 0xb7e12482de8c33 0x12643798419095d 0xcb427d46c1892e) (w 0x104a27dc3f108d2 0xbb4377c26703ca 0x5060a0814512a2 0x20fa0a2c5f10b25)) (q (w 0x1bbc1754593818e 0x6ac38c46ef85da 0x92c12688288de3 0x6b4073871e8e1b) (w 0x11a41c784fa8e2b 0x172a1f8c5b507e2 0x122423684690492 0xbfc1f344fb87e2)))) (q (q (q (w 0x18a44b3857507ca 0x55c08f866b0ce2 0x1c342e545b588a6 0x20fc2da86590f0a) (w 0xf4234860f03b2 0x11b430c850d0cea 0x76627d83f10912 0xf94214820b07ad)) (q (w 0xd5434f85e9050a 0x11dc23c81e10f82 0xed44b4852a83c3 0x141c244850d03c2) (w 0xcb43f384530056 0x11a41ca838f06f6 0xfc4244846d03b2 0x2a439041d989f6))) (q (q (w 0x172c263856c8153 0x7861ca838f0a06 0x55c06680d3119d 0x18540388065107e) (w 0x18cc33e8139032a 0xba4106850a80cb 0xb1419183070a82 0x1ca43a180a90cda)) (q (w 0x1934032865f04da 0x11a41c7839503c2 0x76433786950fce 0x18641f8848908da) (w 0x4a40b640a988d6 0x78612287e883b3 0x82e1a381ab0969 0x1afc094816905d1))))) (q (q (q (q (w 0x7620a2c5f1028a 0xd9400541d9825a 0xc8e0f88168841b 0x213a1b2c6c90bb5) (w 0xe3e18a823905e2 0xf5e1ca83890dbd 0xfc6196832f08d1 0x13ee1f683f711d9)) (q (w 0x172c273823911c1 0x1eca285c389072a 0x13ac1f98507057a 0xebc17f8301050a) (w 0x11e41f283ab075a 0x19c4335865908ee 0x215410843018c52 0x1c8c13881411156))) (q (q (w 0xfdc23688250a4a 0x11a421983ed07f2 0x5061f881f307ae 0x8e40ca87ab0bcd) (w 0x232a108c5cb0a16 0xfb41fb88250e46 0x8ac108895887cb 0x139c0e985cb0472)) (q (w 0xf9423483950712 0x139c4b588cc8423 0x103c25e8395104a 0xf410884430866) (w 0x173423581410056 0x13342c3830107e2 0x114c28686190152 0xddc2be89148423)))) (q (q (q (w 0xaac20f834d0006 0xfb41fb85490a4a 0x20a427a862108d2 0x1734229878f0cda) (w 0x131c45543018c32 0x1884281879509c6 0x10cc357840f072a 0x161c2e683010886)) (q (w 0xc0610883f10152 0x188427188c91151 0xf5c1c483950b96 0x1ffc278839a87db) (w 0x138c27384bd1192 0x13ec23483950712 0x84610880a90602 0x19bc1eb80650c99))) (q (q (w 0xf940a0802a80cb 0x1a5403284690866 0x1a4c054846b0b0e 0x84432f86190cde) (w 0x11a42c383ec80cb 0x1864337806509f6 0x1afa032c2110152 0xe3c18c40a986b2)) (q (w 0x846447861c8283 0xadc2e480e502d1 0x244425d85c281cb 0xe2601088be8603) (w 0xf21c7c50f0079 0x32c30643958466 0x28c05d40cb91ae 0x1c8a05dc3fd0a4e)))))) (q (q (q (w 0x45c307439b8a6a 0x17da08bc6150c3a 0x6d21ebc66f102e 0x18c41e40238046) (w 0x8c4100823287cb 0x55435888d88403 0xfc60f2863087db 0xfce214842b0b41)) (q (w 0x15221fbc29105a9 0x230a19dc2c90676 0x13141cc426184c2 0x11e21ccc54b0a92) (w 0x53a1fcc3ad08ae 0x30c2b34443843a 0x23dc020856688d3 0x22d2236c479074a))) (q (q (w 0x6ec41344bd8262 0x8ac04b803f0036 0x9f40ac8157045a 0x1dbc10b87328037) (w 0x8ae27a888a812f 0x6e18c801b062d 0x30c079809502a9 0x40c3578090812b)) (q (w 0x13c6004889884fb 0x255227dc2c70fa5 0xb1c159450b80e6 0x18c038838e8a1f) (w 0x149e40e80f6871f 0x15b600580071059 0x15f6121882f0f2d 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(10,123615616849935886723506194),(13,30225580676782081947459598),(14,62871522110316105037971596),(17,1035927981128999055),(19,134702725259445),(21,1425561),(26,65289816615538114453618857),(30,1425454),(33,247610677466957843638193053736),(35,792727553399939208),(39,1058470169930997930),(50,133605495619799),(53,990912328102002771),(59,19109680895795185690677187267669344262),(64,68915671624570731414888598),(65,117658213859384),(74,396347555614760979),(75,15503851693),(76,6494033124652764741768),(77,282270278373146871828672757766),(79,8929070911221921120426),(80,15503917240),(82,117660227911766),(84,73449143430113391803678854),(86,128657491050589),(93,40546383056589018126502645403584004248),(95,972876487102504990),(101,117659959230487),(104,15772483757),(108,9003105606937009897652),(114,64986515114354248252702858),(123,14496899225),(125,30226576909058900492615714),(127,1103507265045233832),(128,6789108968389319221384),(139,8634058113479888044062),(145,1507497),(146,1026919682966642856),(147,282277532887434866873424109578),(155,8043627195683594010770),(158,1115162498626862568999740453831568170053509146),(159,1049464069583937707),(160,102816082640952),(162,8965964399368870273158),(179,91819019944070),(180,94018043199622),(181,842273747645841542),(182,124804368777350),(184,14362820694),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194621209362531),(199,2089335797133173826439968242941962),(201,64684505060910222651138134),(203,1053969871657107627),(204,10847144907794660253702),(215,819750800968704134),(216,1035927981531660455),(217,1035923583082487942),(218,1035927981128999046),(222,13282119658814654971974),(231,128103306305670),(234,4243233079294842822703),(235,8412544060560386654376),(236,1022419930287661190),(237,8670951598329846628490),(238,284756435575738605669514952710),(239,91816201084998),(240,127005338452137),(241,90068884541281916531621932),(252,837765199746654346),(253,133605159772313),(254,1053944578930204810),(256,8597218666330316988586),(259,1094503917571096749),(261,1040455773166362759),(262,8412557569709195894923),(264,128657490796574),(274,3288653839),(275,828762948696744074),(277,129208119853229),(279,1026919682631073959),(296,2028404386284037923462673126735878),(297,127008761372841),(300,1058442681200779406),(301,11289920813158069854226),(302,13960085673),(304,968375087236817043),(306,846779546430816403),(308,15570763865),(309,6936818045460759527558),(313,837769598330101906),(314,1089971177462849682),(315,1089973376486105234),(318,4624936612328584705021965742735496),(319,96768768655375),(320,753717),(322,282282973643959492505714098242),(327,102816753819818),(342,127008022659223),(354,981883686357368922),(364,1099011915513610422),(366,15772262576),(367,15503794351),(369,10469744726),(381,1035911484024758359),(384,133056410615988),(388,50032745603103),(389,414381199000559647),(390,56631426211878),(401,842269349062525062),(404,16242114761),(409,10402127886),(410,5839069206),(413,118759538204838),(415,981886983817895994),(416,564566853059838394362036953227),(418,1053925882802675799),(421,1089954680358510679),(425,8043618117555973234715),(428,96768768655499),(429,128108541304966),(430,8043618171433854951451),(431,828762948898070675),(432,53198934889711962890010758),(434,6862873374452841963534),(437,30225064172451068622733346),(439,11812020305),(440,50031738871839),(444,15906463915),(450,123615100291544634567647238),(452,824254950485975175),(453,972878681494798406),(455,68915671633582328580923407),(456,130307833077932),(458,96768432914478),(459,846779545893945483),(460,1026939476457914552),(461,133605160034473),(475,15772287149),(476,963872585039945786),(478,963856092365529116),(479,127555631227030),(482,12470404365078758055954),(483,1103484725191131290),(484,12470512453668838203410),(487,1099011914909573335),(490,127555698294956),(491,8043618171433854951438),(496,134702725243034),(498,78621994311760),(499,14315123789751940145186),(502,837755298705039382),(504,64684431242410379890196566),(505,15052993573043099418649),(506,116562192629933),(507,1103483625746530456),(508,745549),(509,1736877),(512,47832447049742),(520,35365286459720864111280180),(521,1026919683100868776),(534,247614909629780805311978291224),(537,125358889951436),(538,1026940026482163865),(541,8929061902373466005673),(545,71636972226331059042861204),(546,1067478468093370536),(558,50033282244637),(562,126449676247070),(563,8486331036855090684078),(564,1012654900665982928595003195398),(565,14832844956),(566,2028439052534552579656995739648006),(570,133605831139541),(576,69823878815973622005727400),(577,127557308981417),(578,16242262243),(580,15705358563),(581,16242229475),(582,128104850071694),(584,1621352497279205414),(585,8633913992795529773222),(604,1675403390463148084),(606,68916852234211894783967389),(613,125358554194093),(615,1099011913835520147),(617,119857236893723),(624,828762946549137542),(632,96768768565387),(635,1058458625931321514),(637,73146838206245638688153714),(645,102816082665611),(647,824258249557745814),(653,1089990971155439762),(659,125358017159321),(660,129204428857483),(665,119856968695832),(668,15704916137),(670,842270998598623371),(679,1058470171944280203),(686,14351864145614343323654),(687,1094498968963309715),(688,824191721117311002),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(694,8412526041763293757582),(695,100617059385513),(696,5839020054),(697,127557845721241),(698,117570471175457090184601610),(699,6936818045462168944774),(700,7969822188495894134932),(701,116010826260627),(702,127555094290574),(704,127557845835945),(705,96768768688143),(709,127008089907353),(711,1022418831782772889),(713,30239724134425),(714,8634121164425769902251),(715,80273610948675),(716,2028448957264014187361744988487686),(717,14942313105852063088706),(718,80273610948638),(719,1035908187906162790),(720,15052993570294320398402),(721,12483526717),(722,7969835714140062326938),(723,842270998598467723),(724,3187027),(725,1044960471567237273),(727,1515580),(728,1089951383434608754),(729,1094498968694874259),(734,986391134677213214),(735,15369420952),(736,127008761389270),(739,1810649),(740,968374537145409671),(746,684627416971264024),(747,14496268347),(754,810742502202212376),(759,1058460273722392606),(760,846779546028187787),(761,68613440138143526198296711),(767,7896048723000072126550),(772,15369683096),(773,119858848473178),(785,122407096840658888262115334),(787,819735405792378934),(789,837749804301860922),(790,128658431410380),(792,963869287847886934),(794,981864992377716826),(797,123615875086320927760302090),(799,1842027227269890082),(801,69521204589670402100715667),(802,4026966041),(803,119311374540951),(807,3959857177),(808,14905419600110645796898),(809,102816485294234),(810,819754099772031030),(822,14497013929),(846,1035926881885814886),(848,824254950418882710),(854,118209782366361),(856,50031738740758),(857,8966176093294126874824),(858,1810512),(859,1026940026280878283),(860,1515697),(861,828762948495417479),(862,50031738740750),(863,1094477525801844870),(864,133606166798551),(865,1044961570743255174),(866,129757942767789),(867,1062978716085379211),(869,7674638253419138211976),(870,483384),(871,127557778735257),(872,963850593868234838),(873,1040432131049119914),(874,792729753295634571),(875,1040432131183337622),(876,134154848501913),(877,103366643826827),(878,14315123807345938333762),(880,1094504467595583658),(881,128107466768470),(882,393245),(883,29922832695026112912244742),(884,15570960559),(885,1053905541636317214),(886,1089999759597133854),(887,73450656103665879947215002),(888,127005405601927),(889,16309330130),(890,1035930179346415643),(891,1876152),(892,842274297670213779),(893,14564270256),(894,129206173802669),(895,128658431148204),(896,102816753819802),(897,133056477987028),(898,2028404384168011861222355525255174),(899,8633913992245169733770),(900,463901001343385614),(901,129207784136843),(903,129207784038539),(904,103915594293390),(905,517946946456313882),(906,8966158069546815512711),(907,117659825217622),(909,11745443982),(913,16376332457),(914,15839133777),(915,63229167108181),(918,6107578442),(920,458781),(921,15503851696),(923,58830449500202),(925,1044954424790089901),(926,134702725243050),(927,6107512858),(928,3154370586),(929,1099011914909311159),(930,1044953873088143527),(931,1094503917571219669),(932,16442556507),(933,824256049930616982),(934,396364600662482975),(935,133606166692053),(936,47832447049754),(937,65288783476248604570755208),(938,745560),(939,252231819058208793),(940,1810520),(941,56630755123222),(942,720925),(944,133605831123154),(945,9596821526),(946,1712220),(948,1026937276696076429),(950,1777755),(951,15839584464),(952,16442556508),(953,109413756493959),(954,8486331036855090659496),(957,3959832618),(958,56630755123282),(959,14160715850),(961,127008761381033),(962,133605830877365),(963,8597223194671170576526),(964,517972787999858726),(965,1044962122311319752),(966,16376455384),(967,133605159788725),(968,745552),(970,133604757135541),(971,96218878656654),(972,3959767066),(974,1777756),(975,1062978719844090060),(976,981904030141407378),(977,1712219),(978,1712216),(979,391843957598208031),(980,2028456387322249135360833805762570),(981,3691380761),(983,56630687907854),(984,1044962122311000233),(985,1450040),(986,12507189738243388162054),(987,9003051564291103056050),(988,15502901308),(989,1058470171877130378),(990,8117414157133615882380),(992,58830046847058),(993,8080516174183870578843),(995,127008761364680),(996,129208186962093),(998,842273747780214938),(999,655437),(1001,1089970077414260850),(1003,127008761372873),(1005,116004651491354),(1008,15839338672),(1009,6241755206),(1010,102158438020457321854566470),(1011,133605830910133),(1012,1040428282691272873),(1013,129207784661197),(1014,127008761258150),(1015,1777744),(1017,8929066404872709161106),(1019,483376),(1020,119311374590104),(1021,119857237680263),(1022,15503851695),(1024,1026942225773822109),(1025,655389),(1027,73146875099735434166681735),(1030,1515568),(1031,8929066404873044705419),(1033,15302557905),(1035,50029859676174),(1036,1044962122311344342),(1037,5839126553),(1038,125358889861273),(1039,103915862761628),(1040,828762948562706598),(1041,8966135548799832473746),(1042,133604757168309),(1045,1040432681274695830),(1049,517946396499173414),(1051,15503999142),(1053,129207784546474),(1054,56630687957006),(1055,3154370582),(1057,117653515919375),(1058,129207784284330),(1059,119860794843274),(1061,8412526042313250930856),(1062,98967590600734),(1064,846779546095444141),(1065,15772459226),(1067,102816283992218),(1069,101716571013289),(1070,842269349196808334),(1071,833266548525547670),(1073,58829979648070),(1074,58829979648014),(1075,1876144),(1076,14631010397),(1077,8486321992267675230262),(1079,11745443979),(1080,102816149790859),(1081,8670987648018593210506),(1082,1058470170803527855),(1083,127008962789590),(1084,96768768680071),(1085,96217066496030),(1086,98967926202398),(1087,101167351849095),(1088,129207784300717),(1090,130303873360038),(1092,12081045534),(1093,15839584432),(1094,977399328988913830),(1096,58830046847002),(1097,792729752824963094),(1098,14630494238),(1099,1094503917571219657),(1101,824254950284607626),(1103,1058449279075877039),(1104,981870491076845706),(1105,1058442681200779430),(1107,1058473471016042667),(1109,124806650757288),(1112,123615100178952994481725446),(1113,1012654900665982928595003260938),(1114,68915671624569631903293594),(1116,68915671629080378624761991),(1120,11745411214),(1122,133056477724852),(1123,517946396499173398),(1124,124806986391724),(1126,1026919682631098536),(1128,981870484633411611),(1129,981870484633411598),(1130,8486484121854260568154),(1134,40686628233247),(1135,391843957598109727),(1137,4026982425),(1139,968367938397724810),(1141,1876184),(1144,1824012830908153922),(1145,1115162497796095071634168033266692056919957538),(1146,8744598960837414461610),(1147,1837523629790265410),(1149,10133692430),(1151,6863017558368784269427),(1152,127008761045161),(1154,6936696433977169445003),(1156,1040432681274704047),(1158,828762948562706567),(1159,117570471193471488694116358),(1160,16376455352),(1161,963869288183488598),(1162,15839133788),(1163,129207314784426),(1164,1450043),(1167,16616688732437931716369072554770653190),(1174,8966176092743229816966),(1175,130304678666394),(1176,1062978718233125037),(1177,1049438780816457782),(1178,7181393946),(1180,10133692442),(1181,16376070236),(1188,12550791307),(1189,1825580289944514910987658006249487),(1190,117269494108169190139822114),(1191,11677196310),(1194,102816082665614),(1195,963870386016346143),(1197,806240550365814922),(1199,47831910178841),(1200,100617059377294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082117,get4 s2082117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161e16982d11199 0x16d627183870f3d 0x20822e1c24310a1 0x172e166819b8336) (w 0xd5e3c58357095d 0x173626087450fd9 0x152a027c1e9009d 0x8c22f4c2b50c8e)) (q (w 0x18c2280c5010952 0x8c43f484a90f92 0x23a2fbc1f31226 0x99230cc075005e) (w 0x242132c6d10bfe 0x1db434246218e2e 0x422314c1710262 0xbc0868939101a))) (q (q (w 0x1a14309876d0bfe 0x242323c1710262 0x2dc0a1864d9026 0x8e42ff802f0d12) (w 0x18a449c81028ce3 0x43430986470ce2 0x17fe0b885ff005e 0x17fa0c9c3070325)) (q (w 0x23ec081462982b6 0x1932323c0630c26 0x5e408480570392 0x2cc05b868901d6) (w 0x3ae0ad80310c8e 0x204c04883670ed1 0x9408481c9039a 0x191c05b80eb0042)))) (q (q (q (w 0x86018815b0d12 0x19ec31786870035 0x17c1d88090804b 0xc40ad8689103a) (w 0x9432540218042 0x18c0108239048a 0x1e9404740218c26 0xc40c0815b0e2e)) (q (w 0x1ad40a540258042 0x23c1d5831505e2 0x56c08582b90392 0x108401086290062) (w 0x1a244094091804a 0xd9a075c091016e 0x4240bc83310052 0x7240e5805700be))) (q (q (w 0x2cc075808f0112 0x942108091016e 0xc40ad86890042 0x52c2e387528043) (w 0x2d405281930e02 0x1a2417586ef04ea 0x294010819302b6 0x56c2ff802f000a)) (q (w 0xbb413283f0804b 0x56c2ff80250be2 0x9605280210326 0x51c05983970da1) (w 0x294010819300ba 0x992047c15b0bfe 0x18c405a814700ae 0x840c9815b0bfe))))) (q (q (q (q (w 0x184a047c08f014a 0x3043258091907e 0x204c0444025804a 0x2dc05a863100ba) (w 0x40a044c15b0d12 0x94044814b0b8e 0x840c9808f005e 0x2260ad85ff014a)) (q (w 0x114c03c879d0205 0x64c0ad814b028e 0x9404480a50042 0x11e41d58620804b) (w 0x134176408f805e 0x534229808f0da2 0x2cc05a863100ba 0x64c0448629004a))) (q (q (w 0x86052815b0042 0x20643c140258bbe 0x15141fb854a8113 0xafc01285fa811f) (w 0x197418b83190606 0x8cc0118230804b 0x2de4ab86128047 0x3ae25d88190f19)) (q (w 0x42e2a183290f8d 0x3ac08588190141 0x23d437f40eb8976 0x1eac2ef410b8a0a) (w 0x1cf427f854d103a 0x1a2441d84e5051e 0x12420e6c9130472 0x18fc28a85bb0532)))) (q (q (q (w 0x11fc18c8317057a 0x1a2c31786870d1a 0x9940f981cc84cb 0xda41d242758472) (w 0x142403184e90756 0x8c10082330a72 0xa7c0ac86128533 0x12dc2518515044a)) (q (w 0x1a3437f826508fe 0x9d414c81f303ca 0x1a2c052868f0cba 0xcdc2d0426581d6) (w 0x64427784ed0ad2 0x12dc25084a309ae 0x79434686ff08fe 0x29414c81d303e6))) (q (q (w 0x197433d862f0d0e 0x64629785310d16 0x11fc18b855109ad 0x1a2c0e981f30d1a) (w 0x135402184d684eb 0xc6418b82bd0aa2 0x9d40e6868d08fe 0x99429881910472)) (q (w 0x197434380eb0d16 0x88434780a505ae 0xa3c39e89108087 0x12140f9848b0bee) (w 0x1142021c0a50086 0x10f434283eb0262 0x72416986fb08b2 0x114c29689110f1a)))))) (q (q (q (q (q (w 0x18c4187855b0aae 0x121427584dd09ea 0x222a075c2f10916 0x3ae24580eb0e2e) (w 0x1c5c44584df013d 0x29407584850916 0x64611c802481d7 0x1fbc3c641cd8a12)) (q (w 0x14241ea83ab0522 0x61425d80250472 0xc52075c48b01d6 0xafc1f982658c7e) (w 0x118c2fd80210bbe 0x19ec317868708c2 0x94325823d0cba 0x10c1d5847b08f2))) (q (q (w 0x177c017802c84eb 0xa8415382bf0182 0x1b9c04982570da2 0x1a4037823d0476) (w 0x9e411484a300c6 0x65438483490362 0x1b8c25d84c50c62 0x1a3c32e84b7098e)) (q (w 0x734016c0430c96 0x2940e981f703da 0x11ac1fe406984ea 0x8440e80b90a76) (w 0x13140e786310662 0x1241ed808b098e 0xc004870f06ea 0x9411c8509005a)))) (q (q (q (w 0x13a442282750d12 0xb607580691076 0x156c28883110541 0xe942cd83810aaa) (w 0xcdc01282230ca2 0x9e425284a307ba 0x131431881950662 0x1a1c25b84c70dc6)) (q (w 0x1a2432e867b0c5e 0x734021864b0d1e 0x20ec4228275005a 0x139427584e906d2) (w 0x1b8a012c0eb00d2 0x1a3c32e84b703aa 0x1a340e680430c96 0x1362012c275004a))) (q (q (w 0x64c041402d86da 0x1524210875c8087 0x17ec02182b900d3 0x10e05284c70326) (w 0x1c22037c2490045 0x65425184d11086 0x12dc32e85570dc6 0x20e021852d05e2)) (q (w 0x85437e838707e9 0x131429a86310662 0x94344868d098e 0x20e04180430526) (w 0x8040f284c70c61 0x294041803d1226 0x1b8c24f80430526 0x20e23e84a28087))))) (q (q (q (q (w 0xe4c10f40b985b2 0xcc40f684f507ea 0x1a2429b85350c62 0x12dc05280250172) (w 0x65426284c70086 0x53205cc6e30cba 0x2004030814f01f2 0x17ec19885df0262)) (q (w 0x1a41f587a1057e 0x9c415082b90a92 0x19742918521049e 0x18c426280430d12) (w 0x131c01280a50fce 0x131c1fd863080c3 0x12243f380610a6a 0x9432e81950172))) (q (q (w 0x18637184bb014a 0x227c31884890fcd 0x12ec030803d0b86 0x10c0528025098e) (w 0xba40f9848880c3 0x1a648982670fce 0x65438b80830fcd 0x12ec37180690c96)) (q (w 0x12dc05280250cba 0x2da021c0610086 0x1e742a540218042 0x17ec23187310572) (w 0x42a010c0430042 0x4a418740618b2a 0x60435f86d105de 0x1acc2948023033a)))) (q (q (q (w 0x13d444f85090766 0x1840f982310a0a 0x192c0c880250086 0x212a010c0a50042) (w 0x1682012c307060a 0x1c12021c423084a 0x70400982050506 0x3d418c809501e6)) (q (w 0xbe42ad401382b2 0x1a623f81bc80c3 0xe2a009c0130629 0xce423f875b0842) (w 0x25612a82e48107 0x102c20683df0791 0x155c1f484b8814b 0x55a05bc2f900c2))) (q (q (w 0xaec15e82f5123e 0x56418c831701a6 0xb8417985628173 0x2532075c1530aea) (w 0x3ac0aa82a3121e 0x19c03680eb84a2 0xc6405c82f5057a 0xafc3ab40b9862e)) (q (w 0x41c03d810481e7 0x8c4121841280f7 0x49207ac25f0ade 0x97c486838912c2) (w 0xaac37b816b10fe 0x186c041861c81f3 0x20e41f861f0c26 0x20fc2e884270eb5))))))) (q (q (q (q (q (q (w 0x186a083c0df0182 0x41c048410b907e 0xf407380c10216 0x1a3a048c16b01f2) (w 0x12ec25940f992be 0x5ac01482af0122 0xf0420b86128053 0x14b4298818f0a92)) (q (w 0x1bb428a85190946 0x187c30b8611108a 0x7ac07a803d03fe 0x131c245861b0826) (w 0x93c4628301096e 0xa401c82af04be 0x24613682ab0dee 0x22d207ac1f101e9))) (q (q (w 0x3040414107825a 0x8640434083807a 0x554031810d05da 0x38c01b815d02b2) (w 0x131c26280c10106 0x41c125848b108a 0x104c0f580910006 0x97c18088c5098e)) (q (w 0xaac37b80f504da 0xf62014c2af0052 0xde28d854907de 0xd8200ec15d0039) (w 0x6ca02cc00300b2 0x2312041c2b50602 0x20a048c2cd098e 0xa400180910b5e)))) (q (q (q (w 0xbb4178826d04be 0x219a025c04d0096 0x57402c40f58f66 0x834209804b0496) (w 0x20c16782b901ea 0x9b401480030122 0x1822025c94904be 0x19202cc6f7059e)) (q (w 0xa24287406588de 0x1b5c29e88a08107 0x3d6120803c8123 0x1d3c488843905a9) (w 0x5fc0c283fb0a6a 0x1c44aa803c820f 0x1c04466410b80c6 0xa415a412d838a))) (q (q (w 0x5760d587ec8053 0xb34014c0290561 0x126c222418f8342 0x64e163835e8323) (w 0x190a0cec1830a4d 0xc9c01a40af815e 0x1de18f8076806b 0x23ca0d0c15b0681)) (q (w 0x1b1c3cb41b18622 0xd20e6c1e909ea 0x4bc0d040358766 0x1ccc0838390825f) (w 0x4d42d341a19116 0xec00b809a83ab 0x1d4446f87a705fa 0x9fa00bc3150802))))) (q (q (q (q (w 0x2d409241eb8472 0x56c0438151048a 0x17c21a8102810f 0xbac043814300bf) (w 0xf40ad802f05d2 0x3840ab806300e2 0x1c412c803c810f 0x214c00540e180c6)) (q (w 0x23441a9410383b6 0x76e0c680288287 0x7de23d88030779 0x183a10cc8d307ad) (w 0x234c08b422387ae 0x11bc08bc8690446 0x9463aa86148447 0x14d405d425988de))) (q (q (w 0xedc1fd84890796 0xeac3dc866d109a 0x964210878f08f2 0x17b4032845b0606) (w 0x238a05dc46f0c2a 0x17b405d860d0606 0x211c27340bb8ba2 0x7a40e682430a0e)) (q (w 0x4fc281425989ea 0x20ec27985b50a0e 0x1784063865e827f 0xf4038822284eb) (w 0x72c05442238176 0x107a054c19f0f62 0x15220e5c5210a7e 0xb540e5840f0a3e)))) (q (q (q (w 0x9b40748253095e 0x12ec047427f84e2 0x9b4129827f082a 0xac28586be811f) (w 0x2a404786c10826 0x53a047c08f0056 0x17d4086805d060e 0x197c085881702ae)) (q (w 0x9b4032846f0b26 0x174199814e8153 0x205c2e7410b860e 0x2a42f080710216) (w 0x9c423a80bd00ca 0x12d436081a50826 0x82c015803d068e 0x942054c46f011e))) (q (q (w 0x183415082a701de 0x12d40c680a90ba2 0x23c10583470056 0x23e237824f04da) (w 0x14ac20c84bb095d 0x22a047c08f0153 0x124370821709fa 0x126103870f03de)) (q (w 0x13f411186cb029d 0xac0328217043a 0x42e01582228117 0x53c028824b043d) (w 0x42c02d80650116 0x2f40e780490996 0x6b415484e108ea 0xac36081a30826)))))) (q (q (q (q (q (w 0xf4413984b50352 0x23c0548419095e 0x150420e82b48093 0x152a02dc4b1096a) (w 0x12ba045c4150956 0xaa404580bd8396 0x2a4290805b055e 0x13e4362405b8092)) (q (w 0x2f441b81af0956 0x94c3eb84130662 0x16c4118005014e 0x1b0404780a90092) (w 0x116413a404988ea 0x22e0f4802280b7 0x63c0b4408f8206 0xd0c01a40a78b66))) (q (q (w 0x40c23a83310866 0x214c09f879f09ea 0x164c2ea40a988de 0x14aa05ec6270b3a) (w 0x2f2085c3d104e2 0x7e4053810b0152 0x1e7c27a81030f76 0xac2378853027e)) (q (w 0x106401a40a7807a 0x10cc2c04035881e 0x40c23a83310992 0x214c09f879f09ea) (w 0xd419840a988de 0x1e7c27a810308ea 0xd62378853027e 0x152c20f81c90d85)))) (q (q (q (w 0x2a407480350866 0xc00483310992 0x12423a802b014e 0x4fc3cf84f50206) (w 0x97201ac46f10a6 0xd412384751026 0x4fc3cf84f50206 0x223201ac46f10a6)) (q (w 0x14e4166866d0386 0x29e0e1874a8093 0x104a024c0350091 0x11d443380a987f6) (w 0xae43d982b70092 0x1bcc05440bd856a 0x11d420d852b0092 0x79c11b40a9817a))) (q (q (w 0x1af431540bd8e0e 0x18c03986350b3a 0x23ac20786f281d3 0x4fc1fd822e827f) (w 0x12623a80a90092 0x5e2054c47507f5 0x91411a835900ea 0x104c295413f8056)) (q (w 0xdb439683b50de6 0xd409f800f058a 0x42e08580a908de 0xed403186f30ad9) (w 0x20fc3968159007a 0x21342f280c706da 0x4fe32a800f058a 0x4fc0a7c24d0a71))))) (q (q (q (q (w 0xd402480a90216 0x70c37f410b88de 0xeac316413f838e 0x8bc3c8832d0932) (w 0x11bc085813f058a 0x208a085c0a9006a 0x3c006836d0efe 0xb1406c849d029e)) (q (w 0x124054810b029e 0x22aa006c46f006a 0xeda007c00d0b86 0x152421984f7070e) (w 0xe341bb403585aa 0x11610e804509ce 0x9b445584970069 0x3428e800f0056))) (q (q (w 0x122416a8910806b 0x9b4007802b006a 0x1222007c00d0a3a 0x84c09280359116) (w 0x22ac24b800f03da 0x207c01a400f801a 0x22ac00783070436 0x1adc2834035801a)) (q (w 0xac16a8549085e 0xd424386fd011e 0x3c183881f0436 0x125c237851d04da) (w 0x72007c00d1156 0xc941a6841f086e 0x211c1bb88a107a2 0x1bf43fd805302da)))) (q (q (q (w 0xba40228307042a 0x215c23781ed090e 0x7600688ab001e 0xac01e87410175) (w 0x122408388aa806b 0xd2022c00d003a 0x11438a81d90122 0x3c2378857021a)) (q (w 0x3400e84891156 0x76243808e801f 0x196201ac275107d 0x5b2022c6bd06ca) (w 0x1743de814d09e2 0x90448a404982b6 0x1224378804910d2 0x10c439d40498482))) (q (q (w 0x3a41e880dd083e 0x22140d584ad0952 0x11bc03282410092 0x644119802b0912) (w 0xac12080650092 0x11bc00688ab001e 0x8c425485048093 0x904024820f0436)) (q (w 0xac00688ab0912 0x124120801c8093 0x34455846f0056 0x1ef403e85088093) (w 0x87410d80650432 0x8cc07488850952 0x1224378800f0322 0x344558241003a)))))))) (q (q (q (q (q (q (q (w 0xafc366405388de 0x183430785d1011f 0x12400780530123 0x5a403e87bc80a7) (w 0x14043c38359041e 0x1414283805d0952 0x90424486f1022e 0x74007806500a6)) (q (w 0x11bc00688ab0482 0x8d4254857c80a7 0x74244805300c6 0x3423788ab0482) (w 0x1c40228034803b 0x1160388044806b 0x7401e80350121 0x76024800f08de))) (q (q (w 0x1af43fb823901c1 0xeda01ac5e10bb6 0x382024c4790756 0x14e0ab807101ea) (w 0x16142c8825b03c5 0x3142ae856507ce 0x7fc11c80e102b2 0x193c08c811d099a)) (q (w 0x19bc02987f705f2 0x14e319867d0d22 0xd402984590091 0x122423782970a1a) (w 0x1262758724806b 0x1fdc03084790472 0xd4029c8950c1e 0x10bc3a7403588de)))) (q (q (q (w 0x256a01ac03507f6 0x2f4137824106b2 0xac24381a90dae 0x9bc356407d81c6) (w 0x22ac007801d006a 0x226c1184091801a 0x7a41378241039a 0xd4015807d0912)) (q (w 0x3c006801d1156 0x2440e6816c8153 0x122401580a90b92 0x3c00e803500fa) (w 0x21e2007c00d1156 0x137c100401d848a 0xe6a01ac5070a12 0x934007407d885e))) (q (q (w 0x24440985088123 0x1f4263800d092e 0xbc02f400d801e 0x194182814502a2) (w 0x3405a802b0312 0x924015400f82b6 0x341e884ce80bf 0x103c2d7854880fb)) (q (w 0x24600685370a4a 0x14dc04882871275 0x2462378869001a 0xbc42d18267026d) (w 0x14dc03e846f0122 0x1db42a4407d801a 0x2a6473807a8123 0x3414682870121))))) (q (q (q (q (w 0x1b6447185e08123 0x24432f866f05f2 0xa1c133828d08de 0x1f6c4124091801a) (w 0x14c18282eb021a 0x9d2029c615112a 0x55c1ce873f010e 0x16a043c15508f2)) (q (w 0x21c0aa80c1001e 0x43409486db02fa 0x244029830505d6 0x194006807d0312) (w 0x1b642f0400f88de 0x1b3447182b90a6e 0x3432f866f05f2 0xd202dc00f08de))) (q (q (w 0x1f0433b84870492 0x148c29283b50616 0xf201ac4790756 0x14dc01a802b008a) (w 0x244029805b08b2 0x3c237800d00fa 0x34207878e801f 0x340078795001e)) (q (w 0x3e1618318801b 0xd6271819109d1 0xb1c0c986bb09c1 0x199406b861a808b) (w 0x121c3c1803480a7 0x196123825c80b7 0x14a03ec4b703bd 0x21e20484070672)))) (q (q (q (w 0x11dc23d83af11ed 0xa0410485628123 0xc5c18a81bf0ab6 0x3661aa813c8177) (w 0xd72074c2470335 0x1c41ca40f591a2 0xafc2f0410780c6 0x2ac05181488217)) (q (w 0x123401e40ab84ee 0x45e0ac883f00c6 0x15b2094c38f02b1 0x1582041c7110106) (w 0x20209bc11305ee 0x143419440818d42 0xdf41c184d4827b 0x5164358666827f))) (q (q (w 0x16620a6c0230055 0xeec39b803f067a 0xea409f834f0786 0x21943e0847f1122) (w 0x225c198403f86da 0x1fc0a3413f8e8e 0x14403407f810a 0x7941218230800b)) (q (w 0x168c18a4085834e 0x1606f8004828f 0x37e11788ab106d 0x53e26384830a95) (w 0x5840b287370c79 0x15a431f864482a3 0x5a6327891e82c3 0x195c23780f90c3d)))))) (q (q (q (q (q (w 0x9ec15040f98bd6 0x16843548569032a 0x8e411d823d0e66 0x10a421583ab075a) (w 0x11dc23c87ab062a 0xafc35186830c82 0x1a6422c85eb0cae 0xa413b416d81f2)) (q (w 0x15240d980af051a 0xfca057c0a10eea 0xc5411e87550c7e 0x1a0c32082b90632) (w 0x8a20bcc6570d46 0xbd4101867903b6 0xebc2d0417d8cae 0xfcc23b847b08aa))) (q (q (w 0x5f418b419b87f2 0x5820bec6570476 0x1a0c351819b0c82 0x1a641fc817902fa) (w 0x17ac07c816d0cd2 0x3e11e800e81f3 0xac2f5865701f2 0x200c06c831481f3)) (q (w 0x1c6a06cc4630eba 0x92407c416180c6 0x5e616885aa82db 0x5f60bf81c70925) (w 0x1a620d2c7990cf1 0x19a20d6c46f126a 0x32406b85eb0102 0x55406081ad0d1e)))) (q (q (q (w 0x6940f981e50d56 0x20607c86a503a6 0x1f4a0d2c249113d 0x6b607c828f10b6) (w 0x20407c816102ad 0x10843ac81488103 0x304080807b00f2 0x2cc0ad8081021a)) (q (w 0x3e403a80730b62 0x8cc031815900f3 0x82405b407b81f2 0x1b448780eb0b8a) (w 0x190433c82db062e 0x20401d86a30d06 0xbac29c8024816f 0xaf412780b703e6))) (q (q (w 0x1a9415282a70576 0x3e411a818d021a 0x20403d876302b2 0xcc4008698816f) (w 0x15c02381210292 0x2d43e680450cf2 0x2dc33489610fa6 0x43407c86a50ec6)) (q (w 0x11e03d815b0102 0x1f4c14589050089 0x1a944b080830566 0x141a041c15b01f2) (w 0x12401640b789d6 0x19e40f986ab10ca 0x1a3c23786990d7a 0x1e4041866901ae))))) (q (q (q (q (w 0x74c02380c102a6 0x20408680f900f6 0x1f4c0db823e808f 0x188c33c858d0e02) (w 0x1a3c23786990d7a 0x1a0c32080d701a6 0x54c08680f90442 0x1a8427d40798102)) (q (w 0xc6410280790cd2 0xae407c80c1062a 0xb2c27d4079808e 0x1f4c0e2889280f7) (w 0x3e4023807905a2 0x4b406b8128808f 0x1ec0d687010cd2 0x44c33c810d0d4a))) (q (q (w 0x45434c846f0d1e 0x26c15340798102 0x74415d807b831a 0x56408b801700da) (w 0x16c437c866901ae 0x444341801d0062 0x11bc34780f910e2 0x44c33c81150d32)) (q (w 0x1ec11a40178102 0x35c0ac806300da 0x1f4c13c80450cd2 0x21c43478079002e) (w 0x44434c867908de 0x11c30281150226 0x5b404080f90d06 0x19e43e68604802f)))) (q (q (q (w 0x1f4c33487f70606 0x8e412283170f56 0x17ac040810d01f2 0xec0934031802e) (w 0xd2c064840902b2 0x1a64237868f05f2 0x17ac09d845908be 0x2dc14240478102)) (q (w 0x11dc1d58355075a 0x1a8c341804708f2 0x1042023c031002e 0x156c1aa84290706) (w 0x1a0c23c84770ab2 0xe7c20540798bd6 0x32403dc47b02b2 0x11bc347834b0107))) (q (q (w 0x17ac03c84590d32 0x11c13c801700f3 0x172c4718668808f 0xc400b85eb01f2) (w 0x19a2018c0470fa6 0xbac2bb824f01e6 0x193c03c409b81f2 0x7404d867905f2)) (q (w 0x17ac040810d01f2 0x5e02387d3002e 0x5e00b82f10061 0x48430280250cf1) (w 0xc607c86a5022a 0xce441e836f0949 0x19a40d486a9008f 0x1a64237868f01ae))))))) (q (q (q (q (q (q (w 0x8c40c681590062 0x1c4410a820f00c6 0x5c0bf808101f2 0x109447b80ba8063) (w 0x18ec487809105f2 0x1a0c320815301aa 0x11bc347811d0d46 0x214433c81210d32)) (q (w 0x20401880f9002e 0xe840c584da80f3 0x16dc2d680a50672 0x1b435581d3070a) (w 0x1e40ac80e1020e 0x1a3c08c86830c82 0x19e4090869908de 0xc407c801710a2))) (q (q (w 0x3e400b82410102 0x78425f88a6802f 0x12ec1ab40319202 0x5c30f4079812e) (w 0x20623483f2802f 0x80204dc4bb032d 0x5f428440b789fe 0x115422b86dc8193)) (q (w 0x3ae24e80fe81c3 0x15b2079c52b002d 0x228a07cc2450482 0xb2c07440ff8486) (w 0x44613180168203 0x5a089c267002d 0x149400b41278a6e 0x4b624380168253)))) (q (q (q (w 0x121209dc6bf002d 0xf3400b41498a1a 0x5b61e9801682c3 0x5a0bec26d002d) (w 0x9bc00b418b8a6a 0x6b6286848a832f 0x5a0d7c50d0e05 0x1e3c00b41b38f2a)) (q (w 0x70e16c8016837f 0x203a0e5c7e7002d 0xf3c00b41cf8a1a 0x7663a1801683a3) (w 0x5a0edc825002d 0x143421d41df8f0a 0x79e2af801683c7 0x5a04fc50d013d))) (q (q (w 0x143401b41a18342 0x7b628687f2806f 0x5a0f7c761002d 0x3400b405b80b6) (w 0x2ae28680aa801b 0x1209fc13f002d 0x143405740058a1a 0x7e64968016815f)) (q (w 0x2a00bc1fb002d 0x135a005c2450482 0x19620fdc02d11aa 0x79401142038d9a) (w 0x15c0b3420782fe 0x9244608619011a 0x236246856c80af 0x422104c49710ed))))) (q (q (q (q (w 0xa4406f402f805e 0x91c12180a10f1a 0x28416480de8213 0x82e21083ab012e) (w 0xb3416488c90901 0x170409e42098412 0x154c28b413d8f8e 0x4860908712841f)) (q (w 0x213406b8249129d 0x61c0e8863110ce 0x76433181830312 0x1620c1c497093a) (w 0xbc4189405988de 0x1804098823900fe 0x108407e82b90eba 0x16fc37b850310ce))) (q (q (w 0xcbc0c18059035e 0x140a02cc49b0932 0x1a4c24d84990f46 0x2464433405980b2) (w 0xcc402cc0590ce6 0x1e02c800680ff 0x207207ec0591001 0x164209418380b2)) (q (w 0x62602c884a830f 0x75a0e8c0591171 0x16409741d780b2 0x76602c820c825f) (w 0x9f2106c0590b0d 0x1642b6421580b2 0x87602c84bc842f 0x9210fc0590731)))) (q (q (q (w 0x164092402580b2 0x4fe02c813e824b 0x5e206fc05901bd 0x16407c417980b2) (w 0x2e02c800a81f3 0x422046c0590119 0x164105410980b2 0x2743da83c880b3)) (q (w 0xce43ad840d07be 0x5640aa803b00da 0x6c413285a08077 0x21ec2f9409d847a) (w 0x5b42ce844d0ca6 0x44c0e581db03aa 0x12dc37584a08227 0x26c37f861b08ca))) (q (q (w 0x26e0c2865303e6 0x17b42de80d90dc9 0x4343e1813105ce 0x181c23786130136) (w 0x26e08986110c2e 0x61416481d10051 0x5b614e83188227 0x6c618e831b11b9)) (q (w 0x160c1d441cb8c22 0xc7418d84db03a6 0xf20e8c2490642 0x227a0e8c1d10396) (w 0x23c3354025804a 0x1a041248031004a 0x11bc33d402583a2 0xc635e84010cfa)))))) (q (q (q (q (q (w 0x19f407e812b0295 0xb7c2cb83090166 0x8d40fa81ab02b6 0x9240188063020e) (w 0x1a0401285dd063a 0x694335402583a2 0x960e88681004a 0x7cc18281e10205)) (q (w 0x484335403184b2 0x10fc238800d0062 0x9417881d10d02 0xc606b8570804b) (w 0x9433e846f0cf6 0x11bc22e867c804b 0x942fc80310cf6 0x23743244025863e))) (q (q (w 0x9618e831b004a 0x1842018c1b10c91 0xeac3744025804a 0x12dc18e831b0746) (w 0x19fc190831b0942 0x129a090c025011f 0x19240ca831b0642 0x96012867f0242)) (q (w 0xc2090c4f51261 0x562018c611011e 0x2302047c31903d6 0xc7418d83a900c6) (w 0x1924012865b0352 0x55a012c0310396 0x22ca018c067023e 0x3e208fc0250186)))) (q (q (q (w 0x4ae03181070ca6 0x11c2003c18f000d 0x14ec03f414b801a 0x22e0bf808a831f) (w 0x32a044c12d0111 0x12ca0cac0c1056a 0x130c16681a30bd2 0x5b4330801a8347)) (q (w 0x20fc038822d02be 0x3c2b4401b804a 0x5b6012819b001f 0x22a003c113000d) (w 0xa6c3bd41138482 0x8c30781d30d9a 0x5fc06b887d040e 0x10c1bd807e834b))) (q (q (w 0xaec2a58569098a 0x93c15182b9057a 0x10341da80f303de 0x1224210861708ca) (w 0x7c04c41ab804a 0x2f437a81b502b6 0x18c086885d01f2 0x6ac0ac81550076)) (q (w 0x5c0158021034a 0x340ff817f0842 0xc3431c401f804a 0x50204cc15f02ca) (w 0xfea05ec20303ca 0xae407cc5490316 0x108404c801f017a 0x44c006802b0042))))) (q (q (q (q (w 0x2342b9401f8056 0x100401d80630d3a 0x9404c801701ae 0x2f407b8654817b) (w 0x340158021017e 0x7e210801f002e 0x28c2728443028d 0x5ec0f4804f0572)) (q (w 0x574075854b0276 0x62c03f80f30982 0xdcc224844b089e 0x4b402d81c30a9e) (w 0x16e17d868a809f 0x65c03f818b0251 0x69c0b387e1035a 0x9641b9844b0352))) (q (q (w 0x48444080ff0486 0x382051c4f5039a 0x11dc1d780310aea 0x73a05ec02508f6) (w 0x218a05fc8730e16 0x9423980e106a2 0xebc1ef86dc81ff 0x15d407f84790f82)) (q (w 0x1a9c05e83f90062 0xac34a81ad017e 0x14c010846f001a 0x1a6c31c86650c36) (w 0x71c014400d804a 0x1ea205ec2cd0b02 0xe7c23d40ff804a 0xcc07e41138816)))) (q (q (q (w 0x1740ad80ab042a 0xce43f184788067 0x15fc0218199075a 0x1b408985650ace) (w 0x20fc0aa8159023a 0x1592021c1bb004a 0x942b3405d804a 0x3f6012863a8157)) (q (w 0x1b72089c0250b35 0x942d04121804a 0x51e012855c8253 0xe1200ac0250029) (w 0x94458415d804a 0x66601288f08317 0x243a0d2c02511ed 0x944a541ab804a))) (q (q (w 0x6ee01283f28363 0x4a0e1c02508d9 0x9405c4013804a 0x71e012842c8173) (w 0xfa048c0250121 0x940cd403f804a 0x5a601281688337 0x362000c0250001)) (q (w 0x9407d40d9804a 0x38601280e081f7 0xea040c0250101 0x9404e403b804a) (w 0x27609c8142804b 0x1be40b3804b03a9 0xac16786bb0052 0x92407b80228273))))))))) (q (q (q (q (q (q (q (q (w 0x50e07583c68047 0xc5a0e5c8ab0069 0x11e206cc30301b2 0xeac04b41d1875a) (w 0x7863d5860c83ab 0x2842a480eb08cd 0xac2e881e10d72 0x11dc2108249049a)) (q (w 0x11bc44a824b0472 0x11fc369861a83c3 0xb601684d503a6 0x7d4072c28701c9) (w 0x7a636981a91212 0x14a403088730c1d 0x6b43c8872509d6 0x225430a814b03d2))) (q (q (w 0xfa030c1e108de 0x39201fc789044a 0x1b4c0d4890906b2 0x1bfc25b803f0c36) (w 0x18540a580610c3a 0x22540f086070c2e 0xb34074406188de 0x1e44024802c81cb)) (q (w 0x1854051861d0422 0xb4030884c805b 0x784237814b01ca 0x1261668122805b) (w 0x185c426827902d9 0x39c20f40618c0e 0x52c057821f0ee6 0xbfc0b640a388de)))) (q (q (q (w 0x10bc05182b9062a 0x1841fd83270656 0xac11d85d10092 0x185c30a802d007a) (w 0x183a016c46f0c0e 0xde4419861d10ea 0x80415c81b9007e 0x15241b5861b035a)) (q (w 0x14b429882050e66 0x13ac25b85550ab6 0xeac39284210a12 0x181c30b879108ee) (w 0x18540a5803d0c1a 0xb4237889503c2 0xeb42148024807f 0x1e4423b85d1075e))) (q (q (w 0x183401f82210056 0x181c30b8615005a 0x96406846f112a 0x1522016c3ab0e65) (w 0x1c9421084eb0ee2 0x1854012879108ee 0x96237889503c2 0x66a01fc7cd03b1)) (q (w 0x30c31286610156 0xc441f8593018a 0x1b408d80aa80c3 0x66c08f815902aa) (w 0x28e01886250cc2 0x42c32f40af857e 0x23a057c0ed015e 0x31c15280e7831a))))) (q (q (q (q (w 0x18603080a3007a 0x20fc15280e70079 0x2bc03082750cbe 0x2c4078406181da) (w 0x6ac0b4856b0382 0x19bc04e864f0232 0xbc410281a70aee 0xc6418a808f0852)) (q (w 0x43431986910026 0x24421581a48027 0x1a440d882f50176 0x18cc03380ab028e) (w 0x23e012806d08de 0x23c04e81f10255 0x7fc0eb826102ce 0x18cc348805d02ee))) (q (q (w 0xae40318961021a 0x1b400982c30582 0x69c0aa815900ce 0x94030883f007a) (w 0xfc337405d88de 0x43c08c81670bfa 0x4340d3805d0126 0x564031896102aa)) (q (w 0x94030883f007a 0x105c19d403f88de 0xa415a805d91fe 0x1b400982b9007e) (w 0x5640aa803d00ce 0x52c0128061107e 0x217c15a401388de 0xc5417c866e807f)))) (q (q (q (w 0x23e08682b90e02 0x5742a484210121 0xacc12f80eb0cde 0x1a440c08185011e) (w 0x30423780610c66 0x23e0128013018a 0xeb41d2837f08f1 0x141c4978006813b)) (q (w 0x8e4178826b0756 0xc6418a866f074a 0x3bc01c811d0082 0x31431986910102) (w 0x242003c153021a 0xb14497866f02ba 0x182c2838509098e 0x274003847b0756))) (q (q (w 0x1a440868153011e 0x31423780610c66 0x242003c0250026 0xeb43e740398d22) (w 0x19c08f80390102 0x4c062800702ae 0x11bc01286910c66 0x1b408d8146800f)) (q (w 0xc408f815902aa 0xb241db81028027 0x1e4439185490756 0x5940a885150a5a) (w 0x66c090801302c6 0x10ac214842107f2 0x1ac403680008027 0x8fa01cc03102b2)))))) (q (q (q (q (q (w 0x418c858906e2 0xe406280ef028e 0x18dc28a85130786 0x123c0b9816f02ea) (w 0xc414b8013092a 0x52c03080070eaa 0x37a000c02508de 0x25c15683bf014e)) (q (w 0x772003c7330976 0x45440b801380da 0x4e00981568073 0x6a4415802900b9) (w 0xac167846f0296 0x11643b280068053 0x423780290bc2 0xfec3e685e4800f))) (q (q (w 0xf742e7810d0bb6 0x53c01c80130bae 0xeac1d78421038e 0x178c22c87910eaa) (w 0x4e2f083f90ba6 0xd6c20f857b006d 0xb3c35d86cf086e 0x1c009802b01c6)) (q (w 0x94237814b07fe 0x11cc39340078002 0x141c29984eb038e 0xeac2f083f90bc6) (w 0x6c01e4013875e 0x4e00982390492 0x641a8814701c1 0x46c22083a3074a)))) (q (q (q (w 0x178400987908033 0x6601880188027 0x6e1f184610241 0xae40ad88e7005d) (w 0xa8c2fe81cf0646 0x95c087866f03da 0x6c0a381ab0126 0xac033806d02a6)) (q (w 0x9400080070026 0x43421083ff0296 0x104055401b88de 0xe9406980cd0252) (w 0xf8c00d8159013a 0x9423c847b0032 0x2e411282a68037 0x50c046402984aa))) (q (q (w 0x83436786d9091a 0xa4337885d0256 0xd441d3806302a6 0xac08680190036) (w 0x9400080070026 0x11e41ff846f0296 0x56c434401988f6 0x1b640468295020a)) (q (w 0x6e015846f0d9e 0x6c15c820d0281 0x1c009802b12aa 0xffc0a580250002) (w 0x11bc23d842108f2 0x95410787128037 0xffc1e2801b0cde 0x11e41f1846f0296))))) (q (q (q (q (w 0x55406680c108f6 0x16b4012815700c6 0x33403380ab0f22 0x640aa815701a6) (w 0x1e4432f4019804a 0x6623780070032 0x145415c852d0db1 0x57c0b286250542)) (q (w 0x6e237814b02c6 0x6c00c87910d21 0x9400080070026 0x661ff846f0296) (w 0x24cc16887490db1 0x13ac284846f0cbe 0x4c01582490a0e 0x11bc0a580250002))) (q (q (w 0x1c00c83ab07fe 0x41c35e86588037 0x614109821b013e 0x197c12485070036) (w 0x400380130056 0xffc237814b004a 0x15a00dc0190756 0x5641f6806302b6)) (q (w 0x4c01580c101ba 0xffc0128001000e 0x11bc0a580190756 0x74c04a833e8053) (w 0x8641ce8107088e 0x17c009402f81ea 0x52c0128001000e 0xba018c3ff08de)))) (q (q (q (w 0x1b6414a80290af2 0x10dc07b819105a2 0x4c0158733016e 0xffc0128001000e) (w 0xeac01885070a12 0x11bc00c814b0036 0x2fc05685548053 0xb4436c852d0052)) (q (w 0x2dc0e9819103f6 0x142439984eb035a 0xac07b80310a0e 0x4c21b80190756) (w 0x52c0128001000e 0x1a5a014c3ff08de 0x2dc05f81d303f6 0x1ff2017c4eb035a))) (q (q (w 0x142401780318756 0xbe1d582490a0e 0x55c04a81d3020d 0xd6405a80a8806f) (w 0x644109820d046a 0x3dc39980b7036a 0x134c0ad8619086e 0x1424017866f006e)) (q (w 0x6c01482490a0e 0x4c01580190756 0x52c1ff8001000e 0x492000c02508de) (w 0x1e11a82370392 0x6ba009c06d02b9 0x5200cc5450a76 0x1a00ac0cf0806))))))) (q (q (q (q (q (q (w 0xf40318269038a 0x1e41f8159022e 0x5aa00dc00108e1 0x1c042d240258096) (w 0x47400980fc8053 0xbe42eb8561034a 0x42ef85d30bc6 0xa9c08c80428027)) (q (w 0xbe12a8751118e 0x178c00985d90196 0x42ef85d10ba6 0xb2401385488027) (w 0x16e419c8068804f 0xedc089805b068a 0x11e41d583ad00b2 0x19b42f284230bc6))) (q (q (w 0x109400983b9004e 0xde21080010bbe 0x87441f81e50079 0x69423985cf002a) (w 0x19b42f2803708c6 0x17442e985e3004e 0x109400d80130772 0xde00084210bbe)) (q (w 0x7dc0c583ad0251 0x1c2f24039877a 0xf442e80390052 0x20fc086806300da) (w 0x176406587510802 0x108400983b9006e 0x109421185d30bc6 0x4e00085df0ba2)))) (q (q (q (w 0x3fc00a85a90149 0x11840d284730242 0x158408e81190bae 0x174c2f1842105f2) (w 0x10fc2ef84250846 0x4009801b0ba2 0x74409440158bb6 0x564036815d034a)) (q (w 0x176c00a80cb02aa 0x109421185d30bc6 0x5600085d10bbe 0x43409880d90779) (w 0xa60be800110ae 0x6fc01480bd0bc9 0x6c2e985e30842 0x1522014c0150026))) (q (q (w 0x76c093844d0e02 0x179416a80f8806f 0x540148421006e 0xdc003801b0026) (w 0x108400a80290196 0x4c000801b0ba2 0x5c40138020800f 0x4d40bd40138002)) (q (w 0x5601288570266 0x2140dd800f0079 0x5c423c8281075a 0x109c01086870c5e) (w 0x30c0e1400f83fe 0xf441f80710e82 0xb8c239821d03ca 0x184c00a8011001e))))) (q (q (q (q (w 0x4c05e86310036 0x840b8862f0d0e 0x421084270856 0xf842a44007800e) (w 0x46086800f8e02 0x1d52009c4650815 0x4942834015800e 0x4c410e87cd0322)) (q (w 0x11ec2fd83ab0092 0x5c400a86850eba 0x20c00380010042 0x4443db4015800e) (w 0x8240eb812703be 0xd8c03f40258002 0xb243fc854702c2 0x1a740df81270366))) (q (q (w 0x1fa013c001004a 0x130c04440298b9a 0x12ec06840378002 0x3cc014804e8073) (w 0xdcc225813f03de 0xa601b812d006a 0x11ec1d589190e65 0x52201ac0070c1e)) (q (w 0x4f43b7865309be 0x11ec2f683ab0262 0x1c00d80350eba 0x75423d40358002) (w 0x3ec4714037800e 0x1834065833508ee 0xdc42681b70346 0x181c30b8613000e)))) (q (q (q (w 0xd600a80350002 0x65401ec07d077d 0x1c000875b0182 0x11943ad80cb0592) (w 0x5400386130c36 0x6f2021c001006a 0x6642f785b90dd6 0x11ec1d583af1112)) (q (w 0x119430b800708ee 0x5402186130c36 0x206a01ac001006a 0x430980970756) (w 0x424f81a3004e 0x11ec11c802c804f 0x6c013860d0f56 0x9e01a8015000e))) (q (q (w 0xebc3f285a90241 0x11dc23d87e308be 0x10fc021c007005b 0x430984650c2e) (w 0x9c01a80150036 0x4e03d8012802b 0x1ec30b84650059 0x3041df80ca804f)) (q (w 0x1c25d807b0002 0x542e880010bbe 0x1e401c8148806b 0x400a81a30bca) (w 0x126065807a8073 0x42ef80070072 0xd601a80150ba2 0x19c0ab80410f5d)))))) (q (q (q (q (q (w 0x1f8c1d7877d00ee 0x1d6c23b847b01aa 0xd42f380398672 0x174c2f180070ba2) (w 0xd600a80010bbe 0xdc01240418296 0x12401a80010346 0x174400085df000e)) (q (w 0x178c0214007802a 0x400a85df0672 0x1c2f38035087e 0x1cca003c0150082) (w 0x425d810906ae 0x85a012c149002b 0x163a007c00f10ba 0x42405080150456))) (q (q (w 0x108401280070b16 0xc423d80070056 0x62200ac0070056 0x153c00380450202) (w 0x63a012c2491102 0xd60bc8549098a 0x1a6c3328053005d 0x83401a402f8132)) (q (w 0x6740c1814d0312 0x92401ac0070056 0xac44087eb004a 0x6b40008471000e) (w 0xb2c0f14025802a 0x4bc3014037800e 0x186c33a859f026e 0x1f419d4041800e)))) (q (q (q (w 0x10e00382cf0a96 0x4c060803d007d 0x10419c80430842 0x5c416781d70326) (w 0x1c0158037000a 0xde00a801b0002 0x180c11380b30065 0x10409b800901b6)) (q (w 0x6c002861b0cea 0xac1218185002a 0x1601b8007059e 0x129403184b70af9) (w 0x261218339008e 0xb3c47f818d000a 0x1c0158037030a 0x1a002c00102e2))) (q (q (w 0x14019c01b0272 0x186c0178674800b 0x2302017c0010042 0xac21080f7036a) (w 0xc0028015000e 0x114c0354003809a 0x1540018477010e 0x54002802100a2)) (q (w 0xac437801b0002 0x10840114003800e 0x1400a80070056 0x8e012800303fa) (w 0xeac03782470191 0xc0fe802308f6 0x5400280070056 0xf9411a4003804a))))) (q (q (q (q (w 0x840178009031a 0x53410985070756 0xac001817f0486 0x140008015000e) (w 0x1a7400887508007 0x4010861b0cca 0x434031800e8013 0x62007c15502b2)) (q (w 0x51432a84a1096e 0x84007840301ae 0x26a007c4210002 0x3c008c84d0492) (w 0xac21080f70012 0x260008471000e 0x198406b86250071 0xeac032801101ae))) (q (q (w 0x24009847b001a 0x9400a80070056 0x11c400180050042 0x90c10340098002) (w 0x14003802b0012 0x2442001c0150006 0xc00382d1024e 0x261678908800b)) (q (w 0x90400480030341 0x37c01480070056 0xc003802b000a 0x7e424940058036) (w 0x5fc0cf8245003a 0x1c01580030002 0x112c0794005800a 0xc45581870396)))) (q (q (q (w 0x60c0fa89168013 0xac00181bf008a 0x89a006c0070036 0xc0e6817b032e) (w 0x22007c0070d76 0xac006800f01ca 0x2600382cf0036 0x92404582dd0069)) (q (w 0x1400480070056 0x258436a82168013 0x102005c0730016 0x14004848903ce) (w 0xb3c35d801b0006 0xb2006c0070056 0x123c25b854b0842 0xad40c684a7094a))) (q (q (w 0x3419c803b0182 0x40b8843f0132 0x6c0018007059e 0x2c2ce400d800a) (w 0x12240f381df001a 0x6c00180050012 0x1c01582cf0d76 0x2e330802c8013)) (q (w 0x2c3a686170059 0x7c0438027080a 0x2e21f8003000e 0x6c000800902e2) (w 0x4ec42b4005800a 0x255412080750f86 0xac00181e50a16 0x162c06f801b000e)))))))) (q (w 0xc423d8421002e 0x1400180070056 0x84005801a8007 0x1401980010006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h16 h31 h32 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h120 h123 h124 h125 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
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
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082117 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1077 18),Z2172,Z3954⟩,⟨(R u72 Z396 72),(R u18 Z1303 18),Z2511,Z4093⟩,⟨Z612,(R u62 (R u32 Z1515 32) 62),(R u120 Z2904 120),Z612⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3517,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1129,Z2223,Z3981⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4144⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),Z634⟩,⟨Z951,(R u39 Z1971 39),Z3641,Z951⟩⟩,⟨⟨(R u1 Z212 1),(R u72 Z1211 72),Z2285,Z4011⟩,⟨Z512,(R u32 Z1406 32),(R u124 Z2681 124),Z512⟩,⟨Z701,Z1780,(R u124 Z3112 124),Z701⟩,⟨(R u18 Z982 18),Z2080,Z3816,(R u18 Z982 18)⟩⟩,⟨⟨Z293,Z1264,(R u62 (R u48 Z2343 48) 62),Z4042⟩,⟨Z547,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2736,Z547⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z3321,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1044,(R u34 Z2125 34),Z3930,Z1044⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1089 18),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3962 u79 79)⟩,⟨(R u72 Z401 72),(R u82 Z1319 82),(R Z2537 u97 97),Z4117⟩,⟨Z616,(R (R Z1548 u96 96) u126 126),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z616⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3545,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 Z2236 48),Z3985⟩,⟨(R u65 Z447 65),Z1369,Z2624,Z4155⟩,⟨Z650,(R u98 Z1737 98),(R Z2963 u125 125),Z650⟩,⟨Z961,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3697,Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u120 (R u72 Z1218 72) 120),(R u111 Z2304 111),Z4020⟩,⟨Z519,(R u124 Z1424 124),(R u120 Z2692 120),Z519⟩,⟨Z719,(R (R Z1793 u97 97) u103 103),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z719⟩,⟨(R u82 Z1007 82),Z2089,Z3854,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1271,(R (R Z2376 u112 112) u126 126),Z4047⟩,⟨(R Z559 u79 79),(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R Z559 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3328,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1053,(R u34 Z2134 34),Z3935,Z1053⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1108 82),Z2198,(R Z3967 u79 79)⟩,⟨(R u72 Z405 72),(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z4125⟩,⟨Z620,(R u32 Z1617 32),Z2921,Z620⟩,⟨Z926,(R u98 Z1943 98),Z3560,Z926⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z1177 u95 95) u119 119),Z2253,Z3996⟩,⟨(R Z484 u2 2),(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z484 u2 2)⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2972 62),Z654⟩,⟨Z965,(R u120 (R u72 Z2053 72) 120),Z3756,Z965⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R Z2327 u125 125),Z4027⟩,⟨Z528,(R u124 Z1436 124),Z2707,Z528⟩,⟨Z723,(R u34 Z1801 34),(R u62 Z3195 62),Z723⟩,⟨Z1021,Z2106,(R Z3919 u79 79),Z1021⟩⟩,⟨⟨(R u39 Z320 39),Z1280,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z4057⟩,⟨(R (R Z586 u16 16) u140 140),Z1500,(R Z2776 u56 56),(R (R Z586 u16 16) u140 140)⟩,⟨(R u18 Z894 18),Z1877,Z3449,(R u18 Z894 18)⟩,⟨Z1063,(R u98 Z2154 98),Z3942,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),(R u111 Z2207 111),(R Z3974 u79 79)⟩,⟨(R u1 Z421 1),Z1343,(R u98 (R u82 Z2583 82) 98),Z4130⟩,⟨Z630,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2938 u59 59) u61 61) u185 185),Z630⟩,⟨Z940,Z1955,Z3632,Z940⟩⟩,⟨⟨Z194,Z1182,(R u124 Z2265 124),Z4005⟩,⟨Z501,Z1394,(R (R Z2673 u56 56) u60 60),Z501⟩,⟨Z671,(R u39 Z1763 39),Z3001,Z671⟩,⟨(R u18 Z971 18),Z2067,Z3799,(R u18 Z971 18)⟩⟩,⟨⟨(R u72 Z276 72),Z1256,(R u62 (R u48 Z2332 48) 62),Z4034⟩,⟨Z532,Z1452,(R (R (R Z2724 u55 55) u61 61) u181 181),Z532⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u98 Z1827 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1037,(R Z2115 u97 97),Z3923,Z1037⟩⟩,⟨⟨(R u72 Z380 72),Z1288,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4062⟩,⟨Z604,(R u62 (R u32 Z1504 32) 62),(R u120 Z2795 120),Z604⟩,⟨(R u82 Z901 82),(R (R Z1901 u97 97) u103 103),Z3493,(R u82 Z901 82)⟩,⟨Z1070,(R u98 Z2161 98),Z3947,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1081 18),Z2179,Z3955⟩,⟨(R u72 Z397 72),(R u18 Z1305 18),Z2512,Z4097⟩,⟨Z613,(R u62 (R u32 Z1516 32) 62),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z613⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3521,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1132,(R u48 Z2224 48),Z3982⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4147⟩,⟨Z639,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z639⟩,⟨Z952,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3651,Z952⟩⟩,⟨⟨(R u1 Z213 1),(R u120 Z1212 120),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4012⟩,⟨Z513,(R u32 Z1411 32),(R u124 Z2682 124),Z513⟩,⟨Z702,Z1781,(R u124 Z3113 124),Z702⟩,⟨(R u82 Z997 82),Z2083,Z3823,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1265,(R u62 (R u48 Z2345 48) 62),Z4043⟩,⟨Z548,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2747 u119 119) u125 125),Z548⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z3323,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1046,(R u34 Z2128 34),Z3932,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1094 18),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3963 u79 79)⟩,⟨(R u72 Z402 72),(R u82 Z1322 82),(R Z2538 u97 97),Z4118⟩,⟨Z617,(R (R Z1549 u96 96) u126 126),(R (R u120 Z2911 120) u128 128),Z617⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3546,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u48 Z2241 48),Z3986⟩,⟨(R u65 Z449 65),Z1370,Z2630,Z4159⟩,⟨Z651,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z651⟩,⟨Z962,Z2011,Z3703,Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u120 (R u72 Z1224 72) 120),(R u111 Z2313 111),Z4023⟩,⟨Z522,Z1428,(R u124 Z2693 124),Z522⟩,⟨Z720,(R (R Z1794 u97 97) u103 103),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z720⟩,⟨(R u82 Z1009 82),Z2093,Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨Z317,Z1273,(R (R Z2378 u112 112) u126 126),Z4051⟩,⟨(R Z564 u79 79),(R (R Z1496 u95 95) u125 125),Z2753,(R Z564 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),Z3412,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1057,(R u98 Z2145 98),Z3937,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1109 82),Z2200,(R Z3970 u79 79)⟩,⟨Z406,(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z4126⟩,⟨Z621,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2933 u59 59) u61 61) u185 185),Z621⟩,⟨Z934,(R u98 Z1944 98),Z3561,Z934⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z1179 u95 95) u119 119),(R u124 Z2257 124),Z3997⟩,⟨Z486,(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z486⟩,⟨Z663,Z1746,(R Z2989 u60 60),Z663⟩,⟨Z966,(R u120 (R u72 Z2056 72) 120),Z3765,Z966⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2329,Z4028⟩,⟨Z529,(R u124 Z1440 124),Z2719,Z529⟩,⟨Z735,(R u34 Z1802 34),(R u62 Z3196 62),Z735⟩,⟨Z1023,Z2109,Z3920,Z1023⟩⟩,⟨⟨(R u72 Z329 72),Z1282,(R u48 Z2446 48),Z4058⟩,⟨(R (R Z588 u16 16) u140 140),(R u32 Z1501 32),(R u120 Z2782 120),(R (R Z588 u16 16) u140 140)⟩,⟨(R u18 Z896 18),Z1886,Z3488,(R u18 Z896 18)⟩,⟨Z1064,(R u98 Z2157 98),Z3943,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R u111 Z2209 111),(R Z3975 u79 79)⟩,⟨(R u1 Z423 1),Z1344,(R u98 (R u82 Z2586 82) 98),Z4141⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z2946,Z631⟩,⟨Z948,(R u39 Z1959 39),Z3633,Z948⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1184 32),(R u124 Z2269 124),Z4006⟩,⟨(R Z506 u66 66),(R u32 Z1395 32),(R u124 (R u120 Z2678 120) 124),(R Z506 u66 66)⟩,⟨Z681,(R u39 Z1764 39),(R u124 Z3007 124),Z681⟩,⟨(R u18 Z972 18),Z2070,Z3800,(R u18 Z972 18)⟩⟩,⟨⟨Z281,Z1259,(R u48 Z2333 48),Z4036⟩,⟨Z541,Z1453,(R (R (R Z2726 u55 55) u61 61) u181 181),Z541⟩,⟨(R u72 Z814 72),(R u98 Z1828 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u72 Z814 72)⟩,⟨Z1038,(R Z2116 u97 97),Z3924,Z1038⟩⟩,⟨⟨(R u72 Z384 72),(R u18 Z1293 18),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4081⟩,⟨Z606,(R u62 Z1510 62),(R Z2804 u126 126),Z606⟩,⟨(R u82 Z902 82),Z1905,Z3495,(R u82 Z902 82)⟩,⟨Z1072,(R u98 Z2163 98),Z3950,Z1072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2185,Z3958⟩,⟨(R u72 Z399 72),(R u18 Z1306 18),Z2513,Z4114⟩,⟨Z614,Z1532,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z614⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3524,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1135,(R u48 Z2228 48),Z3983⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4148⟩,⟨Z640,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z640⟩,⟨Z953,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3665,Z953⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1214 72),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4017⟩,⟨Z517,(R Z1418 u60 60),(R u124 (R u120 Z2690 120) 124),Z517⟩,⟨Z713,Z1782,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z713⟩,⟨(R u82 Z998 82),Z2086,Z3842,(R u82 Z998 82)⟩⟩,⟨⟨Z314,Z1267,Z2362,Z4044⟩,⟨Z554,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2748 u119 119) u125 125),Z554⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z3325,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1051,(R u34 Z2131 34),Z3933,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3964 u79 79)⟩,⟨(R u72 Z403 72),(R u82 Z1323 82),(R Z2539 u97 97),Z4119⟩,⟨Z618,(R (R Z1550 u96 96) u126 126),Z2912,Z618⟩,⟨Z917,(R u98 Z1938 98),Z3550,Z917⟩⟩,⟨⟨Z139,(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2247 u60 60),Z3991⟩,⟨(R u65 Z450 65),Z1375,Z2636,(R u65 Z450 65)⟩,⟨Z652,(R u98 Z1740 98),Z2965,Z652⟩,⟨Z963,(R u48 (R u39 Z2013 39) 48),Z3706,Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u120 (R u72 Z1227 72) 120),(R u111 Z2315 111),Z4024⟩,⟨Z524,(R u124 Z1429 124),Z2700,Z524⟩,⟨Z721,(R (R Z1795 u97 97) u103 103),(R (R u124 Z3123 124) u128 128),Z721⟩,⟨(R u82 Z1011 82),Z2096,Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z318 39),Z1274,(R (R Z2379 u112 112) u126 126),Z4054⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R u62 Z2761 62),Z565⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1866 39),Z3441,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1058,(R u98 Z2148 98),(R Z3940 u79 79),Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),(R u111 Z2201 111),(R Z3971 u79 79)⟩,⟨(R u1 Z411 1),(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z4127⟩,⟨Z622,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2934 u59 59) u61 61) u185 185),Z622⟩,⟨Z935,(R u98 Z1948 98),Z3587,Z935⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z1180 u95 95) u119 119),Z2258,Z3998⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z497⟩,⟨Z664,(R u39 Z1751 39),(R u124 Z2994 124),Z664⟩,⟨Z967,Z2064,Z3773,Z967⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u48 Z2330 48),Z4029⟩,⟨Z530,(R Z1441 u96 96),(R (R (R Z2721 u55 55) u61 61) u181 181),Z530⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u34 Z1810 34),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1025,(R Z2112 u97 97),Z3921,Z1025⟩⟩,⟨⟨(R u72 Z332 72),Z1285,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4059⟩,⟨(R (R Z590 u16 16) u140 140),(R u32 Z1502 32),(R u120 Z2783 120),(R (R Z590 u16 16) u140 140)⟩,⟨(R u18 Z898 18),Z1898,Z3489,(R u18 Z898 18)⟩,⟨Z1065,(R u98 Z2158 98),Z3944,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1121 82),(R u111 Z2214 111),(R Z3976 u79 79)⟩,⟨(R u1 Z424 1),Z1349,(R u98 (R u82 Z2587 82) 98),Z4142⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2947,Z632⟩,⟨Z949,(R u39 Z1962 39),Z3637,Z949⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1187 32),(R Z2271 u112 112),Z4007⟩,⟨(R Z509 u66 66),(R u32 Z1399 32),(R u120 Z2679 120),(R Z509 u66 66)⟩,⟨(R (R Z694 u16 16) u142 142),(R u39 Z1765 39),(R Z3016 u126 126),(R (R Z694 u16 16) u142 142)⟩,⟨(R u18 Z974 18),Z2076,Z3810,(R u18 Z974 18)⟩⟩,⟨⟨(R u72 Z287 72),Z1260,(R u62 Z2339 62),Z4039⟩,⟨Z542,Z1455,Z2732,Z542⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1836 98),Z3317,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1039,Z2117,Z3926,Z1039⟩⟩,⟨⟨(R u72 Z388 72),(R u18 Z1299 18),Z2488,Z4083⟩,⟨Z607,(R u32 Z1512 32),(R u120 Z2897 120),Z607⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3496,(R u82 Z903 82)⟩,⟨Z1074,Z2166,Z3951,Z1074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1088 18),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3961 u79 79)⟩,⟨(R u72 Z400 72),(R u82 Z1316 82),Z2525,Z4116⟩,⟨Z615,Z1534,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z615⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3525,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1150 u31 31) u151 151),(R u48 Z2230 48),Z3984⟩,⟨(R u65 Z446 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4153⟩,⟨Z643,(R u98 Z1736 98),(R Z2962 u123 123),Z643⟩,⟨Z960,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3670,Z960⟩⟩,⟨⟨(R u65 Z226 65),(R u120 Z1215 120),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4018⟩,⟨Z518,Z1423,(R u124 (R u120 Z2691 120) 124),Z518⟩,⟨Z718,Z1792,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z718⟩,⟨(R u82 Z1000 82),Z2088,Z3848,(R u82 Z1000 82)⟩⟩,⟨⟨(R u39 Z315 39),Z1268,Z2364,Z4045⟩,⟨Z558,Z1490,(R (R Z2750 u119 119) u125 125),Z558⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z3327,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1052,(R u34 Z2132 34),Z3934,Z1052⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1107 82),(R u111 Z2197 111),(R Z3965 u79 79)⟩,⟨(R u72 Z404 72),(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z4121⟩,⟨Z619,(R (R Z1552 u96 96) u126 126),Z2920,Z619⟩,⟨Z924,(R u98 Z1942 98),Z3559,Z924⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u124 Z2252 124),Z3995⟩,⟨(R u65 Z452 65),Z1381,(R (R Z2641 u119 119) u123 123),(R u65 Z452 65)⟩,⟨Z653,(R u98 Z1742 98),(R u62 Z2971 62),Z653⟩,⟨Z964,(R u48 (R u39 Z2016 39) 48),Z3726,Z964⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R u111 Z2317 111),Z4026⟩,⟨Z525,(R u124 Z1430 124),Z2706,Z525⟩,⟨Z722,(R u34 Z1800 34),(R u62 Z3194 62),Z722⟩,⟨(R u82 Z1012 82),Z2102,Z3918,(R u82 Z1012 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1277,(R u127 (R u111 Z2420 111) 127),Z4055⟩,⟨Z575,(R (R Z1499 u95 95) u125 125),(R u62 Z2762 62),Z575⟩,⟨(R u18 Z893 18),(R u39 Z1867 39),Z3445,(R u18 Z893 18)⟩,⟨Z1059,(R u98 Z2151 98),Z3941,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R u111 Z2203 111),(R Z3973 u79 79)⟩,⟨(R u1 Z417 1),Z1341,(R u98 (R u82 Z2577 82) 98),Z4128⟩,⟨Z628,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2935 u59 59) u61 61) u185 185),Z628⟩,⟨Z936,(R u98 Z1949 98),Z3613,Z936⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1181 u95 95) u119 119),(R u124 Z2259 124),Z4001⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),Z2647,Z498⟩,⟨(R Z666 u79 79),(R u39 Z1752 39),(R u124 Z2995 124),(R Z666 u79 79)⟩,⟨Z970,Z2065,Z3774,Z970⟩⟩,⟨⟨(R u72 Z275 72),Z1251,(R u48 Z2331 48),Z4031⟩,⟨Z531,Z1447,(R (R (R Z2722 u55 55) u61 61) u181 181),Z531⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u98 Z1826 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1032,(R Z2114 u97 97),Z3922,Z1032⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1286,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4060⟩,⟨Z596,(R u32 Z1503 32),Z2789,Z596⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u97 97) u103 103),Z3491,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1069,(R u98 Z2160 98),Z3945,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,(R Z2220 u123 123),(R Z3978 u79 79)⟩,⟨(R u1 Z426 1),Z1355,Z2594,Z4143⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z2948,Z633⟩,⟨Z950,(R u39 Z1965 39),Z3639,Z950⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1205 u8 8) u56 56),Z2276,Z4008⟩,⟨(R Z510 u66 66),(R u32 Z1400 32),(R u120 Z2680 120),(R Z510 u66 66)⟩,⟨(R (R Z695 u16 16) u142 142),Z1770,(R u124 Z3111 124),(R (R Z695 u16 16) u142 142)⟩,⟨(R u18 Z981 18),Z2077,Z3813,(R u18 Z981 18)⟩⟩,⟨⟨(R u72 Z288 72),Z1262,(R u62 (R u48 Z2341 48) 62),Z4040⟩,⟨Z546,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2733,Z546⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z3318,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1043,(R u34 Z2119 34),Z3929,Z1043⟩⟩,⟨⟨(R u72 Z395 72),(R u18 Z1302 18),Z2499,Z4091⟩,⟨Z608,(R u62 (R u32 Z1513 32) 62),(R u120 Z2898 120),Z608⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3505,(R u82 Z906 82)⟩,⟨Z1076,Z2170,Z3953,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
