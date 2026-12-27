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
private def s2560127 : Store4 := (node (node (node (node (node (lf 90119) (lf 15637881001) (lf 14832771277) (lf 7785513020)) (node (lf 25840603750407) (lf 11879702701) (lf 48384350765126) (lf 3318163)) (node (lf 963870385950048390) (lf 3825655861) (lf 121510733455517) (lf 12482723875)) (node (lf 10805813401) (lf 1745097) (lf 130307900137643) (lf 15369715802))) (node (node (lf 9597689991) (lf 129205167038635) (lf 1712333) (lf 3162391)) (node (lf 936845490254889096) (lf 102816619602099) (lf 5973401685) (lf 10200793112)) (node (lf 17044376608787) (lf 101717040857240) (lf 106994141352965631956762658) (lf 16241680498)) (node (lf 1417379) (lf 127008023044231) (lf 15906709681) (lf 133056611369066))) (node (node (lf 13490266249) (lf 7315365933) (lf 133605361361107) (lf 3162411)) (node (lf 14161240211) (lf 4094107701) (lf 1794139) (lf 10469269532)) (node (lf 120407060603019) (lf 103366643826842) (lf 57731273482279) (lf 117659958689846)) (node (lf 56628540137479) (lf 15638077641) (lf 134706483716307) (lf 56628540137479))) (node (node (lf 13624369291) (lf 26391433527334) (lf 5973385237) (lf 3227973)) (node (lf 47832447000599) (lf 31339772698647) (lf 999920078253801626) (lf 11677319198)) (node (lf 103914386186381) (lf 103916399599773) (lf 13282128667113555558440) (lf 12483231802)) (node (lf 8486322021408760414342) (lf 129207314768011) (lf 112434528969722038816768052) (lf 8486322021408760414342)))) (node (node (node (lf 1335431) (lf 32438747504683) (lf 8707854109071898132620) (lf 2097374)) (node (lf 11745222795) (lf 1450157) (lf 122610110882003) (lf 3178857)) (node (lf 101715094462613) (lf 8120639543) (lf 121510666272924) (lf 14362632278)) (node (lf 352291) (lf 1876181) (lf 129758144315562) (lf 14630715482))) (node (node (lf 10134610055) (lf 129204361715851) (lf 63227757764691) (lf 3326235)) (node (lf 3422740499) (lf 133603213615283) (lf 66526426882073) (lf 100065759117336)) (node (lf 50031738724379) (lf 33539064487963) (lf 1089997568963535010) (lf 102266258800686)) (node (lf 1876137) (lf 5436416071) (lf 140753327947984) (lf 1876137))) (node (node (lf 1812062219) (lf 11611234445) (lf 133605092909203) (lf 3178801)) (node (lf 10182981059645284720658) (lf 12416622771) (lf 50583642390554) (lf 102265050841116)) (node (lf 837755303000948874) (lf 1548349) (lf 57181517430822) (lf 126456051843126)) (node (lf 100617059377319) (lf 15638012041) (lf 134156727763122) (lf 100617059377319))) (node (node (lf 10537246859) (lf 97318524477583) (lf 14832804051) (lf 3162439)) (node (lf 47830836371463) (lf 30790016876566) (lf 6241869909) (lf 14362001438)) (node (lf 121508719730829) (lf 4026990640) (lf 15638012073) (lf 15435874371)) (node (lf 2751782921) (lf 1679437) (lf 66528306077753) (lf 2751782921)))) (node (node (node (lf 89070240874630) (lf 58827026554891) (lf 5033746447) (lf 3227907)) (node (lf 10805698697) (lf 63225610018867) (lf 118211661586583) (lf 3244397)) (node (lf 119309428007061) (lf 8120639541) (lf 6241853521) (lf 1876003)) (node (lf 1400995) (lf 56630687899719) (lf 7315742765) (lf 15705350250))) (node (node (lf 13355901063) (lf 8633913990596238000266) (lf 63227757748243) (lf 3260709)) (node (lf 5570453523) (lf 133602945163411) (lf 5973286937) (lf 119856968712216)) (node (lf 50029859659787) (lf 32989308665882) (lf 860261) (lf 11677769774)) (node (lf 1026919682631073954) (lf 7047094345) (lf 140753059315888) (lf 1026919682631073954))) (node (node (lf 5033385995) (lf 15906349229) (lf 1089990970819895442) (lf 3162419)) (node (lf 117110136316053) (lf 12685090997) (lf 122610379350171) (lf 10469810204)) (node (lf 981886983751221386) (lf 499771) (lf 127008828350631) (lf 12482797626)) (node (lf 127005875314855) (lf 7181279307) (lf 2007157) (lf 127005875314855))) (node (node (lf 11611119757) (lf 96768768688270) (lf 16443449557) (lf 3244363)) (node (lf 100615582834835) (lf 100617327796375) (lf 6241869909) (lf 15435874334)) (node (lf 8117414157133615939724) (lf 581699) (lf 59930565173291) (lf 119861129461846)) (node (lf 11879653543) (lf 7315529805) (lf 66528238960696) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 102816082665643) (lf 4966629390) (lf 3326211)) (node (lf 792721504878035080) (lf 63225610002451) (lf 972895731106496662) (lf 3252619)) (node (lf 7969822186296669536392) (lf 94300641405253634983526424) (lf 720976) (lf 15436374118)) (node (lf 827437) (lf 98531217821732469624815622) (lf 130307900154029) (lf 1876088))) (node (node (lf 13490004103) (lf 7315234859) (lf 102158438020455122562727954) (lf 3211559)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 119311441764505) (lf 128653061865496)) (node (lf 85232590957988797898440714) (lf 103916399583387) (lf 1908965) (lf 133052584837166)) (node (lf 56628540153895) (lf 14564270279) (lf 63779392733266) (lf 56628540153895))) (node (node (lf 10403045515) (lf 26941189349415) (lf 6241820755) (lf 3211577)) (node (lf 17044108140563) (lf 16443154581) (lf 122610245001371) (lf 133051376877596)) (node (lf 414364153013288972) (lf 499765) (lf 127008761233574) (lf 15369453626)) (node (lf 127005338427527) (lf 99740291233316286277107722) (lf 7852679253) (lf 127005338427527))) (node (node (lf 1171471) (lf 3288719405) (lf 1761367) (lf 3277139)) (node (lf 118209782161559) (lf 828762948696850582) (lf 6241820701) (lf 11677319203)) (node (lf 2080587798) (lf 696397) (lf 59380809154602) (lf 128657222615126)) (node (lf 12416589993) (lf 14027432139) (lf 7852630077) (lf 12416589993))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637749897) (lf 15906513101) (lf 7785381948)) (node (lf 2080497671) (lf 11879702697) (lf 48384350765078) (lf 3162467)) (node (lf 1253401) (lf 66524279136309) (lf 121510733389981) (lf 12483584058)) (node (lf 10805805208) (lf 1876169) (lf 129207851638955) (lf 126458467762266))) (node (node (lf 10134560903) (lf 129204227498123) (lf 1712329) (lf 3211543)) (node (lf 936845490254872712) (lf 100617462112403) (lf 5973401673) (lf 10200834072)) (node (lf 17044376608779) (lf 101717040758936) (lf 106994141370980030466244642) (lf 983075)) (node (lf 1482915) (lf 117661167575174) (lf 17248919729) (lf 15704457322))) (node (node (lf 110512261243017) (lf 7315234829) (lf 120410819158163) (lf 3244331)) (node (lf 14161436819) (lf 3825639445) (lf 51133398212635) (lf 10940022812)) (node (lf 120409073885339) (lf 103366643761306) (lf 56631493189671) (lf 119858981978166)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 133605898215603) (lf 88858040197222780681601030))) (node (node (lf 13624500363) (lf 26391433527310) (lf 7852499029) (lf 3260741)) (node (lf 30238650327059) (lf 30239992635415) (lf 990912328639266970) (lf 12214255646)) (node (lf 121506572230797) (lf 103916332548268) (lf 13282196222757233557544) (lf 14362001475)) (node (lf 1384489) (lf 119860459298954) (lf 134706483601589) (lf 1384489)))) (node (node (node (lf 1204363) (lf 58827026571307) (lf 5436432455) (lf 3162371)) (node (lf 11745222791) (lf 1450153) (lf 122610110881991) (lf 3211625)) (node (lf 101715631349911) (lf 66524279136297) (lf 121510263619740) (lf 14630469667)) (node (lf 417827) (lf 125358554317000) (lf 129207784521898) (lf 15435874405))) (node (node (lf 11208351879) (lf 129205167022219) (lf 63228026200147) (lf 3178789)) (node (lf 5570224147) (lf 133602810945683) (lf 8120901717) (lf 102264782405656)) (node (lf 32437673615379) (lf 33539064422427) (lf 1089999767986790562) (lf 11677491246)) (node (lf 1482925) (lf 5973286983) (lf 140753327947952) (lf 1482925))) (node (node (lf 2885804043) (lf 15906218155) (lf 133605361344659) (lf 3211569)) (node (lf 86321931657363) (lf 12685058227) (lf 50033282596890) (lf 10469531676)) (node (lf 981870491076804746) (lf 4094124085) (lf 56631426072614) (lf 128655075131446)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 96218610196615))) (node (node (lf 11610988683) (lf 96218744414351) (lf 16443416787) (lf 3211591)) (node (lf 47832447049751) (lf 30239925518358) (lf 6241869901) (lf 14630469662)) (node (lf 6936696433977169445004) (lf 491576) (lf 1049465172316979368) (lf 15704342595)) (node (lf 3825606697) (lf 5436448843) (lf 66528305946681) (lf 3825606697)))) (node (node (node (lf 1105927) (lf 90067113590792198824411146) (lf 5369315398) (lf 3260675)) (node (lf 14026924169) (lf 63225878454323) (lf 122609976533143) (lf 3309933)) (node (lf 6789122479188201341064) (lf 3825541145) (lf 6174736464) (lf 1335397)) (node (lf 1466531) (lf 6912925767) (lf 13429720636300764741676) (lf 16241279077))) (node (node (lf 13356032135) (lf 1417261) (lf 63228026183699) (lf 3309861)) (node (lf 10403094675) (lf 133603213598867) (lf 8120901657) (lf 10201374744)) (node (lf 50031738740763) (lf 32989308600346) (lf 893029) (lf 15369355310)) (node (lf 1368103) (lf 7047159881) (lf 1990771) (lf 1368103))) (node (node (lf 10403029131) (lf 15906218125) (lf 1089990970954113170) (lf 3277107)) (node (lf 954862087250813074) (lf 12416622741) (lf 121510733439179) (lf 15369207836)) (node (lf 1286173) (lf 4094124077) (lf 127558852821190) (lf 117660227125306)) (node (lf 127004935774343) (lf 7181393995) (lf 8121131123) (lf 127004935774343))) (node (node (lf 13758603405) (lf 96768768655502) (lf 14564368533) (lf 3293515)) (node (lf 118207768879251) (lf 828762948696850582) (lf 6241869901) (lf 15704342558)) (node (lf 8117414155484147122316) (lf 614467) (lf 58830516477995) (lf 14362124374)) (node (lf 12416524455) (lf 5436448781) (lf 66528238829624) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 96218878664843) (lf 1712209) (lf 3350935)) (node (lf 936836692953890952) (lf 92484965266054652776169490) (lf 999917878962077846) (lf 3187075)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 1859683) (lf 15704342563)) (node (lf 827445) (lf 127008023060679) (lf 15906480301) (lf 128658296356966))) (node (node (lf 92919001325703) (lf 4094042157) (lf 120410953392339) (lf 3260711)) (node (lf 12013723795) (lf 1482805) (lf 119311441666201) (lf 133051108442136)) (node (lf 102814874558611) (lf 102816351084699) (lf 1941733) (lf 11677925422)) (node (lf 30239724199943) (lf 15638012103) (lf 63779392733234) (lf 30239724199943))) (node (node (lf 11476787339) (lf 26941189349391) (lf 7852433491) (lf 3350935)) (node (lf 17044108140551) (lf 9002857885867424759956) (lf 120410684874907) (lf 10469965852)) (node (lf 414364153013239820) (lf 499757) (lf 1908841) (lf 126456320278586)) (node (lf 127005875298439) (lf 129207314784459) (lf 7852679221) (lf 127005875298439))) (node (node (lf 25840603750411) (lf 3288719401) (lf 48934106587159) (lf 3293523)) (node (lf 118209782145171) (lf 101167352037526) (lf 761933) (lf 11678277678)) (node (lf 2080587790) (lf 827477) (lf 58830449360938) (lf 133055269191766)) (node (lf 11879653513) (lf 14832738507) (lf 7852499005) (lf 11879653513))))) (node (node (node (node (lf 1138823) (lf 8560118009301034123400) (lf 15906611405) (lf 7248511036)) (node (lf 3154239495) (lf 11879702697) (lf 48384350666774) (lf 3309923)) (node (lf 48932092846103) (lf 3825655849) (lf 121510666338508) (lf 1335363)) (node (lf 1335331) (lf 1745101) (lf 129758144512202) (lf 128657491050586))) (node (node (lf 11208302727) (lf 102816082649227) (lf 1728595) (lf 3277079)) (node (lf 1204243) (lf 133602945179827) (lf 8120901719) (lf 10939990040)) (node (lf 32437673631771) (lf 101716906541208) (lf 133606435250403) (lf 1335416)) (node (lf 1417385) (lf 126457260597382) (lf 17248886961) (lf 16241328242))) (node (node (lf 900812294652502150) (lf 11879686315) (lf 133605361377491) (lf 3309867)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 50583642456138) (lf 95667980976156)) (node (lf 120409073868947) (lf 846779546229620890) (lf 57181517660230) (lf 12214640694)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 134156727894226) (lf 88859811084653856798556166))) (node (node (lf 7453250302387237781643) (lf 26391433494542) (lf 7852433429) (lf 3293509)) (node (lf 47830836371475) (lf 30790016974886) (lf 999919527894007962) (lf 12482723870)) (node (lf 121508719763613) (lf 103915929829532) (lf 15638257865) (lf 14630469699)) (node (lf 3288670247) (lf 128656552321162) (lf 134705476960436) (lf 3288670247)))) (node (node (node (lf 1335435) (lf 58827831877675) (lf 5436432399) (lf 3187075)) (node (lf 9597722761) (lf 1466419) (lf 122609976631495) (lf 3309929)) (node (lf 101715094446217) (lf 66524279136281) (lf 14967070935) (lf 14631067738)) (node (lf 811043) (lf 1630279) (lf 1941613) (lf 15436914790))) (node (node (lf 13355835527) (lf 6862972516324592599178) (lf 63228026216531) (lf 3195173)) (node (lf 3422773267) (lf 102816619585683) (lf 5973385241) (lf 10201096216)) (node (lf 50029859659795) (lf 32439015923739) (lf 1876069) (lf 117659421818926)) (node (lf 1876141) (lf 7047028807) (lf 129757943038128) (lf 1876141))) (node (node (lf 5033287691) (lf 12685025453) (lf 981902380739747986) (lf 3244337)) (node (lf 99516339658901) (lf 12148170901) (lf 122610379350227) (lf 117658213859356)) (node (lf 981886983818403986) (lf 4094124077) (lf 128108608643239) (lf 133053121708086)) (node (lf 127005338443943) (lf 1663051) (lf 1099011914909499570) (lf 127005338443943))) (node (node (lf 95118293049483) (lf 792729753094504590) (lf 14295916693) (lf 3342663)) (node (lf 84023517438318590189256710) (lf 101717107957927) (lf 761947) (lf 827422)) (node (lf 8117288054694580748428) (lf 491568) (lf 1925227) (lf 16241279043)) (node (lf 7046832169) (lf 6241755211) (lf 66527500640313) (lf 7046832169)))) (node (node (node (lf 1006706695) (lf 90068884478223274941366282) (lf 5369315342) (lf 3285391)) (node (lf 14027071631) (lf 32439284424723) (lf 999917878962176198) (lf 3285391)) (node (lf 7969714099905612644488) (lf 8120639529) (lf 753752) (lf 1876131)) (node (lf 1859747) (lf 5839052807) (lf 15906726093) (lf 16242221170))) (node (node (lf 1122313) (lf 3288703019) (lf 102157552558725185994768402) (lf 3326245)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 66526426767385) (lf 15369175064)) (node (lf 50031738707987) (lf 32438948806682) (lf 958565) (lf 126455514972206)) (node (lf 30239724216359) (lf 3837319128084159971336) (lf 64329148555347) (lf 30239724216359))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 1744981) (lf 3309875)) (node (lf 954862087519248530) (lf 16443187381) (lf 122610245066955) (lf 126454307012636)) (node (lf 51131384569883) (lf 4094124061) (lf 127558852821158) (lf 119859250413626)) (node (lf 100617059360903) (lf 6107521035) (lf 66528306159701) (lf 100617059360903))) (node (node (lf 112711552966797) (lf 96218677297294) (lf 16443482325) (lf 3342667)) (node (lf 100615582834823) (lf 101167352135846) (lf 6241869853) (lf 16241279006)) (node (lf 8117414157133615890572) (lf 680003) (lf 59380809351242) (lf 15369683030)) (node (lf 11342766217) (lf 7315628109) (lf 66527433523256) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 129204361732267) (lf 663629) (lf 3178765)) (node (lf 936845489046913160) (lf 92487031301390908245950482) (lf 999917328870719638) (lf 3219847)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 63229100089443) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 1067481769849749676) (lf 133056342933606))) (node (node (lf 11342651529) (lf 3288702989) (lf 133605092925651) (lf 3309863)) (node (lf 14161207443) (lf 3825639475) (lf 119311374647496) (lf 10201530392)) (node (lf 120407060603027) (lf 846779546229620890) (lf 2007269) (lf 102266795671606)) (node (lf 56628540203047) (lf 13490512009) (lf 63779392602162) (lf 56628540203047))) (node (node (lf 13624270987) (lf 26941189316623) (lf 6241853525) (lf 3178821)) (node (lf 30238650343447) (lf 1499191) (lf 999920078253867210) (lf 286750)) (node (lf 103914654638235) (lf 499741) (lf 66527500755017) (lf 128655343566906)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 8121131093) (lf 6715398561535624495238))) (node (node (lf 2080497675) (lf 1369121227842879528) (lf 48934106488855) (lf 3342675)) (node (lf 118209782145159) (lf 100617260679318) (lf 6241755165) (lf 12214255651)) (node (lf 2080555022) (lf 11953940565911115726914) (lf 130307900334283) (lf 14362280022)) (node (lf 15637815465) (lf 15906480331) (lf 7315628093) (lf 15637815465))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 14832738445) (lf 2105567)) (node (lf 3154370575) (lf 1450159) (lf 47834259308566) (lf 3342691)) (node (lf 396347555212083208) (lf 3825655833) (lf 121510666338460) (lf 14362001443)) (node (lf 319523) (lf 1876173) (lf 129758144512170) (lf 133055537627226))) (node (node (lf 13355786375) (lf 129205167055019) (lf 50033618231379) (lf 3244315)) (node (lf 1812127763) (lf 102816485367955) (lf 5973401625) (lf 95667712540696)) (node (lf 50029859676187) (lf 1531963) (lf 1053968771944571042) (lf 100067235512366)) (node (lf 1482921) (lf 1646665) (lf 15638077617) (lf 1482921))) (node (node (lf 1138699) (lf 12684992683) (lf 120410953375891) (lf 3326251)) (node (lf 46732801187861) (lf 7852236853) (lf 50583642456090) (lf 100066027552796)) (node (lf 120409073868939) (lf 102816283967642) (lf 57181517660198) (lf 15369420854)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 134156727894194) (lf 88859811120682653817520134))) (node (node (lf 1207006484530044938) (lf 25841342136334) (lf 14564368595) (lf 3342661)) (node (lf 30238650327047) (lf 30790016974870) (lf 1810525) (lf 548894)) (node (lf 121508719730837) (lf 4094107697) (lf 15638257833) (lf 1876035)) (node (lf 3825541159) (lf 128657491845258) (lf 66528306077785) (lf 3825541159)))) (node (node (node (lf 1335443) (lf 58827831894059) (lf 5436399631) (lf 3195139)) (node (lf 14026924173) (lf 32439284441139) (lf 122609976631447) (lf 3342697)) (node (lf 119307280490633) (lf 3825639449) (lf 14967062742) (lf 827427)) (node (lf 1368227) (lf 5839069255) (lf 7315742797) (lf 15704342629))) (node (node (lf 11208417415) (lf 8633859947400709554314) (lf 50033618214931) (lf 3227941)) (node (lf 5570256915) (lf 133603213631667) (lf 8120901705) (lf 117657945423896)) (node (lf 32437673615371) (lf 32989308665898) (lf 827491) (lf 119858445107246)) (node (lf 1876149) (lf 5973352521) (lf 140753327751344) (lf 1876149))) (node (node (lf 2885902347) (lf 15906250925) (lf 1089988771796639890) (lf 3309873)) (node (lf 117108525703317) (lf 16443154611) (lf 122610379350219) (lf 119857237147676)) (node (lf 981886983818403978) (lf 4094124061) (lf 128108608413863) (lf 12214796342)) (node (lf 100616656707719) (lf 6107537483) (lf 133605831098546) (lf 100616656707719))) (node (node (lf 112711552835723) (lf 96768768688294) (lf 14832836821) (lf 3162443)) (node (lf 84023517546404981246148614) (lf 101717107957911) (lf 6241869853) (lf 1875998)) (node (lf 8117414157133615939732) (lf 458800) (lf 59930565173323) (lf 983107)) (node (lf 7046897705) (lf 6241787981) (lf 66528238960728) (lf 7046897705)))) (node (node (node (lf 1543626759) (lf 90068884532266470469812234) (lf 5369282574) (lf 3293443)) (node (lf 11879587977) (lf 63225878470707) (lf 999917878962176150) (lf 3309941)) (node (lf 7969822190145161576596) (lf 8120639513) (lf 753744) (lf 15435874339)) (node (lf 827433) (lf 6912794631) (lf 15906726061) (lf 983141))) (node (node (lf 10268778631) (lf 4094009387) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 103972048106303450790821912) (lf 126454038577176)) (node (lf 85231410240267290920763402) (lf 103916399648939) (lf 1876195) (lf 128654538260526)) (node (lf 56628003282983) (lf 14027399367) (lf 64329148555315) (lf 56628003282983))) (node (node (lf 13624254603) (lf 1433647) (lf 5973385299) (lf 3326259)) (node (lf 1237015) (lf 16443220149) (lf 122610245066907) (lf 128653330300956)) (node (lf 414364153013288980) (lf 4094074909) (lf 127558852591782) (lf 12483076154)) (node (lf 127005875364007) (lf 58829979607051) (lf 66528306159669) (lf 127005875364007))) (node (node (lf 918828892453707914) (lf 1450033) (lf 16443416725) (lf 3162451)) (node (lf 118207768879239) (lf 101167352135830) (lf 761941) (lf 983070)) (node (lf 17044242358287) (lf 811075) (lf 59380809351210) (lf 126458199326806)) (node (lf 15637749927) (lf 7315496973) (lf 7852630109) (lf 15637749927)))) (node (node (node (lf 4764917767) (lf 102815948431499) (lf 663625) (lf 3277077)) (node (lf 936845490254889100) (lf 92487031319405306755432466) (lf 1777753) (lf 85772107743256)) (node (lf 1269787) (lf 101717040857256) (lf 106993846205060452603936802) (lf 16241279011)) (node (lf 1384611) (lf 127007083520135) (lf 15906709713) (lf 15436021862))) (node (node (lf 13490135177) (lf 7315267629) (lf 118211795902611) (lf 3326247)) (node (lf 12013756563) (lf 4094074931) (lf 119311240331416) (lf 10469228572)) (node (lf 102814874558603) (lf 103366643826858) (lf 1892455) (lf 12214362166)) (node (lf 56628003266567) (lf 14564335817) (lf 63228495937586) (lf 56628003266567))) (node (node (lf 11476885643) (lf 216198623455920142) (lf 7852466261) (lf 3195205)) (node (lf 47830836387863) (lf 31339772796951) (lf 999920078253867162) (lf 1335326)) (node (lf 86322065875085) (lf 103916399665309) (lf 66527500754985) (lf 133053390143546)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 8121131061) (lf 8486285992611741450374))) (node (node (lf 3154239499) (lf 11879702701) (lf 47834326425623) (lf 3211609)) (node (lf 819738705199775878) (lf 1515577) (lf 761885) (lf 12215148598)) (node (lf 17044175241230) (lf 1679561) (lf 130307900334251) (lf 14630559834)) (node (lf 12416524425) (lf 13758980237) (lf 7785513052) (lf 12416524425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ada3d3c3bf0715 0x4cc0bc47a98966 0x1ea63d4879e8f57 0xe2a3d6c5250aa5) (w 0xbfc17b47af8976 0x1ece1fc87a68f63 0x1ed607882b105ed 0xac42e7855105f9)) (q (w 0x1ee611382748f6f 0xd0a3ddc1bd04c1 0xabc17b47bd840e 0x3d40ea82fa8f7f) (w 0x1f0e07b849a8f83 0x98a3e2c13302f5 0x129428c47c7841e 0x1f2e0ec85568f93))) (q (q (w 0x1f360c982b30021 0x18ac328c69b0ca1 0xb923e7c19d053a 0x153c2b547d18612) (w 0xd441b447d38776 0x1f5e16a85e48fab 0x16223ecc3b70749 0x1f7613887db80ba)) (q (w 0xad23efc0dd02f9 0xd441b547e18592 0x1f960eb85548fc7 0x44a3f3c7090021) (w 0x50400847e9863a 0x1c0c3aa87eb827a 0x1c3638680108fdb 0x1fb40a1813b027e)))) (q (q (q (w 0x1c0e38180108fdb 0x18d41be861b0ccd 0x1ebe25c87ae8fdf 0x12523f8c1d704dd) (w 0x2c0a647f3888a 0x1c54008414d829e 0xcc238ac38b029f 0x1bfc00847f5851a)) (q (w 0x1d04184877c8dff 0x1fe60eb82fc8fef 0x1d3a3fdc4a50ded 0x18b23fec741094a) (w 0x19660ce86590d3a 0x18c414f86150ca5 0x1dd438481b08c2b 0x1ffe32e837c8e13))) (q (q (w 0x186e0ce861b0c69 0xb0e1be82c30cce 0x171a31ac05904e9 0x200e29b88018a7a) (w 0x20161a0805f067d 0xbf2403c447092d 0x9ba404c18f0326 0x89c2c4480b844e)) (q (w 0x203e05f8010901b 0x155a408c5250b0d 0x9d2409c1cd0ace 0xd741b6481583ae) (w 0x20661ae86c4902f 0xc663cb86590631 0x18d611286350685 0x4232cc6fb0021))))) (q (q (q (q (w 0x147437948099012 0x35240ec6f51037 0x14f42e2481f859a 0x10fc24b48218a6e) (w 0x63c0ef48238972 0x20960fb85b083bf 0x16bc2d583c10ad5 0x3c415682f6904f)) (q (w 0xefc1e285b09053 0x1cb4252873a877f 0x20b62b283ca9057 0x20be12382510b11) (w 0xd54418c20f0665 0xc8c0d383209067 0x15402d80988643 0x167629d859c8647))) (q (q (w 0x20d616482d10681 0x18ac41bc69b0c15 0x84441cc19d0006 0x156c2f8483b8416) (w 0x20fe25985f2907b 0xd02420c5d30ded 0x83c13348438692 0x211e1a48600908b)) (q (w 0x182e306860b0005 0x8c2306c5d30b79 0x11a42854849848a 0xc1c18486bc9097) (w 0x1d84107873a909b 0x21461848726909f 0x1a823dec3490f79 0x6f41334853861a)))) (q (q (q (w 0x20fe186883e90ab 0x14a242bc1bd0a95 0x162a294c1950a6e 0x162a42cc05f00c2) (w 0x18aa42dc05b00ba 0x21760ce86770d36 0x9c242fc14509bd 0xcc2430c247049a)) (q (w 0x1a6c33b4863852e 0x19ba432c65d0cef 0xeec102466f8d36 0x81c1a34867877a) (w 0x21ae22284e490d3 0x21b601780330939 0x15aa437c46f0715 0x21c62d485af03fa))) (q (q (w 0xc92439c28d05f9 0x12a42f94875834a 0x21e60f981de90ef 0x21f617e887b85ee) (w 0x1972352c6a50021 0x20de1be8003106e 0x21fe14782951071 0x42440c2d70bc9)) (q (w 0x146c2e3419f833e 0x221615782fc9107 0x672443c2af068d 0x14dc29347ef8fde) (w 0x6a4020838a8a4f 0x141c1c285088083 0x8840f981b08a0f 0xd1c17b82fd05a2)))))) (q (q (q (q (q (w 0x125a284c2af0682 0x1ebc3e14889888a 0x223623a85c49117 0x125a447c44109be) (w 0x672448c49d0772 0x3f400846158c2a 0x90c3f7489381f6 0xc4418a846507ee)) (q (w 0x55c0ac86030c0a 0x47c0bc424386d6 0x13941fd84de87ef 0x225606f817888cb) (w 0x14a244bc2af0b9d 0xa8c17b48998aa2 0x226e2e985f28547 0x131a44ec4ed0989))) (q (q (w 0xf5441b489f885a 0x49c12143d5879e 0xedc2ab424386ba 0x14942e248a18782) (w 0x137403083e49147 0xd741b548a589be 0x9c1de8044914f 0x22ae09984c89153)) (q (w 0x109e2178427106d 0x9dc456c55b0b61 0x22be18b836f0bea 0x22c61e981270991) (w 0x6c2459c3d30af5 0x7640e680110436 0x16ac2cd838a916b 0xb5c19f48b7877e)))) (q (q (q (w 0x4940bc48b9859e 0xe2c21d83e29177 0x22fe27684c8917b 0x171a460c08702f5) (w 0xb3c2f248c3855e 0x1134462c5c50b9e 0x231e29283a30702 0x178c464c5970361)) (q (w 0x232615288c89197 0x7dc1c588cb0b8e 0x15640fb81dd0aca 0x149439986fb0aa6) (w 0x233e27685fe919b 0x12342e288d18ba2 0x163439788cd118e 0x162c2c383e107be))) (q (q (w 0xf7e00585250e66 0x173c11585e30569 0x1bec29283df0b8a 0x12e435348c78016) (w 0x233606b80dd0932 0x1a9c259830d020d 0x41e39386e1119a 0x178c032806b0361)) (q (w 0x1ae2e785c90afe 0x1ac469c28d05cd 0x1bec03c803d10a2 0x41c0be87270e66) (w 0xe9437088cd006a 0xd62878727118e 0x11c4035c8d30b91 0x1212083c0dd0932))))) (q (q (q (q (w 0x41c39683930952 0x2c37080ff01ba 0x1a9c18688c70e6a 0x49c0bc41078e4e) (w 0x235e06788d58d8a 0x235c08e818111a9 0x5b423a806a91af 0x42408588d500d2)) (q (w 0x126439388d705fe 0x143c39388cd0972 0x1cbc08380350dc2 0xd0a01ac8c7074a) (w 0x3ac24241078692 0x42e1c9882b0213 0xd4286872d0dc2 0x1c9c46387350e76))) (q (q (w 0x1b844668178806b 0x235e070848491ab 0x1b8446cc0eb02f1 0x1c9c46a872d023e) (w 0x231c1d28035023e 0x1b140348064806b 0x14540bd84ef00f2 0x1ca42e281330afe)) (q (w 0x1bec24c850908e2 0x143439786e10e66 0x231e11588868a13 0x35c24c849f0a11) (w 0x1b84394813302f2 0xe94286872f118e 0x159c2aa4509806a 0x6c446dc1d111ab)))) (q (q (q (w 0xf7c2e282230bc6 0x237639986fb0a4a 0xdf446fc41f0a31 0x145432d84eb0cce) (w 0x36c06c80030c32 0x126424f84b90d4e 0x1cc437c872b01ae 0x143439786e108aa)) (q (w 0x238e259851491c3 0x47c37088e102f1 0x237402383a50a12 0x13b428a4509806a) (w 0x2396260850e91c3 0x138c473c4e70a29 0x20ac47288e98e5e 0x1202476c50911d7))) (q (q (w 0x186432d867d0872 0x1cac07480e50006 0x143c26081790df2 0xe4c08f80470dc2) (w 0x11542d9882b0e5a 0x142447688dd0e6a 0x211c1a14035806a 0x1eaa284c6fb056a)) (q (w 0x1ca424c86e101ae 0x11c428488c711ca 0x173c1d285d10bc6 0x15f439783df0b8a) (w 0xd41f0806300c2 0x121201ac58d0016 0x15fc1a343df8726 0x1ca408f87cd0b9e))))))) (q (q (q (q (q (q (w 0x1cbc46687ab02f2 0xd428686e1074a 0x211e47088e88a13 0x1b14466c4ff0a29) (w 0x239439787eb11bb 0x142447586fb1056 0x1f34125822c91cb 0x1262474c5cf0b16)) (q (w 0x23b644988eb874a 0x1cbc271813d11b9 0x11d4476882b119e 0xac42e485d108e2) (w 0x23a429288e50e4e 0x1bec01a80110b1a 0x1424085872c91bb 0x4415887270e6a))) (q (q (w 0x15f42e786e10df6 0x232a085c03511ba 0xe8c2a9855903ee 0x17141f1810b0a1a) (w 0x1bec01a88dd0afa 0x1ca201ac3850e66 0xbea085c6e10f56 0x1cba284c1cf063a)) (q (w 0x232417e48dd91c2 0x126435380330a12 0x224c46e849f0966 0xd400287330df6) (w 0x60403b48938a1a 0x6c4145809d0142 0xaa428b841b0b2e 0x1de39986fb09da)))) (q (q (q (w 0xad43f080d10231 0xb446885c900ee 0x1a9c07b8499004e 0x224c470849f0966) (w 0x163437d850d0e5e 0xd40038005070a 0x346333837c80ef 0x104c32d8667883a)) (q (w 0x15740e183d50c7e 0x15142a5842f0abe 0x23442e2851b0902 0x115439886f90e56) (w 0x50c1b2442f8726 0xcfc1a385e3105e 0x225c157857f0b92 0x165c0e781b09127))) (q (q (w 0x121417f80d705f6 0x1bec2e885e30be6 0x94c0ba48c98e66 0x33c0c081b1105e) (w 0x225435380f50a12 0x211c08f814909a2 0x1c00287330df6 0x23242e482a50dc2)) (q (w 0xe4c393850f1126 0x42437044d18e5a 0x1cec41584d1108f 0x1cec03b872d0726) (w 0xf8a03bc735006a 0x232439d44d1870a 0x42439348938b8a 0x1b841c9882b1126))))) (q (q (q (q (w 0x15f4268850d0e5a 0xd4002873500ee 0x6c40e988d480ef 0x224c0d288ca9127) (w 0x225629285c50bc6 0x1ccc37d803500ee 0x1de06e82e6806b 0x145a465c07902f9)) (q (w 0xd4439448d58836 0x3fc157810a91bb 0x11c425c85c90176 0x3fe24e849501ae) (w 0x42e1c988470e4d 0x10bc074808302fd 0x1ca42c686e10266 0x172408582dd055e))) (q (q (w 0x1f32085c58d11a2 0x20ac085417f8456 0x104a217c73b0e5a 0x3fc21748478836) (w 0x1cd401a872f074a 0x10be1d2849481ff 0x51c39483550661 0x47c14680bf0022)) (q (w 0x172437d87eb0d8a 0x3fc27284dd08ea 0x42c39d40ff806a 0x20ac397810b8e6a) (w 0x203c26f47eb8e5a 0x11d421787eb07c2 0x1bec2e285cf08e2 0x3fe07f857d006a)))) (q (q (q (w 0x1fae24a8031092d 0x1fac468c49f11c1 0x2394085872c91cb 0x42e397803501fe) (w 0xd407f88e51055 0x1452085c72f0216 0x11bc3f588e59056 0x3fc01a84dd09ce)) (q (w 0x20641b548e98216 0x1bec42882b50286 0xe4c39d882b1192 0x1c2f187350e5a) (w 0x173c44784710fd6 0x42c474857d0b8a 0x233a07fc0ff006a 0x14942e285d10b1a))) (q (q (w 0x203a085c72f01fe 0x42c44784dd00c2 0x22542e285cf08ea 0x1ccc37d80ff0a4a) (w 0x1fac2174035806a 0x42e13b809e81ff 0x10be019803105f5 0xbdc2bec02f03bd)) (q (w 0x69c2be480f85ea 0xe2a2bec2f505ee 0x1ccc01a88198b2a 0x22561a8832e806b) (w 0x20ac464c3930901 0x16541c5843d0e5a 0x1cd401a84250e66 0x1a0c34d865c91d3)))))) (q (q (q (q (q (w 0x7e417d465d86fa 0x23be05e82f691db 0xdf2478c22d0b15 0xf3426246618cc2) (w 0x155401983a291e7 0x23c247bc55311eb 0x7742ac48f187c6 0xaa447880050746)) (q (w 0x23dc2b381b1054a 0x10f423585c70a4a 0x165c2ca838b0882 0x149401a87330df6) (w 0xe3424c403591d2 0x23c6276851691d3 0xdf247cc3510665 0x10842d748fb8cca))) (q (q (w 0x125c07986a691fb 0x145247fc49f0966 0x240e07f8901893e 0x21c2482c4ed11ca) (w 0x2414483c6070842 0x2426399838b006a 0xf6c26e84e71205 0x1ccc1c589090e5e)) (q (w 0x2196432837c9207 0x240c472490b8872 0x1cbc1ed84dd09ce 0x241c399838b1212) (w 0x239601a87330716 0x1ca2481c14709c9 0x47c483c33b066a 0xa342c484e5040e)))) (q (q (q (w 0x243620d88f09213 0xf8a487c0eb05cd 0x24462c3858500c6 0x1a4c2c982410c05) (w 0x10741be86650d02 0x157420e890a8ccb 0x12042a284130156 0xf34485c393090a)) (q (w 0x16cc398872b1212 0x146c415872f08aa 0x239401a85c50b92 0x1cb448287350e76) (w 0x1cc4395890a9213 0x1cec47284550b66 0x242e4828735079a 0x161c1468207120d))) (q (q (w 0x20ac485851b0b9e 0x11d426e84df023e 0x1cbc47280351212 0xdaa483c72d120a) (w 0x2426362814311ba 0x1a9c18b851509fe 0x127c23787af09be 0x1cec1c2873301fe)) (q (w 0x2394482872f120e 0x241620d851891cb 0x20ac303873310e2 0x21c2483c03511ca) (w 0x14343978733121a 0xd44728607120e 0x241e2ad85ee91cb 0x242e39d88f71056))))) (q (q (q (q (w 0x223c05f80110fd6 0x11c42e785d10df6 0x143448546fb8b8a 0xe1403183e30df6) (w 0x161440885c50ba2 0x231447280350a4a 0x1bee47285250e66 0xbd2472c30706dd)) (q (w 0x207a485c2f7005e 0x654293481f816a 0xae60c982b88a4f 0x14aa0eec18f03b9) (w 0x64c15b452b832a 0x8b60c8822c856f 0x8ba118c1910461 0x63c0f0422f8322))) (q (q (w 0x1f4e29c87d283c3 0x1f5a15ac1930569 0x14f42f247d78a7a 0x15ae29c856a8bcb) (w 0x21aa3f0c1930fc1 0x644424486b8a1a 0x220623a88809093 0x158210ac1890429)) (q (w 0xdc41cc45618a62 0xf661b983d88733 0x158a10bc189042d 0x14d42f045638a62) (w 0xa7e0c5829e8bc3 0xa6a14ec18b0539 0x61c0e1429b8316 0x164e29985928387)))) (q (q (q (w 0x10d221cc3750871 0xdd421b443586ea 0x84e0c48212886f 0x7120e3c187038d) (w 0x63429041c5830e 0x147e0c6851e8a43 0x208a291c18d0a45 0x3d4284482381e6)) (q (w 0x1f3e0c587ce8a13 0x22d218cc7230631 0x62441d48b58322 0xf561b983d49077) (w 0x235a213c375084d 0x2444948d7894e 0x185e30b80029127 0xa30cc6190005))) (q (q (w 0x1844001460f8c1e 0xe30980028c23 0x672309c62b0339 0x18bc0ce462b8c5a) (w 0x18be318819c8c5b 0xdf20cec6330339 0x198c1be46318cbe 0x18ce34d868286fb)) (q (w 0x188232fc69b0cd1 0x1a6c31b46218d36 0x190634d86408c6f 0x18aa307c69d0c1d) (w 0x1a74318462b8d3a 0x184634c86108c63 0x1982316c6990c59 0x1a5431d46618d32)))))))) (q (q (q (q (q (q (q (w 0xe34a80028c77 0xdf2317c6950c5d 0x1a04339437d8d2a 0x19a6340867a8cc7) (w 0x23ea30bc6810c2d 0x196c31446738d02 0x18fe32d863e8c53 0x195a323c65b0c8d)) (q (w 0x196c30c46578cb6 0x63e0c780108c33 0x420d1c1a30021 0x6140084195832a) (w 0x6460c88010830b 0x420c9c1930021 0x1c1400841a18342 0x19ee38980108cb7))) (q (q (w 0x42340c6df0021 0x1c8400846838e32 0x1a6636180108d2b 0x4234dc7250021) (w 0x240d840118e3a 0x3600681b08013 0x1482007c00f0361 0xddc28f41b186ee)) (q (w 0x14861bb85228a3f 0x147a0d8c52f0361 0x14bc290451f8a5e 0x148e29b852a8a43) (w 0x2202295c1f70fa5 0x14ec449469d8a7a 0x121c0bb84188d87 0x76c15a46df8996)))) (q (q (q (w 0x64c1d0844c8e0b 0x15ac2d847138186 0x21c42ce824f034a 0x1c7617787e08e33) (w 0x1c8600680090325 0x1fba392c34f06d5 0x21f23e9c55d0abe 0x8ba3f0c007017a)) (q (w 0x3041a38341048e 0x185c32a422f8016 0x2236234888c9103 0x11ae2e3846b0b9d) (w 0x16a42d8824f0b39 0x3a407286189127 0xd6c30d48fb82fa 0xd5427a86049227))) (q (q (w 0xe541c78836922b 0x246627a88b0922f 0x1132457c4a9115d 0x17942e4491b8186) (w 0x247e13b836e923b 0x1962490c6190cf9 0x248e006800f0012 0x220a492c4250b91)) (q (w 0xa343d84883851a 0x24a613b836c924f 0x229c484492b8b62 0x24b621284de9213) (w 0x1272497c483023e 0x10cc1ea49318742 0x24d61e984c49267 0x13142dc856f0bfd))))) (q (q (q (q (w 0x24e6067816e926f 0x13d449dc35d0c05 0x1b8249fc5d3127b 0xac0c7494182f2) (w 0x251618685f29287 0x251e2c986730d25 0x2526315868b0ac1 0x125c3f580b90cb1)) (q (w 0x250606b89409297 0x242417f885105ee 0x18432c4909823e 0x1fac26e84df0172) (w 0x47c46c494d892e 0x25462128496929f 0xd023f0c0c30fc1 0x12724a9c11f051a))) (q (q (w 0x19ac1cc4955805a 0x248e399892292af 0xe624acc865086d 0x6cc2aa495b8036) (w 0x17bc0f7856092bb 0x23cc2c2495f8be6 0x23ce37d8525084a 0x1054209866b12b5)) (q (w 0x19ae25785110c62 0x164a4b0c5d30bfd 0x258e2ff86030482 0x107433086910ba6) (w 0x1cac39889658a2e 0x259e39d84ab095e 0x154a2c9c6910b25 0x1862348c39b0aca)))) (q (q (q (w 0xe3409884190106 0x1be439584950dc2 0x248c150885092d3 0xa24145834106de) (w 0x4cc2d7872904ee 0x16341a4811f0dc2 0x13242e985ff0c06 0x25a24b5c73b07a6)) (q (w 0x1074068896b0c0e 0x109421985170836 0x259c1e989350992 0x127c41584af0956) (w 0x145439d872b0e62 0x25a628d85ba92cf 0x10da4b3c4ed12cd 0xdf4370812d0cf2))) (q (q (w 0x24d428b841d0992 0x25ae395873107a6 0x10da4b6c5250d21 0x10841c5496f815e) (w 0x16bc1e085aa92e3 0x25d61ad819c92e7 0x13124bbc96d0069 0x104a4b7c8bf12de)) (q (w 0x15124adc41512b6 0x1a144b785210816 0x10741be86730cf2 0x1cd42ff85170bce) (w 0x1cac398858d12ee 0x12ac4b587370e72 0x16b24bbc4af094a 0x15142ad85ed123e)))))) (q (q (q (q (q (w 0x1cd420d89798816 0x109444e88f30a2e 0xe843e148f38df6 0x1a1429088f28f87) (w 0x10f41c583e90ce6 0x1cac39887330df6 0x12ac4b587370e72 0x23ce4bb84af094a)) (q (w 0xdf433c897912dd 0x146c28b841b083a 0xdfc4b689110e6a 0x25ac39b897711e6) (w 0x1ce4260872b0e62 0x20ac25584a5095e 0x23ce28a89670e76 0x16124b3c5251189))) (q (q (w 0x74417d496b8a4a 0x23ce27688f292df 0x7a400a82e10385 0xed420b85490bea) (w 0x18ec1be841f0aba 0x25d200ac72b0e62 0x7bc2ae82c10ce6 0x174c44d85ef0c02)) (q (w 0x13ec00a86790872 0x1be439587310b1a 0x120424280ab08b2 0xfb420941c38726) (w 0x5c30c41e987de 0xed620b8413009a 0x9dc188897506d9 0x3441da841b0b5a)))) (q (q (q (w 0x7bc2ad855d0ce6 0x10e42e9889b0bde 0x70c0f480150cf2 0x120424284590156) (w 0x1be439587310726 0x20ac39688f30e76 0x12140558438802b 0xed433e41c38902)) (q (w 0x120424280ab0872 0xd42b287ac83df 0xd42ba8736806b 0x6c40e1838d0816) (w 0x19cc3ff86850cee 0x1cd43958731083e 0xd628c87390b1a 0x14640ce841f0ce5))) (q (q (w 0x180418a831106b6 0x13dc01a85d31136 0x1cac398858d09f6 0x1cb4479873b0df2) (w 0x7ba01ac0151056 0x1b820f7c41f071e 0x248a1dac47f02fa 0xbdc2b38233054a)) (q (w 0xbfc42885ad033a 0xdb41b5827703d6 0x35c4af85df0bf6 0x106c20783b50906) (w 0x146439a86f90e62 0x1ffc34586770386 0x1ce439886310ce6 0x13ec39586f903de))))) (q (q (q (q (w 0x18c4345895e83df 0x13ec2e988df076b 0x1cec395873103de 0x54415872d11e6) (w 0x70a00ac4f7006a 0xb7c14d403590ca 0x16e4058843483df 0x1ebc4a5463b8b76)) (q (w 0x137426f83e107b6 0x1612345c50d0e66 0x1962428c59507b6 0x137427084470282) (w 0x8fc1b649238a1a 0x6741ad89758c02 0x25de37c87310622 0x105c209804d07b1))) (q (q (w 0x1574339897692f3 0x226c2e985ef0abe 0x13dc27d872b0e62 0x1ebc1ff809a92ef) (w 0x36401386a70302 0x1f406b8619093a 0x3440bd817900f2 0x1cc4399841b083e)) (q (w 0x13dc27d86f90e56 0x146400984ff0d8a 0x4f437086591296 0x137426f811f00c2) (w 0x1b1428684e7088a 0x25dc1da494b89fe 0x13ec3958731083e 0x1ce428c85d309ee)))) (q (q (q (w 0x23cc397873b1296 0x3f449843b5802a 0xf343e189229263 0x1cac39887350cd6) (w 0x1a9c255850d08f2 0x19ae273849f0966 0x1a2c44584470cb1 0xf841ed850d0e66)) (q (w 0x1a2c07b89228d17 0x1cdc4bc838d0936 0x1444286866b0a3a 0x1cac39886610ce2) (w 0x12cc35384af0956 0x13ec39784e7093e 0x19dc31d84ff0d8a 0x1cc427d85d30ffe))) (q (q (w 0x12ac25784790e56 0xfd41f685748cd7 0x23cc33580149247 0x2532335c73b076a) (w 0x1ce24a5c50d088a 0xed424f894b0cd6 0x23cc39784e7002a 0xed62868608802b)) (q (w 0x19ae43581410a15 0x180a4a6c0150a29 0x51c362872906aa 0x19641f084e50282) (w 0x143424f88ff0fd6 0x1a4c4b149778ba6 0x108c1e546938ce6 0x155c07c81dd0086))))))) (q (q (q (q (q (q (w 0xe6c2b2888b0936 0x10ec34983e90716 0x1cc4399856d12ee 0x12ac257849f0e56) (w 0x12cc353872f0a1a 0x48436240438ba6 0x20c1c5860b0a02 0x106402384df08ca)) (q (w 0xe3432c86e1023e 0x125c24a87eb1282 0x1be4395873311fe 0x2372349c50d093e) (w 0x16f414689090682 0xd242e98693084a 0x1ffc33b863b0ade 0x1a442ff86030b1e))) (q (q (w 0x1cc402187370a46 0x1294257872f0e56 0x10e39c85d30956 0x22f432c839d0d15) (w 0x1ccc4bb844709a6 0xf841ed84b30d4e 0x174c2ff858d0b0a 0x163c432863a8adf)) (q (w 0x17fc2b787370a3a 0x174c02187350a52 0x1cbc39587310e72 0x10e25584a5095e) (w 0xf841bf83810cd5 0x1a4a2b7c4450df6 0x35c28b817d081a 0x127c370850d092e)))) (q (q (q (w 0x1cc42ff858f0ffe 0xe6c25584af0e56 0x19ae24f850d092a 0x1ae2e885eb00d5) (w 0x19ac293888d1189 0x1c9c2b7873700d6 0x1fac06b80f90cb2 0x11144a588ff092e)) (q (w 0x127c00a87330086 0x23cc397882b0a1a 0x1cec4a684b30d4e 0x10e0a0886a802b) (w 0x1552035c03d0409 0x15f22b7c5590776 0x179232cc5e50fae 0xfec488466b85ae))) (q (q (w 0x126a345c52512d6 0xb2c15b46938742 0x1be61a383430d4f 0xd0a37dc0630685) (w 0x1cce1158731827e 0xdb239ac0cb0189 0x2c226473786a2 0x3a41ea482b87c6)) (q (w 0x22f6212848090cb 0x90a46ec5eb0c05 0x30c117424389ea 0xdfc2b28892845f) (w 0x23fe06b895091e7 0x242626f84250b79 0x3044a0c3e509c1 0x252e452844f0016))))) (q (q (q (q (w 0x3424a6c2af05e9 0x14041c5496389f6 0x190c10a49778a06 0xe7424d42158c5a) (w 0x25f627f851692f7 0x15542a9803303b9 0xbec16482b892ff 0xbfc1b7498185fa)) (q (w 0x261624f85189307 0x23da4c3c0fd0d25 0x120a4c4c5530772 0x13ec28b498b884a) (w 0x11bc20087a6931b 0x263e09e84de8f4f 0xcfc1a180bf056d 0x264e28e85b89323))) (q (q (w 0xd024cac2ad05f9 0x46a4cbc35f0542 0x10ac4994999807a 0x24ce20d85b08857) (w 0x16ba4cdc42d1191 0x88419f499d8836 0x112c2e7499f855e 0x268e14585b09343)) (q (w 0x14624d2c4e70c09 0xabc1a049a7894e 0xd627b80349353 0x14824d5c35906d5) (w 0x1c404c49ad8cba 0x171448d85c6935f 0x26c6157880e9237 0x26ce29086330c25)))) (q (q (q (w 0x1fba4dac24b0459 0x18ac32549b783ca 0x48c47d462b84fa 0xb5c1a0464b82f6) (w 0x176c14885ba9373 0x26f62e986029377 0x26fe2af81b90a8d 0x1f3a4e0c0eb02f9)) (q (w 0xe342a249c3857a 0x19cc34b85e0938b 0x1a5e20d85128bc3 0x271e163845f0bc1) (w 0x125a4e4c147118d 0x17fa4e5c44901f6 0x13924e3c605138e 0x125a4e6c44b028a))) (q (q (w 0xe1425e49cf8892 0x16342d649d186fe 0x27561e284bc93a7 0x17224ebc2b3068d) (w 0x194c14d49d98556 0x27761d8854493b7 0x11424c7c44b131d 0x7c40ee49df88ce)) (q (w 0x278e3e6834093c3 0x3424f2c28d05e9 0x131a4f3c29b0cae 0x2f40c749e98252) (w 0x76429349eb805e 0x9c24f6c22704e6 0xd0a4f7c5890b46 0x118416149f1844a)))))) (q (q (q (q (q (w 0x55c0f5823d07e6 0xc5c3a7415782b2 0xb0e113834682b3 0x162a1f9c4b311c1) (w 0x81c13844618a4a 0x27d6259874e93e7 0xdaa4fbc0ad0f9d 0x4bc30c49f9862e)) (q (w 0xc444d549fb8256 0xdac16286029357 0x9ec30949fd86b2 0x4c430b49ff84f2) (w 0xc3c1b54a01825a 0x672502c34b1407 0xd1a503c27904f6 0x1bfa504c3430596))) (q (q (w 0x282e3a3800f001a 0x9a6015826913c1 0x16ba4f0c0091415 0x119c2e24a0b850e) (w 0x22c1394a0d88e2 0x1961148064941f 0xd0a508c28704e1 0x14945064a13844e)) (q (w 0x15342d38272942b 0x28661408270942f 0x9d244cc5b31131 0x1552424c2731092) (w 0xff41f14a1b839a 0x287e2c58a1d8b0e 0xd024f0c74713c1 0x2cc0ba4a218566)))) (q (q (q (w 0x7dc0f040b382e2 0x26241e2838a9447 0x26824c4c525142a 0x15e2512c6ff0f9a) (w 0x73413743d187a2 0xd0c05f833e944f 0x28ae093817a9453 0x992516c3550d7d)) (q (w 0x27ac24d4a2f8366 0xa044134a31892a 0x11bc26f4a33834a 0xb2c1b24a358716) (w 0x126a51cc24d146f 0x2ec0c94a3b93be 0x171416782b4947b 0x16443004a3f8b9e))) (q (q (w 0x290e1dc83a49483 0x111c522c49d092e 0x292622285ce948f 0x11142e282cf0b9d) (w 0x293611b88389497 0x111452582b50b9d 0x294611286f8949f 0xbea51ac4651469)) (q (w 0x63c13a4a5383ae 0x92c2d54a558322 0x15640fb81dc94af 0x26d42c24a598aa6) (w 0xae417b49b58b16 0x26040ef81a703e6 0x6fc0db883894b7 0x297e14b82e494bb))))) (q (q (q (q (w 0x29861bb852f1071 0x298e1e283bb0935 0x290a532c259065d 0x290e24e8497005a) (w 0x299e015802d0ab1 0x28d2534c5d30be1 0x28d624e84970736 0x1382535c39b0935)) (q (w 0x29b6481844f08d2 0x98419781b313c9 0x29be05e85c893cb 0x162a439c1b310e5) (w 0x105a1fec58707fa 0x21c0be4a718726 0x29d6043841694e7 0x296253bc5970b0d))) (q (q (w 0x29e61f180050746 0x106253dc0590139 0x229c35f4a7d8726 0x84c30b864494ff) (w 0x3400486949503 0x243814a838f2a 0x9ba542c759001a 0x340048191031e)) (q (w 0x2a26377800c950f 0x1a02545c6ef0011 0x250a544ca8b1512 0x250e138826f00b2) (w 0x250a542c00f1509 0x3c5434a8b9452 0x2a2e5458342950f 0x3c5444a8d8432)))) (q (q (q (w 0x3d417e4a898dde 0x11ac3eb4a8f83aa 0x100c2ce4a918b8e 0xd02201c5ab0b62) (w 0xc7a549c347048e 0x2a560f982c905da 0x156254bc56f0745 0x14942aa4a998a4a)) (q (w 0x2a76168833e9537 0x2a7e0fc81f304dd 0x2a8613a821d1091 0x2a8e10c88610685) (w 0x26b254ec2c91539 0x12cc34f49ad8aba 0x12cc3584aa58db6 0x298c2b54aa78f12))) (q (q (w 0x2aa616482fc94c7 0x6c2555c4ef0d91 0x104a556c61b0d0e 0xf4c20a4aaf87a6) (w 0x2ace2248a449563 0xf96272846507c9 0x131a55ac1d505f9 0x13fc3674ab789da)) (q (w 0x14743a44ab989da 0x2af602e886a9577 0x89455fc08904e1 0x2b0e1138a1e9583) (w 0x2492562c2270b15 0x14e447b49258ba2 0x3042e44ac78706 0x7641394ac99442))))))))) (q (q (q (q (q (q (q (q (w 0x72c5074acb94ce 0x8940c88a89159b 0x2240c74acf8432 0x9c4137808b15a3) (w 0x2243404acf959e 0x22c1364ad38116 0xa4017827284db 0xbec17a8a3d15ab)) (q (w 0x2b6610e8a7695af 0x2b6e125824f04dd 0x2b76139805b0461 0x7e40f981a5153e) (w 0xa241458a8895bf 0x2b8e01f811495c3 0x7be15e80a903dd 0x26da572c0610291))) (q (q (w 0x235c35049b787d6 0x17362e686f491af 0xe2a573c3d30991 0x50c26f4ae98846) (w 0x2bb627686ea95d7 0xf161e283b90f59 0x149450a86ef1189 0xad400589b495df)) (q (w 0x5ca578c1d1039a 0x1552579c6bf0692 0x5fc544856715e2 0x14944b5858b0496) (w 0x46442985f082ff 0x14942e285d115de 0x143451a48538dee 0x8041018852946b)))) (q (q (q (w 0x8b40e685550ab6 0x214e03185251512 0x28d41f183851189 0x8744bf83bb0746) (w 0x2ec3718853034a 0xaac15880bf016a 0x149437780070186 0x80417d485380c6)) (q (w 0xe1438988c495df 0x18c377871387c6 0x5cc5164af18a4a 0x91c19a811f065e) (w 0xad45778a890492 0x11042e285e308ee 0x2bc41ed838b111a 0xe7c019803111ee))) (q (q (w 0x1b9442986810742 0x18c10385250dde 0x46446b4853851a 0x262422085c508ee) (w 0x149437783db0716 0x80438986e9071a 0x9c0188a8911ee 0x88437183a1073e)) (q (w 0x214c15482af0f9a 0x1c4e03185250dde 0x214e1d180070899 0x235e1d084490d01) (w 0x26261c583db10a5 0xe7c488844b0d01 0x11ac46b898906fe 0x160403187130b9e))))) (q (q (q (q (w 0x1a022c0c5250dde 0x20ac389c44b07c2 0xe041cd839f118a 0x14942c083fd0dde) (w 0x2ec51a83a29057 0x1b0a4c4c007017e 0x178c4c4868114ee 0x161c1f084410b8a)) (q (w 0xff4415838b08d6 0x262629286ef0b02 0x17fc30084f515e5 0x10f42e285d108ee) (w 0x1402b80610746 0x22344c486eb07c6 0xff42c6882b0716 0x149437785810b0e))) (q (q (w 0x17142f1817e8b03 0x5fe292846b087a 0x2062415ca9105ed 0x1bbc00283a302fe) (w 0x231240cc58112d6 0x1bbc1d088d702fe 0x23120bfc5810a4a 0x8b2429c52510a6)) (q (w 0x1b0c2d082a904e6 0x299c2c5896b0496 0x153c429852508d6 0x20640bf88f70746) (w 0x20662c085250dde 0x11042e285e30d85 0x1b0c428838a8d87 0x25ac12586ef0746)))) (q (q (q (w 0x206429285810b16 0x21ac02f817e8d87 0x16042c588190d86 0x9dc04e417f8a4a) (w 0x15437086c384c2 0x162c103885b0452 0x6cc1de83b70b02 0x1606292817f0ade)) (q (w 0x1b8a40cc44b1189 0x1a84254894505ee 0x30c4f580b70232 0x246c2e888c50fae) (w 0x1ba42c086811032 0xe6c1cf83bd0ade 0x1bdc0bf83810772 0xe2a0bfc5250dde))) (q (q (w 0x11ac254c5950aca 0x25ac52c8a89054a 0x1403182290446 0x14942ac81f70dde) (w 0x8b22c0c17f0f5a 0x30c154868103b2 0x12a240cc5c50b8e 0x92c54488190bc6)) (q (w 0x14942ac81f70dde 0x214e2c0817f0f5a 0x1b0a46bc6510c25 0x15941c583f907fe) (w 0x296453380250dde 0x81c0d987ad0dc2 0x27ac17b885312d6 0xb5437785e3118a)))))) (q (q (q (q (q (w 0x16040d58819059e 0x1b0e292817f0ab2 0x764389889d0dd5 0x178c46284250d86) (w 0x156437781ab1032 0xf342c0817f0a4a 0x1a02361c85312d6 0x1c4e06187058e0a)) (q (w 0x20662e3846b0bc9 0x2a2411085810e26 0x14942ac81f70d86 0x2962389c17f0f5a) (w 0x156438280070562 0x1c1438985ce8e0b 0x1b0c544821d0442 0x14942ac81f70b02))) (q (q (w 0x5ca2c0c17f0f5a 0x764340805700c2 0x1bac48a86bf14f2 0x1714372843d0882) (w 0xa9415482cb059a 0x2a24446846b0bc6 0x1bbc2b28a770952 0x5fc3d6855903ee)) (q (w 0x161c2c6858b07fa 0x11aa361c5250b02 0x29dc2548a890556 0x1eb42ac81f70dde) (w 0x14942c0858702fe 0x14742a5417f8d86 0x129425386bc8557 0x1b0e25986ae8b03)))) (q (q (q (w 0x1aea2c0c5810efa 0x16c1374705894e 0xbd405d82b88e27 0x3e4374485385f6) (w 0xec07b811a922b 0x1f7611487dc9237 0x1bd2389c71304e5 0x2626378894582fe)) (q (w 0x28b60fe81f704e5 0x29e627384df1571 0x1862577c0cd0239 0xe2a578c0d100f6) (w 0x33425f4af380e6 0x14343f9447388e6 0x1b0e25286c28fe7 0x2862390c00f0e41))) (q (q (w 0x3f455a4af5843a 0x29860c68a60956b 0x2312254c53b0951 0xdd44ac48c59042) (w 0x178629a85e092b3 0x22da540c1891501 0x61c52e48b7835a 0x1f4e29887d294bb)) (q (w 0x28ca564c2b31591 0x2c5284a33835a 0x2a163ac8a8494a3 0x255257bc5e50b8d) (w 0x230439449558052 0x7544c047298dca 0x14003814895f3 0x2bee27384de8293))))) (q (q (q (q (w 0x23d63d6852511e9 0x288a57ec51d0a8d 0x8c22a7c0330a9e 0x2bfe13787130496) (w 0x1522580c37f0b39 0x6cc1394b038726 0xb2c17b4b0580f2 0x2c2629d8910960f)) (q (w 0x2c3629b8b0b870e 0x2c3e29c853b0b55 0xbea588c3a50935 0x2c042b54b138052) (w 0x2c5615882fc9603 0x64258bc05f1285 0x14a258cc2b10116 0x18c1164b1b8b86))) (q (q (w 0x63a58ec5870b0a 0xc451e4b1f83aa 0x2c8e0078a549643 0x24006800f0d35) (w 0x2a5c2ac4b258f32 0x2c9e1e984ca952f 0x2a2a594c5d30ef5 0x2e40a54b2b844e)) (q (w 0x2cbe10e826e965b 0xd02598c3c90089 0x3e417b4b338172 0x245648a86a0966b) (w 0x2a4259bc57f0b55 0x174c3ca4b39855e 0x174c5414b3b8f32 0x24006800f0d36)))) (q (q (q (w 0x3c0ca4b3b9676 0x2cf629b8009001a 0x63a59fc2a10e41 0x13d43c44b41801e) (w 0x174c3a74b438db6 0x2d1e42086f4968b 0x1faa5a4c4450b89 0x48430c4b4b888a)) (q (w 0x36c30c4b4d8246 0x2d460a184e0969f 0x2cfa5a9c3e11205 0x2d561a3834306c2) (w 0x56a5abc08b04e9 0xabc19f406780ce 0x253401782f696b3 0x2cfc17b4b5b855e))) (q (q (w 0x258a5aec02f039e 0xee443749638c36 0x2c4a437c497093a 0x22413a4b138056) (w 0xd1c02c886096bf 0x2d8e1438abe96c3 0x1c4a5b0cb61067d 0x3e43504b65849a)) (q (w 0x2da6143827296cf 0xbda580cb010805 0x75c17a4b6b81f6 0x2bee2128afa96db) (w 0x249626389250c05 0x250a5b7cafb0b79 0x5fc3794b71828a 0xa5c1734b738dea))))))) (q (q (q (q (q (q (w 0x2a7454f8b3c96eb 0x2c8659082f496ef 0xe8a4dcc9b91185 0x18c4354b798a1a) (w 0x3c3524b7b80be 0x1ad400486b5001a 0x2dfe11785c896fb 0x3c00680090021)) (q (w 0x72417d4b818f22 0x240c84b83863a 0x2cf440c4b85801e 0x2e2609286ce970f) (w 0x1e0a5c5c17b0f8a 0x4cc5c44b8d8a3a 0x2e3e1e988aa9713 0x9ba5c8c1e10e25))) (q (q (w 0x1aba5c9c1b3040e 0x1aaa5cac0eb01ba 0x238c35d4b9791c6 0xac11882709733) (w 0x4cc35f4b9b800a 0x49c3644b9d8252 0x1aa406f8740973f 0x37435b4b95972a)) (q (w 0x243414ba1837a 0x2e8e3c6800d001e 0x1e7a5d2c00f1505 0x137a5d3c74f037a) (w 0x1434222846510de 0x2eae04384189753 0x3ac1744bad8726 0x2ec651e8496975f)))) (q (q (q (w 0x8ac2c58b1b068d 0x2c6e3038903028e 0x1f442a385d11105 0x160c44b48838be2) (w 0x5144e6844b068e 0x11c43eb45838c0e 0x2ece1038260939b 0x168c2c34bb58686)) (q (w 0x2d765ae82fa976f 0x642537ca3d14dd 0x9925dcc0f301ee 0x1cc2824bbb810e) (w 0xdba5dec16f02d6 0xabc2e44bbf8612 0x30c05d84969783 0x6ac43a4bc38c0e))) (q (q (w 0x2f160e5827290eb 0x13440c82bb14c1 0x5c146827b04f2 0x1f4413082670152) (w 0x1d043fb81bd05d2 0x15f440c4a618a36 0x22543a9457d9522 0x29842be828d055e)) (q (w 0x14fc12b85730a36 0x16b22bec51d0ef6 0x17ac1b54847908e 0xfc44b04a618bf2) (w 0x67431986730a42 0x12ac4d585170c26 0x26ac5e3c963095e 0x1dcc3b184ab095e))))) (q (q (q (q (w 0x14825e4c77d0e0e 0x1f4c31985ef0ba6 0x177c2f94bcb8c26 0x13ec27b8bcb0622) (w 0x9ec13c8bc90a2a 0x1df438387730ec6 0x2ca446187529793 0xdac2f883510ba2)) (q (w 0x17442e38b28979b 0x2f3e3e885f1051a 0xc545e78bcd0e81 0x2f463be855f03ca) (w 0x26ce2e985df1365 0xd241a88b2b0ea5 0x181411f89b297a7 0x8fc3004bd58c06))) (q (q (w 0xdac0ce85eb17af 0x2f5427d86731356 0x1d8c5e884af0956 0x2f4c3be87070ee6) (w 0x1de413b8bc90e5a 0x13dc3394bd98a36 0x17d444d89ac97b7 0x148420f865c935b)) (q (w 0x146411f86010ba6 0x13dc4d683111796 0x1d8c5e88bd509f6 0x2f4c3be87070ee6) (w 0x1de413b8bc90e5a 0xdb232ecbd90a36 0x19743bc828717a6 0xd245ac8b28935b)))) (q (q (q (w 0x9841b485f1040e 0x2f3c3ea87410ea6 0x146c0db855f062a 0x26b4396865d0efa) (w 0xd641ad8bc6836f 0x1c1c3b9876306da 0x12bc25581b70cba 0xd644894bc78efa)) (q (w 0x15040a18bb49227 0x26cc47085ef0ee2 0xd241a8835b0ea6 0x2f1c46686cd06da) (w 0x1dcc4d6872d036e 0x6de32e877d0e0e 0x2ca232ec2511515 0x15e24d6c5d11186))) (q (q (w 0xb943a049b3840e 0x2f1e15989a0976b 0x11ac3f381470899 0x225c41488191372) (w 0x1cdc3a982af16b6 0xbfc3fb83170d5e 0x2f3a5e4c77d06de 0x1d042bc8517136e)) (q (w 0x12ac2578a610bf6 0x1d8c2fa85f1179a 0x8ec4d587070ee6 0x23542d649b786d6) (w 0x1f4a530c58d0bfa 0x157c3154bcb89f6 0x8ec5458207136e 0x95c4d5836b0692)))))) (q (q (q (q (q (w 0x1d4c13b87070ee6 0x6f45e749b78fc6 0x2f362f889ad0e82 0xcfc5ac828d1769) (w 0x29842be8579040e 0x156c2a0836b0692 0x1d4c4db872d179a 0x2f2413b877d0fc6)) (q (w 0x146c0db851d0ef6 0x26de4fb83328afb 0x27de2b8823f112a 0x18b4326820f04f9) (w 0x171c1468895046a 0x146c4fb86010ba2 0xc441b383150612 0x27ac02f88b88c9b))) (q (q (w 0x1efc44b88191372 0x1d4c4a688c3055e 0x15f417f87f70c9a 0x146c38387731792) (w 0x6dc28e877b0efa 0x13ec27b80d0836f 0x19361f0858a8afb 0x1dc23dfca9105e9)) (q (w 0x12bc46f49eb89da 0x2ed627d8bda93ef 0x1d4a5e4c5dd0ce5 0x3d417d4bcd8e6e) (w 0x20a43f38bcf83b6 0xc1418987410d5e 0xd6c366861b0e66 0xdb41a4835906ba)))) (q (q (q (w 0x1c1c3b9836f05fe 0x1a1c3bc8777179a 0x15825e8c1b70a3e 0x2c825eac5f1095e) (w 0x75c52985590e26 0x1cb41b582ff0fee 0xd4413b87770a36 0x27fa590c1b717a2)) (q (w 0x1dcc3be8b211356 0x6dc28f86330e0e 0x75c3fb4b2197a2 0x89c5e9826f06d6) (w 0x1df44d589ff0e5a 0x1c1c3b98b210ea6 0x147c31987790eee 0x2c865e88277036e))) (q (q (w 0xb43f382b10f7d 0x75c2ac871304e6 0x1efe0db87770a36 0x2ab62e985df1559) (w 0x1efc5e8c7f706d5 0x6c431989ff0e5a 0x1dcc59485d30bbe 0x9dc3be81b70e0e)) (q (w 0xbfc5b687f68f7f 0xec42f74bd986d6 0x2ed45edc4af0a32 0x1d8c1498a0717bb) (w 0x186a5efc7070ee6 0x6c440c86870576 0x1cb413d8bdf0ef6 0x8fc44a828d17b2))))) (q (q (q (q (w 0x1dcc30086030ae2 0x6dc3bb851b0e0e 0x1df439b87bf1642 0x1f9a5ecc75306a2) (w 0x294c0eb8ad50e26 0x281c5ee860297bf 0x1fdc4148bdf0e5a 0x1abc13b87bf05fe)) (q (w 0x27e41b689ab06d6 0x1c1c3b987630efa 0x1efe5ec81b70eee 0x146c3f285a517bd) (w 0x71a5eec1b70eee 0x2f8613082630032 0xd0c2ff814313d5 0x1cb45f082070ae2))) (q (q (w 0x184c414863717ba 0xc2418a89ad0d5e 0xdbc17f87f7062e 0x1df428d87070ee6) (w 0xd641ad835d0d9a 0x2c845ec87bf0692 0x159c50d4571836e 0x27ae1538340935b)) (q (w 0x2b2c3f34a1b8276 0x8644d687091436 0x1ddc28d8a8b044a 0x1a3c5ea4b21836e) (w 0x2ab430d85f317ab 0xd9c590872d04f6 0x1b343be857104ee 0xd241ac835d06b6)))) (q (q (q (w 0x1c1c3b98bd90f7e 0x2a414f41b7836e 0x1efe1128b608ae3 0x2562590c13b0fcd) (w 0x1a40b54b61815e 0x22e645c881897b3 0xa6a5eec1bd0a8d 0xeac4bc4be191ae)) (q (w 0x145c27684fb0afa 0x19d43b987630a32 0x25e6225885e8ceb 0x9c25f1c08b0fcd) (w 0x2f9e42d8be58452 0x15bc2ac8a670745 0x224034806497d3 0x1c4c56b406587c2))) (q (q (w 0x1b325f5c1d715af 0xd241ae83410276 0x2fbe30c857c97db 0x2f8258dc3e11635) (w 0x16ec18a835b0162 0x2efc1b7836d1356 0x6dc38387730b72 0x2d6c40287e697c3)) (q (w 0xabc17f834917da 0x2efc3a0836f06da 0x2f825f6cbcd0efa 0x2ca43bd8bcd064e) (w 0x9ca5e6c77d17da 0x274a5f0cb1303aa 0x17a428c86010836 0x6cc2a3855b0bda)))))))) (q (q (q (q (q (q (q (w 0x1ddc5f087e70e26 0x1fdc35787b517be 0x6dc1b589f905fe 0x17b65e682770efa) (w 0x21725efc75306a2 0x180431d81eb047e 0x13b427b89ab06d6 0x2f7c3bd8b29137a)) (q (w 0x1df40db87070ee6 0x21763a98351179a 0x15f446ec8dd0a29 0x26ac1b589f70c36) (w 0x1c1c3b9876317bf 0x1d4c1a88bed8efa 0x2174396827904f6 0x23741b5485d979a))) (q (q (w 0x9e413d8bec97e3 0x17b65e685ed0e5a 0x19cc5f6c4ab0a29 0x19d44fb841d176a) (w 0x186c503877d0ec6 0x1de45e9872d04f6 0xd6c3b98bcd04ee 0x19d62f683590e0e)) (q (w 0x20f62fc883d14c1 0x1d04146825905c9 0x2a2c5ac833f0e5a 0x19d441e8577040e) (w 0x6dc2f6834906ce 0x21745e682770efa 0x1dc457586cc8bdb 0x139c27684ff084a)))) (q (q (q (w 0x6dc1b588dd0b72 0x1df4594860710ba 0x6720dbc5ed0ef6 0x17fc5da85f103da) (w 0xd9c2f9883d095e 0x2ca40db835906b6 0x1d8c5e682770bda 0x6de3be87070ee6)) (q (w 0x2f422f6c12f0c15 0x18b42c9467586a2 0x18b612584028b27 0x1f5233ac6750ea5) (w 0xf6c2c4485d84ee 0x83431548dd8b2a 0x2f3601f838a94c3 0xb7e19882df02f1))) (q (q (w 0x2f4e2e7846b0899 0xbaa5f9c1f103c1 0x1e44f94bf58366 0x9ca4f9c17b0666) (w 0x2ed40ce4bf780f2 0x2fee073860a97f3 0xcc25fec3010c55 0x288a5ffc355024a)) (q (w 0x47c4844a238056 0x300603c82709213 0x5f2601c8d50b5d 0x9dc39b4c0581ce) (w 0x152c1078520980f 0x3b400b801f04ce 0xa544ff86330c42 0xb941748a5f051e))))) (q (q (q (q (w 0xeb42b140ed837a 0x17b2147c5470a96 0x17b630982958256 0x144a310c0e317f5) (w 0x13b43014bfb895e 0x302e107832e9813 0x16ea606c6330a3d 0x1a140ce851f0bae)) (q (w 0x136e26d858a8baf 0x303e040807b0c2d 0xad2608c20904c1 0x2e543744c138186) (w 0x13b40998924982b 0x30663f18752982f 0xa7260dc525152d 0x22542be812b0cae))) (q (q (w 0x9dc11a89f713e6 0xd445f8873717be 0xb7438387730ec6 0x1df418883150ea6) (w 0x27ce37486750b66 0xd4439b827917bd 0x1c1c3b98763183b 0x1df44f9872d062a)) (q (w 0x2ed450349f38ea6 0x27ce4f98c18983f 0x8fc30d8bdb0af9 0xd444de87370c02) (w 0x1d4c38387730ec6 0x27cc594877b0efa 0x1df460c83150622 0x4cc3fa8c1693e7)))) (q (q (q (w 0x305e10e858897b7 0x12de318867f096d 0x2ba2318c2ff06d5 0xd44318467f8842) (w 0xa2c144870895d3 0xcbc05689c29833 0x14742df49c38666 0x308e0d98afe9843)) (q (w 0x16c2612c0f10fcd 0x5c2613c5650846 0x24e41c54c298302 0x5f400e82949273) (w 0x30ae043826702f6 0xbd2616c68f051d 0x1f12617c2cb05a2 0x303c5034c31810e))) (q (q (w 0x214e0e488529867 0x1b1a61ac5d30db1 0x220414f4c378612 0x30ee27687889873) (w 0x98a61ec2190805 0x97a3dec36d0f7a 0xd0c17d82070366 0x5f41a4811f01ae)) (q (w 0x1cc212fc36d02f6 0x2c145d74731844a 0xbfc48f4c3f9382 0x340c782fc9883) (w 0x310e59f800f0012 0xc24622c8cd0d8d 0xd241b64c47894a 0xb9c14683411893)))))) (q (q (q (q (q (w 0x311461f80eb04ee 0x1afc363894f094a 0x253e2528c47119a 0xd041a3824706c9) (w 0x312e4658272988f 0x20c5a686670a2d 0x1e5c3b789c111b2 0x128c3a784ff0e46)) (q (w 0x1b6c37b88cd0942 0x2332333c181129e 0x1294622494f894a 0x18443138138989b) (w 0x1ec05688e1189f 0x5e436586c10376 0x23345d782e702fa 0x1294626830901d6))) (q (q (w 0x314646686be989b 0xc9c626c4a5189a 0x315604389c098a7 0x54629874f0dee) (w 0x1b3a333c1810cce 0x2cfc1a388e1028e 0x9d413881c904fe 0x1b4c34c82250112)) (q (w 0x12943e08829119a 0x3166494827098af 0x1a6c1ae82250112 0x20a43e08c570db6) (w 0x16c482809c98af 0xd9434c834300aa 0x69c0d2803d0a12 0x317606b817c98b7)))) (q (q (q (w 0xc545ef4c5f85ee 0xd9c12f4c6186d6 0x1b641198c611136 0x21c62f82af167e) (w 0x1b2c00a882918b6 0x316e36986c10da2 0x97a631c11f1181 0x318c62d8277010e)) (q (w 0x129462b80150d7e 0xd0a12fc4a5119a 0x1b6a62dc2510496 0x27f418c4c65919a) (w 0x205c1b5827b04f2 0x315c00a82dd0206 0x97c36d835d09fe 0x30fa333c6670302))) (q (q (w 0x313436386c51882 0x129446686bf064e 0x226c36c4c3f85fe 0x233462382af1883) (w 0x1f420f8bee988f 0x3a407285150a32 0x311c08f817902f6 0x1b0435f8c3f0636)) (q (w 0xbfc46686cb0da2 0x229c36d4bef894a 0x199c5f7c2ff17de 0x18a433e46678302) (w 0x30fe05784390272 0x311e1b88375090d 0x974626c2730029 0x315e13b80790366))))) (q (q (q (q (w 0x30e60c580ad1871 0x2d6c276889f0de9 0x4fc0a186810dd6 0x1622633c829023e) (w 0x35c0bc45998b32 0x31ae1c9885698d3 0x313a636c3010c25 0x2d5a637c07d0106)) (q (w 0x27f45034b57844e 0x13fc35f4c7186da 0xe3c251848498e7 0x31de460801498eb) (w 0x284263cc2a106c9 0x99a63dc089044a 0x8842cc4c7d809e 0x2f762908bdc8b33))) (q (q (w 0x105a63fc1f705f5 0x320628c817d08fa 0x2862641ca730029 0x2e545394c858432) (w 0x322604386e2990f 0x1aa2645c08b0325 0x313a0acc84d02b2 0x3843504c8d8e16)) (q (w 0x29da647c479172a 0x9ec0e34c918442 0x13c5d6826304ce 0x344627863f00a2) (w 0x13dc27d841f02f6 0x3a407285150a32 0x320a31fca73010e 0x37c5394c8381be)))) (q (q (q (w 0x325618b889a9927 0x325e14181c904e5 0x131a5c2c00d1709 0x6f41324c9988f6) (w 0x1ec31087fe9937 0x1324515845707d6 0x145c28a83af098e 0x327609384ef02f2)) (q (w 0x115c1f5808115e1 0x131c2648a2b0866 0x13bc28b8515075e 0xa2c3904af1824e) (w 0x1c6c5784c9f8512 0x1e8436b878f0ed6 0xc7418d8c429943 0x145464c81789947))) (q (q (w 0x328e65182f69933 0x2e92652c8210f29 0x15a42d84ca78f2a 0x24ce2ad89329953) (w 0x317a655c18f05e9 0xf4c45f4c5f810e 0x32be0438a2a995b 0x2672658c8a70d99)) (q (w 0x181c1b7851704ee 0x32d63398a069967 0x229a658c7f71961 0x32de3c486cf0612) (w 0x1e5c3918c9d0db5 0x1b0465a4c9d8ede 0x12bc20e86cb0da2 0x23c41ae83590956))))))) (q (q (q (q (q (q (w 0x32745df8bf111c2 0xd745f84c9d996e 0x3274363874f196b 0x1bdc65a86be993b) (w 0x143455c8c9d196f 0x5433381811962 0x13f427c80d0993b 0x1d9449a876a89f3)) (q (w 0x61c13344fd86ea 0xc241b54cb98312 0x28be51782fa9977 0xd7465ec4ff17e1) (w 0x10743394cbf8efa 0x32fe65f86cc9983 0x99a333c6670302 0x2d6444282070366))) (q (q (w 0x28ac36d4cc381f2 0xd243184cc58f12 0xabc6618b35198f 0x32d665a86ce9987) (w 0x32cc664c3151225 0x12bc20e858d01a2 0x238447885ff0956 0x1b2c36886c1186a)) (q (w 0x32ce65a8bf106ba 0x32ca65ac35d1379 0x2ae40438cc51986 0x143455c8cb70a1a) (w 0xa2c41282fa9967 0x328a412c607063a 0x32cc00a4cb7967e 0x199e0c08c9d0cce)))) (q (q (q (w 0x5ea64cc1331931 0x81c53b4c9d824a 0x5f406b8a2e9967 0x145420f84f8945f) (w 0x70a325c64b0a32 0x192c3644cc38752 0x1d5c25280870302 0x27cc3b087010ea2)) (q (w 0x5ec14a89fe8c97 0xdac0748311198b 0xcac1314ccb94e6 0x21c667c17b199b) (w 0x327436d4cd186da 0x1b443608cca99a7 0x33560bd81250d96 0x335e29a85310bdd))) (q (q (w 0xd440438cd519a5 0x54325818119a2 0x1b92325c66713e6 0x3346333864b0e6e) (w 0x1b7437386ed1839 0x1b94668827b0dee 0x192e3258667002a 0x33463aa8caf0d91)) (q (w 0x334428680871715 0x192c2868667002a 0x32ec3714cd18302 0x1fd459a4cd38dee) (w 0xd3c669836b05fe 0x1bac0c086bf173a 0x14343338cd10dca 0x4b441b464b8c96))))) (q (q (q (q (w 0x334610382668ccf 0x262332c6650bfd 0x87c1228191006e 0xd8403883431442) (w 0x145c1f584c899ab 0x28040bd4cd989d6 0x2efc1ac8a0719b7 0xd0a66ec4ed17e2)) (q (w 0x4fc5904cdf843e 0x14003814a9643 0x1b34578877a99c3 0x1d8c3b987070ee2) (w 0x3396110858699c7 0x2d5403882450131 0x33a620d80a299cf 0x14245898ce70011))) (q (q (w 0xc8a589c997006e 0xabc4a6834703e2 0xd0c124816a99cf 0xd8466f4ceb86c2) (w 0x149c45080a299db 0x23141c580370056 0x133428187cd19aa 0x32c15b8221048a)) (q (w 0xd041a18171019e 0xd840388ceb19da 0x2bba266c143035a 0x40408b4cd59202) (w 0x335401f8037097a 0x5bc15384e70a02 0x50c1af80cd0682 0x1cfc3fe863e99ab)))) (q (q (q (w 0xc9c62a87450dfa 0x143c0a984c1002a 0x33c1df84bc99df 0xb9c06b81130236) (w 0xd041b7828d04ee 0xd241b544bd8c0e 0x1c2401e84bd19e3 0x133467787410fee)) (q (w 0x143c325814319aa 0x10844bb8938897b 0x50c30385b10846 0x8040fc8cf11273) (w 0xbfc41a831f0352 0x143c0a1864b097a 0x3356252889a897b 0x28ba677c9130af9))) (q (q (w 0x33b40d04cf3810e 0x265c3cc8b251626 0x19ec31f4cf59052 0x33b4589865b030a) (w 0xb740a98327035a 0x2c3c59f4cf79052 0x181c679827719ee 0x317e67a84a518be)) (q (w 0x33de051841b1901 0x21c0388ceb021a 0x33545414cf9802a 0x9dc17f8cf9164a) (w 0xd041b782af055a 0x50c62f82ff132e 0xbfc67880150982 0x50c260801518be)))))) (q (q (q (q (q (w 0x19ec252863e9507 0xc8c34d865b030a 0xb741938cf304ee 0x33da62fc1530686) (w 0x33ce34d8cd580d2 0x196c0c2867b18c1 0x9dc0438cf319aa 0x317c1a4836d04f2)) (q (w 0xf418e85091052 0x50c26080151506 0xc8c0838bde9507 0xf4517827704f2) (w 0x1f9c676800d03c6 0x265c04388291626 0x1c1c3ba87730ec6 0x24e41e08976820f))) (q (q (w 0x9140b8810d0146 0x2d541b0807119d6 0x1df4083831d0e12 0x12f44cb8a830eea) (w 0x143c00a864b0286 0x4361678720820f 0x1d3a1e0cc550029 0x41c00a83c118a6)) (q (w 0x5ea1e0c1071962 0x330463844bd823e 0xd7425184a11902 0x1c8c36d8c6509fe) (w 0x21c12f876f0f2e 0x2fbc08383c1002a 0x41e0838cbf020e 0x97e002800702a1)))) (q (q (q (w 0x5b21e0c1330e79 0x44a49cc501019e 0x64c6554a83819a 0x314e0a0813d17df) (w 0x1d3a62fcc550e79 0x1d1437e873f183a 0x317c39b827b18aa 0x326260ec9f3002a)) (q (w 0x31863c48c5f89da 0x15f2427c84f0f45 0x233431f4c6593f6 0x1d443ab84a505ba) (w 0x18fe26087610e02 0xc640bd8c6513f9 0x32041b580e9083e 0x1c8c3cb876f14e6))) (q (q (w 0xb740818351010e 0x1cdc00a827b04f2 0x1062632c0150c7e 0x624665837106e6) (w 0xbdc66b828d065e 0x29cc1b580d705fe 0x1cdc1a88087094a 0x3074287863f18ca)) (q (w 0x41e00a810713e6 0x18fe0bd811f0f79 0x307600a87bd810e 0x10540de83a90731) (w 0x81c02882670832 0x244c1a18c8d0cda 0xc9c23c834906ba 0x14343b2870b0efe))))) (q (q (w 0x130c20a4c65823e 0x39c66d4c718a2e 0x32665038c8d94e6 0x1c8c3cb876f06b2) (w 0xc0464c4cab810e 0x1e5c3b78cab06d6 0x1e243de80870e46 0x1d3c00a81070a1a)) (q (w 0x16bc62d8b3e9933 0x47c20d8341104a 0x32ae303817b18e2 0x3e43c487990692) (w 0x21c28687bd04ee 0x1ef600a81071932 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,1425454),(26,18943527411179467740962517548528091202),(32,116561924137097),(33,8966104026352293486731),(50,8670956099179688181899),(51,663563669154990303189645033482),(53,8560118009301034123417),(59,252231819058208793),(89,8117414157133615882380),(104,15052993570294320398402),(118,140212952265807278160991804337182757601304),(127,8486502191785355919560),(131,1004420376325988383),(132,396364600662482975),(133,936836692953890865),(134,1103507265045233832),(164,102265051635847),(166,119859250954395),(167,125903880405126),(171,1115162498626862568999740453831568170053509146),(172,12215058489),(191,133606435250206),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209362531),(219,17248731222),(225,102158438020457321854566470),(226,10847144907794660253702),(227,10847144912192706764806),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(244,6241755206),(247,1378133375638200343),(265,10994520702001000833034),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(278,837765199746654346),(279,1053958323832209555),(280,1053944578930204810),(289,299611716010184109129430458397),(303,119859250946183),(308,100067437764751),(310,792729753094504583),(327,13282196221657587449894),(330,117570471193471488694116358),(333,11289668611578937106450),(334,11289920813158069854226),(335,11289920815357093109778),(337,828762948898046099),(341,517972787932479526),(346,837769598330101906),(347,1089971177462849682),(348,1089973376486105234),(353,1058448728716075162),(367,2213875032562933686298),(396,36269877760486248263516184),(400,12416630936),(401,792727553399939208),(446,14794739153262386675778),(460,12027736550504451858438),(474,17181663447),(479,140752052625584),(480,6863008500583537827867),(482,1094503917571219657),(488,59380809179178),(490,247615514018863101733507317766),(492,12175328519691929477130),(495,56630755123222),(498,8634076146023963771018),(505,8120918041),(507,10402127894),(510,129207784546474),(513,1153050163037995180),(531,2028466291749516060052333485178886),(533,284756435538809090376894529542),(535,109413756493959),(538,12470404365078758055954),(539,12470512451469814947858),(540,12470512453668838203410),(560,1094503917571096746),(562,999919527894032538),(565,133605831123122),(569,977391082450165909),(596,1067482319941329108),(603,2434136767347830231678982132613144),(606,10402127886),(614,4523519615875526993670438468690073),(616,119861063278730),(621,8670987648569959596187),(636,15052993575241854238749),(638,128657490935875),(643,14832844956),(644,100616656593031),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,15637995687),(679,128106460790951),(688,1621353597059530792),(689,1621361843598065704),(693,128108541313192),(695,127008761258150),(696,11289920815357093109783),(702,1837523629790265410),(704,14362542169),(705,636374631107183155799016226963),(713,269902968788123804504984715298),(716,1058458625931436205),(718,130307833036972),(742,9003029036946714148894),(747,67128468243458542767206983551720685602),(752,297140974714950986839901093940),(754,16443408564),(758,16616688732437931716369072554770653190),(773,14351864145614343323654),(774,66528171671602),(775,14499438098204019736582),(776,14647012050793696149510),(777,14315123789751604543522),(778,2312442300355490579888528234397714),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(784,117570471175457090184601610),(788,3350811),(789,30225064172451068622733346),(790,9445800447509408383147),(791,14794739135668052885538),(792,1515580),(793,3187043),(794,846779546028261515),(795,3186983),(797,102158511920029105136517204),(799,842199521751719950),(800,3186987),(803,3350827),(805,122607224758425),(806,1058470171944239243),(808,3186995),(811,3350835),(812,9039940540592490430638),(813,80273610948675),(814,8744598960837414461610),(815,3187015),(816,14647165200672710262850),(817,3318091),(818,287234129338191203542279716930),(819,136128068440738034159215693611858126782470),(820,3318099),(821,16443408573),(823,3187019),(825,14942313105852063088706),(826,117660227911766),(827,3187027),(829,80273610948709),(831,15302557905),(832,80273610948638),(833,1035908187906162790),(837,8966180598543021744346),(840,127008761372873),(841,8523395679932774531207),(842,1089951383434608754),(843,14026506328),(844,702641815480746012),(845,80273610948728),(846,16443482301),(850,684627416971264024),(851,1089975025887764626),(865,117657945710681),(879,3357699279667662995487),(892,8929066404872709161106),(893,914334090999840907),(895,819735405792378934),(897,837749804301860922),(898,1089954680358510679),(900,963869287847886934),(902,981864992377716826),(905,96768768655499),(906,7822338331537795268742),(908,77379886567516035832447176),(910,837771247530205330),(912,1026919683100868776),(914,3959881757),(916,102266258800666),(920,846779546028187787),(921,1058449279075721355),(922,63475173277808086433841299),(923,483376),(979,125359158403281),(980,126454038577241),(981,50031738740758),(982,1094503917638443206),(983,1026940026482163865),(984,100617260548153),(985,1026940026280878283),(986,1094475876802961555),(987,73450766883216111613165715),(988,1058448728514674830),(989,463901001410535466),(990,67404514309509599717728287),(991,842270998598623371),(992,828762948495417479),(993,8523395679932774555783),(994,50031738740750),(995,481917598943272974),(996,8120885328),(997,1044962120431952007),(998,1094477525801844870),(999,282280554095039643588122443794),(1000,66524144877606),(1001,2454431560583041301546289728946210),(1002,3959881776),(1003,16443408569),(1004,126457864577158),(1005,1062978716085379211),(1006,1062978716488294539),(1007,30238650343438),(1008,1035943925054292115),(1009,483384),(1010,1044962122311065775),(1011,963850593868234838),(1012,55314591967526261657600136),(1013,999917878962176135),(1014,707150362641645626),(1015,2028448957264014187371642338213922),(1016,1040432131049119914),(1017,1094495120471548102),(1018,98410317701146),(1019,117659958689849),(1020,1040432131183337622),(1021,5973401630),(1022,117659958714422),(1023,14315123807345938333762),(1024,133606032556210),(1025,16309330098),(1026,103366643826827),(1027,8191340775807120490643),(1028,824241204979908742),(1029,1058448728581857446),(1030,1062978718233223343),(1031,8486331036855090659496),(1032,1094504467595583658),(1033,127006881996969),(1034,1040432130981970062),(1035,393245),(1036,133605830852786),(1037,1053905541636317214),(1038,1089999759597133854),(1039,116560246309013),(1040,16309330130),(1041,999917329071677587),(1042,8228184706213609676950),(1043,9445795941710489321640),(1044,842274297670213779),(1045,1094498966547349654),(1046,8523368653936024666248),(1047,129206173802669),(1048,481918149437284378),(1049,481917598876016666),(1050,102816753819802),(1051,2028448957264014187361744988487686),(1052,2028404384168011861222355525255174),(1053,2170465435547780508135207559380998),(1054,792700062186053688),(1055,66528238559257),(1056,7852679198),(1057,102816283836477),(1058,481917598876090382),(1059,1062977067220025414),(1060,8633913992245169733770),(1061,121510196510876),(1062,10201014327),(1063,1053944579064004651),(1064,129207784661197),(1065,73146875104243433854066857),(1066,463901001343385614),(1067,463924642386993199),(1068,129207784136843),(1069,129207784038539),(1070,11878752312),(1071,8191345281055680061587),(1072,103915594293390),(1073,517946946456313882),(1074,16617195862012337758510131421869432850),(1075,7416487435123968778406),(1076,102816283836459),(1077,1094495120404332698),(1078,999917328870465671),(1079,68916963067816319242567830),(1080,9445795941710489583816),(1081,100615380688935),(1082,12416557208),(1083,544999332425170969),(1084,1035929630799093894),(1085,69519986937908557633470598),(1086,8486326530506415587462),(1087,16616688732438838669006218255830958086),(1088,11326598117525976858630),(1089,73446708122085549928800294),(1090,1094477526070509718),(1091,1094477526070542490),(1092,8966117539351138853014),(1093,68916963040788673358667911),(1094,133605831188693),(1095,8966135555399117086874),(1096,999917328870744214),(1097,1153050163038257356),(1098,3959832618),(1099,1094498968359362743),(1100,124807925784691),(1101,66528171720760),(1102,6107578442),(1103,517964540790104090),(1104,127007620407462),(1105,1099011915513651410),(1106,8634076146574324023500),(1107,458781),(1108,109412682498185),(1109,414381198463688735),(1110,140751448440937),(1111,1153035861937020953),(1112,481935743770681373),(1113,58830449500202),(1114,69823878608786598065922194),(1115,9445777920164080517293),(1116,9039999095084496076970),(1117,32437673631766),(1118,116004383023174),(1119,6107512858),(1120,3154370586),(1121,1099011914909311159),(1122,133605831114962),(1123,8966176068551893532811),(1124,56630755123282),(1125,9596821526),(1126,720925),(1127,7785513051),(1128,1777755),(1129,98410049232918),(1130,1712220),(1131,11326751249810657181730),(1132,47832447049754),(1133,127008761110697),(1134,129207314784426),(1135,720969),(1136,745560),(1137,8120926233),(1138,3691380761),(1139,1810520),(1140,972895731106103367),(1141,69521204589670402100478086),(1142,824256049930616982),(1143,950360688727310483),(1144,745552),(1145,1153050162971148489),(1146,8966176093294126874824),(1147,1044962122311319752),(1148,3959767066),(1149,123615875086320927760302090),(1150,140753327726768),(1151,999917878961135639),(1152,1777756),(1153,8191340772507713495179),(1154,1712216),(1155,128101225758808),(1156,67103500542356449185382427),(1157,101167352135815),(1158,1712219),(1159,391843957598208031),(1160,1062978719844090060),(1161,1842027227269890082),(1162,824241750708305944),(1163,2028456387322249135360833805762570),(1164,58829979246621),(1165,65289927187896921448718471),(1166,1094491271777910962),(1167,1450040),(1168,12507189738243388162054),(1169,58830449516621),(1170,8965919311140156309530),(1171,100615380738099),(1172,1450044),(1173,140753059315772),(1174,999920078253408339),(1175,67103500542341054143356950),(1176,8523395679382683443335),(1177,140749300375633),(1178,58830046847058),(1179,4280162597887810429010),(1180,66196547657538609962229900),(1181,7785381917),(1182,7785373725),(1183,66528171745309),(1184,70730351792736861997449354),(1185,792729753094414482),(1186,129208119345182),(1187,269902968788159846498022473772),(1188,259998239548003133278107533346),(1189,599233709365916789913845137612),(1190,1094477526137757862),(1191,8120885277),(1192,999917878961684563),(1193,103366642786331),(1194,999917328870269063),(1195,14462706768234112671750),(1196,282280555275775397087943393298),(1197,12027736550504988753992),(1198,127558852821031),(1199,13282200732404309229640),(1200,66528171884636),(1201,2028471242602572963445848871862306),(1202,299616250035536101286695469122),(1203,8966176092744169717970),(1204,124802355322930),(1205,1094504467595583690),(1206,1094503917571203273),(1207,1040432681274646678),(1208,125358554357960),(1209,140753327694000),(1210,7785119789),(1211,1026942225773822109),(1212,8966117539901095764115),(1213,8191327264457543041159),(1214,655389),(1215,8560329705972183711912),(1216,8929061901822569136274),(1217,1515568),(1218,1777744),(1219,8523395679932774801543),(1220,129200267509790),(1221,116004383023126),(1222,655437),(1223,8966117539901095518355),(1224,8929070911221921120426),(1225,522480785875066962),(1226,842273746773524627),(1227,842273747780214938),(1228,7969822195093433688214),(1229,517970588104065111),(1230,140753327489105),(1231,8966176069101918019757),(1232,1094498968963268755),(1233,140753059315881),(1234,14831943740),(1235,5839126553),(1236,1094478076094898330),(1237,991285),(1238,127008761045161),(1239,6494033124652764741768),(1240,73450729886136926427529384),(1241,94015492808778),(1242,8670987639222433071242),(1243,18943527329466054718489169284099817512),(1244,73450582312183786861117594),(1245,63228495716405),(1246,66528171753532),(1247,544992186337779753),(1248,47832447049742),(1249,2312442300960211771139970346336296),(1250,109408387129442),(1251,2434171435411844410366175868420162),(1252,8966176086144348250251),(1253,8966117537701804040339),(1254,16443449529),(1255,8966117537701803770003),(1256,14564376781),(1257,127557308907629),(1258,128107669012692),(1259,1094477525197996179),(1260,1099011913835520147),(1261,14757656497436332810258),(1262,463924643125338182),(1263,1089990971155439762),(1264,819754099772031030),(1265,8965964399367460831366),(1266,55617339480852336189235242),(1267,16617053857906804222975521130776256530),(1268,414381199000559645),(1269,846779546430816403),(1270,68613440138143526198296711),(1271,9482684910861561446542),(1272,846779546028163211),(1273,14362820694),(1274,100061531258905),(1275,991305),(1276,8120664089),(1277,123615100291544634567647238),(1278,753717),(1279,14315123789751940145186),(1280,122407096840658888262115334),(1281,4026966041),(1282,3959857177),(1283,14905419600110645796898),(1284,102816485294234),(1285,140753327751343),(1286,133605831155925),(1287,96768768655495),(1288,11745443982),(1289,1058449279075868826),(1290,1094503917571219669),(1291,8597223194671170576526),(1292,96218878656654),(1293,846779546430840979),(1294,8670987648019666911370),(1295,1058470171877130378),(1296,1094478076094660755),(1297,1049465169229701263),(1298,601707171482019217629267410998),(1299,1040428282691272873),(1300,103366643761299),(1301,50029859676174),(1302,128104850071694),(1303,6789226004248357232654),(1304,8191327264457341853834),(1305,1153051262415397037),(1306,69823878784448976383066262),(1307,103915862720668),(1308,103915862761628),(1309,599230082440861471039386992786),(1310,98416425255046),(1311,8966135548799832473746),(1312,63778855551021),(1313,8486502191235264069775),(1314,8486502191235264069766),(1315,69521425968616430548181126),(1316,1094498968963571890),(1317,1094498968963571893),(1318,16616688737389691836617105506075492358),(1319,73450582456316567458594962),(1320,8929066404873044705419),(1321,1040432681274695830),(1322,788210208669253766),(1323,1153049059768246443),(1324,8523413684433464967302),(1325,599232499111764944048062873734),(1326,2089335797133173826439968242941962),(1327,517946396499173414),(1328,2170465433432160332818455227334690),(1329,8597218688323166732438),(1330,2213875028714240466983),(1331,127008760782983),(1332,66528171851832),(1333,8523395679932774949014),(1334,4908892835657731691631724427624587),(1335,9003105565702706249862),(1336,56630687957006),(1337,3154370582),(1338,43985163116575),(1339,129207784284330),(1340,999914576467411037),(1341,7674638253419138211976),(1342,56630687907854),(1343,10469441566),(1344,163425616307353245215308726278),(1345,55617266144289887205113992),(1346,837768498281513018),(1347,8412526042313250930856),(1348,98967590600734),(1349,846779546095444138),(1350,846779546095444141),(1351,824256600088977543),(1352,133605830893746),(1353,102816283992218),(1354,12416606375),(1355,1040455773099180166),(1356,1094503917571063974),(1357,1094503917638443174),(1358,102816753819818),(1359,101716571013289),(1360,6862977020473640075402),(1361,842269349196808334),(1362,85772108242972),(1363,119856968712281),(1364,833266548525547670),(1365,837755298839748666),(1366,299616854350871959857212489762),(1367,58829979648070),(1368,58829979648014),(1369,73450730043779953600913542),(1370,968374537145409671),(1371,6107578394),(1372,14631010397),(1373,8486321992267675230262),(1374,8966104026349072146571),(1375,96768768688267),(1376,102816149790859),(1377,8670987648018593210506),(1378,1058470170803527855),(1379,127008962789590),(1380,1099011912359174291),(1381,1040455770549117063),(1382,96768768680071),(1383,6899893028269067485214),(1384,788221753809821830),(1385,96217066496030),(1386,96768768532615),(1387,828762948562706598),(1388,129207784300717),(1389,130303873360038),(1390,70729023428980979902275750),(1391,1053944579802652841),(1392,12081045534),(1393,7969898751338826875028),(1394,914332989407846546),(1395,58830046847002),(1396,1515579),(1397,8191345281055680061597),(1398,14630494238),(1399,65288783476248604570755208),(1400,284756435538732513787516280861),(1401,1026937276696076429),(1402,129204361732238),(1403,1094498968493523122),(1404,73146875099735434166681735),(1405,999919524135018579),(1406,517972787999858726),(1407,8744810635517526139046),(1408,77379997265995973963120808),(1409,57181517570086),(1410,96768767614991),(1411,851281496925184150),(1412,1058471821681836236),(1413,129207986045146),(1414,15772459226),(1415,17181745328),(1416,69521425955105635021537414),(1417,4624852434824613520148967676125319),(1418,1094475325906272403),(1419,792729752087707787),(1420,73448995856160252102828170),(1421,9482684926257677164683),(1422,8707921672960638042284),(1423,824254950284607626),(1424,7896048723000072126550),(1425,564555066033151200969620537478),(1426,98967590600824),(1427,58829979664410),(1428,1089988765688963158),(1429,1058449279075877039),(1430,981870491076845706),(1431,1058442681200779430),(1432,1049431082355728518),(1433,846779546229465235),(1434,968375087236792473),(1435,9445791439210306470059),(1436,1094498966815842487),(1437,1089970077414260853),(1438,124806650757288),(1439,8412557571359201657000),(1440,68915413320611904489603206),(1441,119857237393501),(1442,100063410806838),(1443,16241303582),(1444,1099011914909573335),(1445,8966117539351138852999),(1446,123615100178952994481725446),(1447,1012654900665982928595003260938),(1448,8191345281055143190685),(1449,8670969634171383144587),(1450,68915671624569631903293594),(1451,1058448728514674823),(1452,1094478076094898346),(1453,1094477526137757831),(1454,68915671629080378624622727),(1455,96218677297291),(1456,282280555275775397087943393307),(1457,11745443979),(1458,851276548451647627),(1459,968374535332282392),(1460,11745411214),(1461,968375087236792467),(1462,1040432681274720431),(1463,67103463356134325987549234),(1464,8080516174183870578843),(1465,127001244287006),(1466,517946396499173398),(1467,8375664084311025746090),(1468,1004423126850265222),(1469,1094495120404078731),(1470,810742502202212376),(1471,73753441168057331587858579),(1472,1053941280395296874),(1473,824254950418882710),(1474,1026919682631098536),(1475,1094473677444317352),(1476,981870484633411611),(1477,981870484633411598),(1478,8486484121854260568154),(1479,481935743770910751),(1480,69519950035413760782459014),(1481,96768767647783),(1482,963870386016215063),(1483,837753101695549498),(1484,1089954680828477532),(1485,70729023428980979902242951),(1486,85768014356507),(1487,6862891406993494630427),(1488,69518842685763405895426071),(1489,1035926881885814886),(1490,8929251051358054056050),(1491,1035927977906790439),(1492,8966144560948835467414),(1493,40686628233247),(1494,463918595341410335),(1495,391843957598109727),(1496,67103352950441142341681286),(1497,94011465785382),(1498,1824012830908153922),(1499,1157554312018534570),(1500,968367938397724810),(1501,26391433494559),(1502,65894279435249244284600468),(1503,8120623152),(1504,1099011913835569335),(1505,1157543865919889555),(1506,792729753027199111),(1507,1094498968963342483),(1508,122408203875023178735091778),(1509,2454431560583373378968413519839266),(1510,1026937276964479113),(1511,1040432681274515591),(1512,117659958689852),(1513,8966135553199758000274),(1514,123314898235231651372662824),(1515,63775701344301),(1516,6936696433977169445003),(1517,1094424741257109535),(1518,106994141370982229757845551),(1519,36573695689427838153588770),(1520,828762948562706567),(1521,7895994673756424454230),(1522,1058442681200525451),(1523,1058470169058599051),(1524,1040455773099180175),(1525,1040432681274704047),(1526,8120926293),(1527,828762946549137542),(1528,8120926268),(1529,1035927981732978822),(1530,91812912316438),(1531,96768768655375),(1532,247616118039010507887974088738),(1533,66526628151369),(1534,247605237079368113227076796450),(1535,32438948716573),(1536,96768768688143),(1537,140753327489116),(1538,30238650253319),(1539,1450043),(1540,7785373756),(1541,481918149437308975),(1542,213862125977699),(1543,122406174417886809864421391),(1544,265738769448411174),(1545,950361788171845811),(1546,963870386016665623),(1547,1062978718233125037),(1548,117659825217622),(1549,8966176092743229816966),(1550,102816014532639),(1551,247616118039010507888309690402),(1552,517972787932577842),(1553,8744810635517526138919),(1554,64684283546847403920375894),(1555,140752992149680),(1556,8117414155484147163276),(1557,117570471193478636257951775),(1558,15053083652733704405030),(1559,103916131229862),(1560,50031738871839),(1561,2028404384168196360188290884845583),(1562,1089956879851757596),(1563,819740902209036316),(1564,282270278373146871828672757766),(1565,14630715485),(1566,77379886576500692951097515),(1567,282277532887434866873424109578),(1568,8928926759743652298780),(1569,68915671624575129729958038),(1570,100066027831350),(1571,5839020054),(1572,1548336),(1573,792729752824963094),(1574,96768164479022),(1575,1825580289944514897476308764278790),(1576,10469703710),(1577,8080502667232071082118),(1578,47832447180831),(1579,3288653839),(1580,96218677100604),(1581,130304678666394),(1582,10133692430),(1583,50033618018335),(1584,981850695303389215),(1585,10402258975),(1586,2486825763544246456741857526037525362500550662),(1587,463045192032649977095921524766),(1588,10133692442),(1589,463924643527843887),(1590,117269494108169190139822114),(1591,1825580289944514910987658006249487),(1592,50033147994126),(1593,10469744670),(1594,5839069206),(1595,11677196314),(1596,6973711533609856630940),(1597,12550791307),(1598,211690075019395083),(1599,1049439880529387670),(1600,47834124771342),(1601,95663350341657),(1602,102816082665614),(1603,963870386016346143),(1604,100059182391311),(1605,806240550365814922),(1606,1002758937318772197031986585614),(1607,819738700904062999),(1608,129207784399021),(1609,47831910178841),(1610,66528171720729),(1611,100617059377294),(1612,67404514345549943823859743),(1613,463901001410535438),(1614,32437673631758),(1615,125356406628529),(1616,73148645865531383233241119),(1617,68915671624574030218207382),(1618,15369650290),(1619,1089970077414260850),(1620,1153035867306459305),(1621,310374574675834433584611797940916409589774),(1622,7181393946),(1623,50030933434397),(1625,129207784284203),(1626,66528171753501),(1627,68915671624570731414888598),(1628,3154403342),(1629,8120664119),(1630,8120664093),(1633,836881924263586380632608612425),(1634,16616688732437931900868038489257656326),(1635,1548473),(1636,15089981642829000548386),(1638,2250768515762013560846),(1639,2250768515762013593614),(1640,94011398602766),(1641,12214304798),(1643,8121000024),(1644,6107537434),(1646,20106601902532254200028863909207326726),(1647,846779545893945483),(1648,119857237680263),(1649,73148055830957290370228255),(1650,1062978719843836077),(1651,4929088578879388617042222359077000),(1652,792721504743784529),(1653,6899861494274374975636),(1654,842268248611438731),(1655,30226576909058900492615714),(1656,1548344),(1658,3793266213131874463259612398428280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2560127,get4 s2560127 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2560127 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c20d882519e9 0x5ec5158c71023e 0x1e243de836b05fe 0x3264043850d01f2) (w 0x1ef600a864b020e 0x5ea4ccc31d1331 0x29cc07180e718ca 0x1d0c00a808706d6)) (q (w 0xc245df827b0a1a 0x1ef400a850d0e86 0xdd466e4c65820e 0x12ac29a83d5113a) (w 0x22b404385f50be2 0x27dc638841b1972 0x29cc07180e702f6 0x17c2456c0870c0e))) (q (q (w 0xd9c4564c999266 0x546328c1d04ee 0x33441a148ad8f7a 0x5f408f8a01003a) (w 0x21c1ac8a0702f6 0x32646384cb18692 0x32c264cc60702f6 0x22b439f86fd0e8a)) (q (w 0x22b600a8c65183a 0x2fc2311c62301dd 0x31944568c1d89da 0xd6431748ad8f7a) (w 0x99c00e80ef0c4a 0x47c0538343040e 0x29cc13c827b02f6 0xb7404381030c7e)))) (q (q (q (w 0x3be385877f0692 0x21c3038b0f1955 0x1434077863f04ee 0x21c07c834908f2) (w 0x9ec5ef40ef802a 0x1dfc31f862584f2 0x3bc28687650e16 0x1ef44568015010e)) (q (w 0x3bc60e462f820e 0x18bc08387bd115a 0x333c0738cc481df 0x18be1a5808714e6) (w 0x1d8231fc50d0f11 0x18844ff47bd86a2 0x1cf40988301115b 0x5ec38087510eae))) (q (q (w 0x29cc1b6836b1862 0xa9459a4c65810e 0x30c43b04cab8636 0x41c00a863f1963) (w 0x18bc1b5463f81de 0x1c2c3b287430612 0x18be28687550efe 0x9dc50382c71931)) (q (w 0x1cf41848bbf191a 0x21c38087510eae 0x18bc632862f1862 0xcac615462f802a) (w 0x21c66789ff02f6 0xfac1ec432b8696 0x83c00f8419082e 0x19bc6158295025e))))) (q (q (q (q (w 0xdb418889ff02f6 0xd44043836b14e6 0x1d543bf870b0eca 0x260c51744178a1a) (w 0x10745e4466f810e 0xb1c63889f7140e 0x1d4438087291932 0xd9c13b80870eae)) (q (w 0x18bc20b866f002a 0x3bc31f8351002a 0x307420b462f820e 0x3bc31f862f002a) (w 0xc744b740ef820e 0x20144858190820f 0x10843d74417867e 0x8842cb82548c5f))) (q (q (w 0x18bc412463f80e2 0x1bda317c0f91332 0x3bc394c6e3177e 0x18443138136904b) (w 0x205c49a88bf015e 0x4de10883d309da 0x1bc2313c51b0a95 0xbfc589881d152e)) (q (w 0x174c44d81b30b76 0x81c37a852304c2 0xd041a1828d055e 0x1afc377850f0286) (w 0x1ba437b84a5119a 0x6442848b3e92df 0xd041a182ad0442 0x25bc399850f0286)))) (q (q (q (w 0x1bdc25288cd0d7e 0x1a024b7c6e90dde 0x8ac65180f501e2 0x28be5ac899f055e) (w 0x192c077896f0dc1 0x4dc042826492df 0x25bc372413784c2 0x2fea412c0ef104a)) (q (w 0x10ac263496f883e 0x260c17d442b8992 0x1b9c36e81370366 0x1bcc28686eb01f2) (w 0x2a2428d8ce4826f 0xa34150831d0b76 0x10aa589c2fd05f6 0x81c0428343023e))) (q (q (w 0x2c4c0d9826104ca 0x23842ff84af0b1a 0x1b7457688410dee 0x28bc37a80f90dda) (w 0x4dc28686eb0dde 0x1b8441286e50e52 0x31cc289413781de 0x143c20d81ab099a)) (q (w 0x17d42ad85b10806 0x181c37b8309094a 0x133637186e904ee 0x2096303859511f9) (w 0x15742d8857d0d2d 0x17d430d86f10ab6 0x17cc37a85df02fe 0x9e413b86071136)))))) (q (q (q (q (q (w 0x1bb437386dd04f6 0xc2434bc6f7094a 0x133437186e90dee 0x1b9432580ef0dc2) (w 0x16c2266c0ef026e 0x23f613b860711aa 0x23f2589c3930a95 0xd9c5ef48fd89da)) (q (w 0x2d6431685aa9793 0x226c2fa86f50ab6 0x181c37b84a51792 0x1ba413d827904ee) (w 0x18b637686e70dba 0x18b437b8bc90d2d 0x1b9436e86e70dda 0x18b613d82790dd2))) (q (q (w 0x4da5fdcbc91135 0x133407786e10c5a 0x18b62c68c02899b 0x47c1a182070af2) (w 0xf4c13b8607117e 0x143457686eb0de6 0x18cc5ee86f09857 0x177c37a89ff02fe)) (q (w 0x1bdc18485f11082 0x30ac2b688fd0ab6 0x143437586ed0dba 0x2f0437a4bdd8dc6) (w 0x10942f885d11082 0x23f45e489350ab6 0x1bdc37686e70dba 0x17c45178b469857)))) (q (q (q (w 0x2f24615855b0de6 0x2f7457686f711fa 0x1b9c37686ef0dd6 0x133428686e50dba) (w 0x1b8409b827904f6 0xd7c35f413781de 0x2a22266cae1102e 0x5b247ec36106be)) (q (w 0xd7c38447a78f4e 0x2b8661b86da945f 0x2d1e4f083091649 0x34004800f0d31) (w 0x3bc1a48cd297bb 0x24e433f4c2b826e 0x133401e80690146 0x20a463386810a1e))) (q (q (w 0x1afc47e831d0a12 0x1bdc25286ef119a 0x129462844cd8dd2 0x2fec37a4c378dee) (w 0x20a4633868119ce 0x23f418e8509007a 0x133413c827b186e 0x1b9c37686f7094a)) (q (w 0x3bc37086e90dba 0x1b9461581370c96 0x2fc437b44cd81de 0x1334286834915da) (w 0x334a09bc13701de 0x4dc07784cd86a2 0x237e25188de91fb 0x1dfc38587650fdd))))) (q (q (q (q (w 0x30ae03c809e97f7 0x144c302841d0b25 0x83c4db8c0a8a27 0x17cc44d86f30bbe) (w 0x9e413d8bc90d2e 0x1bdc1a884a50e6e 0xb7436e86e70dda 0xc9c4f980ef0dc2)) (q (w 0x100a34bc8fd026e 0x1e1247ec5ab04a2 0x299452f49b789da 0x304c2e34a65852e) (w 0x29944c44bc98b8a 0x1bb436e830901da 0xa3428d85cc81db 0x302c2bd84250b6a))) (q (q (w 0x174410783d3126a 0x5fc31788268b6b 0x210407686f50dc6 0x40c30382770dee) (w 0x18142c686ef08f2 0xd4460485b50de6 0x3b628686eb15da 0x144c371820913c9)) (q (w 0x1bdc2f58309062a 0x3b43ea82ff058a 0x2bb41a88c090b6a 0x143436e86ed0dd6) (w 0x192c07786e10d2e 0x9442c340ed826e 0x4de21284e281df 0x233a289c429106d)))) (q (q (q (w 0xf5c26545b58ba6 0x81c19a43d78262 0x18be1228b848b9b 0x6f457e464b83fa) (w 0x1b8604382668d2f 0x171a4c4c4a50be5 0x24d2532c2cb05ae 0x4944194c37884a)) (q (w 0x20ce3b086db0dee 0x138a5c3c721170d 0x21c37244e3879a 0x319627f89bc98a3) (w 0x2cf450f8b0b1709 0x242c078818e9617 0x52a485c2f705ea 0x1a82633c341100a))) (q (q (w 0x31ce35886ab1862 0x3c00680090e19 0x12cc3b04c8d8f02 0x1184125896a9933) (w 0x330655c8514997f 0x2a9a64ccc990d55 0x1b6a662c5810a1a 0xfcc37b4ccb89fe)) (q (w 0x333e06b8a7287e7 0x180a5d2cb871749 0x5e266ac77d1652 0x145427380df125e) (w 0xa444244a7894e 0x336e50688c4925f 0x32345c084ed1269 0x339609984c699bb))))))) (q (q (q (q (q (q (w 0x2a92673c5510939 0x12fa679cc991176 0x3f40ca4cf5878e 0x9dc5dd4cf781f6) (w 0x20ce41987a29777 0x33e63b08bff0db5 0x180267dc4ff1869 0x318c1a14cfd8ba6)) (q (w 0x3406115858a99ff 0x2d0600680091681 0x100a555caab0ea9 0x233436b4d038ace) (w 0x341e46686c89a0b 0x342636481270ea9 0xbea151c0f10545 0x1eac3674d0b81f2))) (q (q (w 0x32843c24d0d9176 0x2f763698bdc9a1f 0x112688cb970ec1 0xf0e04c809f0786) (w 0x2d2a598c2031661 0xd7c50d4b4b8a1a 0x323e16e8c8e9437 0x2cca676c13f19d9)) (q (w 0xa844dc4b338176 0x160e15985829373 0x18fa537c00714dd 0x2c3c413463f8512) (w 0x2c1e1688b06904f 0x2ab24a3c533128d 0xacc5bf4aad831a 0x164e299859296ff)))) (q (q (q (w 0x18fa43fc18b10fd 0x14d4556463f86c2 0x11a41c28940955b 0x28ea227c3e5089e) (w 0x2e124a0c955005a 0xe4c3784a3b8496 0x13741588ae49a27 0x1d8a572c5cf09be)) (q (w 0xab40c94c47988e 0x1d4e25287529a2b 0x209a4edc00313b5 0x33ec3004b019602) (w 0x8741384cfb8c0a 0x214e0d388529a2f 0x254268cc44509b9 0x22344624951893e))) (q (q (w 0x1022572c44515ca 0x2b74137406f80de 0x1c242528b2495bb 0x34763a987609a37) (w 0xe342df88730a95 0x21ce24b849b084a 0x2e1268fc2ad16d5 0x14744394d218432)) (q (w 0x349653c85149a47 0x2daa693c1c90e25 0x250c55e4d298562 0x2f9255ecb7b04e2) (w 0x3ec4034be58112 0x9c412483c2900f 0x34ae2e885f28787 0x34b629389b91031))))) (q (q (q (q (w 0x2212463c2af118e 0x27e2697c2af10f6 0x3ec43e4d3186a2 0x21e44ca4d33855a) (w 0x1a461448799052 0x21e607888789853 0x244c69aca0706d9 0x34de28a857d176a)) (q (w 0x348a69cc0f91011 0x2ce45f74d2381f2 0xd443af4d3b832a 0x17ac2e98d3d86d6) (w 0xbf406189809a7f 0x224034809e9a83 0x21ec4ca4d438302 0x1ac457886ba90f7))) (q (q (w 0x1a8c35686a10d3e 0x2bc43ce4d458d66 0x1e2c37886d50f06 0x642578c7170ed2) (w 0x351e1a18341055a 0x1ba2612c0f91849 0x4fc35f4ce399c6 0x1bc43d587829a93)) (q (w 0x6040894d4b8eb6 0x125c4f94d4d8196 0x1a926a7c49f094a 0x1a826a8c0b9184a) (w 0x33ce06b80f919e6 0x1a8464c87ab154d 0x19326a9c0d701f2 0x5e448a4d558452)))) (q (q (q (w 0x34e4352491581ae 0x355e0c0816a9a73 0x356611382ad068d 0x67c0d181030649) (w 0x1f4a6adcd3917de 0x27e450285f5069a 0xf46a64d5d862e 0x268615889a09abf)) (q (w 0x254628a8951098d 0x72416981110649 0x34a44e582fd018a 0x31607d82b10892) (w 0x4460bc80d712a1 0xdac19880d7124d 0x27342e5492782f2 0x1bd4252899a8b97))) (q (q (w 0x231c37886eb0dd2 0xe042338b10939b 0x21042de446788a2 0x21f424b828d084a) (w 0x127c25986a101f2 0x21ca588c6f50a2a 0x145424f84b316ce 0x2f9a40ec6f5103a)) (q (w 0x168e2c386090b46 0x1bc45888225103a 0x2734576881d8a52 0x3e44fc86a09623) (w 0xd0411283491a5e 0x273458882af068e 0xd0c53b8c78939b 0x1b3253bc22b068e)))))) (q (q (q (q (q (w 0x1c1c3b187730486 0x2ae428a84a5095e 0x62c0c685be8487 0x10cc1f889e69623) (w 0xd6449b85ff0b76 0x1dcc3b18cd51652 0x13b447889378ef6 0x1ddc3bd87790a3a)) (q (w 0x238425284ab095e 0x31e619382dd16cf 0x13b466a4d61918e 0x1ccc1a488e1094a) (w 0x231c4e682431ac2 0x129446686ce8487 0x279a66ac2430ee2 0x16ec2dc855d0162))) (q (q (w 0x26ac27b85d30bde 0x1e1428e85151246 0x1dfc3b2832705ba 0x35863b884a50f06) (w 0x1ccc2c6834919f9 0x358467ec22b0b0e 0x14a4121878719aa 0x348c36c4243918e)) (q (w 0x127c25981271a8a 0x328455c85150222 0x1b5a578c01515e2 0x1a7c36a86d91a46) (w 0x44424f84b3024e 0x14a453b8ab90a2a 0x21ca650c243139a 0x335624f851d199e)))) (q (q (q (w 0x1e3c3b589b712c9 0x259625784ab19aa 0x11b41b0846902e5 0x125c4cc8b3f08a2) (w 0x1a407c818110fa 0x2c3ca86bb136f 0x1e344db87a899ab 0x127c2598cd512ca)) (q (w 0x2734005801511c2 0x259663d8ca10486 0x30224dbc03d0139 0xd2460e4cd58bd6) (w 0x231c4b28ca10e66 0x21cc4ef8a448e67 0x1e0c3c38a7301ae 0x29dc68789658a3a))) (q (q (w 0x1e0c3c385290016 0x2c4b2878494ef 0x90c39987830f0e 0x90c53b8cfd139a) (w 0x1ccc3c38529139a 0x1b3c55c8cb492cb 0x19a427b8434939b 0xa6c1a48655137a)) (q (w 0x16e414680b1067a 0xcf62e983270b76 0xcf428e85a30f09 0x1cbc11282dd1356) (w 0x11e4294878712ca 0x231c39987830486 0xcf6156887a8487 0x1ddc3bc851d126d))))) (q (q (q (q (w 0x145c25284ab095e 0x356a2d1cab90a2a 0x90c63c87339a66 0x13b4332851690f7) (w 0x24de3b187731652 0x238425284ab095e 0x90c399887b0ada 0x89c0c9834690f7)) (q (w 0x21ec63c89659ab2 0xd246a3487b8486 0x356c68f82ff06d6 0x34b243dc24310f6) (w 0x29de1578347044e 0x34ec53785d11811 0xd041a48a771a5e 0x21ee121887b055e))) (q (q (w 0x17bc18a855d1a6d 0x30762e9889b1356 0x1cbc3998771094a 0x1e0c385877f0eca) (w 0x31e643d87870486 0x17bc2dd855d13cd 0x248c2e989ab09ee 0x1d9419382dd0a2a)) (q (w 0x1e0c28e80a50efe 0x1dc461288729247 0x248c24f84a5154e 0x31e44b287850a3a) (w 0x90c38687830f0e 0x27e4358487390f6 0x29dc51088790692 0x90c43d870d10e6)))) (q (q (q (w 0x1b9c6ae86e48487 0x545398c730dba 0x13ac27480d701f2 0x35c6a548738a2a) (w 0x21ee25288e090f3 0x21e2233c4671489 0x21ce005846710e6 0x12cc43ccd5308cd)) (q (w 0x2d8a439c00b10e6 0xcd438049238452 0x281a4f3c1890316 0x24d43794c738622) (w 0x32864a8813318f3 0x347407c8c37092d 0x13b44708b97093e 0x10946504cb58eba))) (q (q (w 0x13b42598d531a9e 0x32d443d89f311c2 0x281c1b74ca18486 0xfac33286730bd6) (w 0x13b44d5889d0a2e 0x109465ac4af0956 0x12cc68e8d531a9e 0x1d5c3a8870111c2)) (q (w 0x270a67ec0150ada 0x1b7465a4d0f84f6 0x4cc44e83730dda 0x354c6a78951084a) (w 0x27cc25984ed0ada 0x328467e88e1094a 0x349a67ec243002a 0x2edc5f34d1f850a)))))))) (q (q (q (q (q (q (q (w 0x248c67e4bb78452 0xd446044ca19942 0x64c40c4d238ba6 0x1a52693c1950346) (w 0x27ca691c7031a46 0x35161218d2d90f6 0x2a1414085970b59 0x1f64155831b0eba)) (q (w 0xe343ad875f1932 0x6cc0e4852b15d2 0x126c0618d4116d6 0x3ec470849f1a9e) (w 0x32841218d451ab6 0x3146ad452b99fa 0x33f42958d2d018b 0x1f4a295c2431942))) (q (q (w 0x26ac2f78601047e 0x13dc2e983510e6e 0x328628c851507de 0x1d543c1870b0eca) (w 0x27cc2528cfd8f0e 0xa140e4826e9a8b 0x35762cb8a329a97 0x26ac4de84af183d)) (q (w 0x35861a88c1d0e6e 0x1c2c3bf8765002a 0x358e3c387550f06 0x12bc27d831517f5) (w 0xdac300823f0956 0x1cdc65089ab137a 0x1c2c3b285d306a2 0x14ac3aa87870f06)))) (q (q (q (w 0x19a46614d658486 0x26ac13d8a071a6e 0x146428a873709ee 0x1dfc3b28cc3894a) (w 0x359e2d987550e16 0x2fec6b4c3a90a91 0x35ae38587650fa6 0x350e13b841b1a85)) (q (w 0x1ac46a187b50e19 0x2ae41b589f905fe 0xd4428a85190e6e 0x12946b380151a87) (w 0x35aa6b3c75513e6 0x9e413d89c304b2 0x1cdc4d584f706d6 0x14641f7877f06a2))) (q (q (w 0x1e0c2d982dd0a2a 0x17ac5da86029ad7 0x1cdc4d5836b140e 0x35ac6b6c4af06a2) (w 0x1c2c3bf8765002a 0x1f642d64d6b8eaa 0x180424d8a630b1a 0x12cc13b85eb1aa6)) (q (w 0x350c39b836b093e 0x35ac0628d1f06a2 0x14ac3aa8d651ace 0x2c53642438486) (w 0x27c46a3452b80c6 0x27c61f08a6c8fb3 0x1822531cd5912ca 0x30743bd4d439636))))) (q (q (q (q (w 0x120c62387770e0e 0x1db438f8bde988f 0x34da6acc5d317bf 0x16f41d8876d0e3e) (w 0x335c28c8d590bde 0xc441b6827b04f2 0xd1c1a4828d06d6 0x1a5269bc0630686)) (q (w 0x1a0c0c2865b183a 0x10941178d371acb 0x139c26f84e119ae 0x31626b7c0150a2a) (w 0x2c536805d00c6 0x18042ad89d29ae3 0xab443449d38bde 0x17dc3d086950af2))) (q (q (w 0x106c13b89d30ba6 0xf3428a851906da 0x90c3ec834909c2 0x1f641a48d7111ce) (w 0xd0a434c2431ade 0x27c2295cd470a56 0x19ec6b249f18016 0x139c3f084de9acb)) (q (w 0x274a3f0c5d30c06 0x9dc13c827b1ab2 0x1e4c28c836d0836 0x27c400a8d650fc2) (w 0x21a4531852b0692 0x109469b47e18486 0x145427384df09c2 0x1f841218733002a)))) (q (q (q (w 0x89402e8c5890d3 0x137c27084471ab6 0x1f641a4851509ce 0x1f863f0824310d2) (w 0xd243018c1f06d9 0x1d8c3b98b291356 0x12bc252852b0e0e 0x2e6414589b68a57)) (q (w 0x145c20d860d194e 0x1394270842509ce 0x15402d828d0542 0xd0c1a0821f00c6) (w 0x16f45ef40558486 0x10940318347051a 0x139c29984df09c2 0x9ec2f586030c02))) (q (q (w 0xd241b6836b04f2 0x54295873300aa 0x16e202ac7e10486 0x26f428e84e7125a) (w 0x1ddc3bd8b290ef2 0x201c63d8d5a8a57 0x1543ec83490a56 0x1f84252849f0486)) (q (w 0x2594113864c8a57 0x90c294852b00aa 0x14ae1de83a480ab 0x311c326c0d714b5) (w 0x1f86212801519ae 0x27e4434c5fb0be5 0x3582496c515062e 0x1adc35d86ad0d46)))))) (q (q (q (q (q (w 0x335c07c892d0d56 0x5400587e114b6 0x62c60e46ad80aa 0x26ac60f47e18c1a) (w 0x26de38b875b0e6e 0x1f843af871f1985 0x12041b883a9136e 0x335c28c851513e6)) (q (w 0x1f842238d648fc3 0x139c26f84250d5a 0x15400a84c10a2a 0x264c3ae46ad8486) (w 0x180c1a8875b0ebe 0x109427387e19a7e 0x1d724c9c4e509c2 0xddc297851d1ac2))) (q (q (w 0x27c630685b90316 0x1e4c3b6871f1ad9 0x14bc4db4a5b8ebe 0x296c2dc89f106ee) (w 0x1f862578d3f0fc2 0x3e44de83511931 0x109426f8d4f09ce 0x12944f98a5b0fc2)) (q (w 0x3e41f086a493e3 0x201c2598d4f09ca 0x296e24f84a513e6 0x16342738d3f0bfd) (w 0x1a52531c58509c2 0x19ec0c2865b1ac2 0x298a33dc6830e06 0x201c4f8867b07c2)))) (q (q (q (w 0x1ab424f84a513e6 0x90c02a80150a52 0x244c4ba861a8cf7 0x16e40c683770afa) (w 0x335c26f83b1084a 0x139c18883150bde 0x174c28a85191136 0x6cc6b48bb48d5b)) (q (w 0x81c106826f033a 0x17dc2f483cd0af2 0xdac4e984e1062a 0x9dc273841b1356) (w 0xd4439b85150a32 0x1e4c3b6871f0f42 0x17de356875f0f3a 0x2f42218bcd1a99))) (q (q (w 0x1aec17f83e10d2a 0x27e41b584df09c2 0x145446684e70db2 0x1ab43af83510f2a) (w 0x110e2fb852910a2 0x19ea2fbc0c311dd 0x110e12180550886 0x1ab602e80631421)) (q (w 0x14a43048bb71325 0x127c4038d5b0d5a 0x19ec22184a513e6 0x46202ac24300aa) (w 0x34ea1dec3b9077a 0xe4c4db4443918e 0xea433dc37113e6 0x145428c8cd70902))))) (q (q (q (q (w 0x231e00a89f3094a 0x1ab40ca81931055 0x110c4f9848301ae 0x110c4f984a5118e) (w 0x1384212844b088a 0x231e121805509be 0xd04225869d1781 0x2312477c2af0886)) (q (w 0x296c67985270a02 0x12cc4f98445092e 0x23bc28a849f094a 0x231c273824300aa) (w 0x15a402083ca80ab 0x110c47789788083 0x338c48a84968487 0x145424f84a50966))) (q (q (w 0x47c09f8ab9002a 0x23be470870c918f 0x23bc4bac13b1981 0x1dc42d1877a91df) (w 0x1ccc47784a51642 0x168e193805505ba 0x2bc4477c9cd0f0d 0x231c55c8453103a)) (q (w 0x1542d1800b027e 0x353c6a989f28b47 0x1e1a463c4a50966 0x335c3b28783183a) (w 0x30443c476591c2 0x129425988c713e6 0x168c00a89e70eca 0x2d8a2d1c055023e)))) (q (q (q (w 0x168c02a876580be 0x1e1c3f689cc90f3 0x356a463c32716ce 0xb7443c88c712ea) (w 0x205c366499380aa 0x24fc55249b7894a 0x125c07c86b10d76 0x4fc4a18277136e)) (q (w 0x168c02a800b00be 0x168e4c984b3093e 0x168c4638d51092d 0x129424f805505ba) (w 0x23ba2d1c9930966 0x2ae440e8ab90222 0x3042298d39027e 0x47c4c984b30b46))) (q (q (w 0x348c386411180aa 0x4444708cfc88a7 0x35440608d4e8b47 0x129425989f31a72) (w 0x15408888790b46 0x1a541ae8c648223 0x50c0a281470d32 0xccc1078d048b47)) (q (w 0x5240ecd0706a2 0x50440e887996c6 0x328240ec11f00be 0x1a5432d8683030a) (w 0x174c4e941858e06 0x9dc0f582350f9e 0xdb4199836b057a 0x106c66b83510662))))))) (q (q (q (q (q (q (w 0x29409e8d070a32 0x47c16e881d030a 0x1f8443c465b8b46 0x47c48a8d4f084a) (w 0x1f8602f84a50966 0x63c3818ae905f1 0x201c3f08d510326 0x127c25284b313e6)) (q (w 0x15408885a30cb6 0x216456187328223 0x1f9c2168ab685f3 0x47c4ba870d0d2a) (w 0x1dc22d1c52910b2 0x129425584af126e 0x4442b682f90b46 0x145217cc0550a52))) (q (q (w 0x253c3f345a3894a 0x50c0a286991ab6 0x14a402a885905f2 0x21ec6a242f98222) (w 0x358a32dc2f913e6 0x2d8c32d82f910e6 0x1f3a3f0c05500be 0x291432d4873846a)) (q (w 0x1f8422980c10172 0x33ea229c05505f2 0x8d415e83150b26 0xccc1b6833106d6) (w 0x146468383ef06a2 0x4f42b689e70a2a 0x14a442c811f030a 0x353c0c884da830b)))) (q (q (q (w 0x12cc4f98d51100e 0x21640c2849f094a 0x15408882f908a6 0x17c45c41118a52) (w 0x11ac060844d1ab6 0x15415788971186 0x359a0c2c5270222 0xbe60c281111a5a)) (q (w 0x444229c8e11ad5 0x13b44a844db830a 0x15432dc11f1aa6 0x6140888d6b05f2) (w 0x356a0c2c4db0966 0x61417c80550eca 0x272c2e58b6a830b 0xbe40c280bf0182))) (q (q (w 0x616293811100aa 0xbe605f80c10b9d 0x34ea26dc14115c9 0xd4449345cb828e) (w 0x129440e87030d02 0x172c304811f036e 0x44402a852705f2 0x136c6ad4765830a)) (q (w 0x61417c85cb0eca 0x61608880550a4e 0xd940d38a9d1361 0x17c09f8805105e) (w 0x136e1578d3b00c2 0x136c4f984a508a5 0x114e088818500aa 0x353c2e5c7b10be5))))) (q (q (q (q (w 0x17242e880b9067a 0x15422980bf0182 0x34cc26d44538222 0x2384259865a8ecb) (w 0x61422987651ad6 0x27ba229c0550222 0x196e030805900be 0x165c10e83e30b11)) (q (w 0x1f5c0e48385167a 0xbdc17e85c905aa 0x2fc05c80c105f2 0x114c304865b1a4e) (w 0x114e088818500aa 0x137446f867b1179 0x129428a84e719ae 0x11bc07f467b93e6))) (q (q (w 0x137428583810ecb 0x16242ca867b088a 0x349c030805f0282 0x61402a84db002a) (w 0x172a26dc4530222 0x5142e48d4f0ba2 0x172e05f80b90182 0x114c088805509b6)) (q (w 0x196c2e58d2689b7 0x61422984db0c12 0x1bca02ac0550222 0x1bac576811195ce) (w 0x114e52389f2830b 0x141226dc51d1165 0xfc4b845cb911a 0x2241918939013e)))) (q (q (q (w 0x19ee1438b6300d2 0x1ffa218c4310a25 0x266c46f83cf0942 0x394074860b175a) (w 0x1dbc391877d14e6 0x1e7c3d280470f2e 0xf3c6678466879f 0x15434d86f70f12)) (q (w 0x2eb21e7c0550e76 0x119e3be8a6d079a 0x16fc28e8d430f45 0x291443e8425051a) (w 0x1a6c2338a7301ae 0x119e3cf873b0f4a 0xb1414984290b79 0x23ec18c83eb01a2))) (q (q (w 0x37c5d68c8111be 0x21c3cb876f0e46 0x1934539442994e6 0x15439d86f708ce) (w 0xd445ed43cf879e 0x1e242218cb088cf 0xf3c02a873b0dee 0xf84313858a8887)) (q (w 0x81c42782590726 0x9e45d489c30efa 0xdac1b680d703d6 0x1dbc391832b14e6) (w 0x16cc39d87990f2e 0xf3c22182430ec2 0x1a6c37b879f05ba 0x136c3d1424380aa)))))) (q (q (q (q (q (w 0xa1c5b18be5040e 0x90c34d879f0f12 0x1a221e7c0550f4a 0xaac1478397052a) (w 0x9dc0f587130366 0xd4439b836b124e 0x1e8c28e8c7b0ec2 0x14a43d283cf1aaa)) (q (w 0x1bdc3cf876f0e46 0xa3e12180550d36 0x13b45c789230f45 0x1543b086f70f12) (w 0x27f411f8318879f 0x1df427384a70c0a 0x7ac3568abd09c2 0x1bdc39b836b04ee))) (q (q (w 0x29dc1e7876106a2 0xb7434d8243051e 0x35c19e424380aa 0x1cec37b824314e6) (w 0x1e24658828f80aa 0xcf602a873b0dee 0x7ac13c842908a5 0xdac1b680d7025e)) (q (w 0x21c1958a7302f6 0x1c8c16e828f0ec2 0x90c37b87970ede 0x1543d2879f0e76) (w 0x2eb43be428f867a 0x3ec5d4432b8f3e 0x13941e6832b079f 0x1cec147833d0896)))) (q (q (q (w 0x90c02a86f70f32 0x1b7c4328486851f 0x266c46f83930942 0x351c3de432b885a) (w 0x17dc17f836b0692 0xcac3be80fb148a 0x1e7c3cb87230f4a 0x90c052800b0dee)) (q (w 0x1df2195c0550f12 0x29dc062876118c2 0x2c02a86f70656 0x2d6a062c28f0486) (w 0x7e469042439672 0x126a147c27304ea 0xd74364432b8066 0x1c4a0433d86a2))) (q (q (w 0x110e11283468853 0x173a229c2770e25 0x144e15884a78892 0x1c62313c3dd09b9) (w 0x16a2326c8930a72 0x291a356c5390a76 0x51c270471981f6 0xeec1d2473b87ba)) (q (w 0x1ef6223885e8f63 0x1372313c6271149 0x30523f0c8a507c2 0x6f43e8481d991e) (w 0xe1422088a490cb 0x4a60948ae690fb 0x126a45ccaff0b5d 0x1baa45ec02d0052))))) (q (q (q (q (w 0x34c435048c798f2 0xc243f148df8dee 0xf4c5ce84c891df 0x248e24f88e6922b) (w 0x2c223fac7f51249 0xe0428249258a6e 0x4cc3fa493786fe 0xd4427384cd1273)) (q (w 0x101460385ae927f 0x149c44685050802 0x1bdc31287369283 0xd4437686e70dba) (w 0x22e24a8cc310c4b 0x254400a828703ae 0xb40c84971864e 0x9cc13787130932))) (q (q (w 0xa1c5f581d705de 0x17244a882b1002a 0x1004282846908ea 0x24fe49f894112e2) (w 0x24fc4a0cbf10f11 0x256249fc4e706a2 0x172a2c7c96f0b1e 0x172e3458525080a)) (q (w 0x26646ae8cab170d 0x133400a818101f2 0x1896377862511be 0x107420f89fd0bc1) (w 0x3024470851708be 0x24e431285068d17 0xd4449f85cb09ce 0x1f1420688aa8c4b)))) (q (q (q (w 0x25061a88940927f 0x1812312c4e70c4a 0x302409a85dd0b1e 0x1bb42d988c70fea) (w 0xd4423c86f70de6 0x139c1a8893909ce 0x24e604380148b1f 0x8fc2a285e90fa9)) (q (w 0x25bc1ea8947072e 0x227409a85dd0c0a 0x1bdc37887f51812 0x339437686e70dba) (w 0xfec2c2851b06a2 0x11a428283e9080a 0x15b42e580ff084a 0x181c49b84e70b1e))) (q (q (w 0xd445f841358c4a 0x139c09a894087ab 0x10042028870826b 0x1c05d88ea8b1f) (w 0xc2c0dc82e88bbb 0x1c7605d871c8c4b 0x4d23eac4e70a2d 0xe7444541359246)) (q (w 0x1e8c47186b88feb 0x2a9c28a488b926a 0x25461438c269283 0x14e4410848d0aa5) (w 0xa1c4b949718a6e 0xc4430949738c0e 0x25ee07e897a92eb 0x264e4108c370f21))))))))) (q (q (q (q (q (q (q (q (w 0x19624ccc15906dd 0x5ea32cc8c3055e 0xcac697499b9856 0x864390432b910a) (w 0x69468149b18552 0x272e56a8692936f 0x29ca4e6c73113c5 0x4b457349d381ba)) (q (w 0x12ac257841d12b2 0x1d844708517126a 0x16cc27384790dca 0x278e09a875d0eae) (w 0x26c61a189b10681 0x2d824f3c9cd159a 0x231c0c289ef8956 0x266a4f8c6f70dda))) (q (q (w 0x1a2a0b1c11f02c6 0x58c4f3834917e2 0x106c20e841f13e2 0x238428b899309fa) (w 0x283a0b1c4e70b66 0x6444a1468b83b2 0x17224c9c13f0276 0x1c4c19b81910892)) (q (w 0x2c924cdc1cd144e 0x139c34e899b17e2 0x27341b0835f0692 0x1a76143868b1326) (w 0x1d524cdc50713c6 0x141c09a899b0d3a 0x107c4f885148d3b 0x23a24cdc517083a)))) (q (q (q (w 0xf4c49a8419084a 0x278e255895891d3 0x1c6c3c787a3196a 0x35c0bd812d11d2) (w 0x13f424f83af083a 0x11e428a851714e6 0x131227ec0870b66 0x266a262c497084a)) (q (w 0x542d9847909fa 0x2212474c4e70d3a 0x279e0ed899b81fa 0x26a402f813b0321) (w 0x7fc04c49f196b2 0x10744fe8bfa941f 0x9ec13c84ab095e 0x1d0c5df85150a2e))) (q (q (w 0xd245f84a478f12 0x1e2452389e713e2 0x139c474872f0eaa 0x1a7634e8507026a) (w 0x23a627389350eb9 0x222c0c0828702c5 0x4d428388e908f2 0x149c44688c5084a)) (q (w 0x231a0b1c4e70d3a 0x149c462842509fa 0x22342738163002a 0x27a0b1c69d0a4e) (w 0x60438682870116 0x101c5f883490e62 0x139c28289410802 0x90446b44fd8f12))))) (q (q (q (q (w 0x17fc301829f0abe 0x20642e882bb0be2 0xba414680a90b8e 0x1d0c18481bd0fa2) (w 0x112427e872f0cb2 0x16cc27388c50f12 0x1d54385877f111a 0x1a7429381630f06)) (q (w 0x6520b1c507026a 0x123c44242418276 0x1a761d087ca89fb 0x1562445c283144d) (w 0xcfa46bc3a103b2 0x27343e6813b0322 0x4fc12048e98e62 0x2506676800c8483))) (q (q (w 0x28a4e6c2250321 0x7942a349e782ca 0x18cc489836f0a42 0x19943ff80d10bd6) (w 0x10741ad84ab0fa6 0x27dc5f885151356 0x139c2e5875b0a2e 0x1c040b1856d0b66)) (q (w 0x4d43b087510eae 0x289e3ef86aa8a43 0xdac13b83491515 0x10141fd880c948f) (w 0x9c40e58ad0901b 0x3574390828504de 0xaa4159860714b7 0x11d423785c901fe)))) (q (q (q (w 0x2034282892508d2 0x58c11389370b96 0xc24441446f8a42 0x1d9623487649107) (w 0x562085c10b06d1 0x2cf408582ff1236 0xd041a4835f02ca 0x131c693811f117a)) (q (w 0x3fc21284490b86 0x161411588d109ce 0x101c1fd85990b12 0x1d942828401080a) (w 0x172c49b85210a0e 0x2e8437840ff82c6 0x42e17382e5037a 0x42c35489f50a29))) (q (q (w 0x11d42e4828d02b2 0x3b42c7850508d2 0x139c00a80ff0c0e 0x58c2e5893708de) (w 0xe1c1c4850481ff 0x73c6558b3c8217 0x33dc1958885097e 0x16642c4822b0e66)) (q (w 0x141432c840507f6 0x58c2e589370eca 0x11a423a8bc082cb 0x594303858e8657) (w 0xcac282810b126e 0x3fc0b2c1630b96 0x3fe290846f0216 0x1412085c2771765)))))) (q (q (q (q (q (w 0x24dc3c087650b1e 0xda607f81630b96 0x1ac2200c22714b5 0xacc20080ed00ee) (w 0x11d42e4828d0552 0x1e042c7850508d2 0x1bac2e589370e86 0x1d540b1830906d2)) (q (w 0x3fc3c48743026a 0x6f437086ea86d3 0x20342c4872f040e 0x1d94282840507f6) (w 0x58c49b85cb0f06 0x3fc3a181350eaa 0x5921b4c3690c0e 0xda41958505101a))) (q (q (w 0x3fc0b181350eaa 0x4d6523836e81ff 0x58e4d4805f16b1 0xbf455a80fb0321) (w 0xcae67c86f682cb 0xbda1b4c63114a5 0xfee6218b3f153a 0x52200cb650c69)) (q (w 0x9c400a4407851e 0x2e5440e86e288d3 0x12fe07989ce88df 0x1b92282c393090d) (w 0x141e37586f3122a 0x14863aa8a2b0d91 0x9c22c7c02b03c1 0x2e7a2ccc26f1446)))) (q (q (q (w 0x1c222e5c1790f56 0xa421446598432 0x12b425880d08853 0x1cce5f580148e5f) (w 0x9bc54b821d0a45 0x1ba406c27f0d16 0x13ac28b406f8b36 0x94c0b9481d883a)) (q (w 0x1c662868718922b 0x214a48dc14316a9 0x2bc41b492583f2 0x79c526493788b2) (w 0x98c053804f003a 0xb040be817b04ca 0x159c18e806a8583 0x13fc49d406b83a2))) (q (q (w 0xdbc160836c9277 0x273e0058b168583 0x27d60b6810f0145 0xc6c6534a2380e6) (w 0x1161e38044948f 0xdbc1b581e51225 0x51405e83e4878f 0x754156818e949b)) (q (w 0x156252dc2fb05ee 0x174c43b4a6383ae 0x29b618d82f690ef 0x101a53bc1450a1d) (w 0x1e8a203c079010e 0x245914aa78a3a 0x295c50c4ab7801a 0x172c3aa4a578502))))) (q (q (q (q (w 0xfe44884ad19a1a 0xa0454643f98b0a 0x2ba60e48ad695cb 0x2bc647b83b70aa5) (w 0x199a01cc0390145 0x13cc27884cb07ae 0x1b7c49a8395071e 0xb2c2e4438f87a6)) (q (w 0x874077439585ae 0x14d429785b881df 0x6240c6857a87af 0xf5c1b8838e89e7) (w 0xf4c279842d0dbe 0x244c5ea889a871f 0x169c2a6826e87af 0x22c01b80a089e7))) (q (q (w 0x1f9c59089ea8b4f 0xec07a87e88ccf 0x1b7e60c80a28077 0x27cc0a188d10ee1) (w 0x31a44c1811a8fd3 0x23445908037023e 0x27cc0a187710dd2 0x234633f80a28ee3)) (q (w 0xdc3ba80cf02be 0x4524c1c2771642 0x1dc44c187e918d2 0x2c8401b811f0dd2) (w 0xd84517477193e6 0x260e0c087708fd3 0x452047c08f0f4d 0x1e9e03c86e918ba)))) (q (q (q (w 0x46c03481f911a1 0x33c3ba8101033e 0x60401e87a70196 0x28c1e58af28203) (w 0x46c0fc82010cfe 0x33c0808029005a 0xf40c087750f4e 0x1c1c3b982c08203)) (q (w 0x159c2d847078ec6 0x1cc21080a28ec7 0x23c067867e8843 0x156c2fa408f8302) (w 0x1fdc04785b10ee7 0x260c0db87750efa 0x5b2047c101093e 0x1c1c39641018196))) (q (q (w 0x1e404782770506 0x2414050408f8dd2 0xf40d381811832 0x1f540b74707811e) (w 0x28420d836b0692 0x60408e82ff03f2 0x127c0478983007a 0x1dd433f411d8e0e)) (q (w 0xf2a3d3c11d019e 0x46c0cf838b0062 0x7e40fe806900e6 0x32c3d380a10136) (w 0x1c1c24f811d019e 0xf40c08775011e 0x5bc4918aee811f 0x33433a87e9106a))))))) (q (q (q (q (q (q (w 0x1dd41a089b1056e 0x19d404787e90302 0x6043b88037000e 0xd0c3338658823b) (w 0x6043b8811d0e62 0x47633a808f0fd2 0x5ac0658cdf0fcd 0x19d404787e900e2)) (q (w 0x199a1e5c1810ee2 0x1c24066816b00d2 0x23c3f481810ee2 0x1ba21e5c3cb0cea) (w 0x47406b872d14e6 0x1c433f809a823b 0x1dd406780cd0e12 0x248c08a409b8302))) (q (q (w 0xdc08e809b02de 0x19d404787e90796 0x45204dc1810ee2 0x5ac273808d1202) (w 0x23c3f4818102de 0x47608e809b0cea 0xdc28b841b0dbd 0x1f9c02d83428797)) (q (w 0x1c40b884e70796 0x47406580cd0e12 0x23c3f4809b1306 0x1abc047c6750302) (w 0x47604786cc8137 0x2f421e5c25d05d1 0x135c22646598692 0xd042e7846b0182)))) (q (q (q (w 0x1b32226c2a914ca 0xdbc1ae83070136 0x9ba04dc74106da 0xada2c7c2710b1e) (w 0x321c37442b78186 0x1b7e05486148ccf 0x4d230ac2bf0c29 0x23c2374707844e)) (q (w 0x1dc645386cd05d2 0x25223d3c26b1515 0x1fdc2f847d583da 0x197420147e98ab6) (w 0x1fa4201465d8b56 0x6dc33a82270432 0x17cc04786c28fd3 0x1b3459487410612))) (q (q (w 0x23e3be8b291276 0x15e204dc2770135 0xa1c2c746c387a6 0x476453811c91a3) (w 0x199a09cc0ad0271 0x1ba208ec7f7023a 0x1534139807902f6 0x47c5808609089a)) (q (w 0x2a2c4d882270e12 0x6dc08e801515ca 0x196433a808f0eea 0x17445648be2889b) (w 0x2a2c1128a2d0fd2 0x1df432c8675011e 0xc243b84659889a 0x19643968741037a))))) (q (q (q (q (w 0x11342b387770efa 0x30f432e444d8136 0xd1c09d83648cb3 0x72c0d387cd0fce) (w 0x108c47a8be50b1e 0x16ac2cb8b2b0b62 0x113432c822704de 0x1cb404d81b7011e)) (q (w 0x1baa047c675023a 0xd7c543409b82fa 0x10b4593411d86c2 0x20da216c7430e96) (w 0x22ac0558457009a 0x5ec00b8cd913d2 0x14541d7812502f2 0x83441c444d8a2e))) (q (q (w 0x5ec199804b002e 0x128c068465982f2 0xd4430244a18942 0x9b613b826c8cbb) (w 0x1bd2333c3090ec1 0x164a33ac74d1382 0xa5c19a472d87ea 0x121c22b8438866b)) (q (w 0x17b40bd4741890a 0x39c1808305069a 0x17b60be836f06da 0x1884198834b0c25) (w 0xa54636477182ee 0x21fc3b8817905ce 0xd34182807d0106 0x17b61b6836f0bda)))) (q (q (q (w 0x2c0a2822f07c9 0x1dc60c08ae2845f 0x89c13881f10f71 0x1f9e07a8c248eeb) (w 0x45a03bc30700ed 0xbda3f4c1190122 0x13923fbc31b0542 0x1c82272c4e11096)) (q (w 0x352c13788378502 0x2bec24148398542 0x89441c484b8a2a 0x2a5c249855890ff) (w 0x51c09f8ab88927 0x241611385869157 0x24ee30383b501fd 0x29b24a4c2cb14d9))) (q (q (w 0x181c4ce4983854a 0x27a625283de933b 0x52517c27f0029 0x299603c8087190a) (w 0x2b8e0f988351709 0x2a5c0028a671541 0x72456e4aa183ae 0xc44424aef950e)) (q (w 0xac4974af38066 0x2b8c59e8800925f 0x7cc1578887048e 0xbdc17e89a905a2) (w 0xce45b84801855e 0x28ee29d8a3a95f7 0x29242228ce70a4d 0x29be0058a6e9613)))))) (q (q (q (q (q (w 0x3462403c50d100d 0x14343de4b178a1a 0xa8e18d82a28f7b 0x1c62590c0071a65) (w 0xa2c0354719800e 0x4a627a812880d7 0x29323fac37f0fe9 0x1ab44384a4d8016)) (q (w 0x1d961c087648d5b 0x177210ac1890429 0x14c43ea45dd8186 0x1061c080408fab) (w 0x288a438c375126d 0xdd421849378302 0xf0e0d283c286eb 0xf1a218c1810cf5))) (q (q (w 0x1f6c50c43c7830e 0x9c233dc21d0b2e 0xe0c3fa47db844e 0x288e0058abc8feb) (w 0xf0a020c4230081 0x50421843c384fe 0x10c6128859c8847 0x1b8a221c1470885)) (q (w 0x9e43ea459d8612 0x14160758504957b 0xd5c02480191871 0x270446c8baf121e) (w 0x315c5d74b2386d6 0x2ca613b8bf6964f 0x18ba595c0e3053d 0x2640ba8283019a)))) (q (q (q (w 0x1ebc08a40998302 0x2640af8b5580e6 0x60401b833f0682 0x5ec03c8087002a) (w 0xd4c520409981ee 0x21c68b801482bf 0x2c34006435380f2 0x19fc2d74a419616)) (q (w 0x2d865c585209617 0x141a290c5210dc9 0x141e55c85211716 0x238c37b45218a1a) (w 0x2d9647086ea91c7 0x14341f9c3f30dd5 0x216c3ba4b678d42 0x8a4254881096d7))) (q (q (w 0x235c3d681931717 0x1124246843d0b8e 0x2b0a5c7c8a30a4a 0x2e2c3d64b6b96d6) (w 0x259c224848d0346 0x235c2868b0d0bc6 0x26b45204b8b8a4a 0xa144db4b9595b2)) (q (w 0x192c2d44b9d8c0e 0xff42ca83f90b5e 0x1d8c20d8a7487f3 0x2a6c3d681f1071a) (w 0x165c00a8a410ace 0x14344888607172a 0x12620bfc17f070a 0x192e00283a5199e))))) (q (q (q (q (w 0x8b250fc50d143e 0x8b612b8a1f0c96 0x1a8437b8d310dc9 0x95c076822d0c97) (w 0xbbc0168498845b 0x347c1398ad70322 0x541428d4b0392 0x177421e82af045a)) (q (w 0x28341c0846b02fe 0xe1448885971482 0xfcc350422d8a1a 0x1ac406e874285df) (w 0xbbc53988cf07e7 0x2dac00a80ed0b1a 0x28fc48885971482 0x14340bf85dd045a))) (q (q (w 0x11ac50683850702 0x5fe21e85c50ba2 0x1ac43c4883f0e85 0x20fe2ff822d89da) (w 0xb4019828f0231 0x233e07b8499004e 0x89431a8bf31515 0xbac62b8bbe943f)) (q (w 0x30243c487430136 0x126450f80d70692 0x3b446783a50326 0x26e28685dd051a) (w 0x233e1a4822d0c05 0x193628b841b0c99 0x181c51f809b045a 0x11dc2e883850712)))) (q (q (q (w 0x14340bf843d0b8a 0x28341c0846b0bba 0x331418b85f28137 0x193461d84ed0d62) (w 0x14424464d8c0e 0x12641d2802d0066 0xabc32680ed01f2 0x28341c283810136)) (q (w 0x10f42e285d108d6 0x2e1a04dc50d02fe 0x64c08387130502 0xe2428980f903ae) (w 0x26c07688d708d6 0x1fa4100831e8c9b 0x2fc218fc5551092 0xcae1958a1f867a))) (q (q (w 0x2a5408b81811572 0x28fc00580bb063e 0xa3450680ed0c9a 0x10f42e2847708d6) (w 0xc7e04d850d02fe 0x181c64f862d107d 0x17442358389045a 0xc7c286843d0b8a)) (q (w 0x5340298174845b 0x21c290405382a2 0xc920a6cb67002a 0x1f945298089145a) (w 0x235c0eb81930926 0x1aac18b87608927 0x32646188cc48c5b 0x124c00a82ef0a2a)))))))) (q (q (q (q (q (q (w 0xc7c04d850d08d6 0x1d52116c22d0a26 0x124e27686b11a62 0x143418f822d1876) (w 0x9a46428b86845b 0xabc31a8a8b039a 0x2e744a04269844a 0x9a41a486031572)) (q (w 0x17441c488d70f9a 0x14340bf843d0b8a 0x9a6235822d0136 0x33fa18fc2af119d) (w 0xbc24c464d843e 0x26da41fc3a10ab2 0x19320eec1dd03e2 0x159c5b38b87063e))) (q (q (w 0x20fc3e681dd0aaa 0xabc13480ed002a 0x17440bf809b045a 0x10f4506846b0b8a) (w 0x26e28686070712 0x156452c88b516c5 0x26c46287cd091a 0x5fe15782b312e2)) (q (w 0x776038836102e5 0x28ac0bd86c7023e 0x14344e9874314ca 0x5ca116c2af1276) (w 0x9a61b08071097a 0x21c1348a2b0d3d 0x34c49d822d0d62 0x74c39082b30136)))) (q (q (q (w 0x541d0855912e2 0x14340bf88d701da 0xbac0828b6483a7 0x74c35086e305ca) (w 0xe8407685590366 0xa34157817f11ae 0x5fe04d8af70a1a 0x2044127859f0139)) (q (w 0x32fc42d822300ae 0x53453d817283a7 0x24ec12782530b3e 0x3b40a6422381da) (w 0x17c1448254845b 0x1b449d822302e6 0x944585406d845a 0x74c303806d049a))) (q (q (w 0x2fbc04d80d31662 0x74439081db05da 0x15640eb80ed12e2 0x12342a98449056a) (w 0x1792036c17f1032 0x1b42e2817f8136 0x1d7445886c880db 0x13b41f941d38eaa)) (q (w 0x290410e858e8447 0xc7e2f288c284d3 0x1bfc34089d30d49 0x112415985ce8b3f) (w 0x122424680408c9b 0x290404d838b118a 0x2c341fc89110b2e 0x2f221fcc50d0c0e))))) (q (q (q (q (w 0x7c4476448d8bca 0x100c1008c7e907f 0x181c462848f107e 0x13f444b483f834a) (w 0xfe404d883e89fb 0x209c57f80ec907f 0xfe40368607064a 0x13f617d84fd107e)) (q (w 0x13f2458c7371509 0x13f617d82ff123e 0x13f404d848f1189 0x212410d827489fb) (w 0xbc424785ce916b 0x86c48f8270919f 0xbfc0a681d5031e 0x144c40182f71682))) (q (q (w 0x1e427e88cf107e 0x33720a6c3f90a42 0x109411681d50786 0x148403c81830a1a) (w 0x9c460381d2845b 0x44094870283a7 0x74c10d86990e1a 0x2084390893903aa)) (q (w 0x148403c814d045a 0x20fc28983f916ce 0x462868ab909fa 0x86c5c089351919) (w 0x45c08c8097157e 0x63c17684250912 0x7540bf85c70b8a 0x2ae406a801101da)))) (q (q (q (w 0x144c1fc809b0a1a 0x4627e88cf107e 0x81c10d88951509 0x9fc45840d5851a) (w 0x354044827104ee 0x20fc28985c7031e 0x179427e80ed03aa 0x86c0a840d58136)) (q (w 0x4a6430827102e6 0x1c3434087c50e05 0x4a20a6c0790112 0x7540a6807104fe) (w 0x93412888268253 0x4a40ef825f02e6 0x2c92094c60700e2 0x4a45be8a851a62))) (q (q (w 0x24ec00880d501a6 0x144c286806d0136 0x26c18f84fd107e 0x3563038a568023) (w 0x4a604d80110919 0x34e06980b5094d 0x4a449d81dd0305 0xe2a0a8c09b01a6)) (q (w 0x145c20d84090072 0x92410f859f07ce 0x26c41a18015048a 0xe655c81ad034a) (w 0x2ae401c8a391805 0x2a4c62d815119d6 0x14341fc893b0c0e 0x34c094864d0022)))))) (q (q (q (q (q (w 0x29940bd40398136 0xfe401c811f030a 0x163a01cc1290a1a 0xe4076821904fe) (w 0x4403681a50252 0x1c4c045819e8073 0x1b6076828304e6 0x109441087210b9d)) (q (w 0x2e0464683d3113a 0xe428683f900da 0x208455b406d8c9a 0x5f400a842500f2) (w 0x3741e98a73113a 0x2e046468a8916fa 0x1f7c37f40d393c2 0x2b3c03c808b0d4a))) (q (q (w 0x4a614182730e26 0xf4c44e84251189 0x5fe35886b902a3 0x14340bf87df16cd) (w 0x61615e8c3882ff 0x5fe0bf808716cd 0x5fc3a181510e95 0x26c09480150a1a)) (q (w 0xe403680d30c9a 0x1b628683f90022 0x100a069c45712b1 0x4a630381f703e2) (w 0xe1c29c841b1125 0x4a46468b4111e2 0xfe4286806d0c0e 0x26c008848d0072)))) (q (q (q (w 0xe2c33f8ca88023 0x3e45c140398c0e 0x167437b406d81da 0x4a6333873c8137) (w 0xbba0a8c4ef0899 0x5fe07680151182 0x14345728343023e 0x33120e9c011167a)) (q (w 0x106c0eec51911e2 0x18bc07686070b5e 0x14dc0e982190496 0xdaa0e9c011167a) (w 0x16ac27980ed02b2 0xd2415785270b5e 0x181c1288a39066e 0x4459e81d306c2))) (q (q (w 0x77c292882683bf 0x74c1b08a3904a2 0x74e0088b3d0c0e 0xf8c22483851239) (w 0x20bc6708061032a 0x1434110833f06c2 0x4459e81d31526 0x126423885e483bf)) (q (w 0x9bc22485510b92 0xd84126814b165a 0x143410c87bf067e 0x47c0bf8a930022) (w 0x2cf40e9850d1526 0x5fe00881df0a4e 0x74e24484b91239 0x29ca0efc52504d1))))) (q (q (q (q (w 0x289c39e422d87e6 0x273c0ca42458f8a 0x60403880b302e2 0x2ae413f8c0284bf) (w 0x9fc293868b04be 0x126425c88b684bf 0x15340a6844901e6 0x97c56d81d90aa2)) (q (w 0x181c286893b04fe 0x1e22134c0ed0a4e 0x9a4138431f91de 0x24ec303825f1476) (w 0x2cf40bf80ed04fe 0x16aa12fc50d0022 0x91c128826f0a9a 0x181c293827f04be))) (q (q (w 0x97e0768011167a 0x3b412f827f03bd 0x97e0088b3d0a1a 0x2d8405980950b61) (w 0x94c128893b0c0e 0x9c40a68adb0a9a 0x149c345817f1476 0x4459e827f03be)) (q (w 0xc1c3f1414d8a1a 0x94e37186e50d42 0x53612f817f029a 0x91c0c880950165) (w 0x15342798a170e26 0x141c2d585af00e2 0x53413f85270d16 0x77c0bf893b0c0e)))) (q (w 0x14340088b3d04fe 0x9cc2a680d4812b 0x77c293809500f2 0x442868b3d04fe) (w 0x21c122822c812b 0x53604382448167 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1094498969232007348),(10,1425454),(26,18943527411179467740962517548528091202),(28,8412719716890383351977),(29,6752269527285920596103),(32,972889683188564137),(33,8966104026352293486731),(34,977373488317800582),(41,544759510679549847462451773586),(42,1035949972367917177),(50,8670956099179688181899),(51,663563669154990303189645033482),(53,127005875314841),(54,1004420926685913241),(55,8117504253868195029131),(59,30239925461017),(71,14362787926),(74,73450471757819584347234472),(76,310374076762963550628832755827369130057754),(77,12214280222),(89,8043618185733814476831),(98,8486502192882719604870),(104,15052993570294320398402),(105,282280555386464868729455443986),(106,1044957720841920654),(118,14966702233),(119,1058470169931014317),(127,133605495619799),(128,66496823744058005826723980),(131,1040432130579177622),(132,396364600662482975),(133,97318255058982),(134,1103507265045233832),(136,1053892896446726170),(142,68915745429563624255717533),(148,102266795671609),(154,102816082640952),(155,990912328102002771),(156,85232590958001442349342730),(164,102265051635847),(166,6863008534121125634079),(167,125903880405126),(168,30226503095057157787475997),(171,1115162498626862568999740453831568170053509146),(172,12215058489),(175,63778855542829),(177,1094478076094898315),(178,64986515114354248252702858),(191,8966122040749796524200),(194,282270278373169389826809610246),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209362531),(219,17248731222),(225,102158438020457321854566470),(226,10847144907794660253702),(227,10847144912192706764806),(233,73450471766844925543858329),(238,14966521936),(240,1035927981128999046),(244,6241755206),(247,1378133375638200343),(265,10994520702001000833034),(266,262473513392659557448776220682),(267,10994736881380184383498),(273,8043600154838671024151),(279,8634076146022420430995),(280,1053944578930204810),(288,1022419930287661190),(289,1094498966815826055),(290,6863008534121125502990),(297,102266796441630),(303,73450471757819584347177113),(310,788223404419375153),(327,68915671633582329186009230),(330,117570471193471488694116358),(333,11289668611578937106450),(334,11289920813158069854226),(335,11289920815357093109778),(337,100617461899411),(341,517972787932479526),(346,837769598330101906),(347,1089987120515678387),(348,1089973376486105234),(352,30225580676782081947459598),(353,1058448728716075162),(367,2213875032562933686298),(375,14630977566),(380,133605830647955),(396,36269877760486248263516184),(399,119852807708727),(400,12416630936),(401,792727553399939208),(405,102265051119666),(410,517946396431958042),(414,12483526717),(425,1058442681065398287),(436,1040432130981806140),(442,2332724718724998253256490438705158),(446,14794739153262386675778),(455,517972787127312415),(458,133604757184693),(460,12027736550504451858438),(474,17181663447),(478,7416487435122425118868),(479,140752052625584),(480,6863008500583537827867),(482,1094503917571219657),(483,224856839225383),(485,2066283061176164335631),(487,73450656243292862095245459),(488,59380809179178),(490,8120926267),(491,2454458798891347229626521123880994),(492,12175328519691929477130),(495,56630755123222),(498,8634076146023963771018),(505,8043600154838469697559),(507,10402127894),(509,68915671624570731549229206),(510,129207784546474),(512,842269349196906635),(513,1153050163037995180),(515,68915671633582328580923407),(523,6936818046012461826194),(528,923334691372900488),(529,8412701682147754451083),(531,2028466291749516060052333485178886),(532,8929224050653896237191),(533,284756435575738605669514952710),(534,70730204047590304023756826),(535,109413756493959),(536,130307833036989),(538,12470404365078758055954),(539,12470512451469814947858),(540,12470512453668838203410),(545,986391134678147211),(551,599233709365912283561411625098),(553,96218408640561),(560,1094503917571096746),(562,999919527894032538),(563,133596770164767),(564,96768432914478),(565,133605831123122),(567,117659959230487),(569,977391082450165909),(585,981886983549689949),(592,15052993573043837698114),(596,1067482319941329108),(603,2434136767347830231678982132613144),(606,10402127886),(607,8966117537701803794579),(610,67103352950408151153991754),(614,12214296606),(616,119861063278730),(621,517972787932651562),(625,990912328638873675),(626,8191340769209178357914),(636,15052993575241854238749),(642,463918595878346783),(644,100616656593031),(655,194620672491619),(657,16242262243),(659,15705358563),(660,16242229475),(661,126457192980614),(679,128106460790951),(688,1621353597059530792),(689,1621361843598065704),(693,128108541313192),(695,127008761258150),(696,11289920815357093109783),(702,1837523629790265410),(704,14362542169),(705,77682450086326068823122067),(711,8486322025807343861928),(713,32947139636544433371283490),(716,8597218666330316988586),(718,100063678767134),(721,8120926295),(723,7674638264415596781703),(730,66528171884635),(741,837755298705039382),(742,94012204007450),(747,67128468243458542767206983551720685602),(750,8486475169636828995731),(752,297140974714950986839901093940),(754,16443408564),(758,30225580726326076834594847),(763,116010826260627),(773,14351864145614343323654),(774,66528171671602),(775,14499438098204019736582),(776,14647012050793696149510),(777,14315123789751604543522),(778,2312442301262406305528384630046738),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(784,117570471175457090184601610),(785,118477903405421912725274630),(786,544992183451983894),(787,8634076146574324023435),(788,3350811),(789,30225064172451068622733346),(790,102264782405689),(791,1026919682966642856),(792,1515580),(793,3187043),(794,846779546028261515),(795,3186983),(797,102158511920029105136517204),(799,129205167038621),(800,3186987),(803,3350827),(805,12483493918),(806,1094498968694907027),(808,3186995),(811,3350835),(812,145657469730896578290034604044681771958290),(813,1157554308595802251),(814,7248511035),(815,3187015),(816,14647165200672710262850),(817,3318091),(818,287234129338191203542279716930),(820,3318099),(821,16443408573),(823,100608535552031),(825,14942313105852063088706),(826,1089971173032910862),(827,3187027),(829,129204361732235),(831,15302557905),(832,80273610948638),(833,1035908187906162790),(837,127005405601927),(840,127008761372873),(841,8523395679932774531207),(842,1089951383434608754),(843,4243233079294842822703),(844,702641815480746012),(845,80273610948728),(846,1044962121572802695),(851,1089975025887764626),(854,1153051262415667400),(865,59380809293866),(879,2312442300355490579888528234397719),(880,25841342136351),(892,8929066404872709161106),(893,914334090999840907),(895,819735405792378934),(897,837749804301860922),(898,1089954680358510679),(899,129205167054904),(900,963869287847886934),(905,96768768655499),(906,7822338331537795268742),(908,1035948325248360595),(910,102266997989527),(912,1026919683100868776),(914,3959881757),(916,12214206494),(918,32947139713105627036581922),(919,15052993573043099418649),(920,846779546028187787),(921,1040432681274703918),(922,63475173277808086433841299),(923,483376),(925,8191345281055344517259),(928,102158438020456770957393938),(937,963872582959571002),(945,1153048512159940777),(946,1035949974918717653),(952,7969898749689559433364),(953,128101225529400),(954,1058448728514699406),(979,6936818041613878354063),(980,126454038577241),(981,50031738740758),(982,1094503917638443206),(983,1026940026482163865),(984,128108541304966),(985,1026940026280878283),(986,1094475876802961555),(987,73450766883216111613165715),(988,1058448728514674830),(989,463901001410535466),(990,990912328974688403),(991,842270998598623371),(992,828762948495417479),(993,8523395679932774555783),(994,50031738740750),(995,481917598943272974),(996,8120885328),(997,1044962120431952007),(998,1094477525801844870),(999,282280554095039643588122443794),(1000,66524144877606),(1001,2454431560583041301546289728946210),(1002,31738066224962816346259490),(1003,16443408569),(1004,6936818045462168944774),(1005,1058448728581857422),(1006,1062978716488294539),(1007,30238650343438),(1008,8191345281055680200843),(1009,483384),(1010,1044962122311065775),(1011,824242854582894678),(1012,7969822186296669536399),(1013,999917878962176135),(1014,707150362641645626),(1015,2028448957264014187371642338213922),(1016,1040432131049119914),(1017,1094495120471548102),(1018,999917328266371207),(1019,842273747780182166),(1020,1040432131183337622),(1021,5973401630),(1022,117659958714422),(1023,14315123807345938333762),(1024,1094477526070411414),(1025,16309330098),(1026,103366643826827),(1027,986407080079843475),(1028,824241204979908742),(1029,1058448728581857446),(1030,8929264580848835207334),(1031,8486331036855090659496),(1032,1094504467595583658),(1033,127006881996969),(1034,1040432130981970062),(1035,393245),(1036,133605830852786),(1037,1053905541636317214),(1038,745549),(1039,116560246309013),(1041,999917329071677587),(1042,129207583219888),(1043,1153051262415405224),(1044,842274297670213779),(1045,1094498966547349654),(1046,8523368653936024666248),(1047,129206173802669),(1048,481918149437284378),(1049,1053944577856045103),(1050,102816753819802),(1051,8412526043962652614824),(1052,68915671624574580175487142),(1053,2170465435547780508135207559380998),(1054,792700062186053688),(1056,7852679198),(1057,102816283836477),(1058,481917598876090382),(1059,1062977067220025414),(1060,8633913992245169733770),(1061,8191340741713736687638),(1062,10201014327),(1063,1053944579064004651),(1064,129207784661197),(1065,8929061902373466005673),(1066,463901001343385614),(1067,463924642386993199),(1068,129207784136843),(1069,129207784038539),(1070,11878752312),(1071,8191345281055680061587),(1072,103915594293390),(1073,517946946456313882),(1074,544992183452057647),(1075,7416487435123968778406),(1076,544986688108601400),(1077,1094495120404332698),(1078,999917328870465671),(1079,68916963067816319242567830),(1080,2028471242300489109506482273075206),(1081,2312442299146564760276648040136722),(1082,12416557208),(1083,544998782669357081),(1084,11409645614),(1085,8120918103),(1086,8966171584196203208917),(1087,68915671624574580175454347),(1088,11326598117525976858630),(1089,8965662612559271223334),(1090,1094477526070509718),(1091,1094477526070542490),(1092,8966117539351138853014),(1093,127005338452137),(1094,133605831188693),(1095,8966135555399117086874),(1096,999917328870744214),(1098,3959832618),(1099,1094498968359362743),(1100,124807925784691),(1101,66528171720760),(1102,6107578442),(1103,517964540790104090),(1104,127007620407462),(1105,1099011915513651410),(1106,8634076146574324023500),(1107,458781),(1108,109412682498185),(1109,102814740209757),(1110,16616688722534411586584996290064736266),(1111,1153035861937020953),(1113,58830449500202),(1114,8633913992245639692430),(1116,77379886468413752138391718),(1117,32437673631766),(1118,999917878961627271),(1119,6107512858),(1120,3154370586),(1121,1099011914909311159),(1122,133605831114962),(1123,1053962165746810910),(1124,56630755123282),(1125,9596821526),(1126,720925),(1128,1035927981598785704),(1129,98410049232918),(1130,1712220),(1131,1040455773166362759),(1132,47832447049754),(1133,127008761110697),(1134,129207314784426),(1135,10201030686),(1136,745560),(1137,6174261273),(1138,3691380761),(1139,1810520),(1140,8965964399368870273158),(1141,69521204589670402100478086),(1143,8120655927),(1144,745552),(1145,1153050162971148489),(1146,8966176093294126874824),(1147,1044962122311319752),(1148,3959767066),(1149,123615875086320927760302090),(1150,1153050163038101680),(1151,999917878961135639),(1152,1777756),(1153,8191340772507713495179),(1154,1062978719843836079),(1155,128101225758808),(1156,67103500542356449185382427),(1157,828762948696744074),(1158,1712219),(1159,391843957598208031),(1161,1842027227269890082),(1162,71636972226331059042861204),(1163,2028456387322249135360833805762570),(1164,58829979246621),(1165,68916852234211894783967389),(1167,1450040),(1168,12507189738243388162054),(1169,1810649),(1170,8929061901823307538601),(1171,824191721117311002),(1172,1450044),(1173,140753059315772),(1174,8120893465),(1175,1094477526070321287),(1176,8523395679382683443335),(1177,140749300375633),(1178,58830046847058),(1179,544759209186050283942687490201),(1180,11677196303),(1181,133605629862103),(1182,7785373725),(1183,414381198933450783),(1184,8412557569709195894923),(1185,792729753094414482),(1186,129208119345182),(1187,32947139672586426409041964),(1188,851280947034923158),(1189,599233709365916789913845137612),(1190,1094477526137757862),(1191,8120885277),(1192,140752992149679),(1193,103366642786331),(1194,999917328870269063),(1195,14462706768234112671750),(1197,12027736550504988753992),(1198,127558852821031),(1199,13282200732404309229640),(1200,66528171884636),(1201,2028471242602572963445848871862306),(1202,71031291808897980798419078),(1203,8966176092744169717970),(1204,124802355322930),(1205,1094504467595583690),(1206,1094503917571203273),(1207,8120926281),(1209,129757339001007),(1210,117270269065076169429549090),(1211,1026942225773822109),(1212,8966117539901095764115),(1213,8191327264457543311495),(1214,655389),(1215,8560329705972183711912),(1216,8929061901822569136274),(1217,1094475326912929942),(1218,1777744),(1219,8523395679932774801543),(1220,66528238821432),(1221,116004383023126),(1222,655437),(1223,8966117539901095518355),(1224,8929070911221921120426),(1225,6899875013319594303622),(1226,842273746773524627),(1227,842273747780214938),(1228,12215058480),(1229,8966085996559346221191),(1230,129757338796113),(1231,8966176069101918019757),(1232,1094498968963309715),(1233,140753059315881),(1234,14831943740),(1235,5839126553),(1236,1094478076094898330),(1237,991285),(1238,127008761045161),(1239,6494033124652764741768),(1240,73450656103665879947215002),(1241,94015492808778),(1242,8670987639222433071242),(1243,1153050162970886313),(1244,8966135536155247419546),(1245,63228495716405),(1246,66528171753532),(1247,544992186337779753),(1248,47832447049742),(1249,2312442300960211771139970346336296),(1250,109408387129442),(1251,2434171435411844410366175868420162),(1252,8966176086144348250251),(1253,69823657410009290704806023),(1254,842269349062525062),(1256,14564376781),(1257,30239724134425),(1258,128107669012692),(1259,1094477525197996179),(1260,1099011913835520147),(1261,1338782651207984607975840436797446),(1262,463924643125338182),(1263,1089990971155439762),(1265,2454453842597238586166346861051922),(1266,55617339480852336189235242),(1267,66800826230520022209495176),(1268,66527366406166),(1269,846779546430816403),(1270,68613440138143526198296711),(1271,2454453842597238586166346861051931),(1272,8965964399369407144070),(1273,14362820694),(1274,4462667441651053942844626727805068),(1275,991305),(1276,8120664089),(1277,123615100291544634567647238),(1278,753717),(1279,14315123789751940145186),(1280,122407096840658888262115334),(1281,4026966041),(1282,3959857177),(1283,14905419600110645796898),(1284,102816485294234),(1285,140753327751343),(1286,133605831155925),(1287,6826088033726422433932),(1288,11745443982),(1289,1058449279075868826),(1290,1094503917571219669),(1292,96218878656654),(1293,102816485187731),(1294,8670987648019666911370),(1295,102265051357276),(1296,1094478076094660755),(1297,8966104026350548803723),(1298,601707171482019217629267410998),(1300,103366643761299),(1301,50029859676174),(1302,128104850071694),(1303,11879686190),(1304,8191327264457341853834),(1305,1153051262415397037),(1306,69823878784448976383066262),(1307,103915862720668),(1309,130304208887976),(1310,98416425255046),(1311,8966135548799832473746),(1313,8486502191235264069775),(1314,8486502191235264069766),(1315,73146838206245638688153714),(1316,1094498968963571890),(1317,1094498968963571893),(1318,8634076146022420242579),(1319,73450582456316567458594962),(1320,8929066404873044705419),(1321,1040432681274695830),(1322,788210208669253766),(1324,8523413684433464967302),(1325,6899911046515867697290),(1326,2089335797133173826439968242941962),(1327,517946396499173414),(1328,2170465433432160332818455227334690),(1329,1040455772025577647),(1331,127008760782983),(1332,66528171851832),(1333,8523395679932774949014),(1334,824258249557745814),(1335,134156727279763),(1336,56630687957006),(1337,3154370582),(1338,43985163116575),(1339,1004420377198420115),(1340,999914576467411037),(1342,56630687907854),(1343,10469441566),(1344,163425616307353245215308726278),(1345,55617266144289887205113992),(1347,8412526042313250930856),(1348,98967590600734),(1349,846779546095444138),(1350,846779546095444141),(1351,824256600088977543),(1352,133605830893746),(1353,102816283992218),(1354,12416606375),(1355,1040455773099180166),(1356,1094503917571063974),(1357,1094503917638443174),(1358,102816753819818),(1359,101716571013289),(1360,69823804974938738677637293),(1361,842269349196808334),(1362,85772108242972),(1363,1053908291220725859),(1364,833266548525547670),(1365,981886983817895994),(1366,4464639043075850993704),(1367,58829979648070),(1368,58829979648014),(1369,73450730043779953600913542),(1370,968374537145409671),(1371,8412526041763293757582),(1372,14631010397),(1373,8486321992267675230262),(1374,31738066224962816346284066),(1376,102816149790859),(1377,8670987648018593210506),(1378,1058470170803527855),(1379,127008962789590),(1380,1099011912359174291),(1381,1040455770549117063),(1382,96768768680071),(1384,981886983817388054),(1385,96217066496030),(1386,96768768532615),(1388,129207784300717),(1389,130303873360038),(1390,8633913992795529773222),(1391,1053944579802652841),(1392,100066027577372),(1393,68915671633577930871070874),(1394,103366643802285),(1395,58830046847002),(1396,828762948562706601),(1397,8191345281055680061597),(1398,14630494238),(1399,579424854020289055635369484460),(1400,1044962122311319761),(1401,1094484123408851079),(1402,129204361732238),(1404,73146875099735434166681735),(1405,8080525187430506422427),(1406,517972787999858726),(1408,9445786934507744886952),(1409,57181517570086),(1410,96768767614991),(1411,103916131229846),(1412,601709589444483044662576472214),(1415,17181745328),(1416,7718191139),(1417,56631426211878),(1418,1094475325906272403),(1419,1094495670428688586),(1420,73448995856160252102828170),(1421,9482684926257677164683),(1422,8707921672960638042284),(1423,824254950284607626),(1424,8486470650642897944723),(1425,282276625528874778159615303709),(1426,98967590600824),(1427,3209985700644453081103),(1428,96218407903247),(1429,757653760568581784290281644055),(1430,981870491076845706),(1431,1058442681200779430),(1433,103366643605651),(1434,968375087236792473),(1435,9445791439210306470059),(1436,1094498966815842487),(1437,1089970077414260853),(1438,124806650757288),(1439,8412557571359201657000),(1440,1026919682631073959),(1441,119857237393501),(1442,100063410806838),(1443,819754099772031033),(1444,1099011914909573335),(1445,1094495120471548039),(1446,123615100178952994481725446),(1447,1012654900665982928595003260938),(1448,8191345281055143190685),(1449,8670969634171383144587),(1450,4624921752212299321535707997118600),(1451,1058448728514674823),(1452,1094478076094898346),(1453,1094477526137757831),(1454,68915671629080378624622727),(1455,96218677297291),(1456,981886983817388046),(1457,11745443979),(1459,122609976147998),(1460,11745411214),(1462,1040432681274720431),(1463,67103463356134325987549234),(1464,8080516174183870578843),(1465,127001244287006),(1466,517946396499173398),(1467,8375664084311025746090),(1468,1004423126850265222),(1469,1094495120404078731),(1470,810742502202212376),(1471,9003105611335123452051),(1473,824254950418882710),(1474,1026919682631098536),(1476,981870484633411611),(1477,606664070164388092190322499759),(1478,8486484121854260568154),(1479,73753441172585123491274927),(1480,69519950035413760782459014),(1481,96768767647783),(1483,837753101695549498),(1484,1089954680828477532),(1485,70729023428980979902242951),(1489,1035926881885814886),(1490,1026919682631073906),(1491,1035927977906790439),(1492,8966144560948835467414),(1493,40686628233247),(1495,391843957598109727),(1496,67103352950441142341681286),(1498,1824012830908153922),(1499,1157554312018518155),(1500,968367938397724810),(1501,97309933486111),(1502,65894279435249244284600468),(1503,8120623152),(1504,1099011913835569335),(1505,1157543865919889555),(1506,792729753027199111),(1507,1094498968963342483),(1508,9003105606937009897652),(1509,2454431560583373378968413519839266),(1511,1040432681274515591),(1513,8966135553199758000274),(1515,63775701344301),(1516,6936696433977169445003),(1517,1094424741257109535),(1518,810742502202245148),(1520,828762948562706567),(1522,129204428857483),(1523,1058470169058599051),(1524,1040455773099180175),(1525,1040432681274704047),(1526,8120926293),(1527,828762946549137542),(1528,8120926268),(1530,91812912316438),(1532,247616118039010507887974088738),(1533,539769061058762446553242501160),(1534,247605237079368113227076796450),(1535,32438948716573),(1536,96768768688143),(1538,30238650253319),(1539,1450043),(1540,7785373756),(1541,481918149437308975),(1542,213862125977699),(1543,122406174417886809864421391),(1544,265738769448411174),(1545,950361788171845811),(1547,1062978718233125037),(1549,8966176092743229816966),(1552,517972787932577842),(1553,8744810635517526138919),(1556,8117414155484147163275),(1558,15053083652733704405030),(1559,103916131229862),(1560,50031738871839),(1561,2028404384168196360188290884845583),(1562,1089956879851757596),(1564,282270278373146871828672757766),(1565,14630715485),(1567,282277532887434866873424109578),(1568,8928926759743652298780),(1570,100066027831350),(1572,1548336),(1573,792729752824963094),(1574,96768164479022),(1575,1825580289944514897476308764278790),(1576,102258474082319),(1577,8080502667232071082118),(1578,47832447180831),(1579,3288653839),(1581,130304678666394),(1583,50033618018335),(1585,10402258975),(1586,66528171491357),(1587,8043627195683594010770),(1589,463924643527843887),(1591,1825580289944514910987658006249487),(1592,50033147994126),(1593,122105972343534686463975458),(1594,5839069206),(1595,11677196314),(1598,211690075019395083),(1601,95663350341657),(1602,102816082665614),(1604,100059182391311),(1605,806240550365814922),(1608,129207784399021),(1609,47831910178841),(1610,66528171720729),(1611,100617059377294),(1612,102264782659642),(1613,463901001410535438),(1614,32437673631758),(1615,125356406628529),(1617,68915671624574030218207382),(1618,15369650290),(1619,1089970077414260850),(1621,1094492919233421465),(1622,7181393946),(1623,50030933434397),(1625,129207784284203),(1627,68915671624570731414888598),(1628,3154403342),(1629,8120664119),(1630,8120664093),(1632,14631010392),(1634,122605747781721),(1635,1548473),(1636,15089981642829000548386),(1637,10469965917),(1638,2250768515762013560846),(1639,10133823519),(1640,94011398602766),(1641,12214304798),(1642,544985588664074297),(1643,8121000024),(1645,133605831155922),(1648,119857237680263),(1650,414381199000559647),(1652,792721504743784529),(1655,30226576909058900492615714),(1656,1548344),(1658,119311239938185),(1659,1022435325195247754),(1664,1058470170803527819),(1668,8043618171433854951451),(1669,968375087236694169),(1671,18943527329466054829178639826301583402),(1672,102264782684218),(1673,126449676247070),(1674,842273747645841542),(1677,963869287847886937),(1678,117660227149882),(1679,100617059377291),(1682,999914576467411032),(1683,133600461799558),(1684,1094492919300546707),(1685,134698295296056),(1690,14905419604508893634594),(1694,133053390143544),(1696,8929174493463661822102),(1700,842258351797813276),(1701,100617059385513),(1702,6789108968389319221384),(1703,8191300226913437425753),(1706,1058470171944280203),(1707,6936682921528952782988),(1710,1153050712659583149),(1711,6789163013784072274067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2560127 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25400a80b304a5 0x25612f817f0a1a 0x9dc0efc58d1339 0x1b9439b865d0a2e) (w 0x1e22129caed045b 0x1d84286835117b6 0xd442498bf084bf 0x1d5464c88e084d3)) (q (w 0x1434325825f04d2 0x9fc3898c8a84bf 0x75c3fc88b50562 0x9a607c80ed0a4a) (w 0x17940e9838111d5 0x3e422482b10b92 0x5fc04a825f04d2 0x9ba0e9c011167a))) (q (q (w 0xac413f867b163e 0x3b41348527043a 0x4404a8b3d04be 0x19ec0ca43c382fe) (w 0x3b41e18ab503a6 0x25412f82690a4e 0x2560088b3d02fe 0x33dc17e8b1904dd)) (q (w 0xa0c00881c9192e 0xa0c566417f812a 0x97e43383a483a7 0x16bc2d8857f0b31) (w 0x3cc0ac42698c0e 0x127c3aa84990fc6 0x1434224851911e2 0xa0c01c8381074a)))) (q (q (q (w 0x2540e980110a6e 0x177424c80b90586 0xe041d2819f0892 0xe4134841b03a6) (w 0x442928537104a 0x2541418be502fe 0x1494134841b130a 0xa0c5f2801102fe)) (q (w 0x3b40ee4039812a 0x25341b1417f8072 0xf0e0d281f70402 0x221c12081cf1335) (w 0x16ac1b283630afe 0x69400886070786 0x1f1466241cf812a 0xbec667864a86c7))) (q (q (w 0x73c0fb820116b2 0x3b42bf828b0b62 0x5fc20d8039002a 0x73e3038011012a) (w 0x181c2d781fd0b51 0x143453982ee83fb 0x1ea44e284988787 0x35c1f988e1093e)) (q (w 0xbbc1c5843d0786 0x146c286855b0ad2 0x3b400a85250a6e 0x73c2ca80110072) (w 0x2540bf841b03fa 0x181c0bf841b1346 0x23c43584039812a 0x181c14589b682ff))))) (q (q (q (q (w 0x25401c80110a4e 0x5d401b8b548023 0x6bc49d835f11d2 0x60400880cd01da) (w 0xb5424785c88073 0x441528b6d0ff2 0x5dc20688be812b 0x5d628b8ad116c2)) (q (w 0x100a0e7c28701d9 0x1a2c0d187130a9a 0x209a0fec1ab0a4e 0x181c5c7858f0afe) (w 0x73c0768011034e 0x4422489d88517 0x181c14581fc8787 0xf0c0e780ed0022))) (q (q (w 0xa34154832a83fb 0x2ae400881fd0b8e 0x5d43c441fd8a1a 0x9ca0bac22d143e) (w 0x149c24c87e90aa2 0x319c224864d01e6 0xb5416781cf02ea 0x145424f82d705b2)) (q (w 0x7f428680ed1572 0x78413941758022 0x2ee408c87e9006e 0x5d45c58be50b1e) (w 0xb6455c8515093e 0x3b40e781fd05aa 0x5d600881a70a1a 0x56428a88a71549)))) (q (q (q (w 0x5d62868ab902ea 0xaa412b80ed0165 0x5ba059c50d0022 0x60402941cf8302) (w 0xc7c3aa4053839e 0x7f628681cf8e86 0x1f44116c4670e79 0xa2c23387608517)) (q (w 0x44154828d03fa 0x91462b89988517 0x2efc39b8760848b 0x9cc5dc87e8859f) (w 0xb3c13b826f0e26 0xb34470849f048a 0x6cc05980150592 0x8b400882a90516))) (q (q (w 0x14340e780110552 0xaa412980110552 0x442059c0110a1a 0x47c17780ed044e) (w 0x94c1af8341067e 0xfca0e7c6eb15da 0x5ec20688bf0132 0x88a04cc1790a2e)) (q (w 0x2640bc80d70072 0x47c09d88050346 0x2cc0e7835f0682 0x24ec0088175035e) (w 0x2660fe80398a1a 0x1d74292828704d1 0x17242128ce5126a 0x7f628b841b0b8e)))))) (q (q (q (q (q (w 0x8fc111c7d30fa9 0x17fc16784ab0be2 0x1d440948761103a 0x174449f87010e7a) (w 0x145428b83af0576 0x3b40a68014845b 0x264276822d03fa 0x440ba80b3039e)) (q (w 0xbba01cc0390a1a 0x81c0ea80150dc2 0x69c28683fb13e2 0x6cc65581af0356) (w 0x123c17b82d105fa 0x2660088039054a 0x2f92059c3630a29 0x5455a81a3123e))) (q (q (w 0x32ac68880b3010e 0x171c29382ff0892 0xa9424782f705aa 0x21a2059c0390022) (w 0x30ec1b581dd0a22 0xbdc17f8cab0166 0xe400882a5091e 0x2eec2d840b38a1a)) (q (w 0x2542a680150cfe 0x6cc21e81af0166 0xb542e3860705fa 0xe4152848f05ee) (w 0xbbc04c80958022 0x4401c8cab0a1a 0x2d9c63380948133 0x112417b82d10132)))) (q (q (q (w 0x32ac152850d091e 0x5ca04ac0390022 0xbbc568806907ee 0xbdc20b80d719ee) (w 0x173c16a82d91a52 0x32ac04a83950b92 0x24ec0088039054a 0xa1441b40118a1a)) (q (w 0x25603981708073 0x162a04cc31306dd 0x22a2059c5851476 0x53604f809d0302) (w 0xc6c15187c117dd 0x734142820482e7 0x1d2407586f082eb 0x10e1f08042839f))) (q (q (w 0x28f405c81950b9d 0x1fac1f0849709be 0x7760088b17088a 0x120c2408393039d) (w 0x146420f857c83fb 0x8fc309422d8a2a 0xdac0f5860513fa 0x8d410a424586da)) (q (w 0xcc4197804f042b 0x55e1d7815684a7 0x186c064823d02b5 0x3261be80d10c3e) (w 0x27920adc28515d1 0x82613c8209069a 0x26ba11ecaad0aed 0x452134c08b006e))))) (q (q (q (q (w 0x342208ac11b05a6 0x21c234428b9712 0xc1c35842cf80f2 0xb661e0874285a7) (w 0x29cc03c8a2d0029 0x101c0be42ef82fa 0xcae57983a28627 0x7444a682010aad)) (q (w 0x21844a48ab686c7 0x4941a789268783 0xf9e36d87610787 0x27cc28681510f11) (w 0x1dbc1f3874f11b2 0x1d8409287970e46 0x4455941518db6 0x2e0c65b43e7800e))) (q (q (w 0xfe618b869e87ef 0xc144ff8c110c25 0xfc42ba43fb8602 0x2e43fc440787d6) (w 0x12e424b44178562 0x2ec2226c011087a 0x10f4008846b141a 0x1226426836a88cf)) (q (w 0x12363ae851d0eb5 0x3b2247cabb0e95 0x1a3c2b144938b1e 0x12e644788c4894f) (w 0x2552277c645042d 0xb0a279c50d088a 0x1e425e44fd8f9a 0x144e20f85168a0f)))) (q (q (q (w 0xf1650a83c50715 0x14863bb87c90f3d 0xbec17e8201167d 0x1c57c45638a72) (w 0x15fe18d8a828ad3 0x1d412a840502e1 0x30405e880080eb 0x2f6157889717a6)) (q (w 0x9561618a371425 0x1afa202cad50029 0x2ae22c2c11f11b2 0x29e22cfc4e709c2) (w 0x16ae3038ab9088a 0x126c1c68a750d7d 0x129455281b701f2 0x177636d8607093e))) (q (q (w 0x16413a81b30fa1 0x8944028343051a 0x1b1c1a486db067a 0x167e303859e8bff) (w 0x187e1a481630679 0x1b2436b88310029 0x1640a38461102a 0x15408f806100be)) (q (w 0x187c00286db0c0e 0xdac5da8c728c8b 0x5436483a70e6e 0x110440a88870716) (w 0x29e4031805d07ba 0x139c55c864509c2 0x1b2c36086d10da6 0x1436d860700aa))))))) (q (q (q (q (q (q (w 0x164468743dd8c3e 0x83c32e873706d6 0x221c36b80150d92 0x18c02e83e1102a) (w 0x181c02a82dd0da2 0x187c2d980050db6 0x1b32325c64507ba 0x1914325886b0b46)) (q (w 0x1452322c3dd0db6 0x1b6c325c36b19aa 0x191436783dd0c3e 0x1efc617836487bb) (w 0x19760eb887f100a 0x2c1c06b8a730d7d 0x236a333c01506ca 0x20141468b3f12d2))) (q (q (w 0xf7461a86d90cce 0x1b6c30380550cba 0x162232ec6d3000a 0x125c0db45898b2e) (w 0x127c21280d70ccf 0x14542de8179113e 0x51c4558d490d9e 0x20141a1828d023e)) (q (w 0x1b6c3038c350db2 0x87e1ee865d043e 0xd244de88ab0b3d 0xf7436c86db043e) (w 0x1afc40a8c76843f 0x1542cf811f00b2 0x26f400286db0c0e 0xcf41ee86d90db6)))) (q (q (q (w 0x167c3014059843e 0x87c19e805900be 0x16636d83dd186a 0x1afa10fc9bd0db5) (w 0x1b6432286cf1862 0x205400a86c9043e 0x15402c806300ba 0xf7636d80050c0e)) (q (w 0xf74443821f0db1 0x87e02c806300c2 0xf761a483430679 0x9e418889f717f1) (w 0x87c1b6836b04f6 0x17440a801507ba 0x15402c806100c6 0x181c36586c10da2))) (q (q (w 0xdaa02cc0050db6 0x139210fc05915c2 0xcf439d88ab0df6 0x139c55c821f0692) (w 0xf44339421f8c0e 0x2efc13b8a07107a 0x1b5c28a84ab095e 0x81c112822b002a)) (q (w 0x1b6c36586c10da2 0x87c02c8ae10d8e 0x5210fc33d06b2 0x17fc5df82e7115a) (w 0x1b6c36586c10da2 0x16457086c7008e 0x3524402828d06b2 0xcf41a4821f0686))))) (q (q (q (q (w 0x16602c8ae106d6 0x155210fc7eb036d 0x76453382730b4a 0x181c22584b887a3) (w 0x17dc57043dd85f2 0x262436d44b985fe 0x1744224859f8d9a 0x17fe25c80c30b8e)) (q (w 0x1744159833d1811 0x1b3c2ff85c50b9e 0x2b844c443dd87ba 0x1641ee86990486) (w 0x32cc36b45c58db6 0x2f742ffcc0b112a 0x75414682a5002a 0x3d417d85091056))) (q (q (w 0xdac17f83f915c2 0x1a642e286c9067a 0x171636d805907ba 0x2f740ea85ff0029) (w 0xfe407a850905f6 0x1b2419e86db05fe 0x1b243f18ae1054a 0xa3402c83dd0d32)) (q (w 0x17fe2e285d10b8e 0xdac322c5fb0a29 0x17142ff824315c2 0xf7434c86db094a) (w 0x111466045c580b2 0x3441e388828bff 0xe2c36a83e90fa6 0x3dc3fa844d0d26)))) (q (q (q (w 0x127c55284af0956 0x1b2c36086d10da6 0x1faa1e3c6db0c0e 0xf1c28a465d99b6) (w 0xd6c12186c715c2 0x111455c8359067a 0x1641ee86990cba 0x192c2e281b70c0e)) (q (w 0x197422286cf1572 0x181c02c83dd0d32 0xf1e36d85c5036e 0x3cc537847119e9) (w 0x1121eec495093a 0x782022c49d01e6 0x171601281f500aa 0x11629580450929))) (q (q (w 0xf76224860707b9 0x1140ff81fb04be 0x171402c86990892 0x1b3a022c6070db6) (w 0x127424f844511c2 0x11401380230936 0x127c2ff40458c0e 0x9c011849b093a)) (q (w 0x16ac28a41fb8c0e 0x17cc2e885c9017e 0x125c3db849f15c2 0x7fe22486db0c0e) (w 0x29bc5708aa51a55 0xf740ff80fb01e6 0x1b6c02281fb0d32 0xbec570404580b2)))))) (q (q (q (q (q (w 0xcf41b541fb85fe 0x7ec12fc88503ff 0x1256012802307bb 0x1b1c5b48c6b0d89) (w 0x1143668021092a 0x8601283c70a36 0x8436a87730aad 0x9401184a503f6)) (q (w 0x11436686db004e 0x2dfc3f186c88043 0x8434c85f30ba2 0x11436684a500b2) (w 0x2c9c4e040238db6 0x17442cf402586de 0x8434c804514de 0x9435f449580b2))) (q (q (w 0x1b1c022852b8d9a 0x8434c8495162a 0x2ebc35f449580b2 0x1b1c02286cd0366) (w 0x181c36d85c503ae 0x17142928023092a 0xf1c36d8607092a 0xfe43da8ae08047)) (q (w 0x8434c802305fe 0x1a62010c0590db6 0xfe45708bcf0f6a 0x8e02c86db05fe) (w 0x6da022c0f50d31 0x127c2528aa5097e 0x127224ac6db0c0e 0x12fe30384490f6e)))) (q (q (q (w 0x97e01181db04bd 0x1454198811f14f1 0xabc6a786c9067a 0x1b6c303828d0b86) (w 0x19942ee4557878e 0x8b42be85e70956 0x9ec48989f70a8e 0x1b04368836f06d6)) (q (w 0x15b428d86db0d96 0xbfc0d983c70a4e 0x754362855705ee 0x97e12f86d507ba) (w 0x1afc6678b690d89 0x97e12f802f0052 0x29bc36685d11311 0xac41e387f919ee))) (q (q (w 0x15401180590d32 0xf7636d860704be 0x17cc2e88b7f03fd 0x1254292802307ba) (w 0x181c12f869900aa 0x8e02c83c70db6 0x12540608d2b0b91 0x97e0118ae10db6)) (q (w 0x8c57085f30db5 0x87a1eec5c90ba2 0x87e303849f094a 0x131a2abc6db07ba) (w 0x14aa2cfc6cf1572 0x2b84363859f088a 0x14ae212811f0046 0x16412f86990aae))))) (q (q (q (q (w 0xdac42181fe84bf 0x97e12f802315c2 0x181c24f84a50ccd 0x167e3038d248aaf) (w 0xf1c12f85c30aae 0x8c36385850db6 0x60c64f80a08b0b 0x14643d782a90836)) (q (w 0xe8429383db03fe 0x137405f869912aa 0x1b4c2738ab914f2 0x8c57080590042) (w 0x127424b86db0aae 0x97c2e18585036e 0x155c28a8607078e 0xf1c36d825f0b86))) (q (q (w 0x2b8446986c68043 0x60e01080d70046 0xcf41a0852b07b9 0x2b841b581830692) (w 0x3dc34c40238046 0x2a9424a81b70307 0x1b6c0108023094a 0x3cc0c1402180b2)) (q (w 0xd241a0833c8047 0x1b6c61a8ab90c06 0x2f0c01084470182 0x25820c1c0590d32) (w 0x9dc41e85f11796 0xdac1b7835b06b2 0xcc36a8c3503f6 0x155c24d81830d26)))) (q (q (q (w 0x2a9425581b70046 0x181c36586c1094a 0x1b6c01086d900b2 0x10943064023893e) (w 0x1b6c0108c408307 0x11452d41fb8046 0x15a2022c0591052 0x294c02a41ff81ea)) (q (w 0x1140ff869901e2 0x7ec17f83f915c2 0x8402c86db0c0e 0x2fc011859e808b) (w 0x1a6425c80f105ee 0x1b6c1fc82ff00b2 0xa5446041fb95c2 0x7ec00982090c26))) (q (q (w 0x1b2c36086d10d92 0xc4417f86c50d7e 0x7ee57086db062a 0x186c01186cb0459) (w 0x1a6407a8b5d0466 0x1b4c1fc80591052 0x2b8417f804503f6 0xc4436086d1062a)) (q (w 0x8436c889b0db6 0x1c6a010c0230db6 0x8e0c4818d1166 0x280a022c0890d35) (w 0x2d5a02cc61b1226 0x1074111418983b2 0xb1c11d84630762 0xdbc2f985f50a32)))))))) (q (q (q (q (q (q (q (w 0x1db438f836b1732 0x7ee35d84b3062e 0x107c06841ff8f4a 0x1cbc28a851909d2) (w 0x9ec04c4209903a 0x5e405584ca8133 0x33c4ea4223825a 0x329c01d831d040a)) (q (w 0xac051857f00e2 0xee0ff8181006e 0x28212fc18113e9 0x32c08786950076) (w 0xe2a01dc1ff0302 0x281c01f867308aa 0xdac17f83110226 0x1a401d816f0692))) (q (q (w 0x1dec3d2867504be 0x35c3ca89370f5e 0x1db4160827714e6 0x5ec08f87930e3e) (w 0x7fc0c08739010e 0x146420f841d0836 0x5ba01dc51509ce 0x329a087c117198e)) (q (w 0xe2c01680710082 0xdc21080a10146 0x1022020c1810f2a 0xf41c58ca70b36) (w 0x27c051805d007e 0x334020869500d2 0xec08780cb019e 0x146428a841b09ce)))) (q (q (q (w 0x9dc53980d70f2a 0x1e4c38f876d0582 0x1ce4043817b023e 0x1ba01dc1ff0302) (w 0xe2c653807502ce 0x16c02e803f007a 0x1a54034809f0146 0x33c066867f0082)) (q (w 0x1060c087950196 0x244c5de845501a1 0x145c2898349083a 0xbfc273897706d6) (w 0x1043b88117021e 0x1e540c0803b093e 0x9dc53980d703fe 0x1c7c3b682c104f6))) (q (q (w 0x21c0bd811f0f26 0xd5c033403b8e72 0x13e4503861d018e 0x2d3430b860b01a2) (w 0x10541d4801f083a 0x29c13c80871756 0x117c06440418246 0x10744fe835d0c06)) (q (w 0x139c28a85170a26 0x1e1c02083cd09c2 0x29c01d86d9024e 0xb040bd827b023e) (w 0x1db438f808714e6 0x3b408187390f26 0x55c1b5403b83fe 0x10627f88cd12fa))))) (q (q (q (q (w 0x284201dc03b0de9 0x35c0be806780f2 0x1be01d82250dea 0x207449a842701a5) (w 0x238427683af0106 0x1e4c38f878711e2 0x5e40be80490f42 0x1bc34a80a5149a)) (q (w 0xea03ac6f501ae 0x1d456a80a1850e 0xa43dc40758076 0x2e41614029805e) (w 0x1d40148695147a 0x1d32037c03b00de 0x9dc17f830917d6 0xd4401d873706d6))) (q (q (w 0x5f437a40758ebe 0x1f444040c781ae 0x315c17282bf053e 0x5e40bd80e701c6) (w 0x1a52064c76d0e3e 0x2b72067c13d0282 0x1d7a069c1a503ee 0x32b43c3410f91f2)) (q (w 0xfdc3a641138a1a 0x1dec06f80eb0d76 0x1e840bc80d70226 0x81c08782270432) (w 0x329a087c03b0f2a 0x44e01d8a9d153e 0x43c01d806702f5 0x127c473816c80cf)))) (q (q (q (w 0x35c6a687e9011a 0x32c0c08067023e 0xec04580890d2a 0x9c403c817d011b) (w 0xc243d2410f8076 0xec13981b305d2 0x25dc3c341579196 0xc8c099816d007e)) (q (w 0x265c0b9875f00d2 0x1d3464b8ca7019a 0xec3ca88cb02ae 0x43c0c08067023e) (w 0xb345ec817282af 0x325c1e082f7194e 0x59e0c0803b0f2a 0x106c0b6c58d0b5d))) (q (q (w 0x89c3d08ab10d86 0x14343c387c50ebe 0x59c3a680eb0ef6 0x55c06b8177011a) (w 0x47c01d810f040e 0x9f2046c60700ce 0x193c41a8ca703c6 0x1e1c3e28a010ebe)) (q (w 0x3ac073877b0a1a 0xec12b876d0e3e 0x43e0338177023e 0x43c3a68b83148d) (w 0x35c1b5836f0476 0x43e04682ff0076 0xf520abc31d148d 0x1e940b7875f09ce)))))) (q (q (q (q (q (w 0x47c16880cd106a 0x329c0f98c4a82cf 0x604046810f02ce 0xc4a046c0670076) (w 0x20d43a68ae301d6 0x47c3ca81570226 0x14343bd81250ebe 0x43e03381270f0e)) (q (w 0x44e0d98c3905d5 0x2c8c04182050602 0x1d34075817d05de 0x74c01e86951052) (w 0xec56081230eda 0x49c3c3850d0ef6 0xf603381250ebe 0x1e4041811304e5))) (q (q (w 0x5cc3a680eb02fa 0x43c01e8ca70576 0x1d7c2868ac10ef6 0x49c09281230f0e) (w 0xec3b6808d0db2 0x1b6201ec0a100ce 0x1cdc1ae875f132e 0xdb44728ca70e9a)) (q (w 0x47c01d82770506 0x23601e86bb00ce 0x120c0be8049187d 0x1dec1a8870501be) (w 0x13b427b87870a1a 0x28603386bb02aa 0xebc20e816d138d 0x145c28a8b990836)))) (q (q (q (w 0x181c3c9876d0142 0x1782046c08d007a 0x18141d784ad07e2 0x145c28a8b990c06) (w 0x1212050c6bb0eda 0x43e28c817d081e 0x14343bd870501be 0x1aec05084ed0f0e)) (q (w 0x23415d803d0143 0xa3403b874c811b 0x1de01d83410fb2 0x1d7c1a88a050141) (w 0x47c01d81d300ee 0x329c01e86bb00ce 0x27e43d24077811a 0xf435d80770692))) (q (q (w 0x1b6408e875e807b 0xec3ca81270266 0x29c4499854880ef 0x75c3ce808d8726) (w 0x14343bd80eb0e9a 0x6cc0be80770f0e 0x934123807904de 0x181c033803b10c2)) (q (w 0x91203bc03d034a 0x8b41a884a30afa 0x5dc07488fb052a 0x4bc3c9876d0e3e) (w 0x4cc3c3850d0ef6 0xec01e8a8d0ebe 0x15ea050c06700ee 0xe4c20881138362))))) (q (q (q (q (w 0x27ec343867d0e82 0xb3c04187a1040e 0x1c7c050817d06a6 0x14343bd812b0eda) (w 0x2a343af81330f0e 0x19c03b803b007a 0xf601d803d04fe 0x26b44458567166d)) (q (w 0x1fe2033c2850c0e 0xf437a40778592 0xec3838d3c807b 0x48e5f080548143) (w 0xbfc184874d17d6 0x55601d803d0142 0x1e92050c3090141 0x11dc48a415582aa))) (q (q (w 0x1a5408e873082af 0x1e5426f844700ea 0x26b4067803b007a 0x12943bd803b1596) (w 0x59e4898cba819f 0x1d3417f81c91a15 0x78c489816706d6 0x1dec01d87930e3e)) (q (w 0x4745468b3e82db 0x15407c8569151e 0x1f8c59582e483e7 0x59c18486250372) (w 0x1d343c9871f1356 0x33c3ce816d03e6 0x2ed42be86550dea 0x12cc257877b0d76)))) (q (q (q (w 0x1b643c387a5094a 0x554291897d09da 0xec3ca87930eda 0xf428b84e70a32) (w 0xdb4664836e819f 0x1e4c3b6871f0afa 0x12bc06782770a2e 0xcc02a40cf8a32)) (q (w 0x55624d8a5305f6 0x1d32067c0cf0f49 0x12945df877b02aa 0xbfc01d849f0f4a) (w 0x1cdc3af806f06de 0x26cc3d0406f807a 0x50c1e68a130686 0x1e1c27385fd16a2))) (q (q (w 0x1d7c03788e10a2a 0xec1ae87370db2 0x1be01e836d0692 0xebc25582c70fdd) (w 0xdac2fa85f10476 0x1f8c1e98c4e82ab 0xc2407387a1114e 0x1443b6871f0142)) (q (w 0x1d40eb899482db 0x31c0b6874d00aa 0x1064052817b02fa 0x22404586950dea) (w 0x1e43d2803d0076 0x7540eb8054818f 0x1bd44a980c882db 0x1f8c1b5875f0692))))))) (q (q (q (q (q (q (w 0x5b43a683090fa2 0x9dc06382730366 0xf403787a50076 0x5ec0258a80818f) (w 0x38c2fc89530af2 0x17c43e882e901ce 0x18ac0f681e50dea 0xdac3af83490476)) (q (w 0x28418487a10fc6 0x95c3c9876d0e3e 0x1d2025c9ab0076 0x1540fd80f1132a) (w 0x1c4c139808b0d2a 0x102c025874d02da 0xf401d87a5018e 0xee0378277019e))) (q (q (w 0x166201ec24d16ed 0xf419f404b8b42 0xf60eb826f16da 0x8c40d080f110e9) (w 0x2fac152803880df 0x34c2d8407596da 0x31e17f8bea8143 0xa5c52f8b93065d)) (q (w 0x33e54c803a8193 0x34e27484eb0ffd 0xcd20f9ca490075 0x7720fdc2971212) (w 0x2f6c01d41dd878a 0x43629e810c83ff 0x2b02102c5cf0075 0x221c5af81e103e2)))) (q (q (q (w 0x2ac43c441e1800a 0x286459241f18f46 0xdb413681cb0056 0x1f3450483430692) (w 0x31220f0c34703c2 0x78435381d504da 0x1a6a12fc343000e 0x18aa136c25f1452)) (q (w 0x2c941b685db03c6 0x1bdc48c86db06c2 0xd2412b87230f2e 0x22cc1e985750472) (w 0x1e7c0f0803b0a3a 0x9b412f869b054e 0xec3cf851d0b76 0x9d2189c28d03c2))) (q (q (w 0x6cc24f8cc50fd2 0x3ac155848505fe 0x1df437b8393121e 0xc4c3c483e50a1a) (w 0x78401d879f0f46 0x2d40618a3d051a 0x97c34d82ad0e9e 0x1df44d287bc8627)) (q (w 0x1dd403c84190726 0xf342c68251164a 0xc4c5628ac3120a 0xa9c0f085290f3e) (w 0x9b41a4825f0d36 0x277455741e196c6 0x2a0432183970cc2 0x97e1e9857b0426))))) (q (q (q (q (w 0x180a0f0c1e1068d 0x2c941a483611686 0x19ca136ca090686 0x106420a83e90752) (w 0xec1e683e30bb2 0x934408882f0fba 0x7c1cc431384a2 0x24d420c847f0752)) (q (w 0xc4c3d181f107a6 0xc14309819d0cbe 0xbac172826d058a 0x14fc39187970ede) (w 0xd1c14687890466 0xd845a18aa300f2 0x9bc0eb874f0366 0x2c92136c343049a))) (q (q (w 0x89c50487751546 0x28d44e0877c858b 0x28f43a782b70dee 0x9bc408802b03ae) (w 0x934128826d00ba 0x7843cc8b25105e 0x89c1a38a090686 0x782015c2c500f2)) (q (w 0xae113802b1116 0x9b601585070ded 0x1af41568a931945 0x35c07580df0e9e) (w 0x14343be817d0f32 0xb1603c86f7028a 0x270417f82f30e9d 0xd1c1a4826b06d6)))) (q (q (q (w 0x111c061877d0682 0x51416283e5149a 0x9b437b80790016 0x116045804484d7) (w 0x275c01d426b84d6 0x24d422b8514858b 0x4c430580d30ffe 0x107420c817b003e)) (q (w 0x1e40f8817d083e 0x1bdc39187970ede 0x1e8c135878907a6 0x11602280a504da) (w 0x14520f8c3e70075 0x31d427c426b8aae 0x9b60418177169a 0x164a189cc85196d))) (q (q (w 0x178c4514323847e 0xc04129432f92ce 0x2cba1a9c1eb052e 0xc740ad43578502) (w 0xe66222803a82b7 0xea15cc5b30571 0xaa401d42a5854a 0xebe2e3803a8553)) (q (w 0xea1d8c5c90075 0x1f3401d43c78a4a 0xf762d9852287ab 0x11421f3c5c10075) (w 0x10f401d43e98b66 0x1026220803a87f3 0xea208c44b0075 0xabc01d44218892)))))) (q (q (q (q (q (w 0xace159803a855f 0xea158c2b10075 0x16cc294442790d6 0x110644b803a887b) (w 0xea222c88f0075 0x221401d4449918a 0x11464b3803a8897 0xea22ac96d0075)) (q (w 0x223401d445f8f5a 0x11ae235803a88c7 0xea23bc96b0075 0x16cc4a5447f8fe6) (w 0x128e506803a892b 0xea25cc98f0075 0x292c01d44dd949e 0x13a62d9898089c3))) (q (q (w 0xea275c5b314a1 0x288401d4507944a 0x148e564803a8a27 0xea292ca910075) (w 0x206401d45299672 0x15e647a803a8a57 0xea2c2cb4b0075 0x2d6c01d459b9692)) (q (w 0x16862d98b3a8b3f 0xea2d5c8c30075 0x253401d45c196b2 0x17165e0803a8b87) (w 0xea2e3ca3f0075 0x26e401d45c996f6 0x17764cf803a8b9f 0xea2f0cba90075)))) (q (q (q (w 0x2f1c01d45838b06 0x17f6537803a8bc7 0xea230c4610075 0x32ac01d45ff92f2) (w 0x18765e4803a8c0b 0x214a321c8a30075 0x268401d464f8b66 0x10a62d984288cbf)) (q (w 0xea330c5b31a81 0x90c01d46679a4e 0x19ce511803a8487 0xea1e7c3cf0075) (w 0x3fc01d42f985f2 0x19d6474803a81ff 0xea343c87d0075 0x58c01d4695962e))) (q (q (w 0x1a664d8803a82c7 0xea352c8830075 0x16cc49246a7910e 0x113e2d9844e8d77) (w 0x2032362c5b31321 0x2a6c01d46cb8b66 0x1b4e4d4803a8d9b 0xea1cac3950075)) (q (w 0x16cc37c46d99002 0x1bd62d989de8dc3 0xea37ccb090075 0x200c01d46fb925e) (w 0x1c36579803a8e0b 0xea1b1c3630075 0x10c01d40118022 0x1936326803a8087))))) (q (q (q (q (w 0xea195c32b0075 0x12fc01d461f8c3e 0xf161e2803a897f 0xea2b4c5b30ad1) (w 0x119c01d44fd89fa 0x1c7e4e4803a88cf 0xea398c8890075 0x105c01d444d889a)) (q (w 0xade2d982b6882f 0xea2d9c65d0075 0x13cc01d40bd817a 0x1d603a803a89e7) (w 0xea32ecc1b0075 0x260c01d41dd83ba 0xee197803a8e73 0x13f2197c39907c9))) (q (q (w 0x15da3a0c2270dc2 0x2e342bb474d8a3a 0x198424b475f8d86 0x1dc605f83b08edb) (w 0x163a3b9c28d0761 0x17c23bdc1a50432 0x1c405147878612 0x2ec2f040a38512)) (q (w 0xa2626e81f305f2 0x2763a38c9f0139 0xe640088aeb1889 0x1d1c144847f093e) (w 0x118c1cc844889bb 0xe2c1ff809c8f27 0xe7401384a30f66 0x51c28384f30b0a)))) (q (q (q (w 0x1e4c34a84df09ba 0x1d1c0f984e10512 0x1b8a013c3990022 0x127404ec0d702f2) (w 0x9c1ed85270742 0x4426f811f0d2a 0xf1c452439d8732 0xa4539872687ff)) (q (w 0x9c06b83ff0a4e 0xe741cc86e30022 0x1c9c644841887ff 0x12741c688a50f72) (w 0x1a541e6839d07fe 0x441cc886d09e6 0x1ebc0ac87e2873b 0x12741d0852707b6))) (q (q (w 0x9c1cc80110e8e 0xe7439e85850d2a 0xe6426f811f013a 0x2124393409d8022) (w 0x1be420c80791912 0xee4238838b07b6 0x127439883b1071a 0x1bfc2ff80b9017e)) (q (w 0x137c1e68061013a 0xe6400887470d2a 0x2762e8877280c3 0x1b1a1cec92300c1) (w 0x10c39e86e31176 0x161405c86ff16a6 0x441ce873101ae 0x12b433243b98732))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc3a285170a2a 0xe9c2b6806109ce 0x1aa423f83c7074a 0x1744013819501e6) (w 0x109c1f08a3d0762 0x161400887310772 0x180a1d3c399073a 0x25dc363835509ce)) (q (w 0x11fc01385270736 0xd560308747073a 0xec41468bff0dc5 0xe6439e83550ba2) (w 0x149c1cd89770d8e 0x1d1c1ce847f004e 0x1c9a030c3a700c2 0x172402e8a7304ea))) (q (q (w 0x293437186ff1206 0xe9c293855100c2 0x11fc2c280270732 0x441ce873101ae) (w 0x14641f78034804f 0x1cfc3a285a313ee 0x1ff4013808f0982 0x296201ac0270e9e)) (q (w 0x171c086800715b2 0xe2c204846b0c86 0x117c0fb88510aca 0xe4c3a483c7019e) (w 0x23c3a38035071a 0x1a344af4035804e 0x1cfc3a28bb5168a 0x18628c841f0e9e)))) (q (q (q (w 0x169c04f8069031d 0x2ada086c28716d2 0x21740644355945a 0x8741ee40c986a2) (w 0x2a1c139826f17d2 0xf744d6439d83ae 0x8a41ee406780ce 0x2b1a114ca55152e)) (q (w 0xdc08d43a78a6e 0xe761d3839c8237 0x9cc11383dd17d1 0xc5c43b43a784de) (w 0xffe2fd85bc8773 0x992238c55f0be1 0x14e429b808712ba 0x128e04386ee88ff))) (q (q (w 0x544bf88651745 0x6bc0d485390a6e 0x1bba26ec747035a 0x1c141468b47121e) (w 0x6bc0d6859b0e12 0x14f42d587470352 0xee435a44f38a6e 0xee628680ed0e12)) (q (w 0x1e640d681af0352 0x137c10f88e68abf 0xcec0c8855f0c12 0x14743c885870456) (w 0x14dc30685bb084a 0x6bc2d087990a76 0xab414681a9035a 0x1f842ab88e6843f))))) (q (q (q (q (w 0x2de430485bd084a 0x76c17882ed17de 0x87c3c685550aa6 0xe0c29b828d055a) (w 0x1e642d08539070e 0x6bc0d681a909e6 0x3e42428708843f 0xc5c17b86b501ae)) (q (w 0x6bc0d4889b05fe 0x33441a3422b835a 0x201c38a81470946 0x6bc115849f1a36) (w 0xe1c0d681a90706 0x6cc01987990712 0x1ad407c82fd0936 0x8ac24f8d1b0966))) (q (q (w 0x1e640d681a9035e 0x126c68d42ad802a 0xc9444d80f5093e 0x154c407805505fe) (w 0x14dc0d782ad071a 0x1e6429c81ad0352 0x13cc3cc821f0772 0x87e0d781ad0352)) (q (w 0xbfc18b890b0d69 0x125c3f386b4855b 0x346c25284b30a1a 0x110c156889b093e) (w 0x16e421285bb051a 0x24145d187910a3a 0x1e642d0821f0fca 0x13cc29d85390a6e)))) (q (q (q (w 0x87e0d781ad0352 0x9dc3ea883d0e99 0x26ac1b7820706b6 0x12bc2f8813506d6) (w 0x1e6427987111136 0x14ec29b89050f22 0x6bc5a384f30b42 0xab60d6821f0352)) (q (w 0x2cc08583cd108d 0xe3415587910b0e 0x346c17480d70936 0x226c2af81bd093e) (w 0xab400a897f1746 0x14e429b8799168e 0x13cc10f87470a76 0x42e0d781ad0352))) (q (q (w 0x14e4143890d0b59 0x87e29d810b0f02 0x14ec29c88d50b51 0x1f5423f8a88855b) (w 0x12bc1ad83590be2 0x6a4388889b137a 0x1e6427681ad035e 0x145a176c0150f1a)) (q (w 0xd642f887d307e2 0x26f44b084ab06b6 0x1e642d082ed1136 0x1e0427687670e22) (w 0x6bc0d681a90216 0x3d4135421f843e 0x181c276853f00aa 0x2014178826a85db)))))) (q (q (q (q (q (w 0x76c0a789bd0692 0xfa4176878d0aaa 0x2d1c18b86b51052 0x14e41c485370f32) (w 0x13b40d681af0352 0x87c15682ff0f02 0x53e085878109da 0x137448289350f21)) (q (w 0x16ac14684250f32 0x13b40a78705194a 0x14f429b810b0f02 0x301c137410b8a76) (w 0x42c3ac8895040e 0xa3406182b502da 0x42c0d78705194a 0x1520a7c7990c0e))) (q (q (w 0x7ec1468747151e 0x26f4273853f112a 0x27e435a8c090f02 0x109445241fb86a2) (w 0x161c3c8851d0b72 0x139c3c081fb040e 0x53c2d089bd1812 0xd4429d83870a6e)) (q (w 0x6b40d4810b0eb2 0x53e3cc8607035e 0x15ec3c0842509c5 0x147460484e70b72) (w 0x47c1d785a1137a 0x302c1078831051a 0x53c00a8b1d0f22 0xd4429d853d0a6e)))) (q (q (q (w 0x6b40d4810b0eb2 0x258a0a7c799035e 0x26f414984ab095e 0x9ec13c83af0456) (w 0x14dc6058261051a 0x1d9c388852d0a7a 0x25fc3c8820f06a2 0x1d6429d8015163a)) (q (w 0x1e640d681a90216 0x154c1c685550366 0x14dc29c814f0f1a 0x1c146098ca483f7) (w 0x1d1c5a380c9035e 0x53c3c681fb0fca 0x42c3ac85390a6e 0x3260d781ad0352))) (q (q (w 0x42c3ac8c07161d 0x3f42b440c98192 0x2ae414584c68217 0x6a617f82f4829f) (w 0x1eba0d6c0c90715 0x32422841af8192 0x3e064800e83f7 0x22006c0c90019)) (q (w 0x3244bb40098192 0x8ae0648720843f 0x2cfa156c0c9150d 0x32443742b58192) (w 0xbc606485e085db 0x2e121c1c0c9196d 0x3245d243878192 0xe2e06483ce8713))))) (q (q (q (q (w 0x108a147c0c9051d 0x32434c43af8192 0xf3e06489408773 0x2ada1f8c0c90cfd) (w 0x32448d44238192 0x476064811c88a3 0x2bba23fc0c90c5d 0x3245a044a38192)) (q (w 0x138e064883889bb 0xe21fbc0c907ed 0x3241e040398192 0xf1606483c48783) (w 0xc4a0eec0c903b9 0x32401d43138192 0x1d606480748077 0xd52144c0c90511))) (q (q (w 0x248421c40c98192 0xf7c2438457015e 0x5e402480830726 0xe540b7435582fa) (w 0xdba21cc13d0822 0xdc45d544f385c2 0x14de373852d86e6 0x15ec1038c010831)) (q (w 0xa1c1bb837306e2 0x14e429b80148a73 0x1c1c3f187508a73 0x14e43b5876f0612) (w 0x1f8c1a987368a73 0x14b4395435386a2 0x77229cc5390a5b 0x21442cd81ad08ea)))) (q (q (q (w 0x1b9a0eec3c708aa 0x2c1420c44558a72 0xddc1b983710a96 0x11d62cb8c1686ef) (w 0x11d42c58d4b1679 0x14e6142827288eb 0x14b43b4828706ed 0x2ca40be43778dce)) (q (w 0x1e45b4452d86de 0x75c1b983710832 0x14dc39584550e7e 0x5140c7437186ee) (w 0xdce0ea8d5512ca 0xdde03e813102f5 0x11561b880d9169d 0x14e229bc35f13d5))) (q (q (w 0x442874539839a 0x14f618d83868a77 0x1bec2cf81f9141d 0x6a41b5454b8012) (w 0xabc09f813b031e 0x5841af83610a96 0x5762e0834902ba 0x58613c827b0c35)) (q (w 0x6a621d876509bd 0x24e2176c4d305d9 0x134e03c868114aa 0x1dd45518a090845) (w 0x238c350454b844e 0x2ebc02481848aa7 0xdc446c89c105d6 0x35c17d846e830b))))))) (q (q (q (q (q (q (w 0x6b41e28a6a8aaf 0xc242fa455f8022 0x156c47087890e86 0x12740ed839908be) (w 0x1a4c1d0849f019e 0x119c0fd45858022 0x7ee1e3800b0842 0xf142af83f9092d)) (q (w 0x165423b43f98022 0x16140fd819100c6 0xfe61e383f907fa 0x61c27987450581) (w 0xdc4539808704ca 0x21403f860a88cf 0x13c310447786e2 0x6122afc3711182))) (q (q (w 0x5f41b7808104ba 0x14dc115459581d6 0xd041a18aa3139a 0x15141d585ee8b43) (w 0xd24546455d8aba 0x1f8c1b582770eaa 0x2c4c38b45a786de 0x4d22d4c187031a)) (q (w 0xa1c15645c78432 0xa040eb88268b93 0x165c0d2860706ae 0x81c1678c9c8b2f) (w 0x4941b6833304ee 0x188406945e1869e 0x145420f85ff86ee 0x13aa317c3710a32)))) (q (q (q (w 0x2aba33fcac310b2 0xdc428880d30756 0x107c22b87fe8a23 0x18842888517126a) (w 0x1e6c317881d06ee 0x3b43c1843d0cfe 0x73c047850d0022 0x1e2c38b87490de2)) (q (w 0x107c4ab401186e2 0x39c20a84190c1e 0x245a288c37102fa 0x47c2a5469386e2) (w 0x1a664e088d900f2 0x161401783a1019d 0xd8411086c4805f 0xdac0f589c2819f))) (q (q (w 0x1434197458586da 0x1ad63478560865f 0x1b9e242840f0a31 0x982377c7070029) (w 0x9861b888451866 0x10741c981e90a2d 0x186431e84a1038a 0x4bc04186e70c2e)) (q (w 0xdc4539817902fa 0xdc42ff41c583ce 0x17fe1b8883a83cf 0xa308c3710c21) (w 0xdc430b400386e2 0x18661b886188c2f 0xdf2373c37111f5 0xdc43ff437d86e2))))) (q (q (q (q (w 0x3461b880d08e0b 0x183a305c3710c15 0xdc4500460f86e2 0x1c461b889fa8e13) (w 0x297238ac3711501 0xdc43e9472186e2 0x1cae1b889468e4f 0x15f239fc3711769)) (q (w 0xdc4607457d86e2 0x18861b886208e8f 0x13e214ac3710529 0xdc462744f986e2) (w 0x19961b886648ea3 0x31ba3acc3711871 0xdc4160476586e2 0x1cbe1b8872e8583))) (q (q (w 0x17b232cc3710cb1 0xdc425b45ed86e2 0x12861b884a0896f 0x822116c3710459) (w 0xdc44ed420986e2 0x1061b880408ecf 0x97a0aac37102a9 0xdc4677425f86e2)) (q (w 0x34e1b880d28ed3 0xd52136c37104d9 0x7ac315435586e2 0x15c417443718b22) (w 0x5760ae86a68ae3 0x2762f9809d05cd 0x1cc2122c3490489 0x3ec25f47318a1a)))) (q (q (q (w 0x33e0d580ce897f 0x1be23b5cb9b15b9 0x14340d446f98a1a 0x1dbe666836c8353) (w 0x23bc3d1477382f6 0xbaa3bac74b0eba 0x6cc57e47818532 0x8ec3ea478d8ab6)) (q (w 0xdac1b7841f058e 0xb1e3e485f30bea 0x1c123c8c39909bd 0x193414447938c16) (w 0x15d411c87148f2b 0x21c22bac3d31166 0x12400d83a907de 0x1f7c46c89a70a2a))) (q (q (w 0x184a070c0e10906 0xdb41b7835b062a 0x22c5b443ef9356 0x34c03e860a8907) (w 0x1e6630586128e2b 0x2ca3cec3c70a49 0x1041b647a1967a 0x6cc155404186ba)) (q (w 0xa1c07685528f4b 0x5d60ba80148aa7 0x154e2868aed0aa5 0x145a3d4c2c902c9) (w 0x14ec37b896103be 0x77e2868aed0aa6 0x154e33f854d1015 0x294a3d6c2870029)))))) (q (q (q (q (q (w 0xad40b2407780ee 0x1fc40eb8219044a 0x1ece3ea85f08f5f 0x1bf43a286190411) (w 0x29cc4e980db01b2 0x4b430c40d986ee 0x11540be81790106 0xddc37e87450412)) (q (w 0x1d0a183c3070f6b 0xb4e081830705a6 0xba4183c1b30a59 0x3643da801501ba) (w 0xba4183801481b3 0x3641f9874314e6 0xbea06cc10305a6 0x331464a42d39552))) (q (q (w 0x143429d81030f12 0x10541f68516860f 0x10744c647b5883a 0x1ee6096860a8f6f) (w 0x11540be81790106 0x824382872306ee 0x12c425684b3103a 0x1eac04187668413)) (q (w 0x9f222ac37702fa 0x1d9c1b786491862 0x115406d81050c16 0x1c3c2dd85b90866) (w 0x14bc0cc81970336 0xddc16e82090a6a 0x14ec06c830711c2 0x10aa06cc1df0a1a)))) (q (q (q (w 0x1cca082c17b0106 0x12320cbc277140e 0x9c45f2828b0b9a 0x24404b81810626) (w 0x2fbc23681170232 0x10942fb85bf07d2 0xf3c15c40918f82 0x2d440f82cd17de)) (q (w 0x12641d28381077a 0x2cd43e0828d0122 0x3e4076850d0a76 0x9fc2d8409180da) (w 0x181c27484dd012f 0x4662e38382822f 0x45e18d82ff022e 0x3c04bc607012d))) (q (q (w 0x1ec41d283b7022e 0xa3a08bc31b01da 0x45c2b481d5005a 0x2208bc31b01da) (w 0x3e407685690b8e 0x666286853b00da 0x97a08cc2ff0231 0x1d743b085b90baa)) (q (w 0x4cc3ab875b091a 0xca4610419b86ee 0x66c3c187550f0a 0x1ed40bd80a706d6) (w 0x355c0a7419b82fa 0x134c06080b70b4e 0xb3c1e082490436 0x109412b819b00f2))))) (q (q (q (q (w 0x198426e827f0466 0x287205bc0ed0a76 0x2dc059821d17ce 0x46433084dd04fe) (w 0xc6c08b84990332 0x14ec21e809105fe 0x3e407681df0a1a 0x2fc6ab409180da)) (q (w 0x924274833d0196 0x9dc1a487f10f5e 0x143429d836f06d6 0x8ac52982ff03ae) (w 0x3e403b806d0ff2 0xf72048c09101da 0x1dc531822b0b2e 0x25c07640b78ff2))) (q (q (w 0x3c26e84e8812f 0x25e076809707ee 0xb2c16680531571 0x25c1518a6d0542) (w 0x146428a841b09ce 0x122c25d80b70ad6 0x3e40368091093e 0x14e286853b01da)) (q (w 0x163420d89730d59 0x181c276896111e2 0x5fa036c6b10d7a 0x24602980d90a1a) (w 0x1fc438987a90649 0x106c1438beb0ec6 0x181c03681d70122 0x364029850d0a76)))) (q (q (q (w 0x2df40fb856280db 0x106c2d885af18b6 0x47c355899718e2 0x30c413b80d70d3e) (w 0xb045398caf1182 0x1a8c0368015010e 0x181c02986b10d66 0x14e06c81df0a1a)) (q (w 0x156c17281e502a9 0x9dc1a085b1051a 0xc2465d8bbf0692 0x1aac35e806d8836) (w 0x1a8c359811f0266 0x24635886a9103a 0x2440bc81e70209 0x1aa435186b3083e))) (q (q (w 0x182c06940918d62 0x104c20a801b0756 0x23c204bc12d0986 0x24630386b10122) (w 0x1c1204bc377012d 0x46a05bc45d09f6 0x273417f81811772 0x1b8417386cf09d6)) (q (w 0x29414c81210eaa 0x5dc05b860b052a 0x244076807d0106 0x14ec0ef80d900a6) (w 0x2de286811f093e 0x38c06880510c31 0x5f43da841501ce 0x146404b845d016e)))))))) (q (q (q (q (q (q (w 0xbaa05bc1df0a2e 0x34e14b85ed18ae 0x25c05b89f70f11 0x146428b850d03be) (w 0x1e143a6895a812f 0x1c1c1f683f5040e 0x27dc18480d1026a 0x14c04880ed0f12)) (q (w 0x11e429d81df01b2 0x19b428c851708ba 0xffc43140b78a1a 0x10d405b8755052e) (w 0x1174286853b08f2 0x5e407185190a2e 0x1864478867d03be 0x5ec07380e300fa))) (q (q (w 0x25e0ef809702f2 0x1d0a05bc60f0c45 0x1434029809711e2 0x16ec2f58722812f) (w 0x61c0c686fd05ca 0x416286853b0316 0x41404b88f10efd 0x25e28680530a32)) (q (w 0x1f143d58083016d 0x16d43a7410586ee 0xa1c2d7858d0e86 0x77c06c809101da) (w 0x181c20d850d0a76 0x1d8208bc053012e 0xb3c08cc7c50b6a 0x92c128824f0d8a)))) (q (q (q (w 0xab208dc58d0356 0x3b414386070ec6 0x1b4403641218836 0x353436486db0d82) (w 0x80c10081d30322 0x106c30382850b62 0x28ac3e2817b023e 0x166403c805b01ae)) (q (w 0xa142d880c905de 0x172420e841b0c0e 0x16e08d80ed0242 0x14ec21e867f1601) (w 0xa1c30381a70a1a 0x10940a740c981da 0x143408a84990302 0x3dc5c88bb8822b))) (q (q (w 0xeec1e480c9022a 0x181c2c7856b077e 0x3260768287034e 0x172c03c81810219) (w 0x3b406b80f302fa 0x77c06c80530122 0x143429d80970836 0x68c044810c822b)) (q (w 0x10fc24c40898302 0x153c03984a9035e 0xb3c5b4809f0462 0x224005811900f2) (w 0x324345858d0302 0x16c20d86070b62 0xa1c08b80970236 0x364029809101da))))) (q (q (q (q (w 0x454286853b03be 0x81c19a8aaa8017 0x2d8420682cf0992 0x3b4143800b0516) (w 0x3640488117012e 0x77c029850d0a76 0xf4c29b86d68017 0x28ac0bd8511023e)) (q (w 0x226052802306ee 0x1e3c38a8bed0e09 0x182c10386c30f46 0x2940448083059e) (w 0x154c56080230346 0x32429f868b0016 0x3b430382870b62 0xddc20e841f0836))) (q (q (w 0x45c02d811b0b1a 0x11e406c8091012e 0x143429d81df00a6 0x18bc25587048017) (w 0x282a011c3770c42 0x24407686070016 0x106c0ef80d900a6 0x2e286853b012e)) (q (w 0x19fc103875f0f09 0x12e2c6843d0096 0x181c385877f00d9 0x26cc167405b8f12) (w 0x16c08f817b081a 0x107402585530f0a 0xa1c2d7858d0b62 0x18aa025c6070836)))) (q (q (q (w 0x1f441a5834d03ca 0x1e2402dccbb177e 0x1c2c0258755052e 0x25c08b800b0efe) (w 0x14c04880ed04ae 0x77c286853b01b2 0x76c1d085588017 0x4743d385a08097)) (q (w 0x218a029c1cd03b2 0xb241d8406d86a2 0x8e42c9408985aa 0x25e1cd81ac8123) (w 0x14aa04fc4210ee1 0x1122064c1950326 0x7e423f40d98a4e 0x1272086c27304ea))) (q (q (w 0x186c06841158016 0x46607981f0822f 0x2c0bc88ff098d 0x184433883d88237) (w 0x146449985f4823b 0x38607081088243 0x6600c801b0555 0x6e02780510af5)) (q (w 0x281a084c29705d5 0x2c287414f8e12 0xbac09581c482ff 0x61e14b88d916ea) (w 0x16020c6c2190029 0x32543be41938016 0x43c37b41998016 0x1bdc20d88ae8337)))))) (q (q (q (q (w 0x66a0d3c6070a32 0x6640d380df192a 0x43c37141998326 0x69e0cc853a8337) (w 0x1d443a828715b9 0x37c1ef879f03ae 0x716005877d0326 0x1d41c482a50f39)) (q (w 0x7141e388db0b2e 0xf7c3cf8c93002a 0x1bdc06f81990326 0x2220e2c00b0efa) (w 0x2db4147883509ae 0x320c157804503ae 0x37c0e283df0f3e 0x64c005877d0dee))) (q (q (w 0xdaa0d3c1a70332 0x71628a85f30bf6 0x69e0d381931259 0x520efc6990029) (w 0x262c04e4135826a 0x79e6898484813b 0x66a04ec30d0139 0x2c237808f0326)) (q (w 0x152c00a419b834e 0x7e604e86f683ef 0x23c3cb872301c1 0x23c0cc8193013a) (w 0x66c0d3800b08de 0x6640c9819b03f2 0x69c005846f011e 0x38638386e4813b)))) (q (q (q (w 0x1e243d1838f0ded 0x1abc0c9810e8333 0x66e04e86a10016 0x17bc3b4855b1255) (w 0x145428c841b083e 0x226c0d3c607062a 0x1a8c35981930ba6 0x2ca0fcc09d0d7a)) (q (w 0xf1c0e8864309aa 0x80458186b68403 0xa940d385d10bd2 0xbfc2ab82f70366) (w 0x1af435186b30326 0x2c23781f90d5e 0x66c0e2809d01ae 0x27435e819302fe))) (q (w 0x6c400d817a8337 0x3941c9840f0d26 0x1a8433c810f0386 0x13dc39f837d0d0a) (w 0x146428a841d083e 0x1a8c359819311c2 0x7e435c800b0d5e 0x4ec19b013a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(5,1827031),(6,98967590600843),(7,98967590600851),(8,69521462717971248150528023),(10,1425454),(12,517972787932028935),(13,58830448975883),(16,17248256028),(17,2454419177555575822974026829258775),(18,47832514355231),(19,986406528108871734),(20,1058448728514551943),(21,1058448728514576504),(23,1058472920454586482),(26,8670956105228679528502),(28,98968060436655),(29,1058472920119418994),(30,69823841746828046554751146),(32,54977863327770),(33,8670956121169920614514),(34,102816082419832),(37,1040455773166428295),(41,69822365957758155104690330),(42,1035949972367917177),(44,15089887036449090715673),(45,36573695657899892385628194),(48,6715132812868759257142),(50,8670956099179688181899),(51,1040454121214517363),(53,127005875314841),(54,63225878470682),(55,579412160262289608932135616646),(58,1040432681274695794),(59,1040432131384664214),(68,115461137539186),(70,9445525655904395247630),(71,14362787926),(72,32947139636544433304174626),(74,8117490733720645378202),(75,1040449725651321031),(76,3154452505),(77,12214280222),(78,1826968),(79,1098996516981465202),(80,77379886468413752138391721),(81,936843840987570312),(89,1058470170803470504),(91,212942008510136900825406062598),(94,8338910223695779127410),(98,8486502192882719604870),(99,1040432131049119801),(100,810728206537638002),(103,8670811987840976789619),(104,1837523629186318408),(105,284756434358091346327176921103),(106,1044957720841920654),(108,1053968770870689906),(112,1058442123592269854),(118,14966702233),(119,1058470169931014317),(127,121510666362994),(128,66496823744058005826723980),(130,225331081232019938330280132626),(131,1040432130579177622),(132,517946396431925270),(133,7932937721842857205875),(134,833264898855452814),(135,48384350347286),(136,1053892896446726170),(137,13060808273374600577066),(138,118211594469526),(139,247613398103517349159771635746),(140,1035946122064060530),(141,7969961764346052993050),(142,262470491963684835303855570950),(144,1153018269750984760),(145,69521425810972853149229177),(148,102266795671609),(154,102815746162734),(155,990912328102002771),(156,85232590958001442349342730),(164,102265051635847),(166,62871485216827957417459852),(167,2028466281170160629202035841130502),(168,1004404981954969631),(170,2454429083796157685604828032860194),(171,606662256222175263997708968090),(172,12215058489),(173,100617059377305),(174,842273747042017394),(175,63778855542829),(176,15089887040847741313058),(177,846779546564911218),(178,64986515114354248252702858),(179,15089981642828597755938),(182,999899734335611001),(185,824258249356419210),(186,8560329682881566801966),(191,1827034),(193,116006597845042),(194,282276625233713352284165029894),(195,284756435391127040398494785558),(196,1058472918575865991),(198,102815948431406),(199,91819019944070),(200,94018043199622),(202,124804368777350),(203,1000325373997896039789326901282),(204,1053962167626129495),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(211,67402079078053952463773730),(212,1035948325248606362),(214,14228750536),(215,119311441690777),(219,17248731222),(225,102158438020457321854566470),(227,10847144912192706764806),(231,1035927976699158551),(233,11745435783),(238,1058472920723677298),(239,8670811935606254714911),(240,8486344543255389225080),(243,1035876298645553174),(244,6241755206),(247,1378133375638200343),(248,1035946121862733938),(249,1017933926738837618),(251,1058448727105191982),(253,8671010164364777930866),(254,1035927975759634514),(255,513460389326315551),(258,124258908258418),(265,10994520702001000833034),(266,262473513392673069347169959946),(267,10994736881380184383498),(271,121510733349021),(273,50032745373715),(276,4685766509677164152980518955171955),(277,98968060395688),(278,27381235800),(279,8634076146022420430995),(280,1053944578930204810),(286,299616854572264415588386160680),(288,1022419930287661190),(289,1017916332404957298),(290,1747500565980217378),(297,2150183024130998385228195511517224),(298,8670811983992618975386),(304,17780452830676257372643791779796344850),(308,53199193202680189032800391),(309,1157540563022454876),(310,247616118592268703365305950223),(324,8338914727845095194738),(330,14351832620417824284678),(333,11289668611578937106450),(334,11289920813158069854226),(335,11289920815357093109778),(338,100617462112370),(340,102816485367922),(341,517972787932479526),(342,810744701695393960),(343,102816619585650),(344,100617327632498),(345,102816350888050),(346,842273747646120104),(347,950359589014364275),(352,3689565013364829315086),(353,1058448728716075162),(354,842266599142613106),(355,4464571481384053833762),(361,100617462005910),(364,8043618185727237677083),(367,2213875032562933686298),(374,67103537435899028404002966),(376,986406526230118514),(380,124255217016946),(396,36269877760486248263516184),(399,119852807708727),(400,12416630936),(401,32947139636544433706827810),(405,7896107292887120011378),(407,8634062633022300176498),(414,12483526717),(425,4243228573493239406638),(426,34458186293667913147867158),(427,129204361732262),(433,8523287577596651708530),(436,1040432130981806140),(440,269903271019493139769693945890),(441,71032730817071915745009831),(442,2332724718724998253256490438705158),(443,6107160587),(451,98967590625448),(453,8080642278820318175346),(455,517972787127312415),(458,115461405974642),(460,120410953375858),(462,571992982433514145343633424499),(467,69823362131478281614311539),(471,986384536198914187),(472,134154512908402),(474,17181663447),(476,6936818041063652671602),(481,100609273618461),(482,1058472920589369458),(483,129208120270962),(485,2066283061176164335631),(488,1157552112995262599),(490,842271545871089778),(491,2454458798891347229626521123880994),(492,12175328519691929477130),(494,15705333875),(495,56630755123222),(498,8634076146023963771018),(499,134705409843314),(503,1747463182584512546),(504,1736913),(505,8043600154838469697559),(507,6899906538517992513686),(508,1058472920454709362),(509,960671695807917995167299452962),(510,129207784546474),(512,842269349196906635),(513,1153050163037995180),(514,96767157788718),(515,58830449418317),(516,120410819158130),(520,120410684416114),(523,8523220017003292156018),(528,118211661160562),(529,810744151738220686),(531,986406529451376754),(532,8191336271652905345139),(534,70730204047590304023756826),(535,109413756493959),(536,130307833036989),(538,12470404365078758055954),(539,12470512451469814947858),(540,544759812652633238847762882674),(542,15436898419),(544,1017928977057505394),(545,986391134678147211),(546,8338928240844812271730),(548,124259042738290),(549,842273746773524594),(550,968391028141899890),(551,579423041849184339849221587059),(552,8080516178031825715357),(553,96218408640561),(559,1058473471284658290),(560,1058472919582457970),(561,124259646742642),(562,999919527894032538),(563,100058779738143),(564,96768432914478),(565,124259109585010),(567,117659959230487),(568,544999333498912809),(569,977391082450165909),(570,8670879542385613070506),(571,1751926095852224527),(577,11745411207),(580,10201038903),(582,8634112156672665083962),(583,8634112154473641828406),(585,69521462695449952620183705),(586,579423041886100378984556101747),(592,1837523629521952844),(593,70729023460508926341406892),(595,1837534625711849512),(603,297135835857889432578000748568),(604,8191345281052122964082),(606,10402127886),(607,9482666903610414227570),(610,67103352950408151153991754),(614,12214296606),(616,119861063278730),(617,80273610948623),(621,517972787932651562),(622,98967590600871),(624,1017933926738862194),(625,6899906540717217235110),(626,8191340769209178357914),(629,6899902034917157068915),(631,14905446625006609326090),(633,30239791308823),(636,1837523629790265373),(638,71031291772857637833588850),(642,463918595878346783),(643,559615093345517799776568885302),(644,100616656593031),(649,846779544618819698),(655,194620672491619),(656,126458199326800),(657,1098981675721973874),(658,124257230536818),(659,15705358563),(660,1017916332539568242),(661,124256894992498),(662,788221198013292566),(668,127005338443918),(670,6826119560573819879577),(686,544999333499256905),(687,117570065311063619559219223),(688,1621353597059530792),(689,8597025012095827361942),(695,127008761258150),(696,757653760568586289539243728934),(698,264948790447220592726694248454),(700,8671014676764995158130),(702,224307083714632),(703,55315034689386229911437448),(705,77682154866345702977593458),(706,34458075478080090248937514),(708,129206173671594),(711,8486322025807343861928),(713,32947139636544433371283490),(714,34457595853725325345546271),(717,1099002568590942322),(718,100063678767134),(719,842274297670066290),(721,8120926295),(724,15435751459),(725,1099002566443196530),(729,8338928238645587533938),(736,846779546565165170),(737,842274297670320242),(738,1098993770350174322),(743,8338770595064497520754),(747,67128468243458542767206983551720685602),(750,8670816494190054449266),(752,3959676957),(753,1017933924859535474),(754,16443408564),(758,3689614557359716450335),(763,116010826260627),(766,134150553231474),(767,264949393471234821048244518918),(770,968374537346556018),(773,1751918947952836614),(774,66528171671602),(775,1769933346462318598),(777,14315123789751604543522),(778,2312442301262406305528384630046738),(779,1823976541990764550),(780,1841990940500246534),(781,15089887040847405711394),(782,9003029023752843591794),(783,824244503044833341),(784,14351814606019314769930),(786,544992183451983894),(787,8634076146574324023435),(788,3350811),(789,30225064172451068622733346),(790,102264782405689),(792,1515580),(793,3187043),(794,846779546028261515),(795,3186983),(797,102158511920029105136517204),(799,129205167038621),(800,3186987),(802,7852458045),(803,3350827),(805,66526628241468),(806,1017931725836279922),(807,6863017558368448749683),(808,3186995),(811,3350835),(812,17780452833154253255857309269266481170),(813,1157554308595802251),(814,8671010163816297185394),(815,1017933924591100018),(816,7785363769252576936051),(817,3318091),(818,35062759928978418401157192),(819,80273610948722),(820,3318099),(821,16443408573),(823,100608535552031),(825,8080642274973436698738),(826,6936818041062914310258),(827,3187027),(829,129204361732235),(832,80273610948638),(833,1035908187906162790),(835,8634076146574324047986),(837,127005405601927),(840,127008761372873),(842,990912328974811250),(843,4243233079294842822703),(845,80273610948728),(846,1044962121572802695),(850,4464625533376749035558),(851,842273747041992818),(858,1837526379173314600),(861,6863013051470286495859),(869,8523359628592948756595),(870,1058473471284396146),(873,846779546565034098),(876,842273745968218226),(879,2312442300355490579888528234397719),(880,6899902032168378056819),(883,15089828484155772616714),(887,129205166080046),(890,981904029939548275),(892,70730241089731879131857010),(893,842273745229897842),(895,819735405792378934),(897,837749804301860922),(898,1747451636638908488),(900,14942272545964605792262),(902,896319142465953906),(904,15089702383366206349318),(905,96768768655499),(908,1035948325248360595),(910,102266997989527),(911,8670956105778502656114),(912,255045873156951779398740230154),(914,3959881757),(915,299613227610234533879222730786),(916,12214206494),(917,4021867635813772754988),(918,32947139713105627036581922),(919,1837523629521862681),(920,986407080079573106),(921,1040432681274703918),(922,63475173277808086433841299),(923,483376),(924,824258247879999602),(925,8191345281055344517259),(927,222657816272968),(928,581888342461598770553766887558),(931,14942074387581001416719),(934,517973337956999210),(936,222846737750257574251306500102),(937,963872582959571002),(940,34456525915544701768908806),(945,1153048512159940777),(946,222846737750271085600548470799),(947,143617366974359995321851920390),(948,3689767689093768347682),(949,8633913992795529773191),(950,549710667369905753872898637939),(951,265738769448263694),(953,265738769448296462),(954,128655344189546),(957,8486344547104082747565),(960,517944196267687955),(963,66528238960695),(966,1049430530116640871),(968,8191345281056015335538),(969,247613398103517339262421909510),(970,8338914727844826472562),(972,247603725516224686323537100806),(976,1058456975187476648),(978,752164366870962246),(982,1450030),(985,2454458794961231313071221856632866),(986,630798),(987,77),(988,117571393418083533951418374),(989,463901001410535466),(992,828762948495417479),(993,8523395679932774555783),(994,50031738740750),(995,481917598943272974),(996,8120885328),(997,1044962120431952007),(999,282280554095039643588122443794),(1000,66524144877606),(1002,31738066224962816346259490),(1003,16443408569),(1004,6936818045462168944774),(1005,1058448728581857422),(1009,483384),(1010,1044962122311065775),(1011,824242854582894678),(1013,999917878962176135),(1014,707150362641645626),(1016,1040432131049119914),(1019,842273747780182166),(1020,1040432131183337622),(1021,5973401630),(1022,117659958714422),(1027,986407080079843475),(1028,824241204979908742),(1029,1058448728581857446),(1033,127006881996969),(1034,1040432130981970062),(1035,393245),(1037,1053905541636317214),(1038,745549),(1041,999917329071677587),(1043,1153051262415405224),(1046,8523368653936024666248),(1048,481918149437284378),(1049,1053944577856045103),(1050,102816753819802),(1056,7852679198),(1058,481917598876090382),(1061,8191340741713736687638),(1062,10201014327),(1063,1053944579064004651),(1064,129207784661197),(1066,463901001343385614),(1067,463924642386993199),(1068,129207784136843),(1069,129207784038539),(1071,8191345281055680061587),(1078,999917328870465671),(1080,2028471242300489109506482273075206),(1081,2312442299146564760276648040136722),(1084,11409645614),(1085,8120918103),(1093,127005338452137),(1096,999917328870744214),(1098,3959832618),(1100,124807925784691),(1101,66528171720760),(1102,6107578442),(1104,127007620407462),(1107,458781),(1116,77379886468413752138391718),(1118,999917878961627271),(1120,3154370586),(1123,1053962165746810910),(1124,56630755123282),(1126,720925),(1128,1035927981598785704),(1131,1040455773166362759),(1132,47832447049754),(1133,127008761110697),(1134,129207314784426),(1135,10201030686),(1136,745560),(1138,3691380761),(1143,8120655927),(1144,745552),(1145,1153050162971148489),(1147,1044962122311319752),(1150,1153050163038101680),(1152,1777756),(1153,8191340772507713495179),(1155,128101225758808),(1157,828762948696744074),(1159,391843957598208031),(1161,1842027227269890082),(1164,58829979246621),(1172,1450044),(1176,8523395679382683443335),(1178,58830046847058),(1182,7785373725),(1185,792729753094414482),(1186,129208119345182),(1191,8120885277),(1192,140752992149679),(1194,999917328870269063),(1199,13282200732404309229640),(1200,66528171884636),(1207,8120926281),(1210,117270269065076169429549090),(1213,8191327264457543311495),(1214,655389),(1219,8523395679932774801543),(1220,66528238821432),(1225,6899875013319594303622),(1237,991285),(1238,127008761045161),(1242,8670987639222433071242),(1245,63228495716405),(1246,66528171753532),(1247,544992186337779753),(1248,47832447049742),(1253,69823657410009290704806023),(1254,842269349062525062),(1256,14564376781),(1265,2454453842597238586166346861051922),(1267,66800826230520022209495176),(1268,66527366406166),(1270,68613440138143526198296711),(1271,2454453842597238586166346861051931),(1273,14362820694),(1275,991305),(1278,753717),(1279,14315123789751940145186),(1283,14905419600110645796898),(1284,102816485294234),(1289,1058449279075868826),(1292,96218878656654),(1293,102816485187731),(1303,11879686190),(1304,8191327264457341853834),(1305,1153051262415397037),(1313,8486502191235264069775),(1314,8486502191235264069766),(1321,1040432681274695830),(1324,8523413684433464967302),(1328,2170465433432160332818455227334690),(1329,1040455772025577647),(1332,66528171851832),(1336,56630687957006),(1337,3154370582),(1339,1004420377198420115),(1342,56630687907854),(1343,10469441566),(1348,98967590600734),(1349,846779546095444138),(1351,824256600088977543),(1354,12416606375),(1355,1040455773099180166),(1358,102816753819818),(1360,69823804974938738677637293),(1361,842269349196808334),(1363,1053908291220725859),(1370,968374537145409671),(1372,14631010397),(1374,31738066224962816346284066),(1376,102816149790859),(1377,8670987648018593210506),(1381,1040455770549117063),(1382,96768768680071),(1385,96217066496030),(1386,96768768532615),(1388,129207784300717),(1389,130303873360038),(1390,8633913992795529773222),(1391,1053944579802652841),(1392,100066027577372),(1394,103366643802285),(1395,58830046847002),(1397,8191345281055680061597),(1398,14630494238),(1400,1044962122311319761),(1402,129204361732238),(1405,8080525187430506422427),(1406,517972787999858726),(1408,9445786934507744886952),(1416,7718191139),(1421,9482684926257677164683),(1424,8486470650642897944723),(1426,98967590600824),(1430,981870491076845706),(1433,103366643605651),(1434,968375087236792473),(1438,124806650757288),(1442,100063410806838),(1457,11745443979),(1460,11745411214),(1463,67103463356134325987549234),(1464,8080516174183870578843),(1465,127001244287006),(1473,824254950418882710),(1483,837753101695549498),(1489,1035926881885814886),(1491,1035927977906790439),(1493,40686628233247),(1495,391843957598109727),(1499,1157554312018518155),(1503,8120623152),(1506,792729753027199111),(1511,1040432681274515591),(1515,63775701344301),(1522,129204428857483),(1525,1040432681274704047),(1528,8120926268),(1530,91812912316438),(1533,539769061058762446553242501160),(1534,247605237079368113227076796450),(1538,30238650253319),(1540,7785373756),(1541,481918149437308975),(1542,213862125977699),(1553,8744810635517526138919),(1556,8117414155484147163275),(1558,15053083652733704405030),(1560,50031738871839),(1565,14630715485),(1574,96768164479022),(1576,102258474082319),(1577,8080502667232071082118),(1578,47832447180831),(1583,50033618018335),(1585,10402258975),(1586,66528171491357),(1598,211690075019395083),(1604,100059182391311),(1608,129207784399021),(1613,463901001410535438),(1628,3154403342),(1629,8120664119),(1630,8120664093),(1637,10469965917),(1639,10133823519),(1641,12214304798),(1643,8121000024),(1648,119857237680263),(1652,792721504743784529),(1656,1548344),(1664,1058470170803527819),(1672,102264782684218),(1673,126449676247070),(1674,842273747645841542),(1678,117660227149882),(1679,100617059377291),(1690,14905419604508893634594),(1701,100617059385513),(1703,8191300226913437425753),(1706,1058470171944280203),(1710,1153050712659583149),(1711,6789163013784072274067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2560127 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc1ea824d067d 0x1c120c9c2190802 0x13dc20f81c30cee 0x66e28a851903d2) (w 0x29f20d8c10f03cd 0xdd403e817b00a2 0x3a40f4841f1192 0xe4c1ef85150a32)) (q (w 0xbd431a8d148387 0xdb417f8349179e 0x75c1d3827706de 0x274005808f13e6) (w 0x294c0788228838b 0x1e417f8815179e 0x274005817d0a5a 0xe41ce41e783ae))) (q (q (w 0x35c08380770ff2 0x2c04e80ed03ce 0xd041368244820f 0x29415386db0c16) (w 0x108c0ec818f00a6 0x1240338b69050e 0x2a8c39187970106 0x3474275811f00f2)) (q (w 0x12943cb872301a6 0x236408f89c101d6 0x2c0e281070ffa 0x7143fd809d01da) (w 0x182029c09d01da 0x14fc087851501d6 0x3b40e28053020e 0x2fac04d4061813a)))) (q (q (q (w 0x1bdc143812105fe 0x274076860700c2 0x185c31e405380a6 0x27cc3f383f680c3) (w 0x2c047809d0016 0x1ff43a281c280cf 0x5f44e081cf014b 0x1c040e140d38b52)) (q (w 0x41e3b087530eae 0x181c6ae80670eb6 0x10f4005850f1aaa 0x357a0c7c09d01da) (w 0x1d042c780bb152a 0x22c1b982c304aa 0x89c3ed880b16e2 0x35741438d55013a))) (q (q (w 0x56c15641c58c0e 0x35540adc09d02e6 0x426075810883cf 0x6cc08480a50e91) (w 0x34c03c8b690b52 0x14c005809d01da 0x63c6aa8067014b 0x181c6ae81c503ce)) (q (w 0x10f4005850f050e 0x34e04e80ed00a6 0x4261438ad903cd 0x1e2c3a481cf030d) (w 0x347447041878b52 0x4240bf418f8eaa 0x14c21e809d01da 0x2efc13b81208213))))) (q (q (q (q (w 0x1bdc04d84a503cf 0x34c30381090dc6 0x5fa069c00b13e6 0x27407680d3038a) (w 0x2c92069c053087a 0x2740b9815b0d76 0x27418e864e8213 0x7161d786d482b7)) (q (w 0x1d6c5d183c302e6 0x7a604e80ed0de2 0x41e4f981070dc9 0x42437b83af02a1) (w 0x1e941694109813a 0x70c06b86f31512 0x4242528cd713d2 0x56c4f985a90726))) (q (q (w 0x3b40ad81e90016 0x14c069817f013a 0x1a0c1e181c48213 0x54604e86f10eb6) (w 0x129409085d3034d 0x181c3cf878b0e2e 0x3b4140800b13e6 0x56e0298109013a)) (q (w 0x56c046c6070119 0x92c0d98a1900f2 0x27cc3038a3315b6 0x42414080530016) (w 0x352084c09d01da 0x2342a480790ab6 0x143a046c2810726 0x19c68f82b50886)))) (q (q (q (w 0x19e04e80ed0016 0x864137878d11f9 0x1de4033828115ca 0x27407686070eee) (w 0x51c0f040678016 0x143c252869b044a 0x35c07880f50362 0x2c04e80ed07ee)) (q (w 0x2b941288a3281ab 0x3b403380d50c0e 0x34c0298109013a 0x1bc40c3875a80cf) (w 0x1bda06ac00b011e 0x2c0478107014a 0x1294029806701aa 0x2960058067011e))) (q (q (w 0x14540fe84e7026d 0x23c02f8063014a 0x5fc005805300ce 0x17e04e80ed16c6) (w 0x234430382850141 0x8c405285190836 0x19c04e80ed00be 0x28ca02fc0d300a6)) (q (w 0x69414084930496 0x274076805f0c0e 0x2da202fc06700a6 0xe4c15580638366) (w 0x3b43cf80450f46 0x286005808f013a 0x296005808f094a 0x35607586fd0385)))))) (q (q (q (q (q (w 0x354371809b03cd 0x4430380a119ae 0x34c005808f0362 0x17c0338053013a) (w 0x19c0698053014a 0xa043bd401180be 0x17e30b8a0680a7 0x2a5a033c8ef01c1)) (q (w 0x286005800909ba 0xbd2052c8d90859 0x2740eb831b054a 0x43452940d38022) (w 0x6441438aca81ab 0x355426a841108c2 0x3b400883c70076 0x2b82070c17f013a))) (q (q (w 0x334c1b581290bc2 0x3b40698109867a 0x2b6405040d3813a 0x2740768011078e) (w 0x1bc15887f8826f 0x1c4c3f881a100df 0x1d414384830946 0x2820adc1d70022)) (q (w 0x56c08440a1967a 0x34c04e80ed026e 0x74c32e8adc81a7 0x2c0d281cd0506) (w 0x42604e80ed0022 0x10e40d140d381a6 0x2544143821f0ed6 0x5fc3038181075e)))) (q (q (q (w 0x3b406980cd0356 0x1b92066c011013a 0x3840664137899a 0x133c0ab85e4819b) (w 0x1874077858709b2 0xf1c059821d1542 0x27407680110016 0x23ca059c17f0142)) (q (w 0x139c10f85170836 0x68409e810081c3 0x1c41d7868b01c2 0x5fc06986070302) (w 0x28404e80ed0502 0x28606980cd0166 0x87c28b803f19d1 0x28201fc18109ce))) (q (q (w 0x135410240a18212 0x4459e822b0f42 0x2f940c8826e8167 0x33604e80ed0506) (w 0x3b40b9892917c9 0x18c448540d3813a 0x19ec04580c90562 0xcf406980b315ea)) (q (w 0x440bf809d01da 0x1f04629806481a7 0x274076831b02e6 0x4f439a406582fe) (w 0x32420882b101e2 0x2cc13f867b04d2 0x3b4069818100ca 0x196008817f013a))))) (q (q (q (q (w 0x14240e480f10199 0x27407680651706 0xd6075803480cb 0x2ce39183550f3d) (w 0x2cc066c4a5021d 0x34e26080110167 0x3860bf800b13e6 0x2c4f98011006a)) (q (w 0x1960bf80650142 0x1bdc68984a50335 0x4403280ef8dda 0x28400589f30982) (w 0x7540a8406582fe 0x148413f841b1172 0x27407686071746 0x19400885270cbe))) (q (q (w 0x406050800b02fe 0x128c4138c230119 0x2c4f98607050e 0x2e0c00887390202) (w 0x28403280e101ae 0x44077809d01da 0x2c0bf89f30982 0xe4c0cd40658142)) (q (w 0x3ac0e787450ffa 0x1304008808d8166 0x284005817f13e6 0x196032813700ca) (w 0x64422084d70d4d 0x1b62050c011032a 0x2a3c05080f114ee 0x4400582af0886)))) (q (q (q (w 0x2860bf809d01da 0x20c3fe80630309 0x440be810f00f2 0x23c193809d01da) (w 0x18e03280a10016 0x144c0c98395070d 0x15342088a77058a 0x1a2c2d885070dfe)) (q (w 0x106c1438ac10ec6 0x18c07587fd0a32 0x27407680110c0e 0x284005808f02fe) (w 0x19142f9406380ca 0x23c37b84a519a6 0x18c04ec09b0016 0x66a031c0650142))) (q (q (w 0x23c0bf84c10022 0xe4c00587fd0e8a 0x284005808f0e92 0x5fa008c06300ca) (w 0x44075806301a6 0x2c03280a1011e 0x2e03280a1013a 0x1e5a008c2790b09)) (q (w 0x1dc06a406399ae 0x1034264406583ae 0x1e403240778a2e 0x1960bc817b01ae) (w 0x2e5c24f80f90ed9 0x1d840c784ed11c2 0x2c03281d70266 0x1f8c13b80c6813b))))))) (q (q (q (q (q (q (w 0x2743aa80a18e6e 0x12ac0418792813b 0x9dc011812102fa 0x4a43b0836f13ee) (w 0xb6440e87570e02 0x31e1bb8133025a 0x1d8439e89f70045 0x16a069c81d0eae)) (q (w 0xd6c3d9405b852e 0x26ac1b789f701ab 0x4a43b08cbb0ba6 0x4cc16c80e18e02) (w 0x5ec276807681db 0x27429f80ed00ef 0x1e2402d874281db 0x3b4385877f0eaa))) (q (q (w 0x34202dc257013a 0x192c489809d8956 0xb0413d84ed11c2 0x1d5c3b0881d13ee) (w 0x540438cb90f8a 0x1e1c0e340ed80b6 0x34431c85610baa 0x7430c860f0d1e)) (q (w 0x7c5d540ef84f6 0x175c331861707b2 0x3bc4228267065a 0x4bc095827b04f2) (w 0x1ed44608a730ede 0x1dfc3aa878913ee 0x540438cb901da 0x149202dc53f00b6)))) (q (q (q (w 0x3b61e383f90e3a 0x15bc07683d10745 0x75c03a860914c6 0x1c0a076c00b078e) (w 0x2edc1e88d1d03f6 0xf1c09980c711c2 0x31e03b805b01da 0x168c4b789e31269)) (q (w 0x23843ab87610eba 0x4cc096881d09da 0x16c063807701e3 0x23841fc8d1c818f) (w 0x29cc61880f101ae 0x16c06380151182 0x31e39f819680b7 0x27dc4d582ff0e86))) (q (q (w 0xd441b58cbb17e2 0x1dfc3aa87890e6e 0x1f5202dc05b0e16 0x226c2f8835b096a) (w 0x1aac316836b06de 0x4063b085d30e02 0x3ec1b684530d35 0x4260eb836901fa)) (q (w 0x852036c06d0e9d 0x1b2c29e41218e8a 0x75c0358beb04de 0x1bc0c8413d850e) (w 0x1c4c345826f01da 0x1be14381d700ea 0x5463b081291135 0x55e46080650029))))) (q (q (q (q (w 0x8b203bc13300ed 0xc3c30d815b8e5e 0xc3c69a41738f6e 0xd4406d86170fc6) (w 0xa4c0b9831881b7 0xdbc06a836a82ff 0x2fac17f85d31356 0x616380853f050e)) (q (w 0x61e364833d18c9 0x281c2c9873f12c1 0x1ed413d82791356 0x61400a8c510582) (w 0x1d5c380876113ee 0x2dbc4fe41858ada 0x63e18c85db0526 0x9ec13c87e301b6))) (q (q (w 0x5453980870ee6 0x47c097812b0142 0xb743cb872302ae 0x96c19941938016) (w 0x26f43968600832f 0x9e41a885d31356 0x21c65c876f04f6 0xd440cb87368343)) (q (w 0x540cbc1a102f6 0x16c0c281930142 0x201c68e40a18ada 0xd6406a4185893e) (w 0x1c040a8836b095e 0x3563b085d30252 0x28429f80e10e79 0x1e5c2b6835281c3)))) (q (q (q (w 0x157c1fd41938e9e 0x29cc1b5889505c2 0x1d3c14b83510326 0x18aa0c9c7970e46) (w 0x1cdc3f181eb17ae 0x1bf41a885d31356 0x15b40cb88ef0e8a 0x28605080e10326)) (q (w 0xb0417f8311018d 0x1f241638515083e 0x71c63e40c78a7e 0x5462880c681c3) (w 0x1d84380875701da 0x3b409482c681db 0x14fc0ee89f31a3a 0x1d8438080a100b6))) (q (q (w 0x1394034814c81db 0x199c13b83e110b6 0x117c57881db06da 0x11140d685650ade) (w 0xf1c46d865f10a2 0x55a0a6c00b03ba 0x5361a8814d023e 0x32e4163829512e9)) (q (w 0x3a413d827900c6 0x21c08788c10ee6 0x5340764193894a 0x12820a6c0a100b6) (w 0x5e404187110f6e 0x1c8c0d0c17d021e 0x53401a80cd0f2e 0x28402d81dd13e6)))))) (q (q (q (q (q (w 0xe7c416403581da 0x3360c387608143 0x2fac00a89bd1065 0xdb41b5827705fe) (w 0x3b62738035067a 0x2b8409289bd00d9 0x139c066833d06d6 0x168c3b0406d81da)) (q (w 0x1e8c043884481db 0x6cc00a80ed0b46 0x15942b789f30fca 0x5420a6c3dd0d22) (w 0x3ac0d041879a3a 0x6963cb87230e9e 0x27cc0c381a78b46 0xd41ee8691029a))) (q (q (w 0x6ae5318014829b 0x16c036814d043d 0x1b44077406d89ce 0x4ac42287b51972) (w 0x21c4fb8125025e 0x29cc29f819702ae 0xbfc5f580151066 0xcf41b6836b04ee)) (q (w 0x1c0a066c035019a 0x6141a489871852 0x47c28a89bd093e 0x536005876102ae) (w 0x109402381390c19 0x6146a789870e06 0x18a4346895f093e 0x3e40a6857d0e7e)))) (q (q (q (w 0x1d5c0a984c10a7e 0x2c3b081570ba6 0x347448388f68273 0x26ac4fb81010272) (w 0xf7429f87610ba6 0x2de00e80b68203 0x2da09cc4910cc1 0x21c539884501b6)) (q (w 0x4bc0958109002a 0x1c8c3d1815706a2 0x2de23c82dd0f2e 0x5b408f813909bd) (w 0x2c1ee806514c6 0x7403081c680cb 0x4ac3e38cb903ca 0x21c5398845025e))) (q (q (w 0xb7429f819702ae 0x184032801480c3 0xd402d806d016e 0x1b9c250822c80cb) (w 0x6843db812f02ee 0x2de3cb872302ae 0xbfc531842f0745 0x2dc0308a69002a)) (q (w 0x1944f988f70ab6 0x1b4066810107ba 0x1252030c05b006a 0x1841bf83810d22) (w 0x1b401a83dd00b6 0xc0453040618016 0x1f8c605889503d6 0x1d3c14b85ed06a2))))) (q (q (q (q (w 0x1dd43cb87230ec2 0x2efa032c061006a 0x18aa036c73d01aa 0x57c3a286fd062a) (w 0x174c47787e31356 0x14bc1bd863a816f 0xc07786790a6a 0x1ed400e812f0256)) (q (w 0x29cc42288c11972 0x11e44fb80b7010e 0x1dd4032806d0e6e 0x18402d84c10a7e) (w 0x64c05b406d806a 0x1dd403281870e6e 0x14fc030806d13e6 0x8fc3954061806a))) (q (q (w 0x12ac116406589ee 0x1b63db89f701a2 0x213c043801104c5 0x1e5c1a8806f002a) (w 0xd403082dd0ec2 0xd3c16f8724816f 0x15c01f40cd824a 0x47c2138791065e)) (q (w 0xd443f182df0912 0x1e5c39185ed04ee 0xfe00580cd0db6 0x16c01f81a513e5) (w 0x2dc3a7876100c2 0xcf465e403f806a 0x344202bc03f0d92 0xbc43c880f909ce)))) (q (q (q (w 0x13041cc89310fda 0x31c00a40b78016 0x55c087806f02ee 0x15c05b89f31a3a) (w 0x1d5c01f805b00c2 0x50417840578e02 0xc9425f80f90192 0x1d43048adf0112)) (q (w 0x22600583991262 0x12e431381950891 0x224205bc00b0d0e 0x24c405b821f199e) (w 0x1a7a05bc00b0732 0x49418b82f101f2 0xcf40ab836b023e 0x15c01f806100b6))) (q (q (w 0x22405b8014818f 0x18402d8035018e 0x2de03780148113 0x14fc03781930029) (w 0x2244f9805700c2 0x2c3044057807e 0x195c2b887d080df 0x8ec315806d03ca)) (q (w 0x1d5c5df836b06b2 0xfc094873d0e02 0x22612b806100ae 0x1962063c8ef004d) (w 0x15f437e83150e22 0x3a41a887e31356 0x43c20f80eb01ca 0x69c3e4877500c6)))))))) (q (q (q (q (q (q (q (w 0xfc4f984a500ae 0x22401ac0c7006a 0x15c01f806100b6 0x47c17889f280c7) (w 0x29cc460859501ae 0x5401a873d0252 0xfc030805b00c6 0x47c425403580ae)) (q (w 0x4201fc00b02f2 0x152008c73706a2 0x199202bc00b0216 0x23c447089f70956) (w 0x1d542e9805b89da 0x1e22030c7570ec2 0x5b4139406380ee 0x30c403c8015050e))) (q (q (w 0x242044c00b0f8a 0x18043888333062a 0x1b41a887e31356 0x1c2c3bf85d30f6e) (w 0x18c02a80130112 0x1d0a044c00b00c2 0x224031807711de 0x60a030c03500c2)) (q (w 0x47c05384df0536 0x26d41768a731182 0x15c00280fd002a 0x2c21e82dd00aa) (w 0x4a42388166800b 0x26ac32b80050e7a 0x1d6c08385d300da 0xd43ab87010ec2)))) (q (q (q (w 0x1a6c38c89f2800b 0x1e5c06b8ad50342 0x176c12940578e46 0x18e17b828d0b76) (w 0x16dc03bc3230c01 0x81c6a5408984a6 0xaec1498b25112a 0x2b6402b80630112)) (q (w 0x15b421e82571aaa 0xd443db87230f2e 0x9dc3f181eb05fe 0x5cc0c740578e6e) (w 0x544608279023e 0x1f8c39b81eb00ae 0x2c16e87970e46 0x180c032860080af))) (q (q (w 0x174c3db83510e6e 0x15e02b856d13ee 0x2254539855f13fd 0x1cdc14b83530602) (w 0x1e5c391874f0fc6 0x1bf418a832280c7 0xd443f189ab0c02 0x1cdc2e988ef0f6e)) (q (w 0x2144002805700c6 0xd421e856d00c2 0x15e32b806c800b 0x12ac39384070a2d) (w 0x5442f8835b0ed2 0xb741848cbb137e 0x16ec05880570536 0x174c2dc89ab0aba))))) (q (q (q (q (w 0x1d843ae875b091a 0x16ea02bc7570e02 0x1c8c3cb815f02fe 0x8342c8857680c3) (w 0x5cc2ed831880c7 0x186391879700c2 0x4ac149872104c1 0x213c4188c0b025e)) (q (w 0x1e8c3918797002a 0x7ac16e806080cb 0x18639b835106d6 0x95c0308bfd0e9d) (w 0xdac0f5806300ca 0x1e7c3d1851d0e6e 0x15c1a887970e46 0x1da030c035000a))) (q (q (w 0xdac27d8311062a 0x18e1a8873717e2 0x2c09140658e36 0x4ac0c5879880ef) (w 0x544188c0b025e 0x14cc11f806500ee 0xbfc18883150c02 0x4c39b836b04ee)) (q (w 0x1de005835100aa 0x1d1437e855d022d 0xc540af848f0e92 0x13ec27b83090622) (w 0xd445f8836b00ca 0x1842e980770ba6 0x1601a800500ae 0x15e005816d05f5)))) (q (q (q (w 0xbc400580fd00a9 0xbec152810c80c3 0x19607e81d5156a 0x2c02b816d0219) (w 0x1dc15282fc80ef 0x19f203bc00b02da 0x1e22044c4370c32 0x143b0835103fe)) (q (w 0x1d3c16f836a8123 0x1b40098618818f 0x4b4068c00b00aa 0x1d5c38087550262) (w 0x1c2c3bf80d081ab 0x354099812f0256 0x5ec03c807681ab 0x5e446080d7002a))) (q (q (w 0x22e045801480ef 0x1404880d500ed 0x179c0aa4077806a 0x23c402d87b70c4a) (w 0xc245df80d311c2 0x23bc3aa87010eae 0x23bc3ad856d05b2 0x34c3aa40d585b2)) (q (w 0xc5409040d38e02 0x1cdc3f188ef0666 0x230403e80d306a2 0x5ec0bc89ab0ada) (w 0xd403b809101aa 0x34e1ad836c8123 0x243c09881c10eb1 0x1cf409488d9175e)))))) (q (q (q (q (q (w 0x1401a875b0eaa 0x36e078875481ab 0x88c26584f10111 0x5c03e83d315ce) (w 0x1d7406d817902f6 0x1404887010eaa 0x127c08d401788f2 0xc7a044c4ed11c2)) (q (w 0x1d0a048c2d90266 0xb7c0c580a9020a 0x40c04881790662 0x5c1a887e302b2) (w 0x35200bc07708f2 0x1d0a06ac7611356 0x35404888d918be 0x5e03b801713e6))) (q (q (w 0x232203bc0610ec1 0x3b427384df084a 0x27cc08f875b1a3a 0x5c08f80770016) (w 0x5203bc035000a 0x12741d28c5100ca 0x2c03c83991122 0x1d5c03e80d08123)) (q (w 0x281c1f7407d8e02 0x26ac03d87470c16 0x27cc072807c81a3 0x5e40bd80d70122) (w 0x1d8400b800500ee 0x14408e4077806a 0x1f6538841907d6 0x1a6c28083e101b1)))) (q (q (q (w 0x1e4407e80610db6 0xe641c582f1084e 0x1f2030c00b023e 0xe4c0bb807d81d2) (w 0x15b43cf87230166 0x1282048c12b0982 0x1edc46481770dce 0x1e7c39187970166)) (q (w 0x149c2228449084a 0x4bc08f84c10122 0x2c092806113e6 0x67429a80628123) (w 0x194c14e8895046a 0x2cc07480030c2e 0xc4439b81eb0b52 0x18e16e835106d6))) (q (q (w 0xa7460580570029 0x35c07480030ca6 0xbfc16e85a90166 0x18c1a8836b0622) (w 0x27cc095812f0982 0xe09280610122 0x15e29a85330c01 0x5c00280350005)) (q (w 0x2eac00a400380ee 0xe3434a8065079a 0x290c24e8149043e 0x35c1788a451122) (w 0x186005839902f2 0xaf411a80570f9d 0xcc419981eb01ca 0x27cc39b836b02f2))))) (q (q (q (q (w 0x1dc1a8800300c2 0x5c002803505ba 0x5f405687648007 0x142c0a9806185ce) (w 0x6a406b873d0e02 0xe64178879108ca 0x1400b84c1006a 0x2c08f80030252)) (q (w 0x3ac68e803e80c7 0x5c031806593e6 0x18e0bc80030e7a 0x233434a85030d91) (w 0x1aac24f81af07b6 0x18c06b80dd0e62 0x1401a82890a4e 0x194001873d002e))) (q (q (w 0x18e00180170e7a 0xbc407b80f30d35 0x149c570811f0086 0xa2406688ef05be) (w 0x10e1a8836b004e 0x1e7c3a780eb06a9 0x10c4f984c10e46 0x18c1a8836b02b2)) (q (w 0x1400b80350006 0x15f41d4848080cb 0x5dc26f86e7084a 0x168c3e4884b09ce) (w 0x19447786fd0ffa 0x27cc02b811f025e 0xd441b581590086 0x1400b800300c6)))) (q (q (q (w 0x21ca00bc00b006a 0xccc0bc83110152 0x5c06382df0662 0x1cdc1b581eb00ae) (w 0x14001806306a2 0x1665c82c08007 0x7c200bc0831809 0x1840bc403581f6)) (q (w 0x126c21d80968087 0x18640364061892e 0x186005806080c7 0x18201fc4a5007d) (w 0x27441e24065835e 0x16ec22d843480ef 0x2243c140838b7e 0xba415e87588123))) (q (q (w 0x1240de808105d6 0x8d430b84ee8093 0x5dc42a8c9b009e 0x5f204bc0e301ce) (w 0x1452024c1790092 0x2c3e140b38ffa 0xe4c3428112818f 0x168c0cd873f0816)) (q (w 0x3364fb87c9094a 0x125a06ac00b0935 0x2c41140d98016 0x3b6005886c81b7) (w 0x1faa077c00b08c9 0x2c42f40f18016 0x3ee005890281e7 0x2baa07ec00b1461))))))) (q (q (q (q (q (q (w 0x2c1f241018016 0x41600589548207 0x10a202ac00b00a9 0x2c06241078016) (w 0x4260058626818b 0x1312085c00b0e75 0x2c4e5410f8016 0x45e00588bc8227)) (q (w 0x113a08dc00b12f5 0x2c117411d8016 0x48e00585b28243 0x52005c00b02d9) (w 0x75400a4125844e 0x4ae0ec80148253 0x52096c1cb0029 0x9bc00a412f8f96))) (q (q (w 0x4e614280148267 0x520a0c2750029 0x75c00a4149844a 0x5460e68014829b) (w 0x520a9c8130029 0x13ac00a415793da 0x57e12b8a5882b3 0x520b6ca8b0029)) (q (w 0x2b0c00a41779286 0x60e56c801482ff 0x520c2cab50029 0x2f1400a41878e26) (w 0x64e4d68014831f 0x2c820cacb710029 0x352c00a419784ae 0x68633980148337)))) (q (q (q (w 0x520d2c7d90029 0x19d400a41a78cb6 0x6ce4c980148363 0x520e0c3b90029) (w 0x44c00a41c391ae 0x71634e80148227 0x520b2c1650029 0xb0c00a41c99426)) (q (w 0x48612b81208397 0x520e6c88b0029 0x1f6c00a41cf95f6 0x756271801483a7) (w 0x520ebca190029 0xe400a41d995a6 0x79656680148073 0x520f3cb690029))) (q (q (w 0x105c00a41e989fa 0x7c612a801483d7 0x520fcc3d10029 0x62400a40298052) (w 0xae01580148313 0x5201ec03d0029 0x11400a41e183c2 0x1d603a8014808b)) (q (w 0x520fdc3570029 0x273400a400b8016 0x14e029801483ff 0x52100c4750029) (w 0x14e400a420386e6 0x19e03380148413 0x52086c10d0029 0x4f400a420d8906))))) (q (q (q (q (w 0x4f617f85f4802b 0x4de00182dd026d 0x85629a852f0b75 0x1eea10cc0331899) (w 0x1b7a10dc20b04f2 0xb94174835904f6 0x1ad210ec36b06de 0x2c10642259226)) (q (w 0x8a639f8a06844f 0x1cdc4d58351137a 0x1bb436e86e5045b 0x4dc3718055044e) (w 0x8be00186f713ee 0xfc43e4844d13e5 0x142454442318836 0x15fc11782310146))) (q (q (w 0x1bdc02a803701ea 0x28e09b80030dc6 0x1c405f80b502d5 0xe1c123816503b2) (w 0x5462681870636 0x2c3d687330266 0xc371806b0dee 0x27dc1164015826e)) (q (w 0x1b7437286f7002a 0x5600180a30dda 0x1bb437281370021 0x2dcc05b820f0006) (w 0x1b8c05186e5002a 0x1b9446f81370006 0x60446f40118006 0x4600186e50022)))) (q (q (q (w 0x1b8c00ac22700a9 0x1c600186f7026e 0x1b8c3d686310e65 0x1c4372834f026e) (w 0x1c600180110d7e 0x145c28a841d0139 0x9e430d89f709f2 0xdac1b68311062a)) (q (w 0xd3c37686dd0dee 0x4435f80030dca 0x56a001c00300e2 0xc9c00140118f6e) (w 0x1b8425e868080e3 0xadc081409d8006 0xc504834702b2 0x2d615080028147))) (q (q (w 0xa05bc2a70005 0xd7c00140bf8552 0x4de110800281eb 0xa092c1250005) (w 0x51c001415987aa 0x5160a28002828f 0xa0a1c1430005 0x4fc001416b8676)) (q (w 0x4ee09d8002827f 0xa0c3c33f0005 0xd1400141d98686 0x8861a08002841f) (w 0x85a113c3470005 0x1c414f421780e2 0x8be038829a845b 0xa109c0710425)))))) (q (q (q (q (q (w 0x6340014231855e 0x5260a48002831b 0xa119c2b30005 0xd840014235866e) (w 0x8ee19c80028473 0xa11fc44b0005 0x3cc001415782ae 0x3ee07d800281e7)) (q (w 0xa0b6c16d0005 0x148c001417f82fe 0x7be03881ee848b 0xa080c1010005) (w 0x2a740014247906a 0x92e29480028493 0xa126c2b50005 0x1704001424f8b56))) (q (q (w 0x94e2e1800284a3 0xa12ac5c50005 0x173c00142579636 0x97e2ee800284b7) (w 0xa130ca1b0005 0x178c00142638b06 0x6560ca800284d3 0xa136c0710ea1)) (q (w 0x65c001426f8c7e 0x90e1218002832f 0xa0d2c1a50005 0x6c4001410b8216) (w 0x90612080028363 0xa0d9c1b30005 0x4d4001416382c6 0x7060e08002826b)))) (q (q (q (w 0xa138cd010005 0x72400142738d4e 0x72e0e580028393 0xa13ac4510005) (w 0x484001427d8da6 0x9fe59980028243 0xa140c6ef0005 0x74c00141cf839e)) (q (w 0x7560ea800283a7 0xa141c6d90005 0x324400142858dc2 0xa263fb8002850f) (w 0xa145c6fb0005 0xd8c001428f8e1a 0xa5632680028527 0xa14bc32b0005))) (q (q (w 0x7a4001429b8ac6 0xa7638f800283d3 0xa14fc0710ecd 0x2f400141f183e2) (w 0xa60148002817b 0xa0c4c1890005 0xf4001402b8056 0x7860f08002807b)) (q (w 0xa150ca090005 0x167c0014045808a 0x7fe0ff80028547 0xa029c0530005) (w 0x57400142038406 0x7de0fb800282bb 0xa152c0710b29 0x33c00141df83be))))) (q (q (q (q (w 0x33e03885748007 0x25a021c0710085 0x1c430a409780e2 0x1260388048854f) (w 0x16fa038c0710439 0x38c05480ab091e 0x79609c81e4843b 0x1e5427081230191)) (q (w 0x118c08440c98732 0x166c1cc80c90bca 0x10436340c989c2 0x1e7a084c6fd0e8a) (w 0x1ff425286f70a0a 0xe1a091c08f03fa 0x111c0c880f503ca 0x8840a481250206))) (q (q (w 0x2d142dc41fd80a6 0xdc41b542a9891e 0x1e7c3d188170e9a 0x2c040108cbb0f2e) (w 0x81c00482bb0f5a 0xaa40f281250692 0x48c223819103fa 0x88408184251622)) (q (w 0x7f6092814900a6 0x127c08b821901a9 0x10206ac405119a 0x23c46c86dd0dda) (w 0x1eb4580802101aa 0x64402981e50212 0x47c0a18149028a 0x48a06ac1fd024a)))) (q (q (q (w 0x7cc1028123884a 0x356092852701aa 0x174c0f9caa70f3d 0x40c21285bd0b7e) (w 0x5ac1468149024a 0x7940e041fd81aa 0x5ac11a81fd02b2 0x73a06ac14901aa)) (q (w 0x73e0c382270f5a 0x5a61b2816913cd 0x5a41f8850103e1 0x3c079813303ea) (w 0xa1415080c30072 0x1eb40ca400f8392 0x14c0e7800f01e7 0x95c037400f81aa))) (q (q (w 0x4cc0bb812d03d2 0x2fc11980390456 0x354029800f039e 0x35407980a2801f) (w 0x48c07d400f801e 0x4b40cf81a100ba 0xe4115813308d2 0x3c0e780bf0466)) (q (w 0x1afa007c05301aa 0x236436e86ed0082 0x10f4101405d8212 0x4940e5827303aa) (w 0xa409482f2817f 0x61c1b282490346 0x5140ca8a2f049a 0x66c13a80bf028e))))))))) (q (q (q (q (q (q (q (q (w 0x4a41064029824a 0x17da05fc71903fe 0x1c0d283490c62 0x52408180bf023a) (w 0x2c09940bf8052 0x14aa005c0bf03c2 0x2a05fc23104b6 0xa429380bf0f5a)) (q (w 0x101417e400b801e 0x5dc0b581ff0252 0x2e007800b028a 0x2a007c0550d35) (w 0x1bd4076400b8f5a 0x41c626803301fa 0x136c3a14029800e 0x21640bf40338e92))) (q (q (w 0x2fe5df86e280ab 0xa0206ac1df011d 0x3ce3c480ed8612 0x3b4015811f0111) (w 0x4d206ac0d501e6 0x1d0c470805b0bd6 0x15b406a87450e9e 0x26c03340d5824a)) (q (w 0x2c06a86e30dee 0x100c2ad8a6880cf 0xadc276826a81ab 0x9dc0d982610442) (w 0x32ec1a4827f177e 0x3ce1ae802081db 0x147403689bf1225 0x1dfc3c187851976)))) (q (q (q (w 0x3ee3a187890e16 0x3cc01480ed03fd 0x9409a808f0292 0x2efc65d827701aa) (w 0x33a012c0530612 0x24d400b83770866 0x9461d87a303e6 0x191c109402581f6)) (q (w 0xddc0368c09046e 0x1d2c3a78b450066 0x9607d80250e8a 0x206c03689bf02cd) (w 0x1b7437686f10dee 0x19c00580250dc6 0x6e411687d0804b 0x10c489865701c6))) (q (q (w 0x32ec03689ab114e 0x1c2c3bf87830612 0x63c0e040298f12 0x224333811f022e) (w 0x127c252808f052a 0x9dc1a4814911c2 0xc245df8cbb026a 0x1ee438240338a4e)) (q (w 0x2b9c49a8457083e 0x23c400b8377103a 0x1c8c61d87a311c2 0x5e01480330f2e) (w 0x88c44e84a513c5 0xf4c40e89f711c2 0x1d143a5874f0e86 0x20744f74017802e))))) (q (q (q (q (w 0x44428a85a312de 0x1bdc3758aed118e 0x2c01280170dda 0x216c0fb401780ce) (w 0x2c21e817f00aa 0x1f5c2688200804b 0x30417b825505a2 0x33840d38667165a)) (q (w 0x9cc037825102ba 0x2c09280250462 0x4ec0d14025802e 0x75c5928129027e) (w 0x1b6c0cd814103c2 0x1e8c26d8919040e 0x1bdc022879f0f12 0x9400b800b002a))) (q (q (w 0x3c3358162802b 0x93c2358185006a 0x149c00a8231017a 0x2e00b800b004a) (w 0x3e37b859d14fd 0x233200ac4110205 0x168a00bc6c70ffa 0x70c08e40259572)) (q (w 0xf740a4800b03fe 0x103c2434029824a 0x1bdc075897d02fa 0x5c03780211976) (w 0x64c1c380f50692 0x23c0c6812507ba 0x40c2128029088e 0xa609281490016)))) (q (q (q (w 0x1c8c3c481270081 0x2ae44de80338f2e 0x3d401ac06f0042 0x8841a48cd30052) (w 0x4941ee8193070e 0x1b1a014c18d0016 0x1b8c3a587431232 0x10e095820c8083)) (q (w 0xe1c05b805383fe 0x63400583dd0326 0x5a014c1250052 0x60c2a881151976) (w 0xd24115800303f6 0xa8414280c30176 0x73401581cb0392 0x23a001c0290016))) (q (q (w 0x13d43014017804a 0x9637588410d7e 0x92015c029044d 0xd241158239006a) (w 0x28c0e681d90542 0xc015800b0052 0x82401681528007 0x2c00a8052804b)) (q (w 0x5600181250292 0xb5c1d8842100a5 0x24c0ba40298016 0x36c21883210b5a) (w 0x10841d8866b070a 0x159c09c802503fe 0x2c01483870412 0x4940018221031a)))))) (q (q (q (q (q (w 0x10465d80328053 0x16b2015ccd30042 0xe8c1bf88a10862 0x159c09c8153004a) (w 0xac07a838702a2 0x8841a480150052 0x634092800b00de 0x56401281c0802b)) (q (w 0x540a4800b046a 0x21e40ac40158006 0x89c01c81330256 0x2c00180150542) (w 0x2c0a280528007 0x240406c40158006 0x2e409d80c11572 0xc00581c303fe))) (q (q (w 0xa600a812507ba 0x174c052809b1311 0xa4015c08f0332 0x494001811f002a) (w 0xce49e87428053 0x4141f3813d05b5 0x55c24f8473008a 0x156c2b285a50226)) (q (w 0x7e401281c5070e 0x5ac11d818d0362 0x2c014806f0006 0x10418485f2804b) (w 0x127c2a881e7008a 0x91406c81150ba2 0x52c59682f90182 0xc11d8149004a)))) (q (q (q (w 0x540058029024a 0x8ec02181b0802b 0x17400580290006 0xc08f8015011e) (w 0x2e40608114802b 0xa6269809c804b 0xa4095808b0281 0xc0058145028e)) (q (w 0x16940974029802a 0xe63d68132806b 0x69c0a580251132 0x9602a824100de) (w 0x9040e980170089 0x54014802500aa 0x2c0c487ad0006 0x127c184889a802f))) (q (q (w 0x5dc06080b901b2 0x11409d80410056 0xc08f846902ee 0x1eb40148017002a) (w 0x23c4e08032802f 0xec408a8cd30ba2 0x30401083490aa2 0x1e417c82330172)) (q (w 0x11a40bb81b302da 0x2c03781950266 0x1eb40018015002e 0x5040168034802f) (w 0x2c003812b02ee 0xc00a806f002e 0xe0433585fc8007 0xa4c14582970322))))) (q (q (q (q (w 0x9f41238387021a 0x5940c68253047e 0x1e0a4814d0462 0xa6c0188165152d) (w 0x236c2aa81ab049a 0x4940c6814907ba 0xe40058003029a 0x560058003029a)) (q (w 0x64414780350809 0xf40a4800703d6 0x8c403a823f0496 0xc0a6801500de) (w 0x25c0bd40038016 0xc04172400782fa 0x32e4003400b8522 0xc00ac087000f))) (q (q (w 0xecc11240178ada 0x32ec0f183d6804b 0x1e7c5d185d30612 0xa1c00b87170f16) (w 0x942f94017887a 0x961848cbb0be2 0x83c103847710a9 0x1f44014c28d0532)) (q (w 0x9e41a483590c26 0x6f405f836b03c6 0x1bc437b859d1512 0xc00b86dd0dda) (w 0x2eaa00bc43d050e 0x1d14390854300a2 0x99c02782168057 0x194411785bb0056)))) (q (q (q (w 0x29c13c89ff0c82 0x15b40be817b000a 0xae64487450dfa 0x1b8c3a78b451356) (w 0x5e00180170e92 0xb6148830305c9 0x185c4df85310339 0x844105851d0d2e)) (q (w 0x2154003821d01ce 0x6f4016817d1972 0x30b2003c003010e 0x39c0f682110c32) (w 0x5f464d8855043a 0x1e8c04381bd0a8e 0xc003872303e6 0x19dc3848434800f))) (q (q (w 0xecc2b086890d1a 0x226c2f885bd08ae 0x174c0da82e105c6 0x7b42f8403181ce) (w 0x99413385ff0616 0x8740738031005a 0x1c5c0be89c102f6 0x21c2e9879b0f16)) (q (w 0x1e00180070f3e 0x1e62018c5310be1 0x15ec00c8591009a 0x17fa00cc8550e9a) (w 0xb414c8019072e 0x6f44df88570b76 0x210437b86f31036 0x1c36e86ed0de2))))))) (q (q (q (q (q (q (w 0x21c200cc003000f 0xafc4de860107ea 0xaaa016c0b1053e 0x6c01681bf003e) (w 0x15742dd817d02f6 0x2d143a58c89005b 0x1b8c154848f0e9e 0xce37e87450e92)) (q (w 0x5e00180170032 0x129a00ac56d0029 0x7c1d681ed0c32 0xd61558afd04ca) (w 0xa01cc2070541 0x106378803d88ce 0x38c17187090105 0x9740be89c102f6))) (q (q (w 0x1e02021c6690376 0x99c03d87470c42 0x27fc319851f0086 0xaec0018041140e) (w 0x1e2c38b856d002e 0xe600b80390de2 0x27fa00ac003002a 0x1ca43e880f50052)) (q (w 0x1b7437686f7001e 0x6f400b82bb002a 0xaa00ac0030072 0x2d1400186e30576) (w 0x5600a8749002e 0xc00a80330032 0x5e46086e2802b 0x660018c630029)))) (q (q (q (w 0x3a014c5d30049 0xff42c583e30286 0x5442c8855040e 0x6400186f1087a) (w 0xb9414c8616801f 0x214394809b140e 0x6f4005800f00fe 0x6436e86ed0de2)) (q (w 0x47c00180170006 0x5c0018007002a 0x1e0018015023e 0x23a005c4f304c9) (w 0x147c4dd400f9382 0x563848685140e 0x109413382e30b7d 0x2374077851b040e))) (q (q (w 0x226c35e401790a2 0x184032849f109a 0x5e06b8003002e 0x563cb80150f11) (w 0xc242e980310051 0x5c13d80150033 0x5ec0058cb9023e 0xc0be80dd01ce)) (q (w 0x3e007856d0a7e 0x1a00ac27b0051 0x54394400f801e 0x5637b86ed0dba) (w 0x1c29f8003001e 0xc00a8003010e 0x252007c0070a7e 0xd2436d8181043e))))) (q (q (q (q (w 0x99a00bc36b114e 0xc0417080298bfe 0x1e2400b80648057 0xdac1ac8a070e12) (w 0x1e8c3cb86bd0056 0x37407180d71972 0x9ec0bd811f01ce 0x64001817d0016)) (q (w 0x5f429f800b04f6 0x43a005c0031972 0x30ec1e98515093e 0x1a4400540198f12) (w 0x21c1ee89c1011e 0x540078003000e 0x1e003853f0006 0x2e0ce80e70e11))) (q (q (w 0x1b423389ab02c1 0x1d3c3a286fd001f 0x1c00186e3002b 0x74409b84dc800f) (w 0xbdc17e8227048e 0xc64d5814e8057 0x5cc1b5891302b5 0xe60b0806c8067)) (q (w 0xca016c02d0b71 0x9ec02c40338f6e 0xa2008c01104f2 0x9ec4ff8637038e) (w 0x176420f84b68053 0x332c2dd85170a2a 0x2c94143826f0a36 0x1ed400886bd00d6)))) (q (q (q (w 0x16ea020ccb9042a 0x26ac2e989ff181a 0xa3405a82150082 0x35c08f8cb90056) (w 0x11e453988c10cde 0xae2b680870a7e 0xf3428a847d1755 0x4dc13785891996)) (q (w 0x1af40358289164a 0x6dc53980df01ae 0x382020c06f0056 0x281c4ff86170c6e) (w 0x335a021ccb904f6 0x1044d58043094a 0x230433780e501d2 0x1bc01581b714e6))) (q (q (w 0xc043853f05ba 0x139c2ed86028057 0x5c08583670632 0x48435e880900ca) (w 0x1e8c3cb80190022 0x9ec13c8cb905ba 0x15c11440178006 0x2af42f88367137a)) (q (w 0x1062e989ab13ee 0x2eac13385730b75 0x194400f801d045e 0x5a00fc9ff0052) (w 0x14fc348804b0082 0x230408f80d707ba 0x19bc0438cb914e6 0x9b200bc0030056)))))) (q (q (q (q (q (w 0x4744fe804709fe 0x3a41c781210052 0x1e8c3cb877d0332 0x21c65c80a7023e) (w 0x32e433780170082 0xb740158a731182 0xc04380070a7e 0xae10b8266802f)) (q (w 0x10c3208001003a 0x613c80a713fe 0x760438cb9003d 0x34405780ad0c19) (w 0x7e0bc817d0102 0x10605480ab0b79 0x2021c08101a1 0x1e2c3cf82c11356))) (q (q (w 0x46c34d40019972 0x6a40d78257035a 0x1160018197076a 0x11e053839300f9) (w 0x1df402280110d79 0x15b42608851008e 0x1e5c08f8003010e 0x27f4009805e808b)) (q (w 0xddc3cb8c3b018a 0x1e5c16080450f12 0x4053811f1972 0x15b40438a731182) (w 0x2582009c00305ba 0x10d41bc84590b26 0x19a4328822f0c1a 0x9e413d8a0713fe)))) (q (q (q (w 0x1164d58cb90582 0x15c2f883670cdd 0xb7402380450a62 0x230405380871972) (w 0xaa023c5d314e6 0x9e44ff87210c82 0xa7a015ccb90582 0x14bc10a8545072e)) (q (w 0x11c1bb802b0a62 0x29c00080131356 0x21c53988c11972 0x15b4001843d05ba) (w 0x11ec2a085ee8003 0x99c117860d0b76 0x4c40278651008a 0x5ec160802b13fe))) (q (q (w 0x4e00f80411356 0x19542dd81ef06d5 0x1c8430b85db06b2 0x6c13c8035037e) (w 0x1e8c3cf81f30582 0x29c0438cb90f2e 0xb0200fca731182 0x32e43c5879b003a)) (q (w 0x29cc46080a7010e 0x4c28e802c803b 0xa7a009c5d31972 0x85457e801b037e) (w 0x4c298852f0f1e 0x7c2e989ab003a 0x29cc4608cb9014e 0xc00b8001010e))))) (q (q (q (q (w 0x1b2000c00705ba 0x1b7401c40078c36 0xc5400340138dda 0x4c1b6836f06b6) (w 0xc37686dd1356 0xa0a000c0010dee 0x29cc0bd80d7023e 0xc04380010006)) (q (w 0x5e5398002800f 0xe0400485670af1 0xf1c14384490076 0x1d1400886a88013) (w 0x7613c80708037 0x81c0ae401f86de 0x1acc03186bc8057 0xfcc06e80e70262))) (q (q (w 0x35c65c82f10036 0x2304539811f014e 0xf40008003010e 0x6c23780168037) (w 0x1b7400888e48037 0x1a8437180030dda 0x34c019401b8036 0x1bb435080990022)) (q (w 0x6c00180070dba 0x6e04b80888023 0x1bb436e801d017d 0x7637180010006) (w 0x1e5c3918ba7003d 0xa00fc0010006 0x772016c0010092 0x3ac00b40338002)))) (q (q (q (w 0x251201cc08f006b 0xcc0478001006a 0xf61f08270806b 0xdc20480a10359) (w 0x106c01e86670012 0x23c01a874f0f92 0xcc03b826910a2 0x260088001078e)) (q (w 0x127c0a188cd0041 0x199c07b80f105e2 0x4400083990232 0x23a010c06f04ae) (w 0x13040008021011a 0x6f400e40218012 0x26c019c6f10dee 0xc00480210dc6))) (q (q (w 0x2cf4678825e8013 0x142412182ff0636 0x98c14e86670546 0x44000806f0012) (w 0x8662a808e8013 0x1c8c3c4801b0059 0x1b3200dc0030f3e 0x34146856717ea)) (q (w 0x199c248803b040a 0xbc14a80d702be 0xf1c143800307f2 0x3600180210002) (w 0x17ac2f3827b02a9 0x16c47084670f6a 0x1d0c3a78c8911e2 0xc00686fd0e8a)))))))) (q (q (q (q (q (w 0x3a006c0090ada 0xa9a007c78b0e2e 0x1a943e885310316 0x9ec007802f837a) (w 0x2efc1b580e304f2 0x15b400d8309002e 0x5401c80010006 0x3600680090006)) (q (w 0xb43cf887b0f05 0x2514019400f81d6 0xc00686e30136 0xdba006c0070002) (w 0x14542ef85eb0026 0x2bb437b86eb00b6 0xc004800d0dda 0xbc404740098ada))) (q (q (w 0x29cc63180d701d6 0x12006c0030002 0x3944d580430052 0x9c047803f01d2) (w 0x1bf43a2874b0e9e 0x240008003001a 0x643d1400d8a7e 0x14d40118bfa8027)) (q (w 0x2af42fa85f10956 0xc243da89f71356 0x32e45df827b04f2 0x29cc06b8013010e) (w 0x24006853f0006 0x31a009c0030042 0x1cc06586ff035e 0x6040b8816f00d2)))) (q (q (q (w 0xc644817b023e 0x2cc00080ff0022 0x2fc41a4835d0d8e 0x4c3a7874309da) (w 0xc243cf400d801a 0x4075802d054a 0xe4439f40138006 0x142128a070902)) (q (w 0x1b1c4d580430202 0x145446680e509ce 0x1d3c3a487fd007e 0x23c00986fd0e8a) (w 0xc29380010192 0x2a002c00d0012 0x86c04489fd060a 0x1e2461d801f005a))) (q (q (w 0x1e5c3cf87230f46 0x2e007808f0006 0x242009c3cb02f9 0x1e2c38b87830062) (w 0x40178002802f 0x4c07180e7002e 0x2efc65d827904f6 0x3c047800b0612)) (q (w 0x340048003000a 0x8f2002c003002a 0x96413c80250bf2 0x2fc66981b5037a) (w 0xc37686dd003a 0x1bcc37b809b0dc6 0x8fa001c0050012 0x8c400880f90df2))))) (q (q (w 0x187c40440058002 0x76c120809f06d6 0x113417f87d70a4e 0x2cd4295823f0506) (w 0x8c4008860501f2 0x1c001400b8002 0x33401586be800f 0x130400286e9129e)) (q (w 0x1bdc37986ed0002 0x129400586e88003 0x437586f711c2 0x48003000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2560127 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1011 82),(R u98 Z1942 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z317,(R u120 Z1212 120),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3756⟩,⟨(R Z564 u79 79),(R u32 Z1395 32),Z2362,Z3985⟩,⟨(R u72 Z814 72),(R u98 Z1736 98),Z2736,Z4126⟩⟩,⟨⟨(R u65 Z115 65),Z1058,(R u120 (R u72 Z2053 72) 120),Z3422⟩,⟨(R u72 Z404 72),Z1262,(R u48 Z2224 48),(R Z3919 u79 79)⟩,⟨Z619,(R (R Z1443 u96 96) u124 124),Z2512,Z4012⟩,⟨(R u82 Z902 82),Z1792,(R u120 Z2898 120),Z4159⟩⟩,⟨⟨(R u72 Z186 72),(R u18 Z1094 18),Z2096,Z3517⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),Z2276,Z3941⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),Z2598,Z4039⟩,⟨Z937,(R u98 Z1837 98),Z2946,Z937⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2132 34),Z3635⟩,⟨Z522,Z1349,(R Z2326 u125 125),(R Z3963 u79 79)⟩,⟨Z705,Z1534,(R Z2670 u56 56),(R Z4063 u124 124)⟩,⟨Z967,Z1898,Z2989,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1025,Z1955,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R u72 Z329 72),(R u120 (R u72 Z1224 72) 120),Z2197,Z3793⟩,⟨Z594,(R u32 Z1401 32),(R (R Z2379 u112 112) u126 126),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1065,Z2067,Z3449⟩,⟨(R u1 Z420 1),Z1268,Z2233,Z3923⟩,⟨Z628,Z1453,(R Z2538 u97 97),Z4018⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R u120 (R Z2906 u119 119) 120),(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1108 82),Z2106,Z3545⟩,⟨(R Z483 u2 2),(R u82 Z1316 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3945⟩,⟨(R Z665 u79 79),Z1500,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4044⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z948⟩⟩,⟨⟨(R u72 Z275 72),Z1161,(R u98 Z2148 98),Z3642⟩,⟨Z530,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2330 48),(R Z3970 u79 79)⟩,⟨Z717,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u120 Z2692 120),Z4091⟩,⟨(R u18 Z973 18),Z1905,Z3086,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1039,(R u39 Z1971 39),Z3321⟩,⟨(R u72 Z384 72),Z1239,Z2211,Z3813⟩,⟨Z607,(R u32 Z1407 32),(R u48 Z2446 48),Z4002⟩,⟨(R u82 (R u65 Z862 65) 82),Z1754,(R u62 Z2762 62),Z4144⟩⟩,⟨⟨(R u65 Z129 65),Z1074,Z2080,Z3493⟩,⟨(R u1 Z426 1),Z1277,(R u48 Z2241 48),Z3930⟩,⟨Z633,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),(R u120 (R Z2910 u119 119) 120),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1120 82),(R Z2115 u97 97),Z3553⟩,⟨Z501,(R u82 Z1325 82),Z2306,Z3953⟩,⟨(R Z670 u79 79),(R u62 (R u32 Z1504 32) 62),Z2636,Z4051⟩,⟨Z952,(R u39 Z1855 39),Z2965,Z952⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3665⟩,⟨Z541,Z1381,(R u62 Z2335 62),(R Z3975 u79 79)⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),Z2707,Z4114⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1051,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3327⟩,⟨(R u72 Z400 72),Z1251,(R Z2220 u123 123),Z3854⟩,⟨Z615,Z1418,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4006⟩,⟨(R u18 Z896 18),Z1770,Z2789,(R Z4150 u124 124)⟩⟩,⟨⟨(R u72 Z174 72),(R u18 Z1083 18),Z2089,Z3500⟩,⟨(R u65 Z443 65),Z1286,Z2253,Z3935⟩,⟨Z643,Z1481,(R u98 (R u82 Z2583 82) 98),Z4031⟩,⟨Z926,(R u98 Z1827 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z926⟩⟩,⟨⟨(R u65 Z231 65),Z1130,(R u34 Z2122 34),Z3582⟩,⟨Z513,(R u82 Z1334 82),Z2317,Z3958⟩,⟨(R (R Z695 u16 16) u142 142),(R u62 (R u32 Z1513 32) 62),(R (R Z2646 u119 119) u123 123),Z4058⟩,⟨Z962,Z1877,(R u62 Z2971 62),Z962⟩⟩,⟨⟨Z300,(R u32 Z1184 32),Z2170,Z3703⟩,⟨Z548,(R Z1391 u123 123),(R u48 Z2342 48),Z3981⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u34 Z1723 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4119⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R u62 Z3195 62),(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1012 82),(R u98 Z1943 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R u39 Z318 39),(R u72 Z1214 72),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3765⟩,⟨Z565,Z1398,Z2364,Z3986⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1737 98),Z2745,Z4127⟩⟩,⟨⟨(R u65 Z116 65),Z1059,(R u120 (R u72 Z2056 72) 120),Z3424⟩,⟨(R u72 Z405 72),Z1264,(R u48 Z2228 48),Z3920⟩,⟨Z620,(R (R Z1445 u96 96) u124 124),Z2513,(R Z4013 u124 124)⟩,⟨(R u82 Z903 82),(R (R Z1794 u97 97) u103 103),(R u120 Z2900 120),(R Z4160 u124 124)⟩⟩,⟨⟨Z187,(R u18 Z1095 18),Z2097,Z3521⟩,⟨(R u65 Z452 65),(R u18 Z1302 18),Z2285,Z3942⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2610,Z4040⟩,⟨Z938,(R u98 Z1838 98),Z2958,Z938⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3637⟩,⟨Z524,Z1355,(R Z2327 u125 125),(R Z3964 u79 79)⟩,⟨Z706,(R (R Z1548 u96 96) u126 126),(R Z2673 u56 56),Z4081⟩,⟨Z970,(R (R Z1900 u97 97) u103 103),Z3001,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1027,(R u39 Z1959 39),Z3317⟩,⟨(R u72 Z332 72),(R u120 (R u72 Z1227 72) 120),Z2201,Z3794⟩,⟨Z597,Z1403,(R (R Z2381 u112 112) u126 126),Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z4141⟩⟩,⟨⟨(R u65 Z126 65),Z1069,Z2070,Z3488⟩,⟨(R u1 Z421 1),Z1271,(R u48 Z2235 48),Z3924⟩,⟨Z630,Z1455,(R Z2539 u97 97),Z4020⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R u120 (R Z2907 u119 119) 120),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1109 82),Z2109,Z3546⟩,⟨Z486,(R u82 Z1319 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3947⟩,⟨(R Z666 u79 79),(R u32 Z1501 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4045⟩,⟨Z949,Z1850,(R Z2962 u123 123),Z949⟩⟩,⟨⟨(R u72 Z276 72),Z1167,(R u98 Z2151 98),Z3644⟩,⟨Z531,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2331 48),(R Z3971 u79 79)⟩,⟨Z718,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R Z2697 u124 124),Z4093⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z3087,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨Z88,Z1044,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3323⟩,⟨(R u72 Z386 72),Z1242,Z2214,Z3816⟩,⟨Z612,(R u32 Z1411 32),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4003⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1763 39),(R Z2776 u56 56),Z4147⟩⟩,⟨⟨(R u65 Z130 65),Z1076,Z2083,Z3495⟩,⟨(R u65 Z437 65),Z1280,(R u48 Z2242 48),Z3932⟩,⟨Z634,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z4027⟩,⟨Z917,(R u34 Z1813 34),Z2912,Z917⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),(R Z2116 u97 97),Z3559⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),Z2307,Z3954⟩,⟨Z671,(R u62 Z1509 62),(R (R Z2641 u119 119) u123 123),Z4054⟩,⟨Z953,(R u39 Z1866 39),(R u62 Z2966 62),Z953⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3668⟩,⟨Z542,(R Z1388 u95 95),(R u62 Z2337 62),(R Z3976 u79 79)⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),Z2719,Z4116⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1052,Z2011,Z3328⟩,⟨(R u72 Z401 72),Z1256,(R Z2221 u123 123),Z3866⟩,⟨Z616,Z1423,Z2488,Z4007⟩,⟨(R u18 Z898 18),Z1780,(R u120 Z2795 120),Z4153⟩⟩,⟨⟨Z175,(R u18 Z1087 18),Z2091,Z3503⟩,⟨(R u65 Z446 65),Z1288,Z2258,Z3937⟩,⟨Z650,Z1490,(R u98 (R u82 Z2586 82) 98),(R Z4032 u124 124)⟩,⟨Z934,(R u98 Z1828 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z934⟩⟩,⟨⟨(R u65 Z232 65),Z1132,(R u34 Z2125 34),Z3613⟩,⟨Z517,Z1337,Z2320,(R Z3959 u124 124)⟩,⟨(R (R Z697 u16 16) u142 142),(R u62 (R u32 Z1515 32) 62),Z2647,Z4059⟩,⟨Z963,Z1886,(R u62 Z2972 62),Z963⟩⟩,⟨⟨Z314,(R u32 Z1187 32),Z2174,Z3704⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),(R u62 (R u48 Z2343 48) 62),Z3982⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u34 Z1726 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4121⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R u62 Z3196 62),(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1021,(R u98 Z1948 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R u39 Z319 39),(R u120 Z1215 120),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3773⟩,⟨Z575,(R u32 Z1399 32),(R (R Z2376 u112 112) u126 126),Z3991⟩,⟨Z830,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z4128⟩⟩,⟨⟨(R u65 Z117 65),Z1063,Z2064,Z3427⟩,⟨Z406,Z1265,(R u48 Z2229 48),Z3921⟩,⟨Z621,(R (R Z1446 u96 96) u124 124),Z2525,(R Z4014 u124 124)⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),(R u120 Z2903 120),(R Z4165 u124 124)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1103 82),Z2102,Z3524⟩,⟨Z455,(R u18 Z1303 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3943⟩,⟨Z663,(R Z1498 u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4042⟩,⟨Z940,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z940⟩⟩,⟨⟨Z244,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2137 34),Z3639⟩,⟨Z525,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2328 u125 125),(R Z3965 u79 79)⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),(R u120 Z2679 120),Z4083⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R (R Z3017 u124 124) u126 126),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1032,(R u39 Z1962 39),Z3318⟩,⟨(R u72 Z380 72),Z1235,Z2207,Z3799⟩,⟨Z605,Z1404,(R u127 Z2420 127),Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2753,Z4142⟩⟩,⟨⟨(R u65 Z127 65),Z1070,Z2076,Z3489⟩,⟨(R u1 Z423 1),Z1273,(R u48 Z2236 48),Z3926⟩,⟨Z631,Z1464,Z2541,Z4023⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R u120 (R Z2908 u119 119) 120),(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1113 82),(R Z2112 u97 97),Z3547⟩,⟨Z497,(R u82 Z1322 82),Z2303,Z3950⟩,⟨(R Z667 u79 79),(R u32 Z1502 32),Z2624,Z4047⟩,⟨Z950,Z1852,(R Z2963 u125 125),Z950⟩⟩,⟨⟨Z281,(R Z1176 u95 95),(R u98 Z2152 98),Z3651⟩,⟨Z534,Z1369,(R u62 (R u48 Z2332 48) 62),(R Z3973 u79 79)⟩,⟨Z719,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2700,Z4097⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z3091,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1046,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3324⟩,⟨(R u72 Z388 72),Z1247,(R Z2217 u123 123),Z3823⟩,⟨Z613,(R u32 Z1412 32),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4004⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1764 39),(R u120 Z2782 120),Z4148⟩⟩,⟨⟨Z141,(R u18 Z1077 18),Z2086,Z3496⟩,⟨(R u65 Z440 65),Z1282,Z2243,Z3933⟩,⟨Z637,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨Z922,(R Z1824 u164 164),Z2920,Z922⟩⟩,⟨⟨(R u65 Z226 65),Z1126,Z2117,Z3560⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),Z2313,Z3955⟩,⟨Z681,(R u62 Z1510 62),(R (R Z2642 u119 119) u123 123),Z4055⟩,⟨Z960,(R u39 Z1867 39),Z2968,Z960⟩⟩,⟨⟨Z293,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3670⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R u62 Z2339 62),(R Z3978 u79 79)⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4117⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1053,(R u48 (R u39 Z2013 39) 48),Z3372⟩,⟨(R u72 Z402 72),Z1259,(R Z2222 u123 123),Z3868⟩,⟨Z617,Z1428,Z2499,Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R Z2804 u126 126),Z4155⟩⟩,⟨⟨(R u72 Z184 72),(R u18 Z1088 18),Z2093,Z3505⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R (R Z2270 u112 112) u124 124),(R Z3938 u124 124)⟩,⟨Z651,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z4034⟩,⟨Z935,(R u98 Z1829 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z935⟩⟩,⟨⟨(R u65 Z233 65),Z1135,(R u34 Z2128 34),Z3632⟩,⟨Z518,Z1341,(R Z2323 u125 125),(R Z3961 u79 79)⟩,⟨Z700,(R u62 (R u32 Z1516 32) 62),Z2655,Z4060⟩,⟨Z964,Z1887,(R u62 Z2977 62),Z964⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1205 u8 8) u56 56),Z2179,Z3706⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R u48 Z2344 48),Z3983⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),Z2732,(R Z4122 u124 124)⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R u62 Z3197 62),(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,(R u98 Z1949 98),(R u127 Z3251 127)⟩,⟨(R u39 Z320 39),(R u120 (R u72 Z1218 72) 120),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3774⟩,⟨(R (R Z590 u16 16) u140 140),(R u32 Z1400 32),(R (R Z2378 u112 112) u126 126),Z3995⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z4130⟩⟩,⟨⟨(R u65 Z118 65),Z1064,Z2065,Z3445⟩,⟨(R u1 Z417 1),Z1267,(R u48 Z2230 48),Z3922⟩,⟨Z622,Z1447,(R Z2537 u97 97),Z4017⟩,⟨(R u82 Z907 82),Z1799,(R u120 Z2904 120),(R u82 Z907 82)⟩⟩,⟨⟨Z194,(R u82 Z1107 82),Z2103,Z3525⟩,⟨Z478,(R u18 Z1306 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3944⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4043⟩,⟨Z941,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z941⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3641⟩,⟨Z529,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2329,(R Z3967 u79 79)⟩,⟨Z716,(R u32 Z1617 32),(R u120 Z2680 120),Z4088⟩,⟨(R u18 Z972 18),(R (R Z1904 u97 97) u103 103),Z3085,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,(R u39 Z1965 39),Z3319⟩,⟨(R u72 Z383 72),Z1236,Z2209,Z3800⟩,⟨Z606,(R u32 Z1406 32),(R (R (R Z2430 u79 79) u103 103) u112 112),Z4001⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1751 39),(R u62 Z2761 62),Z4143⟩⟩,⟨⟨(R u65 Z128 65),Z1072,Z2077,Z3491⟩,⟨(R u1 Z424 1),Z1274,(R u48 Z2240 48),Z3929⟩,⟨Z632,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z4024⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R u120 (R Z2909 u119 119) 120),(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1115 82),(R Z2114 u97 97),Z3550⟩,⟨Z498,(R u82 Z1323 82),Z2304,Z3951⟩,⟨(R Z668 u79 79),(R u32 Z1503 32),Z2630,(R Z4048 u124 124)⟩,⟨Z951,(R u39 Z1854 39),(R (R Z2964 u123 123) u125 125),Z951⟩⟩,⟨⟨Z283,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3661⟩,⟨Z536,Z1370,(R u48 Z2333 48),(R Z3974 u79 79)⟩,⟨Z720,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2706,(R Z4099 u124 124)⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1048,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3325⟩,⟨(R u72 Z396 72),Z1248,(R Z2219 u123 123),Z3848⟩,⟨Z614,(R u32 Z1413 32),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4005⟩,⟨(R u18 Z893 18),(R u39 Z1765 39),(R u120 Z2783 120),(R Z4149 u124 124)⟩⟩,⟨⟨(R u72 Z172 72),(R u18 Z1081 18),Z2088,Z3498⟩,⟨(R u65 Z441 65),Z1285,Z2247,Z3934⟩,⟨Z639,Z1478,(R u98 (R u82 Z2577 82) 98),Z4029⟩,⟨Z924,(R u98 Z1826 98),Z2921,Z924⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u34 Z2119 34),Z3561⟩,⟨Z512,(R u82 Z1332 82),Z2315,Z3956⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1512 32),(R (R Z2645 u119 119) u123 123),Z4057⟩,⟨Z961,Z1872,Z2969,Z961⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R u98 Z2163 98),Z3697⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R u62 (R u48 Z2341 48) 62),(R (R Z3979 u79 79) u124 124)⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4118⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),(R u62 Z3194 62),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1057,(R u48 (R u39 Z2016 39) 48),Z3417⟩,⟨(R u72 Z403 72),Z1260,Z2223,Z3918⟩,⟨Z618,(R (R Z1442 u96 96) u124 124),Z2511,Z4011⟩,⟨(R u82 Z901 82),Z1782,(R u120 Z2897 120),(R Z4156 u124 124)⟩⟩,⟨⟨(R u72 Z185 72),(R u18 Z1089 18),Z2094,Z3506⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),(R (R Z2275 u112 112) u124 124),(R Z3940 u79 79)⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),Z2594,Z4036⟩,⟨Z936,(R u98 Z1836 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z936⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1150 u31 31) u151 151),(R u34 Z2131 34),Z3633⟩,⟨Z519,Z1344,(R Z2325 u125 125),(R Z3962 u79 79)⟩,⟨Z702,Z1532,Z2656,Z4062⟩,⟨Z966,Z1888,(R u62 Z2978 62),Z966⟩⟩,⟨⟨(R u39 Z316 39),(R u72 Z1211 72),Z2185,Z3726⟩,⟨(R Z559 u79 79),Z1394,(R u62 (R u48 Z2345 48) 62),Z3984⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2733,Z4125⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u82 Z1010 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
