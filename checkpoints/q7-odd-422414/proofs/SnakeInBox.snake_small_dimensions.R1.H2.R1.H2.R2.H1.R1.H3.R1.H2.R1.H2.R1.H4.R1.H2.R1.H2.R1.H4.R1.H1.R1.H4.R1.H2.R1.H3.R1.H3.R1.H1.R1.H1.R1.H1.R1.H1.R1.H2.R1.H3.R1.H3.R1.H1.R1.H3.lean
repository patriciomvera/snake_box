import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2563224 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119857237147676) (lf 90119) (lf 90119)) (lf 11611234445) (lf 12322848423588720590862) (lf 16175177905)) (node (node (lf 1466519) (lf 123157785346106) (lf 1466519) (lf 1466519)) (lf 4094107701) (lf 14832804051) (lf 3211543)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 120960977617050) (lf 3293509)) (node (lf 56628540153895) (lf 5436416071) (lf 893029) (lf 3539315))) (node (node (node (lf 2885804043) (lf 827422) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 12396576851988690042896) (lf 2007157)) (node (node (lf 17044108140551) (lf 119860592590926) (lf 17044108140551) (lf 17044108140551)) (lf 31339772796967) (lf 12617996332616565440534) (lf 3522847)) (node (lf 18144022421519) (lf 499741) (lf 105180088500219139439820828) (lf 3342673)) (node (lf 3288670247) (lf 15638143177) (lf 127008828350631) (lf 3359103))) (node (node (node (lf 43433863553039) (lf 15704342563) (lf 43433863553039) (lf 43433863553039)) (lf 11215841098488869093392) (lf 132506252353681) (lf 206715971502136)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 5973401673) (lf 3440943)) (node (lf 6509830175) (lf 614467) (lf 6510338079) (lf 3293533)) (node (lf 15637881001) (lf 119860593524939) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 79724190736521) (lf 102266795671606) (lf 79724190736521) (lf 79724190736521)) (lf 11289920815357093109794) (lf 14698602707) (lf 3195139)) (node (node (lf 50029859676187) (lf 15705350250) (lf 50029859676187) (lf 50029859676187)) (lf 101717040758936) (lf 1008925627905638600) (lf 3391803)) (node (lf 319523) (lf 56630687899719) (lf 15101305049) (lf 3211625)) (node (lf 129205167038635) (lf 15906480331) (lf 1062978719843958954) (lf 113259898847256)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 114912858267791) (lf 1990771)) (node (node (lf 1728691) (lf 128655343566906) (lf 1728691) (lf 1728691)) (lf 7852236853) (lf 14564368533) (lf 3490073)) (node (lf 121508719730843) (lf 102816283967642) (lf 53332555817045) (lf 3342663)) (node (lf 56628540137479) (lf 7047094345) (lf 1941733) (lf 3424633))) (node (node (node (lf 5033517067) (lf 1966110) (lf 5033517067) (lf 5033517067)) (lf 97318524477583) (lf 114912858316945) (lf 7852679253)) (node (node (lf 30238650327047) (lf 126457662455886) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 118761685926086) (lf 3260709)) (node (lf 10551960966121102950414) (lf 103916332548252) (lf 121510733455517) (lf 3342675)) (node (lf 3825606697) (lf 50033081294923) (lf 127558852591782) (lf 3473791))) (node (node (node (lf 25840603750407) (lf 102266258800686) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849705) (lf 63228026200147) (lf 7852630077)) (node (node (lf 119307280490633) (lf 128657491050586) (lf 119307280490633) (lf 119307280490633)) (lf 466999) (lf 5973385241) (lf 3211569)) (node (lf 53328528777233) (lf 630857) (lf 6376054863) (lf 3440993)) (node (lf 32438747504683) (lf 1679437) (lf 58830516477995) (lf 15369109520))) (node (node (node (lf 97316511015049) (lf 119858981978166) (lf 97316511015049) (lf 97316511015049)) (lf 12550840499) (lf 1744981) (lf 3293443)) (node (node (lf 50031738740763) (lf 16242221170) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 1794139) (lf 3522875)) (node (lf 434217) (lf 56630687883271) (lf 1859683) (lf 3391851)) (node (lf 128655344107691) (lf 14027432077) (lf 7315742765) (lf 10201374744)))) (node (node (node (node (lf 4764917767) (lf 11677319198) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 114363102445710) (lf 1666395641519685682)) (node (node (lf 1243039680132513813) (lf 14362001475) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 12685090997) (lf 9003002018649834406036) (lf 3391773)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 6241869909) (lf 3293515)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 57731273482279) (lf 3187075))) (node (node (node (lf 112161729937549) (lf 12482723875) (lf 112161729937549) (lf 112161729937549)) (lf 96768768655502) (lf 132506252353743) (lf 134706483601589)) (node (node (lf 10256632915856673923078) (lf 119861129461846) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 101717107957911) (lf 118761685827734) (lf 3211559)) (node (lf 18144022470673) (lf 4094107681) (lf 1008927827197329612) (lf 3490135)) (node (lf 11879653543) (lf 58829174300683) (lf 7047274537) (lf 85771570872336))) (node (node (node (lf 81605370723237347941498886) (lf 119858445107246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1080961229026328744) (lf 12470512453668838203458) (lf 208914994790460)) (node (node (lf 7969714099905612644488) (lf 15369764960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466997) (lf 5973286937) (lf 3309875)) (node (lf 6509830169) (lf 11953940565911115726914) (lf 53332555800657) (lf 3162467)) (node (lf 58827831894059) (lf 5167996941) (lf 13355929156955920744490) (lf 133050571571216))) (node (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 5704933397) (lf 3482023)) (node (node (lf 10404369013426366930954) (lf 16108044394) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1414163272303001626) (lf 12765570287955625000986) (lf 3440961)) (node (lf 1876137) (lf 127007486189767) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 7315234859) (lf 8707854109071898132620) (lf 132507057873069) (lf 133051108442136)))) (node (node (node (node (lf 109962438246537) (lf 13825064990) (lf 109962438246537) (lf 109962438246537)) (lf 26941189316623) (lf 53331750412361) (lf 134156727894226)) (node (node (lf 14295474325) (lf 15704342595) (lf 14295474325) (lf 14295474325)) (lf 16443220149) (lf 47834326425623) (lf 3408159)) (node (lf 8117414155484147122316) (lf 4094124061) (lf 53332555767837) (lf 3490127)) (node (lf 100067236446375) (lf 13490512009) (lf 1612345848116297766) (lf 3416479))) (node (node (node (lf 17043571204103) (lf 14630469667) (lf 17043571204103) (lf 17043571204103)) (lf 3288719401) (lf 123709085556881) (lf 7852597305)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 5973401685) (lf 3244331)) (node (lf 2214846489) (lf 175925887434784) (lf 1008927826794610844) (lf 3440987)) (node (lf 12416589993) (lf 120410416455883) (lf 132506789159081) (lf 100065222246416))) (node (node (node (lf 113261375783055) (lf 126455514972206) (lf 113261375783055) (lf 113261375783055)) (lf 63225878454323) (lf 133605361361107) (lf 1974497)) (node (node (lf 7969822190145161560200) (lf 133055940280416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 123709622509721) (lf 3424567)) (node (lf 123705863938193) (lf 1876181) (lf 12986944728738600517712) (lf 3359079)) (node (lf 90068884478223274941366282) (lf 7315628109) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 1269909) (lf 12482797626) (lf 1269909) (lf 1269909)) (lf 1482805) (lf 7852499029) (lf 3178765)) (node (lf 14698373275) (lf 103916399648923) (lf 121510733373595) (lf 3178821)) (node (lf 125356406571176) (lf 126457663258823) (lf 133056612303075) (lf 3359091)) (node (lf 7315365933) (lf 44535523106831) (lf 1067481769849749676) (lf 102265050841116))))) (node (node (node (node (node (lf 1161964990027087878) (lf 123155772080156) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 15906218155) (lf 12322848423038629232654) (lf 16175145169)) (node (node (lf 1728663) (lf 12483076154) (lf 1728663) (lf 1728663)) (lf 3825639445) (lf 16443416787) (lf 3277079)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 120960977551514) (lf 3342661)) (node (lf 30239724199943) (lf 5973286983) (lf 958565) (lf 3252619))) (node (node (node (lf 5033287691) (lf 1875998) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 12396644407632368042000) (lf 958579)) (node (node (lf 30238650343447) (lf 123159127523406) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796951) (lf 119311441748167) (lf 3178789)) (node (lf 17044242358287) (lf 103916399665309) (lf 123709890978005) (lf 3162451)) (node (lf 3825541159) (lf 14564270217) (lf 127558852821190) (lf 3383707))) (node (node (node (lf 25840603750411) (lf 1966115) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 1728595) (lf 206715971371064)) (node (node (lf 84628054252200188107210760) (lf 14630559834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655861) (lf 5973401625) (lf 3457327)) (node (lf 2214830105) (lf 680003) (lf 6376087639) (lf 3318163)) (node (lf 15637749897) (lf 128656686547147) (lf 59930565173323) (lf 119856431841296))) (node (node (node (lf 97316511015053) (lf 12214362166) (lf 97316511015053) (lf 97316511015053)) (lf 102816619602099) (lf 16309215443) (lf 3227907)) (node (node (lf 50031738724379) (lf 1966181) (lf 50031738724379) (lf 50031738724379)) (lf 101716906541208) (lf 1008925627905638552) (lf 3440955)) (node (lf 352291) (lf 56630687948871) (lf 15101305041) (lf 3309929)) (node (lf 129205167055019) (lf 13758980237) (lf 129207784521898) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 16107405340) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 113813078204559) (lf 64329148424243)) (node (node (lf 945853788618670228) (lf 16107651130) (lf 945853788618670228) (lf 945853788618670228)) (lf 12416622771) (lf 16443482325) (lf 3522841)) (node (lf 121508719763613) (lf 1548349) (lf 53332555817037) (lf 3424585)) (node (lf 88858040197222780681601030) (lf 5436416009) (lf 2007269) (lf 3449251))) (node (node (node (lf 9887797121270329483274) (lf 16241279006) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96218744414351) (lf 123709085573321) (lf 7852679221)) (node (node (lf 47830836371463) (lf 128656685744206) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828630) (lf 972895731106496662) (lf 3309861)) (node (lf 10551960965571011592206) (lf 103916332482716) (lf 121510733389981) (lf 3359063)) (node (lf 3288670217) (lf 58829979623499) (lf 127008761233574) (lf 3506559))) (node (node (node (lf 43432789794823) (lf 11677491246) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 63228026216531) (lf 7852499005)) (node (node (lf 119309428007061) (lf 16107913306) (lf 119309428007061) (lf 119309428007061)) (lf 3825655849) (lf 6510288969) (lf 3244337)) (node (lf 6509830173) (lf 696393) (lf 6376054815) (lf 3490145)) (node (lf 58827026571307) (lf 5436448843) (lf 1630362445917470794) (lf 126453501706256))) (node (node (node (lf 114908697059465) (lf 123157516910646) (lf 114908697059465) (lf 114908697059465)) (lf 133603213615283) (lf 5973385299) (lf 3326211)) (node (node (lf 50031738707979) (lf 128658296356966) (lf 50031738707979) (lf 50031738707979)) (lf 33539064422427) (lf 51133398278219) (lf 3350935)) (node (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 63229100089443) (lf 3441003)) (node (lf 1417261) (lf 15906611405) (lf 7315497005) (lf 15369175064)))) (node (node (node (node (lf 92919001391241) (lf 12214255646) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 10537345173) (lf 14630469699) (lf 10537345173) (lf 10537345173)) (lf 12416622741) (lf 1761367) (lf 3490077)) (node (lf 8117288054694580748428) (lf 499771) (lf 6241869901) (lf 3342667)) (node (lf 127005338443943) (lf 14027399367) (lf 57731273252903) (lf 3219847))) (node (node (node (lf 112161730035853) (lf 548899) (lf 112161730035853) (lf 112161730035853)) (lf 96218677297294) (lf 123709085573265) (lf 134706416615604)) (node (node (lf 10256777044238889312262) (lf 123159664394326) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 101717107859607) (lf 118211594469526) (lf 3260711)) (node (lf 2214846493) (lf 4094042145) (lf 1008927827197329564) (lf 3539287)) (node (lf 12416524455) (lf 58829979607051) (lf 13282128667113555558440) (lf 9663922192))) (node (node (node (lf 113811198713999) (lf 123156980039726) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 120410953392339) (lf 208914994659388)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825541145) (lf 123709622509781) (lf 3326259)) (node (lf 6509830161) (lf 1679561) (lf 53332555800609) (lf 3228003)) (node (lf 58827026554891) (lf 6241787981) (lf 1630361895557480490) (lf 85772107743256))) (node (node (node (lf 7674638256168252850312) (lf 128655075131446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16308953267) (lf 6241853525) (lf 3514795)) (node (node (lf 12550643867) (lf 133056611369066) (lf 12550643867) (lf 12550643867)) (lf 1414163272302936090) (lf 12765570287955624935450) (lf 3506497)) (node (lf 1482925) (lf 127008023060679) (lf 133606435250403) (lf 3309933)) (node (lf 4094042157) (lf 1695823) (lf 130307900154029) (lf 10469228572)))) (node (node (node (node (lf 109962438312073) (lf 14362001438) (lf 109962438312073) (lf 109962438312073)) (lf 25841409253391) (lf 53331750412305) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 1966147) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 12617996333166656897094) (lf 3440927)) (node (lf 8117414157133615890572) (lf 4094074909) (lf 6510321741) (lf 3178833)) (node (lf 126455515512999) (lf 14564335817) (lf 1612345848116068390) (lf 3441021))) (node (node (node (lf 43431850270727) (lf 15033172003) (lf 43431850270727) (lf 43431850270727)) (lf 3288719377) (lf 132505178579089) (lf 7852466233)) (node (node (lf 14429905047) (lf 128657222615126) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 53332287348809) (lf 3309867)) (node (lf 53328528793625) (lf 175925887369248) (lf 6510338139) (lf 3490139)) (node (lf 11879653513) (lf 129206509478091) (lf 1080992019110461608) (lf 102264245534736))) (node (node (node (lf 13825851535) (lf 128654538260526) (lf 13825851535) (lf 13825851535)) (lf 63225878470707) (lf 14698586323) (lf 1966304)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 119311441666201) (lf 3506487)) (node (lf 123705863905425) (lf 125358554317000) (lf 12986944728738600517664) (lf 3424615)) (node (lf 90068884532266470469812234) (lf 7315496973) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 1466517) (lf 113262180548666) (lf 1466517) (lf 1466517)) (lf 3825639475) (lf 6241820693) (lf 3244303)) (node (lf 119859250954395) (lf 103916399583387) (lf 120410684874907) (lf 3195205)) (node (lf 1368103) (lf 126458200129735) (lf 1876069) (lf 3391859)) (node (lf 7315234829) (lf 43435743043599) (lf 1080994217999302828) (lf 10469531676))))) (node (node (node (node (node (lf 1006706695) (lf 15369207836) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 114912858300615) (lf 16175145137)) (node (node (lf 1466523) (lf 15369453626) (lf 1466523) (lf 1466523)) (lf 7852204085) (lf 14832836821) (lf 3293463)) (node (lf 85837127663781805736230924) (lf 103366643761306) (lf 120410617757850) (lf 3162439)) (node (lf 56628540203047) (lf 7047028807) (lf 1876195) (lf 3375481))) (node (node (node (lf 2885902347) (lf 15435874334) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 123709085573325) (lf 7852679253)) (node (node (lf 47830836387863) (lf 13825253454) (lf 47830836387863) (lf 47830836387863)) (lf 31339772698647) (lf 119311441649815) (lf 3195173)) (node (lf 10551960966121102983190) (lf 103916399599773) (lf 123709890977997) (lf 3277139)) (node (lf 2751782921) (lf 8560262142083443769480) (lf 127558852821158) (lf 3408255))) (node (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 50033618231379) (lf 206715166064696)) (node (node (lf 101715094462601) (lf 15369715802) (lf 101715094462601) (lf 101715094462601)) (lf 3825655849) (lf 6510288981) (lf 3506479)) (node (lf 53328528777241) (lf 811075) (lf 6376087631) (lf 3375457)) (node (lf 8560118009301034123400) (lf 128657491853515) (lf 59930565173291) (lf 123154966773776))) (node (node (node (lf 114908697059469) (lf 113261912113206) (lf 114908697059469) (lf 114908697059469)) (lf 12282405043) (lf 16309248211) (lf 3260675)) (node (node (lf 32437673615371) (lf 1966309) (lf 32437673615371) (lf 32437673615371)) (lf 1531963) (lf 1008925627905540248) (lf 3473723)) (node (lf 417827) (lf 47834057990151) (lf 15101272225) (lf 3342697)) (node (lf 102266259734699) (lf 14832771277) (lf 1941613) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 46732801187861) (lf 133053390143546) (lf 46732801187861) (lf 46732801187861)) (lf 12685058227) (lf 14832803989) (lf 3244315)) (node (lf 121506572181645) (lf 4094124085) (lf 6510321755) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 7047159881) (lf 1892455) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 11677319203) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 132505178595529) (lf 958549)) (node (node (lf 47832447049751) (lf 16107814990) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 118761685926038) (lf 3326245)) (node (lf 1318945) (lf 103915929829532) (lf 123709890928797) (lf 3408215)) (node (lf 7046832169) (lf 58829979639883) (lf 1908841) (lf 3539327))) (node (node (node (lf 43433863536647) (lf 113261375242286) (lf 43433863536647) (lf 43433863536647)) (lf 132503030833297) (lf 12470404365078758056002) (lf 7315628093)) (node (node (lf 119309428007049) (lf 133055537627226) (lf 119309428007049) (lf 119309428007049)) (lf 3825655833) (lf 53332287234073) (lf 3162419)) (node (lf 2214797329) (lf 696397) (lf 6375989279) (lf 3514795)) (node (lf 58827831877675) (lf 6241755211) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 114908697043081) (lf 12214640694) (lf 114908697043081) (lf 114908697043081)) (lf 16308936883) (lf 6241820755) (lf 3350935)) (node (node (lf 10404224882845128286218) (lf 16108011622) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 32439015923739) (lf 51133398278171) (lf 3375425)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 3288703019) (lf 14832738445) (lf 13429720636300764741676) (lf 126454038577176)))) (node (node (node (node (lf 110511187435657) (lf 12482723870) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 1712209) (lf 134706483716307)) (node (node (lf 14295441557) (lf 15033172035) (lf 14295441557) (lf 14295441557)) (lf 16443187381) (lf 48934106587207) (lf 3522845)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 6241869853) (lf 3359055)) (node (lf 127005875314855) (lf 14564270279) (lf 56631493189671) (lf 3375485))) (node (node (node (lf 1171471) (lf 13825064995) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 132505178595473) (lf 134705476960436)) (node (node (lf 12282175639) (lf 14362124374) (lf 12282175639) (lf 12282175639)) (lf 100617327796375) (lf 1777753) (lf 3309863)) (node (lf 53328528793629) (lf 3825606689) (lf 1008927827197264028) (lf 3359067)) (node (lf 11342766217) (lf 99740291179273090748661770) (lf 132506789404873) (lf 9663963152))) (node (node (node (lf 11678122127) (lf 11677769774) (lf 11678122127) (lf 11678122127)) (lf 32439284441139) (lf 133605092925651) (lf 208914457788476)) (node (node (lf 7969822186296669536392) (lf 128657893703776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 466985) (lf 119311441764505) (lf 3359031)) (node (lf 88521223381137) (lf 1745097) (lf 53332555735073) (lf 3309923)) (node (lf 58827831861259) (lf 7315529805) (lf 130307900334283) (lf 10200793112))) (node (node (node (lf 7674638256168252833928) (lf 16107618358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16308986035) (lf 7852466261) (lf 3547567)) (node (node (lf 14698127515) (lf 16242311282) (lf 14698127515) (lf 14698127515)) (lf 1414162721943142426) (lf 12765570287405265141786) (lf 3522881)) (node (lf 1876141) (lf 127008023109831) (lf 128658297356515) (lf 3285391)) (node (lf 3288702989) (lf 44535523139655) (lf 132507057627309) (lf 95667980976156)))) (node (node (node (node (lf 1006739467) (lf 14630469662) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417126) (lf 53331750395921) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 12617996333166656897046) (lf 3473695)) (node (lf 18144022454295) (lf 499765) (lf 53332555702301) (lf 3211601)) (node (lf 126456052383911) (lf 15638077641) (lf 1612345298024710182) (lf 3506557))) (node (node (node (lf 25840603766799) (lf 1876003) (lf 25840603766799) (lf 25840603766799)) (lf 3288702993) (lf 123709085524113) (lf 7047159865)) (node (node (lf 1253401) (lf 16107880534) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 6510288983) (lf 3326251)) (node (lf 2214846481) (lf 175925618933792) (lf 6510338135) (lf 3539291)) (node (lf 15637815465) (lf 129207314784459) (lf 1049465172316979368) (lf 9664225296))) (node (node (node (lf 1187857) (lf 16107552814) (lf 1187857) (lf 1187857)) (lf 11289668611578937106466) (lf 16309199059) (lf 3162371)) (node (node (lf 17044376608779) (lf 15436914790) (lf 17044376608779) (lf 17044376608779)) (lf 101717040857256) (lf 123709622493337) (lf 3522871)) (node (lf 123156108116112) (lf 1630279) (lf 12986944728738600452128) (lf 3457383)) (node (lf 102816082665643) (lf 14027432139) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 1728661) (lf 117660227125306) (lf 1728661) (lf 1728661)) (lf 4094074931) (lf 7852433429) (lf 3178773)) (node (lf 1286173) (lf 102816351084699) (lf 120960977617098) (lf 3227973)) (node (lf 30239724216359) (lf 126458200178887) (lf 827491) (lf 3424627)) (node (lf 11879686315) (lf 12322848423588720623686) (lf 16175177961) (lf 113260167282716))))) (node (node (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 114912858300559) (lf 1085497268139327664)) (node (node (lf 1728667) (lf 126456320278586) (lf 1728667) (lf 1728667)) (lf 4094074901) (lf 16443449557) (lf 3375385)) (node (lf 121506572230797) (lf 846779546229620890) (lf 1810525) (lf 3211591)) (node (lf 56628003266567) (lf 5973352521) (lf 1908965) (lf 3408249))) (node (node (node (lf 5033385995) (lf 15704342558) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 132505178595533) (lf 7852679221)) (node (node (lf 47832447000599) (lf 15369617486) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 118211661586583) (lf 3227941)) (node (lf 10551960966121102983182) (lf 103916332548268) (lf 123709890977949) (lf 3293523)) (node (lf 7046766631) (lf 1663051) (lf 1044962122311188646) (lf 3441023))) (node (node (node (lf 43433863536651) (lf 100067235512366) (lf 43433863536651) (lf 43433863536651)) (lf 97318524493969) (lf 63227757764691) (lf 7852630109)) (node (node (lf 101715094446217) (lf 126458467762266) (lf 101715094446217) (lf 101715094446217)) (lf 3825655833) (lf 53332287332377) (lf 3522863)) (node (lf 2214830097) (lf 598083) (lf 6376087583) (lf 3408225)) (node (lf 1400875) (lf 128657491869899) (lf 59930564976683) (lf 9664503824))) (node (node (node (lf 88520417992841) (lf 117659958689846) (lf 88520417992841) (lf 88520417992841)) (lf 133602945179827) (lf 1089990970954121427) (lf 3285391)) (node (node (lf 50029859659787) (lf 16241279077) (lf 50029859659787) (lf 50029859659787)) (lf 33539064487979) (lf 1008925627771322520) (lf 3506491)) (node (lf 811043) (lf 56630151012359) (lf 1013430876934635680) (lf 3359083)) (node (lf 128654538801323) (lf 15906513101) (lf 7315742797) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 286750) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 114363102478478) (lf 1666395641519816754)) (node (node (lf 1243039680132481045) (lf 13825065027) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 16443154611) (lf 16443416725) (lf 3293467)) (node (lf 121508719730829) (lf 4094124077) (lf 53332555816989) (lf 3244363)) (node (lf 88859811120682653817520134) (lf 7047028745) (lf 57731273482311) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 114912858284177) (lf 958517)) (node (node (lf 47832446984199) (lf 133054732320846) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 972895731106496662) (lf 3162407)) (node (lf 18144022470681) (lf 4094107697) (lf 123709890863261) (lf 3424599)) (node (lf 7046897705) (lf 50033081278475) (lf 7047274569) (lf 83572547584016))) (node (node (node (lf 43433863667727) (lf 117659421818926) (lf 43433863667727) (lf 43433863667727)) (lf 132503030800529) (lf 12470512451469814947906) (lf 208914994790492)) (node (node (lf 6789122479188201341064) (lf 15033213024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 6510288921) (lf 3277107)) (node (lf 53328528744465) (lf 827477) (lf 1843297) (lf 3539297)) (node (lf 32438747488267) (lf 7315497035) (lf 1630362445917274154) (lf 16107307024))) (node (node (node (lf 7674566190327676371080) (lf 15369420854) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 7852433491) (lf 3449251)) (node (node (lf 10404368998033204142090) (lf 133056342933606) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1414163272303001642) (lf 12765570287955625001034) (lf 3408193)) (node (lf 1482921) (lf 118211393167559) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 4094009387) (lf 15906480269) (lf 132507057873101) (lf 16107372568)))) (node (node (node (node (lf 110512261243017) (lf 548894) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349391) (lf 53331750412365) (lf 133605898215603)) (node (node (lf 12147990677) (lf 1876035) (lf 12147990677) (lf 12147990677)) (lf 12685058197) (lf 48934106587159) (lf 3359007)) (node (lf 8117414157133615939724) (lf 4094124077) (lf 6510321749) (lf 3457359)) (node (lf 127005875364007) (lf 15638012103) (lf 1612345848116297798) (lf 3391869))) (node (node (node (lf 17043571204107) (lf 14362001443) (lf 17043571204107) (lf 17043571204107)) (lf 3288719405) (lf 132506252353741) (lf 7852597337)) (node (node (lf 14429659287) (lf 15369683030) (lf 14429659287) (lf 14429659287)) (lf 101167352135846) (lf 53332287348821) (lf 3162411)) (node (lf 18144022437905) (lf 175925887434800) (lf 995415378645057692) (lf 3391835)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 132506789404841) (lf 95667175669776))) (node (node (node (lf 13825605775) (lf 15369355310) (lf 13825605775) (lf 13825605775)) (lf 63225610018867) (lf 14430150867) (lf 3129438)) (node (node (lf 7969822190145161576584) (lf 16107962464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 466969) (lf 123709622509769) (lf 3408183)) (node (lf 123705863938201) (lf 1745101) (lf 53332287299617) (lf 3342691)) (node (lf 90067113590792198824411146) (lf 5436448781) (lf 130307900137643) (lf 10200834072))) (node (node (node (lf 1237141) (lf 133053121708086) (lf 1237141) (lf 1237141)) (lf 1089973376620331187) (lf 5973385237) (lf 3383707)) (node (lf 120409073885339) (lf 103916399648939) (lf 121510733439179) (lf 3547567)) (node (lf 1876149) (lf 117661570236615) (lf 133056343867619) (lf 3482023)) (node (lf 7315267629) (lf 44535523139599) (lf 1080994218402152620) (lf 100066027552796)))) (node (node (node (node (lf 1812062219) (lf 15033171998) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 53331750363153) (lf 133605831098546)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 12617996333166656798742) (lf 3490079)) (node (lf 18144022454287) (lf 499757) (lf 6510321693) (lf 3260753)) (node (lf 1384489) (lf 14027399305) (lf 128108608413863) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 3288670225) (lf 132505178546321) (lf 206715971502168)) (node (node (lf 31338296188951) (lf 133055269191766) (lf 31338296188951) (lf 31338296188951)) (lf 100617260679318) (lf 53332287348761) (lf 3359023)) (node (lf 53328528793617) (lf 581699) (lf 6510338127) (lf 3244381)) (node (lf 12416524425) (lf 129207314800843) (lf 1080992018976014504) (lf 113259361976336))) (node (node (node (lf 44532435656719) (lf 133052584837166) (lf 44532435656719) (lf 44532435656719)) (lf 11289920813158069854242) (lf 133605361377491) (lf 3187075)) (node (node (lf 32437673631771) (lf 15704342629) (lf 32437673631771) (lf 32437673631771)) (lf 101717040857240) (lf 123709622395033) (lf 3359035)) (node (lf 123156108083344) (lf 47834058006599) (lf 12986944728738332016672) (lf 3506535)) (node (lf 129204361732267) (lf 14832738507) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 1269911) (lf 119859250413626) (lf 1269911) (lf 1269911)) (lf 7852171315) (lf 14564368595) (lf 3277077)) (node (lf 33537319477275) (lf 846779546229620890) (lf 990912328639266970) (lf 3260741)) (node (lf 56628003282983) (lf 1646665) (lf 860261) (lf 3506547)) (node (lf 12684992683) (lf 12322848423588720623630) (lf 16175177937) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a47bc45f0951 0xe4c20748f98736 0x1e8c3ac48fb8826 0x23f63d186968eb3) (w 0x240609288ff8dda 0x1fb2360c78b0d81 0x1e8c3764903899e 0x235c26787ee920b)) (q (w 0x24260748124920f 0x103a485c07f0605 0x243e029890d8852 0x234a37ac6750de9) (w 0x19cc37949039206 0xc0a488c69f067a 0x1e2c3c4491381b6 0x220248bc6f1122b))) (q (q (w 0x15cc2d1491981d2 0x247626d835a9237 0x1d2248fc7a30d7d 0x157c490c7890f16) (w 0x157a492c6431247 0x221a493c1410a82 0x1d12494c8c701d2 0x1eac32b492b91fa)) (q (w 0x1a7c497c673125b 0x195a499c1291263 0x1e1449ac6770f42 0x24e63d18784926f) (w 0x249a49dc7a30e89 0x1e8c3d0493d9256 0x250632b893f8e8a 0x1e8c36f49438abe)))) (q (q (q (w 0x1aaa4a2c7450dbf 0x251e0b587010e86 0x24dc321494986a2 0x190c48b833c9297) (w 0x1d76338875c929b 0x6cc15c494f8b3a 0x24f649e812492a3 0x1b524a9c9050d7d)) (q (w 0xefc27e49399272 0x255e16082b892ab 0x13f24acc1b70b7d 0xf7447c495b88be) (w 0xd6a4afc41112bb 0xae24b0c429085e 0xafa4b1c0b504e6 0x9cc30f89658b42))) (q (q (w 0x25a6339878c92cf 0x25ae20988fb06f5 0x8ca4b6c6750d41 0x61410e496f83c6) (w 0x25ce13882b892e3 0x1eb24bac2710601 0x202a4bbc6570cea 0x14f432b49798622)) (q (w 0xce4188880092f7 0x19dc3d0897a92fb 0x25ee25e86430f0a 0x25fe40881e31029) (w 0x195a4c0c09f0571 0x3a409349838f4e 0x104a4c3c141130b 0x70415b495f92be))))) (q (q (q (q (w 0x20724c4c1950b52 0x207a4c5c53b0a82 0x262e4c588c10a8e 0x20544c6c1d1043d) (w 0x50409e87c4931f 0x264e21984109323 0x1a8c366c7910d99 0xaa24cac16b04be)) (q (w 0x167c2de49978592 0xc4c19b4999872e 0x267614a86349337 0x267e1c9839b0961) (w 0xe4c1bc842706b5 0x244e18589129343 0x1bb434e8339024e 0x1afc36186770ce2))) (q (q (w 0x4ec05181288d7f 0x269636f86ec9347 0x504189833905de 0x26a623f895c934f) (w 0xd4439f87830df9 0x65c2d2473f8a42 0xcec47f81289357 0x1e5c3cc8746935b)) (q (w 0x26c60ab881e935f 0x1d2a4d9c6770f29 0x26de37989b58e9a 0x1c624dcc7770e2d) (w 0x1b1636287198e9a 0x1a5a337c66f0db1 0x1e6437746979366 0x26f619d89bb8f2e)))) (q (q (q (w 0x1cd24dfc5431039 0x270e3a289c18f46 0x1b824e2c6730dcd 0x272634c89c78f32) (w 0x21fa4e2c9c50e75 0x1e524e5c0f301ea 0xdd420649cd9382 0x25de4bb86dc939f)) (q (w 0x1b0a48ec4d51239 0x10941ad46718ce2 0x20642a5889e93a3 0x15342a4881a93a7) (w 0x1e8c36a49d393a6 0x275e49c82ac93ab 0x190a4b4c9690c85 0x275437649d9922e))) (q (q (w 0x277612982f093b7 0x1a6c4efc78b0e5d 0x1caa4f1c49f13c3 0x279e3c289e58f46) (w 0x1ea24f4c66f0d35 0x1b0e32b86c30eee 0x19d436349eb8442 0x25a64b487308d8f)) (q (w 0xafa4f6c2c910cd 0x12f443349ef832e 0x27943a249f190d6 0x27d63cc879693e7) (w 0x21aa339c6730d3d 0x199c367469f8592 0x5e2333c6a904c2 0x1be41a846a9916e)))))) (q (q (q (q (q (w 0x5ac33686ac916f 0xd4414189468cdb 0xc1404283008507 0x207a4a3c1dd0d5b) (w 0x186a4fbc54b0a7a 0x27ee2c289f98b16 0x12b24fec9b70675 0x78c2ef49ff88c2)) (q (w 0x280e2b985dc9403 0x1d1438ac7a30e29 0x281e3cc8736940b 0x15cc30f4a098e5a) (w 0x64c2db85a89417 0x1b0636086d8941b 0x206a36cc0550821 0x151c45849bf937e))) (q (q (w 0x231a4dfc9bf0a96 0x24143d04a0f8896 0xc84482c6570676 0x284e19087f49423) (w 0x206a488c9110251 0x27de4fb88b30a82 0x285646985411049 0x20ac50bc56b104d)) (q (w 0x286e2b588d49433 0x287650c854111b2 0x287e411854111a1 0x288640180e11181) (w 0x288e2c2858b0c31 0x17d621385f50c0d 0x1354512c4570959 0x1eae3a687aa944f)))) (q (q (q (w 0x2d4514c26f0571 0x28b625e884e9457 0x28be40185151181 0x28c60ff820d0bbd) (w 0xbca3b3c7a30ecd 0xb7a519c31903a2 0xcf216fc2e102de 0x1e2c3be42e18476)) (q (w 0xf12371c6e30efb 0x28d6208841307ba 0x1bb451bc7a30ef1 0x5b40b982dc9473) (w 0x14141ef83c29477 0x26ec19c4a3d8a02 0xc84520c653147f 0x29160a5851f1487))) (q (q (w 0x291e3bd87990dad 0x194c3bcc9b30ef1 0x26ce12d83190c1e 0x17e2524c6df0f09) (w 0xa4418145f98b12 0x27d43c34a4b8516 0x293e3768338949b 0x294619c89a505e1)) (q (w 0x1972529c6c10445 0xc3518a558f22 0x72c0e98a5782d6 0x296e2d6864094b3) (w 0x190a52ec6250c85 0xc2c1814a5f899e 0x1dee3cc877a94c3 0x62531c1d10445))))) (q (q (q (q (w 0x254c19d4a658746 0x19740014953843e 0x188c308465d8cbe 0xab449c86448cbf) (w 0x29a60fe81e894cf 0x1f52535c2c9108d 0x10b41ad4a6d859a 0x29c612d82f494df)) (q (w 0x194a33ac6750dd1 0xc6432946e98c46 0xefc2ed4a738a3e 0x297e1668a5e94eb) (w 0x15da53bc1850b39 0x1b7c3ca45778b0a 0x14fc2a0881894f3 0x228c2a6881e94f7))) (q (q (w 0x262c1df8a7b94f6 0x96c1888a5094fb 0x1f542a087e694ff 0x21ac2a088129503) (w 0x2a1612d86129507 0x2a1e07c84610a09 0x12ae48e80b70955 0x5ac39187910d45)) (q (w 0x214c2a088109513 0x2a3607c85009517 0x2a3e46a8541104d 0x1b943b6c7770ed9) (w 0x22040e88a710ba6 0x8141174a9191b2 0x6c41174a9383fe 0x2a5e12d82f0952b)))) (q (q (q (w 0x1da254cc1d10b9d 0x91c11847698f32 0x2a7633a82ee9537 0x1be4391c7910e45) (w 0x1c363c8870c953f 0x1f3a550c3bf0a09 0x71c1844aa38476 0x2a9e1b885a2954b)) (q (w 0x12b41b784d306b5 0xe541bc4aa98966 0x12c2555c4b3095a 0x2abe26b8aad86de) (w 0x1412558c29505c5 0x1e2c3ad4ab388be 0x25464a8819a956b 0xd6a55bc3750825))) (q (q (w 0x149427e4ab98a4a 0x2af6242835a9577 0x2afe1f2899f095a 0x12c2560c3df0a01) (w 0x135c1ad49a99352 0x94c15f4ac389a6 0x2b1e0b682e2958b 0x2ae2564c48106b5)) (q (w 0x1e643964acb8a46 0x2b3e2618642959b 0x1692568c4050951 0x10ac4e84ad38332) (w 0x2b56338821e93a3 0x66a56bc4310819 0x254415f4ad98366 0x19dc3ca865495b7))))))) (q (q (q (q (q (q (w 0xc52a86f88cef 0x95452b4a5586a2 0x2b7e14c863495bb 0xafa570c5690c35) (w 0x9c41844ae384e2 0x21342a4884e95cb 0x213c2a1885095cf 0x15d62c2857495d3)) (q (w 0x2bae426853f10a5 0x14d24fec9fd0ab5 0x12b2299c53306ae 0x122c30c453588be) (w 0x2bbe22c850115db 0x1ee2578c3bf0819 0x199c0b54af3807a 0x12b424386348ccf))) (q (q (w 0x2b042824af58c3a 0x152c05281249583 0x2be6138861e95ef 0xae257dc5a10aed) (w 0x1e6434c4afd84ca 0x2c06311894a95ff 0x1e92581c9410ab5 0x195c2778b05940e)) (q (w 0x2c2629d850d160f 0x2c2e1d483af14a9 0x2c361ce83930b51 0x13f2587c5730c31) (w 0x27a40944b118786 0xc8419c4b138556 0x27664ec8338962b 0x19de27786770e69)))) (q (q (q (w 0x6a58bc5d90611 0x27cc2af4b198732 0x2bfc39b4b1b893e 0x2bfe2228a548e6f) (w 0x1ddc58ec7a90cad 0x137c26e835a963f 0xeb407084f29643 0x24be497873a9647)) (q (w 0x2c962ad83310c85 0x2c9e14782990601 0x106c093892b0abd 0x37c0924b29807e) (w 0x6e00d80749657 0x13ca596c3750965 0x2a541194b2f8a1a 0x17740fe8606952b))) (q (q (w 0x1e9432b4b318be2 0x188c59286529667 0x13c44e1855a964b 0x18343a6877e966b) (w 0x1bac3894b378e76 0x2ce600183b50cd6 0x186a49bc9370c89 0x5044084b3b84e2)) (q (w 0x5e42f885be967b 0x25dc1554b3f8c62 0x100c58f871692ef 0x2d064988124963f) (w 0x24ca5a1c9e90555 0x278c0924b45807e 0x4ec40849e3815a 0x6542db85a4968f))))) (q (q (q (q (w 0x2d2e20c855e9693 0x2c0a5a6c50d1605 0x6c40cd4b4f8a0e 0x2d4e3cc8b3296a3) (w 0x1eac3984b558f2e 0x2d5e24f87ab8cae 0x156a498c9311211 0x147c5814b598e8e)) (q (w 0x2d765aa864e96b7 0x2c0a5afc6210a1a 0x1e643d24b618282 0x1c0c1a847a58f2e) (w 0x4b406987d88e07 0x156c24f82c1017e 0x1e1c3a3872d0c86 0x143432787970f32))) (q (q (w 0x2fe3108487091e 0x27c3cb8acd093d 0x188428680bf0c9e 0x17fe2ff885c8e8f) (w 0x214c566c65910b9 0x2d9605d84ac96c7 0x2e43ec4b67890e 0x2d9c139861c96d3)) (q (w 0x2dae04084ac96cf 0x14ec5af4b6d8c3a 0x1b525afcb630bca 0xaac2ad893b9276) (w 0x143440880a30276 0x1f64166853b04a6 0x187442384b509aa 0x10542ae4b6f96be)))) (q (q (q (w 0xd43d1840f0e8a 0x5041558b130daa 0x2044286884714d6 0x14ec5b784ad013e) (w 0x2d9c5af861d04a6 0x193a36acb6310a2 0x4fc5814b5f935e 0x2dbe189884896cf)) (q (w 0x1edc2868b671021 0x1034516885d086a 0x2b5c42e4b6786f6 0x2ba41bd8b6710a6) (w 0x2d3236ac8510daa 0x214c3ec854502a2 0x12a425a8ac309aa 0x1cc25b3c35710ae))) (q (q (w 0x2b45ab47318e9a 0x1514423881116af 0x1e9432a4b7186c6 0x9c442483130cae) (w 0x1d1c30e850d16e2 0x28b42f2854506c6 0xde45b38b63109e 0x216442886d5109a)) (q (w 0xbd433a87ac8dab 0x21430e47a58cae 0x1b5428284fd0916 0x164c24c82ae8dab) (w 0x18fc2778847017e 0x1b5c39a82730102 0x1e543cc87a30f0e 0x1794286864f0f2e)))))) (q (q (q (q (q (w 0x187c1298621074e 0x21645b185d50c32 0x1e5432740bf90a2 0x1fd43d085150f46) (w 0x83410781190cae 0x215c32c85fb010a 0x2fc51688530bca 0x187c1ab885115d2)) (q (w 0x1864245848f0c42 0x140205fc84f0baa 0x122c5b580bf010a 0x175430c861f090e) (w 0x1bd458a40bf8daa 0x1bdc36e45938e9e 0x29c16689768dab 0x14345a38b028dbb))) (q (q (w 0x25042ac47358fb2 0x56c2b34787882a 0x1d343ce865496c7 0xc64178479d8e96) (w 0x654157884696cf 0x5e42db85a502f6 0x1e6436b885d0be2 0x215c286864f0f2e)) (q (w 0x66236bc09f0bca 0x15cc59f85a5056a 0x5b432c85fa856b 0x12b436b8853056a) (w 0x18c4310885706ae 0x186430f8253090e 0x66215ac0bf0ae6 0x5b459f85a504e6)))) (q (q (q (w 0x28b43a346d78ae6 0x168c1ae865910a6 0x1b5c2fd81790b6e 0x214415a884f15d2) (w 0x18c442b83570bca 0x2fc2b986190c3e 0x1b5e0428aee856b 0x2fc2b9861f056a)) (q (w 0xad61bc84a8817f 0x156a3a3c37b0819 0x17bc42e4797967a 0x2fe42b80bf06b6) (w 0xada59fc5471021 0x5bc0cd4b718336 0x2cf42ae4b73856e 0x3fc08a87f496eb))) (q (q (w 0x3fe096830b01b6 0x1be25bbc0ad0249 0x1be61a887510f22 0x28b45bccb611021) (w 0x2df604182b896f7 0x1e5a37ec6fd06a1 0x25642d54b7f8e8a 0x2d4c37049598b46)) (q (w 0xc0a5a9c2f30dc3 0x28b45b04b818532 0x2d8640888530a1a 0x21742f7845d06b5) (w 0x204205fc0bf10ae 0xd742574b839266 0x2aee1de8aba970b 0x139a5c3c0e909e5))))) (q (q (q (q (w 0x2e2625484b30172 0x195a380c70106a1 0xa3c31a4b8b8a8e 0x1f625c6c6190c3e) (w 0x12d426784ad016e 0x1fd404b8af4971f 0x38404f82750116 0x49c094884901b6)) (q (w 0x204429d8857130e 0x156c3a786f70d42 0x103c01a8b3d171e 0xd6c1dd84270e8e) (w 0x143429d885d10ae 0x12d45bc46a190a6 0x2e4e42982b51723 0x2e4c516853b16f1))) (q (q (w 0x214c29d850d0d42 0x1572350c85d0cb2 0xfc1ff8a05940a 0x25064a0855c9727) (w 0x1c5c3bb869d024d 0x7940b98af4972b 0x2b0407c808500fe 0xd6c1de80bf0bbe)) (q (w 0x2bd6350885110ae 0x114454fca9f06a1 0x126c2d78471172f 0x1a5439585970202) (w 0x1d3437b87a30ebe 0xd8c3a5874f0e8a 0x2b9c516884d0ab6 0x52c57a884f0e8e)))) (q (q (q (w 0x14943fa88530642 0x36c283852b07ca 0x21544258ac109fa 0x176c2b483c90c12) (w 0xd6c3508851077a 0x11c642c80bf10ae 0x1cea350c2ab108d 0x1e94424472b8e9a)) (q (w 0x71c06d873b85fa 0x1d2e12985df0a0a 0xbc23afc0ad0555 0x134c15a46e18dc2) (w 0x1562573caeb15ce 0x71c20a82ef128a 0x156a4a2c5df0e8e 0x2b345b045938b26))) (q (q (w 0x2bd61e085da95d7 0x156c59780ff0ca5 0x14343a487390f36 0x12d448e873481ff) (w 0x11c41ab885716da 0x1cd65758acd10a6 0x1e6e53582d716d1 0x1e243c587490f2d)) (q (w 0x12b45c7879b0c86 0x143439a8621090e 0x2bac2388acd10a6 0x1e5e48b83388e6b) (w 0xff42d78417172d 0x1d6c38b849b0b2e 0x1ea43c587770e5e 0x1c5e32b83630f4e)))))))) (q (q (q (q (q (q (q (w 0x2154425874b074e 0x1cbe42884690c12 0x284c17e89451091 0x141c29485df0a0a) (w 0x1cbc4268955077e 0x94c5668853145a 0x2fc30c861d0ad2 0x1cd4428885908e2)) (q (w 0x212c38b42fd909e 0x11c4234860910aa 0x1c5e39a8859074e 0x177412981c70e75) (w 0x28b438b85690c3e 0x36c4268acd10a6 0x122c27e850112aa 0x214423880bf05fa))) (q (q (w 0xad217ec84f0e6a 0x134c291871792aa 0x3dc5b783388e5f 0x147c3d187f50dda) (w 0x54432b8b030f42 0x247428087d905ae 0x215c15a84b5090a 0x12145b6473b86ae)) (q (w 0x1cbc429873b12aa 0x11c439a885105fa 0x121c24587168e77 0x1cd442882fd0e76) (w 0x148c42942fd88e2 0x213c574853d12aa 0x1cbc59f88508e2f 0xbf45458ae70e2e)))) (q (q (q (w 0x24fc2ae42fd88e2 0x13c2238c50d1716 0xff238bc657160a 0x16fc569472f86c6) (w 0x9d40f2827302da 0x7fc0f247358c3e 0x196439a473b85ee 0xbf4501857310ae)) (q (w 0x1b5c30f4735817e 0x29aa36bc3570782 0x1e2c3c4864304e6 0x188430f8a2d01fe) (w 0x12a207fc53b0c32 0x214407f874b86ea 0x123c24586d7077e 0x176c1d38619090e))) (q (q (w 0x214c17e80bf0ae6 0x15cc42b8b8d0e6a 0xae442340ff85fa 0x1b5e01f812685fb) (w 0x18ca39ac5871331 0x162c4ce46338b16 0x18d62c586348eb7 0x16fa2ddc5870b75)) (q (w 0x16242fd45bf8b0e 0x17de2c485f68bf7 0x2b7a2dec5870b79 0x58c0ec47778916) (w 0x16ce2bf85b283b3 0xeda1b6c33f06d9 0xd041da43b78682 0x76e0b181da876b))))) (q (q (q (q (w 0x97a130c16504c1 0x59412e425f82ca 0x62e0b0818a84bb 0x11422f6c5810bd9) (w 0xd0c22644518686 0x113e1a1844e889b 0x63a0ebc16303ad 0x5840c6418f82c2)) (q (w 0xdae19f836a831b 0x15b22b7c1670add 0x59c2b8456d82ce 0x1e262a089a28ae3) (w 0x24223d0c0b7144d 0x14ec59747a38a8e 0x1ea62a089868f4f 0x2ce2484c1651329))) (q (q (w 0x58c52c49178682 0x14f629e8b1a927f 0x2ca24a2c3411615 0x14ec5a649878a9a) (w 0x26661a18afe932b 0x2cd249ec5411279 0x1504238499d8a76 0x19a6334800288e3)) (q (w 0xa335c66b0005 0x198c00146618cc2 0xe33280028cc7 0x5aa332c6a302d5) (w 0x1a9c0b546a38d4a 0x5ae355816a8d4b 0xd42353c6fb06a1 0x1c2c1c843518dfe)))) (q (q (q (w 0x195e3d686568723 0xe42348c7990d21 0x1d3434443918f16 0x1a4e3a686928d13) (w 0x1a52345c6f70d15 0x1e443a846958dee 0x1bde3c887048d57 0x1ada357c7910d5d)) (q (w 0x1e4c33046b78f22 0x1a8e3c986a28cc3 0x1d4a353c7930d4d 0x1e0c33146fb8f06) (w 0x1a963c186a48cc7 0x1aca37ec7830df9 0x1dd438f46b38eea 0xe3ba80028dff))) (q (q (w 0x1a121a8c77506a1 0x1d0c34746858e86 0x1c163a187108d1f 0x1d02385c7430e4d) (w 0x1d0c33447118e86 0x1c063a187008cd3 0x1b4a35ec6eb0d79 0x1bac33546d38dd6)) (q (w 0x15be1a2856e8cd7 0x15c22b6c3450ad9 0x15f42b74571868a 0x15b62be856c8adf) (w 0x15e22b8c57d0ae1 0x6dc39a45798b0a 0x1c7e2c587768dd7 0x261a393c54b16ed)))))) (q (q (q (q (q (w 0x152c5ab4735827e 0x130425c87008e83 0x1d361ae840c8e87 0x13d425081230805) (w 0x2c7450389df1372 0x1cba3a8cb331306 0x38c5b3472f875a 0x1dd618883388ea7)) (q (w 0x25223bbc0890c35 0xafa3c1c5af0b62 0x20c56d478b95b2 0x1e4e0ff832c8f23) (w 0xc2418181ff03cd 0x1bb23d6c0870f33 0x1cdc0934987926a 0x289e33486d09347))) (q (q (w 0x279e32189e70939 0x296618880df05e1 0x2bb256fc3b90e8d 0x120c30f4ae78902) (w 0x2e542014ae98c36 0x2bb6093881095d7 0x19aa57fc3c50819 0x19b2582c1290156)) (q (w 0x27342794b0b863e 0xc6428a80e30caa 0xd941af8a549637 0x2cbe22a874a9653) (w 0xcf2591c5151645 0x273c4264b35930e 0xcea59cc3a7075a 0x19ac3944b3f846a)))) (q (q (q (w 0x2d5e221861c969b 0xbca570c25315c1 0x24bc2794b6194f2 0xc4c07b884896cf) (w 0x212658a83390fea 0x36c5b4c4430a01 0x2dde23184b296db 0x194a5c5c9f50ca5)) (q (w 0x1bd419c4b9596aa 0x2e662f28af4972f 0x20424f3c0a713cd 0x261c19c4b9b9682) (w 0x18342e1864e973b 0x194a5cfc9f509de 0x188c28a8321137a 0x2e8610185fa937b))) (q (q (w 0x27c2584ba38bc6 0x26061298980974b 0x25124f3c2cd13cd 0x2ea61b28ba786be) (w 0x2eae2f687010ee5 0x1d842d94bad83f2 0x1fc2564baf8d46 0x2e6a5d9c5011763)) (q (w 0xb0453582b9013e 0x36c49a86ed1092 0x2e6e1e789169093 0x1c26335870906d5) (w 0x12b25dac0db0a05 0xc4c4824bb78886 0x38428a84f09773 0x1e4604487909777))))) (q (q (q (q (w 0x2ef606d82530605 0x13ba5dfc77d0e71 0xeb45834b37966e 0x2f0642b8178960f) (w 0xdb25e1ca9f089d 0x6bc2d9436d801a 0x2f1e4a5863f178b 0xffc2ae811f1021)) (q (w 0x281c38c89b509e6 0x2f261d68b33125a 0x13ba5e5c44309dd 0x15cc22185db074e) (w 0x2e444294bcd81fe 0xff4383836c9723 0x132c2a886a707fe 0x2f460a88338979f))) (q (q (w 0x20425e9c62316b9 0x20c2544bd5924e 0x17b25ecc4b117af 0x2f6e327865303f2) (w 0x2eb25eec7710bd9 0x15743278653082e 0x212c42a8b3d0c46 0x13142658b3313ea)) (q (w 0xdcc2da85a297bf 0x100c025866a97c3 0x12a4408835d01ce 0x105c381882d1096) (w 0x2c1c27984431792 0x132c2628bdf075a 0x212c42a84b5145a 0x24b44da872b0e32)))) (q (q (q (w 0x26d448a89f5164a 0x2f7e49689831666 0x2f7a5f1c0b90331 0x15e42d14bdf8a1a) (w 0x2f2420b8bc297cb 0x2f264258855160e 0x5aa5f3c57317c1 0x2f9c05f4be9863e)) (q (w 0x113c385875497d7 0x113c2774bed8ade 0xffc1b683fc97df 0x15c41fa859686db) (w 0x1c04392875517de 0x157431b841706a2 0x281c4fa89b50c9e 0x260c599892d156a))) (q (q (w 0x21542f28beb10b2 0x2f2442d885f1096 0x2fae26584bd098a 0x18f430382350679) (w 0x18f61fa85970b5a 0x2f342ae8859082a 0x1bd455a8a07136a 0x260c599892d1612)) (q (w 0x15c407f84430cae 0xd6c1e487010eaa 0x215442b80ff08aa 0x2f2442d885f1096) (w 0x2fac26584bd098a 0x1c9431e8bee979b 0x157420a841706a2 0x1bd455a8a07136a))))))) (q (q (q (q (q (q (w 0x195c4c18b33125a 0x2f9c57a88590ad2 0x216c5f58bcd06a6 0xfcc42588551792) (w 0x12f4265885f09d2 0x28b442e8b3d098a 0x2e3231ecb7917be 0x15cc2ed4bc98ae6)) (q (w 0x2f7e59e855e979b 0x12c231ec50d0c79 0xa940c54beb8172 0x166c32281a5000a) (w 0x10642d783910802 0x212c42a86b306a2 0x2fa20c5c915156a 0x6bc2d782810e02))) (q (q (w 0x188c580863f0ca2 0x146c0c5872508a2 0x20b442588550bca 0x1c6459989f5122a) (w 0x126c24f846d125a 0x6961b1898313be 0xe461e983cd07f9 0xff401180090cd5)) (q (w 0x2fa419d46b38802 0x1554303823505a2 0x1c0438186b3082a 0x18fc0d785ad0b5e) (w 0x1c9422886231602 0x11b40d283910316 0x245438c849b093e 0x260c49686f513be)))) (q (q (q (w 0x212c42a83630cae 0x28b4427863d105a 0x696228849a8317 0x1ca20d7c1211021) (w 0x126c24f84510d66 0x2fc2da891a8d67 0x2fc2e5885a817f 0x15bc0d2835d07ea)) (q (w 0x1c0445b87550e46 0x216442588550832 0x2fe5ea885f0bca 0x157c0b584190e01) (w 0xb541688331063e 0x2fc3118b010ca2 0x21542f2851b0a2e 0x213c31e882d1096))) (q (q (w 0x260c4ef818b145a 0x26d459989f50ed2 0xd7c35940bf925a 0x12645c14bd58832) (w 0x260c48a8bc69707 0x7ac1338bc0978f 0x181c0b582b90b6e 0x8d40d482c114d6)) (q (w 0x18bc325833b0672 0x2e0c24e809f178e 0x215420a855507f2 0x277c32b86f5105a) (w 0x19aa535c8591306 0xe9c5e6885b0762 0x114424e81af07fe 0x6941b28a6b0abe))))) (q (q (q (q (w 0x1c0c45b87610e46 0x216442a86a70e02 0x1c645ea885f136a 0x20b44c189df125a) (w 0x2f1a1d8c51b1096 0x1002535c6a70ec2 0xd7c2af849f035e 0x146c3118a6b0832)) (q (w 0x18f442588550762 0x277c0c58a2d109e 0x24b44da87191306 0x190a05fc517017e) (w 0x9720c5c63f178a 0x1d840c541af8546 0xa8c17e43b18d4e 0xb0404f861104a6))) (q (q (w 0x2fe05f885c85fb 0x2ec25c1c44d0c19 0x13f428083bd123a 0xef42ed4bc190ae) (w 0x118427e4bc58bde 0x29ac20c8bde978f 0x26d442588550c46 0x1402535c58d125a)) (q (w 0x2f7e22f8bd581ea 0x2fc2838a6b10be 0x145c28d863d10a2 0xcea535c51f0fea) (w 0x5ac18f865103ee 0x20b442a855505a2 0xff401183b697d3 0x2e0c2c7856b0802)))) (q (q (q (w 0x22dc387872317d2 0x16c42d786fd0e02 0x215458086230c7e 0x1df432b86f51096) (w 0x2ccc4fa8983122a 0x145c28d892d0e32 0x1fd42838bde8dfb 0x1bf442c4bdf8a3e)) (q (w 0x2f7c42f849314d6 0x1bf631e8851017e 0x21545e783a7178d 0x141c26284931096) (w 0x216c2308bc094d7 0x133c3ec8a6b0ad6 0x1942535c8510a0e 0x146c5354bc18626))) (q (q (w 0x24b43be87191706 0x188c45b87231306 0x124c42588550a36 0x172a535c4c50996) (w 0x2fa5e3c3d9079a 0x29ae37e863d14d6 0x217a5e7c45f1765 0x1bf425a8bcf14d6)) (q (w 0x18f44288507017e 0x127237ecb79017f 0xdcc25442fd85fa 0x2de64d7855a94d7) (w 0x26dc2ad4bdf8ca6 0x1de45c14be98672 0x1dcc391856d17b6 0x2fbe38088b70eaa)))))) (q (q (q (q (q (w 0x204421f813f0f6d 0x5c4da83a50aba 0x183405c81990efe 0x16d42b484b10b52) (w 0x105c1ad8be106e6 0x110c2298bef0792 0x215442b85c1171e 0x12f426584b51096)) (q (w 0x133c3ec8851098a 0x2dba00bc58d0c46 0x184412988490606 0x1df43118b8f0886) (w 0xdb42ab830b1306 0x1c1c3918b830b86 0x194c2f386a7116e 0x1df44fa87190c9e))) (q (q (w 0x216c4c18b33125a 0x212c42a858d002e 0x131425e84cb10a2 0x2f6a00bc85f0c46) (w 0x2dd21b6c7010ee6 0x21542e0836d082e 0x188c26284cb1096 0x1ede54f8b8286db)) (q (w 0xdb442d856b0bce 0x1df44fa89b50c9e 0x21644c18b33125a 0x215442f8623002e) (w 0x131425e84cb1096 0x5c22f8b8e802f 0x18f44288a2d017e 0x71200bc85d0dfa)))) (q (q (q (w 0xe5c2d240bf8026 0xa6431a436d8b56 0x2f341ef8af48c7b 0x94c15546fd8ae6) (w 0x2dbe376833c9093 0x140a5bac0930115 0xef455d8b8f810e 0x21415c4abb8a4a)) (q (w 0x5c32c885297b7 0x2fbe0558944802f 0x126a5f8c3630935 0x18ec3294bf38886) (w 0x1eb604487ac97eb 0x2fca00bc01710b9 0xdcc5ec4bf393ca 0x2fe604f8bb697ef))) (q (q (w 0x2c4404383c30a05 0x2fee13882b69623 0x2ff606b807701b1 0xbba5ffc51b0e05) (w 0x14a41ad4c01838e 0xfac5d04c038a56 0x7625d0c5db0bc6 0x176a35cc6a50d72)) (q (w 0x17cc0f24c058bde 0x23e22f9c5db0bc6 0x13f247cc48507ca 0xc4c19c4c07971e) (w 0x302e189833a9813 0x1832606c6b10319 0xafa607c9830efa 0x4c06b4c1184de))))) (q (q (q (q (w 0x1eac2258bf09827 0x9c40f083008f57 0x3056232861e97e3 0x305e1f583e109f9) (w 0x2ed260cc3e506b5 0x9c41814bb58a0e 0x307637c85709837 0x2dc23bbc7770c31)) (q (w 0x1aac3324b7184e2 0xe9c3a64c1f8ae2 0x27944e0849b09de 0x30865d08c068e9b) (w 0x1274278811d1021 0x168a611c7310e56 0xe543a34c2586ea 0x11fc4aa4c27881a))) (q (q (w 0x24b46118b029853 0xee46034c238896 0x141406d8aec9857 0xd7401a849b0886) (w 0x792576c40d081e 0x6844a44c2d8406 0x90435186c8985f 0x22dc38683b48d93)) (q (w 0x2502618c0270e1b 0x3745824c33882a 0xefc6104c35824e 0x30de60185029843) (w 0x12cc04f81291021 0x25b44e084ef0886 0x2d1c2ad874f0e8a 0xeec01a891d0fb2)))) (q (q (q (w 0xdd44e78411074e 0x12d400b884d10ae 0x126c008836a968f 0x20c2584c39893a) (w 0x2f6261dc74b06ea 0x12146144c3d86de 0x21345a38c3a9853 0x2d1e59e8c33002e)) (q (w 0xd6a602c3bb1809 0x1f646028c3f8f42 0x2c0c25a84cf187a 0x217459e8b470aee) (w 0x5c426885710a2 0x30a43a54b4790a6 0x109c216835b08a6 0xefc42b89cf10ba))) (q (q (w 0x30f600b884d168e 0x178c1018a8703c9 0x30f42bb83bf0bb6 0x2d1e00b884d168e) (w 0x2134225874d16fd 0x2e3c4aa4b7f802e 0x284c5ef4b8f877e 0x2e3c6018623167a)) (q (w 0x21441df840d06e2 0x213442f885716fe 0x1e1e3c3884f002e 0x1d143c287951649) (w 0x3e42828bf31427 0x217c20681e506ba 0x176c2f18203109e 0xefc2ed85ff077e))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c2bb8c2310a2 0x21345a3884f145a 0x17fe42f8853002e 0x133c2588be30fb1) (w 0x2ec5964787896a 0xee41ad819908a6 0x215c61d89cf0742 0x2540454b25836e)) (q (w 0x2e244e08bca812b 0xf140cc8a1306ae 0x30ec4e78b390742 0x30940db878710b6) (w 0x214442983750b56 0x180c1ce89589673 0x180c5928b388c07 0x215c1ba8c250b56))) (q (q (w 0x2ce6490855a8c07 0x5c426860316f5 0x217c2ff857910a6 0x2d1e49a8a128c07) (w 0x110c5bdc0b70959 0x133c3ec86230c1a 0x260c3be8b47096a 0x2d1c5168a12968f)) (q (w 0x180c42c856b126a 0x217c42985ff10b6 0x16c40c085988bff 0x284e05681288c07) (w 0x24223a6c44b0e99 0xe9c2074b4784f6 0x3fe1b780fe96ff 0x2d925c4c3df1579)))) (q (q (q (w 0x3fc2544b6588c6 0x119407c850481ff 0x24361dd890c9797 0x29ba5f1c3bb0819) (w 0x118c07f4a6f884e 0x2fce23184ac81ff 0x1382611c3c5139d 0x303261ec35306ae)) (q (w 0x17943034c0d8342 0x310e1b78afe9883 0x2e43cd82530d41 0x118c256861f013e) (w 0x15d42ad84cf0fb2 0x24d43a289830cde 0x5c4268c3b01fe 0x16d455340ff967a))) (q (q (w 0x1e6e13a83088d43 0x2cf407f8a2d1605 0x3fe2ff88531722 0x9722ffc3df1591) (w 0x71c2e947d98d9e 0x248a564c569154f 0x1e1a491c63f082a 0xdd461285ab0b6e)) (q (w 0x2e462838b8e8f0f 0x214c07f850d10a2 0x248a622c017109a 0x16ac2d68b250c46) (w 0x2a7a491c375184a 0x188c31f8b830712 0x1d143c2877b0abe 0x21642b589351666))))) (q (q (q (q (w 0x145c42588551246 0x3fc28688510a36 0x2134427885b10a6 0x132c3db4923802e) (w 0x15ac599877b0c46 0x213c491878710b2 0x146c28b884b10aa 0x213442980ff0a1a)) (q (w 0xec23c3c85b002e 0x157c1d8c63f0712 0x2f523dbc7450f0a 0x190c17e89238886) (w 0x36c22d850085fb 0x16d401a835b024e 0x215e42b85a30822 0x215c1ae89230935))) (q (q (w 0x157c20a8aed0772 0x141c17e878d136a 0x1434428851f0fea 0x279447e8017109a) (w 0x163431187b7146e 0x214c07f85170a36 0x15e43c388551096 0xbf642f885d188a)) (q (w 0x165c32e8389116d 0x49c05584990042 0x110c28080db1682 0x174c2e586470c1a) (w 0x157c20a8aed074e 0x1cc43b4877b156a 0x2ccc4c187450ce6 0x21642b58935125a)))) (q (q (q (w 0x20b4425885505fa 0x214428d85170a0e 0x213442980ff0a1a 0x15e43c3885b002e) (w 0x28b442f885d188a 0x31142bc87870926 0x204442f885310ba 0xbf62328bd4802f)) (q (w 0x214428f87f5002e 0x3fc28388530a1a 0x3fe041874a802f 0x1e1e043807f1659) (w 0x1ede2d183a112b1 0xd6a3fac1b10331 0x112c24e482d87ce 0x2156225849a909b))) (q (q (w 0x2b344298b3d002d 0x214e31189d8802f 0x215e1b784630951 0x128242cc2750605) (w 0xbca42dc4ef1412 0x1b4c3814923938a 0x28c58949c584ba 0x268e4d18b22945b)) (q (w 0x16fa54fc6d50559 0xc2566c3a1037a 0x15cc4ac4aed87c6 0x18d40b985fa9627) (w 0xf5c23b8282964b 0x40c08081a903ea 0x11de0a088128507 0x265259ec4d90961)))))) (q (q (q (q (q (w 0x147c2c94c4588ee 0xc8428f89fc8b27 0x311e19087f693fb 0x2652624c1e30611) (w 0x15cc2f14c4b899e 0x313e4c3899a989b 0x2fa2628c4cf1605 0x19aa5f4c4cf05ae)) (q (w 0xc7419c4c5381ca 0xa143294c5585a2 0x1992142c31d0672 0x19a262bc2370472) (w 0x14b41ad4c5981ce 0x8e40b54c5b8a5e 0xeec4874c5d846e 0xc141468308921f))) (q (q (w 0x3186437817898bf 0x1fd2631c6230c19 0x11fc30c42298452 0xc4c37447f5890e) (w 0x319e0f1830498cb 0x8ca634c5730fe9 0x2bea635ca95033a 0x2f145d04c6d8c12)) (q (w 0x2ae62428ab898df 0x29a61188a690465 0x214a638c1930b49 0x270c2774c738626) (w 0x282424d49c38ab6 0xf841e04c7589ea 0x31e62f18c778bba 0x138e271835509c9)))) (q (q (q (w 0x2c62272c0f30229 0x2c6603780710376 0x46a04bc09709c9 0x672272c11700f2) (w 0x15cc5d14c7b836e 0x9d460a4ba3979a 0x31fe0c9822c98fb 0x44c08a820b0061)) (q (w 0x3842a381269903 0x32161b8835a9907 0xd6c0e383eb0bbd 0x121c179895514fa) (w 0x187c30e86df0aea 0x29fc19c88d90dda 0x1e1c04280db143e 0x1fc259836f095a))) (q (q (w 0x4cc4fb8a7b08c2 0x3d44018311103e 0x1a7c4c580f91102 0x71c5b04c879506) (w 0x32262ef8b618ca6 0x29fe06d814514fd 0xb3453f80f50fe5 0x29ec1dc891d1502)) (q (w 0x150450f89f71316 0x29fc546881494ff 0x15044c584fb09f2 0x20ac042861e94ff) (w 0x29f42c6857514fe 0x13ee2a0898b09f6 0x27dc27d87871049 0x27da27dc54114f6))))) (q (q (q (q (w 0xcea53fca7b0f0e 0x10d44144c8b8616 0x1fc27f4c8d94f6 0x324627e898a991f) (w 0x181a649c5051315 0x165c64ac2350b5a 0x19c43ae8a1d043e 0x28cc2ba86e50c3e)) (q (w 0x1b9650a85c103a2 0x188436f879514e5 0x15dc0e3861d05e6 0x2a3c2f98a738bbe) (w 0x12141ad83eb0dca 0x20543f9831909fa 0x3e404280f5095a 0x2a2c64980db00fe))) (q (q (w 0xd741b7803500a6 0x1184414840d081e 0x273c40f898b143e 0x17ce4fb8c8d14f6) (w 0x188c15c82c11489 0x1b9627d882b1506 0x3d4256861f0fe6 0x118440f807f010a)) (q (w 0x104453e83750aea 0x262c2f989f7191a 0xb345224c9394f6 0x12b405d8a830c46) (w 0x140460184850fe6 0x20ac3d08a81103e 0x15d41dc835b15de 0xdbc649837514fa)))) (q (q (q (w 0x17cc64684610822 0x287c4c589f714f6 0x32362428500948b 0x325e1dc8c9386b6) (w 0x187464cc16f0c69 0x168c2d485790332 0x32763c28a5e9937 0xab441589d50c46)) (q (w 0x28542ba81850c3e 0x325c1aa83a11936 0x14c5458a7d103e 0xb34040807f013e) (w 0xee42558a810952 0x12cc05d8a83143e 0x27dc2308a450816 0x17ce53d898b0be6))) (q (q (w 0x2a0c522c0bb13ed 0x27dc25484b309f6 0x325e19087f289f7 0xc2c18983031029) (w 0x13ec30f882b10a6 0x2a040a784b50aea 0x287c4fb84a9123a 0x103440f85f30f66)) (q (w 0x291454182cd0102 0x12a448e8a810966 0x326e53d8a1f13ee 0x1402647cc8f1315) (w 0x326c47c8c8f09f6 0x12cc2c6881f1316 0x326e50f89f70952 0x1034647c8f9191d))))))) (q (q (q (q (q (q (w 0x12cc64d83b9193f 0x29ec4fb8a1f0952 0x255c5414c9b9316 0x287431189b310a6) (w 0x205430f83191056 0x16342ba80f9010a 0x300c3f981490a0e 0x27dc53d8c9b06de)) (q (w 0x1ecc40f8a1f1316 0x129464885050be6 0x27dc64d898b096a 0x12b403f85048293) (w 0x27dc4c581491367 0x188c1668a428293 0x12b44158a451506 0x300c2428ae70fe6))) (q (q (w 0x53c2c685750a0e 0xee41ad87a11502 0x262c0a48a1f06de 0x1ecc53d89f71936) (w 0x1b922f9c81f0be6 0x2143f984ad15d2 0x17cc28080f500fe 0xd6c2c68575103e)) (q (w 0x52450f836f0772 0x29ec4fb8c9b1316 0x17ce216840c8293 0x522372c5e50b99) (w 0x5264c589f708c2 0x32464c5846113ed 0x255457888f90951 0x305c53985da9937)))) (q (q (q (w 0x2054242831906b6 0x1fc07c8085095a 0x326c1b78c030fe6 0x32444aa850501b6) (w 0x27dc50f814914fa 0x163440f898b14f6 0xd6c5f087b68293 0x287c53e83b90af2)) (q (w 0x29ec0a4882506ea 0x262c4fb845308be 0x1e3c1668a9e94e7 0x27c522863f1506) (w 0x247459686231502 0x5ec5ec84b514e6 0x15e42d185ab0b5a 0x20941ba8a1f1056))) (q (q (w 0xee453e89f70292 0x3272539ca7b1316 0xab430e89d50c42 0xe842d4817b0102) (w 0x1214541835b059a 0x140404f8a451502 0x23dc59684fb123a 0x287c1dc8a7308be)) (q (w 0x20941ba881f1316 0x13ee4fb8a7b0292 0x2f6447c846109fd 0xdd44e7898b143e) (w 0x13ec53f8a7b13ee 0x299a0a4c149104a 0x168c2d585ad02f6 0x299e040861c89f7))))) (q (q (q (q (w 0x2a0416684fb0af2 0x27c64d84d5090e 0x1d2c5228a83096a 0x2cb450f898b06ea) (w 0x275a27dca7b13ee 0x16a4166864302f6 0xee4310835b0742 0x12d404f8ab30c3a)) (q (w 0x2043c38a451506 0x1d2c27d80b71502 0x2cb450f898b06ea 0x273a4ebca7b13ee) (w 0xe841ad83b9191e 0x13ec4eb85790b46 0xdd4596874b1936 0x262c53d89f7143e))) (q (q (w 0x12a464f84b289f7 0x275e50f8a7b13ee 0x6140e3822d1515 0x1b543b382ad0ba6) (w 0x6f4322878f0f0a 0x16b41d085bd036e 0x2202539c4b5142a 0x27c155825b151a)) (q (w 0x12cc5228a83059a 0x275c1dc891d1502 0x150450f898b14f6 0x27dc25484850292) (w 0x1e14311864294ff 0x12d4647c9d5153f 0x291454182cd14fe 0xee448e8a810966)))) (q (q (q (w 0x150446c84a913ae 0x27dc53d898b0292 0x181c46b4a7f943e 0xc240ff82270bf2) (w 0x96c54588810606 0x323c15682ab030a 0x257c4ae807f0102 0x236450e8a7314fe)) (q (w 0x326c54784fb142a 0xb341d3809f096a 0x2a042598a451506 0x29ec4eb83b9123a) (w 0x287c4fb84a91316 0x187a113c1490a82 0x12cc2ba82270102 0x29ec4fb8a1f1936))) (q (q (w 0x3222113c4fb1316 0x187418c85750c42 0x3e404288810c3e 0x36c2838c031006) (w 0xee45608c1709fa 0x13ec0a48541143e 0x27dc53d822706de 0x2ec4559495d9316)) (q (w 0xd6c4c58a7d1852 0x29ec113836f12ba 0x2ba24ebca1f13ee 0x15d43fac7f516d6) (w 0x287c4ae835b13ae 0x29ec113836f09f6 0x3234256495d93ee 0x2a2a4ebc081010a)))))) (q (q (q (q (q (w 0x220406f8a9118d6 0x150450a8a1d151e 0x29ce1848a830292 0x8c418182351915) (w 0x220406f8a7094ff 0x5ec0c28a8b14fe 0x1bd433a8ab50b3a 0x71c2e9876f0ed6)) (q (w 0x2a0c1d3840b14e6 0x1fc522812f0a0a 0x121429484ad1006 0x5242a088d906ba) (w 0x28544ae8a1d151e 0x275c3d08a8109f6 0x27dc4c58a7b044e 0x16743ac8a9e8ed7))) (q (q (w 0xae415f82c102f6 0x321c25684b50eb3 0x275c3b5850100fe 0x150446c835d1316) (w 0x28544ae8a1d0292 0x1dae4fb822709f6 0x1dac53e8c291365 0x1dae53d89f71316)) (q (w 0x1dbe1dc8c6f12a9 0x287446c835d0eb1 0x28544ae85770ede 0x12d4643808509f6) (w 0xee4282807f095a 0x89c1b7876b06b6 0x29ec0a48541143e 0x17320a4c9f71316)))) (q (q (q (w 0x11840a44227842a 0xcb20a4c9f71316 0x120460c44fb851a 0x1d661c985050a06) (w 0x19423b5c9a90821 0x187c46c476f8bd2 0x262e2308aaa92bb 0x295a4d4c45f0c3d)) (q (w 0xe5464949b383de 0x275e25984ad1582 0xaf24fbcac11925 0x6dc0cc4a15832e) (w 0x1f1250ec5a30b56 0x15a42e94a1f886a 0x178c61685da948b 0x29ce1d085a894e3))) (q (q (w 0x103a53dc3750b55 0x28723acc4130eb2 0xefc2f14a7d86ea 0x61c0bf8a5694ff) (w 0x2a0e12d86109503 0x2a2e1d385e50bbd 0x872547c77b0c21 0x96c1544a918d8e)) (q (w 0x161c61288dc953f 0x1dac5964c178b0a 0x257a3b5c375156e 0x295a55bc47f0946) (w 0x16a260cc3450afa 0x8541774c2d86ea 0x321e129865e98df 0x12cc256837313ed))))) (q (q (q (q (w 0x3226231857893ef 0x310a646c4b50961 0x302a4cfc353133e 0x29343284c438476) (w 0x323e0c288d2949b 0xbba648c0830c39 0x29ca18ac255062a 0x5ec5624a7386e2)) (q (w 0x324e1ca837a958b 0x183a64dc62113b1 0xf842f14c9d8ad6 0x13c3d94c9f8bba) (w 0xf43df4ca18082 0x1002651cca11032 0x1b0c1114ca586c6 0x32a60278932994f))) (q (q (w 0x1272647cc8f10d5 0xc844014cab815a 0x20a406f880a995b 0x147c2ad4caf9116) (w 0x32ce2f885dc9963 0x195a65acb150fe5 0x32de1898a9d953a 0x32e60eb86690d75)) (q (w 0x190265dc82302f1 0x2ba43ad4a4d949a 0x2ce43214cbd8c36 0x32fe04485049673) (w 0x16aa660c36d06ed 0xa441804cc38ae6 0x331e043861c998b 0x33260dc81b30459)))) (q (q (q (w 0x332e11981df14d1 0x33360ee8a930609 0x22b2662c28b1989 0x16bc60e4ccf8836) (w 0x334626787d2983b 0x15ba669c4cf0fc9 0xff266ac66d0eae 0x118c5554cd7875a)) (q (w 0x336e1ae840299b3 0x3376286851f1001 0x219266fc623115d 0x15ac4384ce186c6) (w 0x31e60f18c7899c7 0x2d5a672c1e30bc5 0xd5429b4b578c42 0x33745174ce786a6))) (q (q (w 0x331e6638858945f 0x33a621c843d06b5 0x33ae12482451975 0x24d2676c1df1965) (w 0x7a46644cef8292 0x540684cf182da 0x6be13d81ae99e7 0x30ba67ac035045d)) (q (w 0xeb440e4c2f8796 0x33e61d684f299ef 0x140221fc43f06b5 0xde45ec4cfb81ee) (w 0x63c0b4825e99fb 0x2c33486b50da2 0x1b7c10e821f05de 0x74419b86ed123e)))))))) (q (q (q (q (q (q (q (w 0x87c00f82f282d3 0x5a4376891f0dbe 0x17320b4c1d1066e 0x143440e491f83a2) (w 0xe841ca891a99ff 0x31a44118b8c9a03 0x64c5384d038ae6 0x12e42608c309a0b)) (q (w 0x270424d84ef09e2 0x1454327879513ca 0x20744df81190fe6 0x208440b8465010e) (w 0x18d414c84431036 0x2e3403e87770c42 0x2f342f283eb07de 0x208c1ab83c90776))) (q (q (w 0xfbe1f985730b82 0x32ec2db8d050b49 0x178c5d1820304ea 0x18fa618c573179a) (w 0x1fcc2d687531492 0x5b4100811915a6 0x205412981e50e76 0x32ec2db86068e77)) (q (w 0x175c39d8ced19d6 0x1b540bd89968e77 0x193c2db879f0b4a 0x177465985e51976) (w 0x207c28684bd0e76 0x1cee40982530cb2 0x83c10681190fe5 0x4662f285fb1636)))) (q (q (q (w 0x77c107c5bf15a5 0x6f4118475382da 0x32ec0f281930b4a 0x1cec08c8a030ea6) (w 0x9d41398085102a 0x30c41d3840b080a 0x18c4247881d137e 0x117430c89550c42)) (q (w 0xfbc1ad8ae715d2 0x208c1ba83711036 0x190208cc35d0ae6 0x340c3c280d514da) (w 0x46440c8545126a 0xfbe2b986190c42 0xddc1f789f71039 0xdb42d681c10386))) (q (q (w 0x32ec0f281930b4a 0x70e08c85731046 0x27dc1e083571719 0x77c569839706ee) (w 0x20440981c302da 0x9b4139808500f6 0x4642b988230112 0x119457a41c384ea)) (q (w 0x187c231837706a6 0x4642b985d70386 0xfbe23283c08387 0x2e32202c6c50441) (w 0x464411835507de 0xfbe2b981c3193e 0x21404089f706ed 0xd6c574811908b2))))) (q (q (q (q (w 0x208c0e18c9f07de 0x70c64f83c10ae6 0x30c20e1c1190ae6 0x2ba422a86190c62) (w 0x20a21f7c57306ae 0xddc1f7835b0bde 0x70c5e681191046 0xfbe32c881e8387)) (q (w 0x204a362c4c313cd 0x1f5426189e70572 0x224041807d01aa 0x18845c6875b0886) (w 0xe6440d89d30eee 0x70c1aa839506e6 0x46608c85731046 0xd6a0e1c3570781))) (q (q (w 0x2e8a39dc5ef0b6a 0x18c439d85bf06a6 0x80c2eb8cbb0eee 0x15cc2d581b71046) (w 0x19924e9c1191236 0x315c10e49e78d9a 0x1b5415482610d9a 0xb24320878f0d8e)) (q (w 0x7941728821101e 0x246c2d686091022 0x188413c81c702f6 0x2e3404182b91026) (w 0xa3c14a88230c62 0x4642d581730eee 0x26c408a48118ae6 0x38c283850d0fe6)))) (q (q (q (w 0x19024d8c4f509de 0x26c439c89150592 0x206c4df86c50faa 0x11942318087103a) (w 0x204c408821312fe 0x2e3422180830572 0xa3c14c82950536 0x208c3bb86210c62)) (q (w 0x46448d85ad0ae6 0xa6e4e98bcd074e 0x186c14d84830c69 0x2872241c5730112) (w 0x120c30f473984e6 0xa6c65d81df0e72 0x246c2b985ab036e 0x9b4574429b8232))) (q (q (w 0x208c659873b1976 0x46448d85ab036e 0x120e2b9829b0bba 0x2245c683551625) (w 0x120c2b981191046 0x186c5748b248233 0x177464f84830232 0x103a08cc5730536)) (q (w 0x14c207429b877e 0x5cc19544838866 0xb1c59a43298652 0x253c58e432b82a2) (w 0x112c42d47398ad6 0x38e0718b669023 0x16fa42dc4c30fb5 0x130c3f3494f873a)))))) (q (q (q (q (q (w 0x133c3f1497f897a 0x133c3ea49b19166 0x25fe4bf89b0937f 0x26c63f884bf11b1) (w 0xada4e9c5750c3d 0x29b615e8a498102 0x2c4e21884411945 0x8c258dc1191055)) (q (w 0xc0a0dec1bd036e 0x64c0bc4b6784d2 0xc0a618c5850aea 0x14045174ceb8102) (w 0x1af43894d038a0e 0x1ecc0a9881e9a0b 0xcc45c549919322 0x14344ca8b331296))) (q (q (w 0x341e04d80d89717 0x2ae2684c04f10c9 0x151c5c344d789ae 0x25e19180969573) (w 0x21325c3c54b1955 0x1514397484d8a86 0x2eee2a38bba8e5f 0x2c8a36bc54d0dad)) (q (w 0x151c4c24b238a8a 0x284e2a58a12930b 0x3062655c5411259 0x162439d4c1982ce) (w 0x2e365118b8c8e77 0x1c325e1c3431785 0x15143d5470d8682 0x32e60b18cb88f57)))) (q (q (q (w 0x2b7a4fec14b13f9 0x150c63a4adf86a6 0x2a060b08a8098eb 0x2c123c1c57f0f05) (w 0x15343a84b058a96 0x21562a188548ea3 0x2c1a663c275198d 0x5445f44b078a8a)) (q (w 0x20462a1881097d3 0x1422a1c5430e99 0xf12028c6630cf6 0x22140bc467b89f2) (w 0x2ba431a861a8e9b 0x215431189689a17 0x3436283850092d3 0x1662687c3771235))) (q (q (w 0x167c63d4d118ad6 0xd40bd82308b3f 0x34561ee83c09a27 0x187a68bc28d0571) (w 0xe9c63a4d19810e 0x16fa68dc40f06ba 0x177268ec5a506da 0x327c2fd4d1f83ca)) (q (w 0x33042d54d218bba 0x230442688b29983 0x188c45f4d2391b2 0x349e1d685d29a4b) (w 0x8b2694c1e30d59 0xf842fc4d2b83be 0x2eec4e686529a5b 0x8c43758410939b))))) (q (q (q (q (w 0x34be05c82b89777 0x15d2698c2711979 0x9c45fd8d0b032a 0x34d6225860c9a67) (w 0x23a269bc52f1585 0x5e269cc1790c46 0x98c0bc4d3b8b0a 0x34fe31188f49a7b)) (q (w 0xc0a42dc85b10cd 0x186265fc0f9197e 0x3743354d4188be 0x351607b85029a87) (w 0x8ba6a3c1950aed 0xac0824d498496 0x2ffe3368bfe8057 0x12b425983951579))) (q (q (w 0x353603f83089a97 0x353e69082090bb9 0xae26a8c3a70a09 0x65c15b4d538176) (w 0x34362218d0c9aab 0xae415e81951a79 0x1de63bc86e89aaf 0x194a6accb550dd1)) (q (w 0x1e545abc4f116ae 0x356e49689350e56 0x26be2ad89af0dd1 0x1aca6aec3631031) (w 0x46441346b386c6 0x96c15541199056 0x33146648d3a9abf 0x2e065c08b3a9ac3)))) (q (q (q (w 0x10326b1c6590291 0x18726b2c4a909ee 0x64415e4d678f5a 0x35ae45381789ad3) (w 0x35b6454818510c9 0x23026b7c0df1001 0x35ba6b8c8a3075a 0x28c3f14d6f81d2)) (q (w 0x31443ee4d73815a 0x1fc26bac1491102 0x31460a488d918a2 0x219a6bbc0e10ff1) (w 0x35ce6b987db014a 0x35e60c280a30fd9 0x4de09b813b0f89 0x5e26bdc8d102f1))) (q (q (w 0x2a4432b4d7d91ba 0x275e22f89d69523 0xe5e1cb83a111ed 0x35fe1c9839b11ed) (w 0xe5c1ad848b14cd 0x117c2808ac113ae 0x299e2a68aea872f 0x26ca575c0ad0559)) (q (w 0x3606110821d0042 0x265c2cc862115c1 0x24543378ab50c82 0x360e51587e695c3) (w 0x119418485d915f1 0x8726c2c0f91796 0x181a6c3c305038e 0x4e419c4d89886a))))))) (q (q (q (q (q (q (w 0x18046a74d8b858e 0x324415c4d8d8bba 0x2046484d8f84e6 0x364602788a29923) (w 0x454088802f0a61 0x36561c685b29b27 0x2442691c7311a45 0x2a0a6cbc23b007a)) (q (w 0x1ac00c4a838896 0x6144754d99873e 0x366e110898d10e6 0x9426cec1b904a1) (w 0x6ee038806f0376 0x367e3f681391049 0x273259ac2c91669 0x18724e6c3210a2a))) (q (q (w 0x2245b54da184e2 0x2b1e0b98ac696d7 0x22f26d1c92309e5 0x33be6778da58cb2) (w 0x8c68582791831 0x241298239046e 0xab44cb821d0446 0x15a443389ed030a)) (q (w 0x32f45b98d0a9b4f 0x9c465b887c96e7 0x1b546d38b7304a6 0x36940a486570d8e) (w 0x163410985c90ad2 0x22ea5b9c56b117e 0x15a42f285c30bb6 0x28141fe45c3874e)))) (q (q (q (w 0x3624303889f082a 0x5045ae85e50b86 0x19644598d631036 0x1e0c4c38c548b87) (w 0x170c262851b0aa6 0x358c41b88910c6e 0x163c2d686591166 0x192431d8b9c8b1f)) (q (w 0x1dce3b985ec8b87 0x1c042b883d517a5 0x1574332816b0d56 0x26d432b86f518aa) (w 0x281626584c5125a 0x22cc5e9c1411035 0x2ffc5024da78cb2 0x13142658da718aa))) (q (q (w 0x22cc41b88b51122 0x358c32b86f50cb2 0x358c6d38b029b53 0x15c26d5c6591166) (w 0x1e0c355863f0c46 0x18bc4a54dad8cca 0x146c28b8dad05a2 0x260c48a8da91b56)) (q (w 0x22d44488239046e 0x19644598d63106e 0x2eec2eb8d889b53 0x10d4029822f081e) (w 0x349459d887c9777 0xce432083130c42 0x195c4c186f5122a 0x206c0a08dab9ac6))))) (q (q (q (q (w 0x34926d7c6591166 0x190412986210c36 0x260c36a8915132e 0x219a6d8cd630cae) (w 0x68416a8db11b5e 0x18bc60f4daf8b62 0x34a443e4c1f8c46 0x307a6d9c30b0626)) (q (w 0x36d6329865503ee 0x18ec6dbc1f70ca1 0x1c0462a833902d6 0x27d46da851b0aa6) (w 0x131432b8b330dea 0x22d44488daf0996 0x36cc4598d63106e 0x15a445d8da9109e))) (q (q (w 0x1c026dcc8bd0cb2 0xb5c5e84dbb8a2e 0x19145808c1c97a3 0x15c420c86f8983b) (w 0x19445dd8623113e 0x250c11e81f70f82 0x307416883351b5a 0x24546da851b0a2e)) (q (w 0x36bc599898313ea 0x358c41b88b51122 0x213c6d986591166 0x15a445d82351b52) (w 0x195237cc8bd1b72 0x1d54380851b0bd6 0x13143118c1f0ae2 0x154c32945eb8996)))) (q (q (q (w 0xcea2a9c33b0bd6 0x36cc32b86f517a6 0x22ec32c88b31ac6 0x34922f5c6f9117a) (w 0x19040e3830b12ea 0x219c43e821d066e 0x313c33886f5122a 0x2c7432b89831b62)) (q (w 0x5fc2d882d51ac6 0x213c37c88bd0ad2 0x163c320417f8bd6 0x28140a983310f82) (w 0x307c0b587010a36 0x24542a9831d063e 0x2ccc4c186f513ea 0x20dc45a88910cae))) (q (q (w 0x13140bf86f91ac6 0x22f432c88b30996 0x1f0618e8b0a8b1f 0x190428d83311409) (w 0x307c0b585910e02 0x71c18e831f043a 0x132c2c78d8d0aa6 0x20dc45a8891098a)) (q (w 0x196445988bb0ad2 0x2c74338817f0df2 0x2ccc4fa86570dea 0x22f46b18983122a) (w 0xcea2a9c5eb109e 0x3dc6c3458f9b4e 0x2e2c31f88b10b22 0xc4c18f887d183e)))))) (q (q (q (q (q (w 0x27f43ff858f0616 0x19c437a89150aa6 0x5fc58e86571306 0x20dc45a85eb109e) (w 0x22f432c88b31ac6 0x18b45e1417f8df2 0x348410686ac8aa7 0x34922f5c1e30bba)) (q (w 0x300237cc6211676 0xaa44334a058cea 0x2e2e5e9833c9617 0x21f22c7c3130b1d) (w 0xb5c3f1858f1456 0x22cc5c582c113da 0x2f4c19c458f8cb2 0x36c2600c3131777))) (q (q (w 0x219c2e78941185e 0x131426585c30c96 0x224432286411b56 0x19644598837116a) (w 0x260c48a8b1d0eda 0x1bd419c81f318aa 0x181a2e1cd630cae 0x358c2f2864d1866)) (q (w 0x307e28d8782983b 0x30be4a18941098a 0x227c2fc83530e8d 0x30bc20a841b0c0e) (w 0x90460e85cf074e 0x16b42d886a50d96 0x1ab40e381dd0b86 0x315419c830b03e6)))) (q (q (q (w 0x22d4448821317a6 0x1db42e0858d106e 0x300443e8235163a 0x22cc6b186570dea) (w 0x36c22e1c8bd0cb2 0x190437c8867030a 0x1be66b18983122a 0xc044ba82531615)) (q (w 0x30745b985cf038e 0x16445dd830b0666 0x170c42786f90b5a 0x19644598c0110fa) (w 0x8d436a8b1d0eda 0x358c32b86f50b1e 0x5fc2b588bf117a 0x242465b45c38ad2))) (q (q (w 0x90237cc5c503ee 0x1b2c38081d1083e 0x32dc0f686a502d6 0x146c30d855f04a6) (w 0x1954310862d0c76 0x26d42b486f90ca2 0xb2459989f5125a 0xcd4168832f05aa)) (q (w 0x1b2e0418af88483 0x27b4120887d12e6 0x1bd42c785c30582 0x19646b188b30cae) (w 0x20dc45a8891117a 0x5fc2b588bf0ad2 0x906041897282ff 0x1c0a2c7cbd31815))))) (q (q (w 0xada2e1c51b0a2e 0x132c5a546f9997a 0x2c2e28d8dba92e7 0x22cc2c78149130d) (w 0x1bb25a5c87d1b4a 0x5f44cb4b7399de 0x300651587e29777 0x19b416282d310ce)) (w 0xb0419d831d063e 0x2f4c41b88b51716 0x36944598b4b16e6 0x30be0bf856d0eae)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(11,11677712430),(13,515043509127709532471063355532),(21,386605299826214757733571640212996262854666),(40,193138595101796550231355113478),(74,7859258829188887683222),(75,990894734506721437),(95,70124486732194071539032209),(113,3468402267055859392541),(127,1040450275608486039),(140,127001244287006),(155,1008885483583037465),(164,1835103),(180,155186539809360768382819225098628385595426),(181,14905419600110310195234),(191,117654657196118),(197,13873572903073956429896),(198,10847144907794660253702),(199,10847144912192706764806),(210,6937420966373282454330931436748870),(215,1378133375638200343),(221,594274089419844137426158207116),(222,128104850071694),(225,119861063303371),(235,10994520702001000833034),(236,10994736874783114616842),(237,10994736881380184383498),(263,72544072590563283458965672),(275,109411771653782901061181479),(276,100067437764751),(288,1094490720478625975),(302,1378133375436881971),(303,1378164161762459699),(304,1378164162030895155),(321,212523165492200682788326650029407069528578917757329434),(322,1711543786435682336),(333,1058466322915647630),(346,8486475169637500305608),(367,12416630936),(368,1441182670238515217),(382,133605428519069),(394,1414162722278776874),(404,12685099164),(405,436900844592824345),(424,14794739153262386675778),(437,12027736546106405347334),(438,127008761258150),(456,12322848430735546228806),(459,8966167083895043580058),(472,7626473243893440432978681079103554),(474,12175328513094859710474),(475,12175328519691929477130),(503,16174022686),(514,1508732266602610702),(543,8892357580805304320145),(550,1522266157846528083),(551,1522279351986061395),(552,1522279352254496851),(568,436899197002973215),(571,100062068129825),(577,1013423729169260689),(597,8412683686993852940441),(619,8412728729038447386839),(625,123159866687640),(626,990895282853224588),(637,103915862720668),(665,123160135155868),(666,1094495120471548054),(670,29319698144468883111936022),(673,1022601344229814078840305811543),(681,35365286531783956445626440),(694,194620672491619),(695,194621209362531),(696,194621209395299),(698,15705358563),(699,16242229475),(700,16242262243),(711,11806880030826456113200),(713,3579091737046895820829),(719,128106460790951),(729,1621353597059530792),(733,131957033582760),(734,128108541313192),(735,131957033337000),(737,15052993577442286829634),(757,1080993118353318063),(758,1639370194860736556),(761,1085481323207401670),(762,8892375592454766067885),(763,131957302050988),(764,130307833036972),(765,131957301805228),(767,1026942225236975816),(769,1612345298024587305),(793,16443654324),(794,16443408564),(798,16443408573),(811,3539038),(814,1751936541212622854),(815,203417369329714),(816,1769950939722104838),(817,1787965338231586822),(818,14315123789751604543522),(819,282280554242613596177798856738),(820,1823994135250550790),(821,1842008533760032774),(822,15089887040847405711394),(823,3449143),(824,3481903),(825,3514655),(826,3547451),(827,32644465531862044113453116),(829,1053963822531436699),(834,3318039),(836,3514649),(837,3547417),(839,3318043),(840,3416349),(841,3514653),(842,3547421),(843,3121439),(847,123157516910649),(848,1085494518957596873),(849,14499591230488700059682),(850,14647165183078376472610),(851,14499591248083033849922),(852,963869287847886934),(853,3187043),(854,12617998506),(855,3186983),(857,31243321877582079523831428445331070963849705832482),(859,3186987),(860,2150183021712667094620374800023562),(862,3350827),(863,750248187656471689896833310734),(864,2548015),(865,2482270),(866,4280068011299847987225),(867,3547439),(868,247603725700719154157431570448),(869,1094498966815826071),(870,3186995),(873,3350835),(874,3547447),(875,10551893412126692425745),(876,936862535235518608),(878,423386197420032025),(879,3383611),(880,423371354281492506),(881,3039547),(882,1630433364417462314),(884,208914927550524),(885,15637995687),(890,3547457),(891,3187015),(892,1094498966547349670),(893,3252579),(894,73450951463264434129682638),(895,3285329),(896,14942313105852063088706),(897,15052993570294320398402),(898,3318091),(900,252563344724350999822212349958),(901,3318099),(902,262473514573395310948597170186),(904,3318109),(906,3383631),(907,423388948615282714),(908,3514703),(911,16443482301),(913,3187027),(915,10551929453568162258970),(917,3514715),(919,100949254004974105169363023),(920,3514711),(922,3579064710499651502097),(923,2842911),(924,4243233078744483151910),(925,8892398125847945208020),(927,2028478672963555933725056765018140),(928,396364600662482975),(929,14942313108601580388418),(931,8486466158589753508040),(933,1040450275608510671),(934,837768498281513018),(936,27506272499040244306853919),(937,594282251772298576948570202283),(940,8412701699742960402574),(941,16443408569),(942,3481959),(943,11437373169657520209951),(947,3383659),(948,3416427),(949,8523422700980246069390),(950,3481963),(951,1711431637256339501),(953,1819514179955556396),(954,1441184320109936669),(955,16376553698),(956,203967125225532),(957,3416435),(958,3449203),(961,259998541189180248672323338274),(963,127008023109787),(964,10551974489564368805902),(965,8486335540454718029974),(968,126457998663854),(969,103915929821340),(971,207261968826400),(972,1053945129088696474),(973,133603213525146),(974,194071050813500),(976,14430150809),(977,10551947470165694996502),(978,423370803921633306),(979,1558298803491651610),(980,10551974509357457203214),(981,4243215057748501389391),(982,128657021952174),(987,8855477612254001307846),(992,1842027227269890082),(1004,1801471740409708595),(1018,1094498968695120082),(1032,34760011924705551143452694),(1046,1067478470241165512),(1060,1396214294534086678),(1062,12618090910408166268950),(1065,517962339686219808),(1066,12618090910408166268998),(1067,1094493471136932041),(1068,133603280773274),(1069,963870386016690230),(1115,14315123807345938333762),(1147,1094495120471548102),(1148,125359158403281),(1149,113813011112078),(1150,3383583),(1151,2629919),(1152,11843233051280771596310),(1153,1035951069798907993),(1154,51681073430560),(1155,131956428963929),(1156,34458075451054643992690728),(1157,103366643826839),(1158,1058459725644046478),(1159,1058459725644292241),(1160,28411823012470417455759374),(1161,102816283074587),(1162,3449209),(1163,32039412254177977467748358),(1164,8264979067335235330075),(1165,1094503917638443206),(1166,1026940026482163865),(1167,13355929156955920621615),(1168,3088737),(1169,1562782060006162458),(1170,35062427860561294573109280),(1171,1585320401054597151),(1172,8486484160886587252763),(1173,2892063),(1174,3506270),(1175,2842718),(1176,3468397745861227175958),(1177,423355959239426062),(1178,3383390),(1179,57180913598520),(1180,3088695),(1181,2892087),(1182,29319698112917294823981078),(1183,264949393987766175309473579014),(1184,436900847076114464),(1185,436900846807679008),(1186,247615514018881117783834509318),(1187,103366643802285),(1188,2028448957264014187371642338213922),(1189,63777983365176),(1190,522465939045089312),(1191,131957033410728),(1192,8486326530506415726742),(1193,2213825487468602064910),(1194,1058466873409683663),(1195,100617260548153),(1196,8855477612254001168582),(1197,1094495670428688586),(1198,8338937243093915549792),(1199,8412692695292820635790),(1200,1026937277300465809),(1201,133603012305049),(1202,8523418188582915293334),(1203,8966158066798841749654),(1204,4243161012903638253624),(1205,1035945575932575886),(1206,3547423),(1207,1058448728514674830),(1208,11142297321521979711530),(1209,12986944728737727979552),(1210,1094478076094898346),(1211,423369154989801494),(1212,131951864815675),(1213,63778184683576),(1214,96722109052197495193927712),(1215,123159664853081),(1216,101167351095319),(1217,3440734),(1218,10551947470165694996494),(1219,2629726),(1220,1040440377856114857),(1221,1035948325248549014),(1222,11142315338119512449038),(1223,91280762051611474205589518),(1224,15033565217),(1225,1013423728900579470),(1226,53332421574688),(1227,170427993702438),(1228,2028466291749516060052333485178886),(1229,175925820325936),(1230,29319845736440270149648410),(1231,8634058129426230091926),(1232,8892366596800853450951),(1233,2170450587824091512782729209135118),(1234,2629947),(1235,3578934093467349237791),(1236,1094498968963571890),(1237,1044962122311065775),(1238,28411970586423007132172302),(1239,34760196405659836839591968),(1240,8929233021562488823895),(1241,2028404386888390116774549011906566),(1242,3514721),(1243,2892097),(1244,3481935),(1245,3121473),(1246,517963988148158493),(1247,83569393999902),(1248,3383643),(1249,240188780772735502628699062304),(1250,2028448957264014187374941544284211),(1251,3416379),(1252,2580767),(1253,86322065391674),(1254,522467590057222173),(1255,1040449725382910154),(1256,1026944424327389391),(1257,1094503367748239538),(1258,3383607),(1259,8966144560948835467414),(1260,522465939313590304),(1261,2629943),(1262,1414228693312036890),(1263,3449175),(1264,2810143),(1265,232759326963731764560974307354),(1266,3383639),(1267,11326751249810657181730),(1268,2547999),(1269,423364756406321166),(1270,117659958689849),(1271,1040432131183337622),(1272,1008923976489705526),(1273,2892119),(1274,3416445),(1275,69823878784448976383066262),(1276,133606032556210),(1277,16309330098),(1278,436900846807416861),(1279,120411020517526),(1280,1062978718233223343),(1281,1094504467595583658),(1282,1950152650922614834),(1283,3416411),(1284,2842967),(1285,1094503917571162290),(1286,1085494517078286505),(1287,8486484121853924925523),(1288,51680267993117),(1289,10551929453568162258958),(1290,1040432681274695830),(1291,1053905541636317214),(1292,1089999759597133854),(1293,8634085096041432768608),(1294,1040455772025569454),(1295,8892339564757392293904),(1296,8265123215508995563547),(1297,16309330130),(1298,118761685950614),(1299,1382641371768242182),(1300,102816686727318),(1301,102816686727321),(1302,232749654376493142173167067150),(1303,123159933321309),(1304,129206173802669),(1305,11585037195888474431514),(1306,1053962173465280654),(1307,3383667),(1308,3039553),(1309,12416630957),(1310,1053962723422486682),(1311,209460992081952),(1312,522468138336845856),(1313,522468138068213789),(1314,1630427866859126826),(1315,3039543),(1316,101167352037527),(1317,102816753819802),(1318,522476937382690872),(1319,226503422312480),(1320,2213875032012842336282),(1321,1400645325454360590),(1322,247613398103517356855681695750),(1323,247607957051759260403119505414),(1324,1414162721943052317),(1325,206723823337528),(1326,1693416687716180024),(1327,1693417238075727897),(1328,102816283836477),(1329,11142315338119445266446),(1330,119308287082633),(1331,23879015370781403396653070),(1332,1053944579131490446),(1333,1040450275608510665),(1334,12349530278),(1335,1085492868750647503),(1336,1058470170803519662),(1337,1040450824827379878),(1338,1062978719844098255),(1339,13208332681418425950255),(1340,3121467),(1341,1040455773166624934),(1342,8523413693780991590574),(1343,1058470171944542378),(1344,255045873673483133110347685898),(1345,111829918476942290041921591),(1346,13651108582383788974135),(1347,120410953302203),(1348,12507342870528068485154),(1349,129204025663563),(1350,120960977617083),(1351,1878064824006098994),(1352,423364756406353958),(1353,103915594293390),(1354,96218677321870),(1355,11585073225236054728730),(1356,13355929156954310008879),(1357,788222854663643278),(1358,423371354281492522),(1359,11437499272096421175334),(1360,1058466323049865370),(1361,131951059410991),(1362,102816283836459),(1363,1630397080533745738),(1364,68917073721256414755258518),(1365,1035946125889749142),(1366,972895730905194646),(1367,1013428127551529110),(1368,134702590918808),(1369,1094495120404332698),(1370,3449191),(1371,8412692696942356586638),(1372,12765561280205473407007),(1373,129207717552333),(1374,1026942225639637192),(1375,8412710711340798976150),(1376,120410617782426),(1377,1026944424662982860),(1378,100615380688935),(1379,12416557208),(1380,1630427871154364490),(1381,1026944424931451080),(1382,131957033476273),(1383,1693417237404647449),(1384,7969961829225159319755),(1385,8560329705972183711912),(1386,1914056233065988110),(1387,1085491219147604166),(1388,126456253759655),(1389,1035928531555958934),(1390,16616688732438838669006218255830958086),(1391,8486488679886492393677),(1392,127248408100490533333819430),(1393,1094477526070509718),(1394,1094477526070542490),(1395,133605831188693),(1396,133605831123122),(1397,11437373169657520111647),(1398,111611974123661),(1399,1094498968963555482),(1400,1058466322915647686),(1401,6715263390866586460175),(1402,8707921672962785788108),(1403,10551929440923711389721),(1404,1094498968359362743),(1405,133056142303399),(1406,101167352160406),(1407,8634058125577939419334),(1408,63228227551288),(1409,436900847076180000),(1410,8296213655892576140887563882840074),(1411,481935743771099215),(1412,53332421525578),(1413,14942313113000029519938),(1414,127007620407462),(1415,1099011915513651410),(1416,1053963273782280396),(1417,1085491219280551951),(1418,175925618802717),(1419,8670992143371883397274),(1420,62871485144761566481203340),(1421,129208119345182),(1422,3473502),(1423,423381800648753166),(1424,1026944424662892697),(1425,12765628834200219279389),(1426,1103513866007642316),(1427,134702725243050),(1428,2028456387322359838346025126608906),(1429,86441664356061815668711446),(1430,1040449725517127830),(1431,8966158070098450620623),(1432,8892389116998953074861),(1433,3407966),(1434,51680737886240),(1435,287236849347507371761057022026),(1436,35062427860563494133235744),(1437,1099011914909311159),(1438,1013428126947156118),(1439,175933739204640),(1440,423355959239458838),(1441,1292563883072307222),(1442,3468343687822224572433),(1443,34458075464566542386429992),(1444,1085494518957400233),(1445,117660227125296),(1446,1526756559844098054),(1447,995348850271780896),(1448,126455716888743),(1449,423371354281426970),(1450,3121246),(1451,7708172377343631250118097261527066),(1452,15348127970173423124512),(1453,436900846807285789),(1454,63778922938460),(1455,194071587815516),(1456,6309308941347003523098),(1457,8302025743848535433361),(1458,133605160050871),(1459,103366643851418),(1460,120960977158227),(1461,14497276083),(1462,120960976576539),(1463,226503153811488),(1464,73450729886136926427529384),(1465,21543698518),(1466,7748434238013682426006),(1467,133605092802710),(1468,14056855885013754511392),(1469,118761685926041),(1470,116010826260658),(1471,114363101986891),(1472,73450582312183786861117594),(1473,916177787583101432530488442964),(1474,972895731106103367),(1475,12617969311018801094687),(1476,1026942225639629000),(1477,11806880030826456088624),(1478,133605831114962),(1479,129207382008015),(1480,129207314800733),(1481,1967626492089843368627883596832785),(1482,63777983397948),(1483,238048294404128),(1484,8670987648019868516461),(1485,32947139645564276338409478),(1486,51681073496096),(1487,69293514628531661270652851772896010322),(1488,1080993118353596618),(1489,8966198612941531087050),(1490,118761685827607),(1491,2028466291749552967052931537059846),(1492,247615514129584102423453556770),(1493,269902968788159846498022473772),(1494,269902968788159846498022473789),(1495,259998239548003133278107533346),(1496,118761685926043),(1497,990912329042026706),(1498,120410079993883),(1499,118761685434451),(1500,51681006321696),(1501,1396146124410445865),(1502,103366642786331),(1503,3039579),(1504,208914994790459),(1505,34458075595187426402336840),(1506,1085496717980950733),(1507,1630361895557636173),(1508,8966176092744169717970),(1509,133605361270971),(1510,1094504467595583690),(1511,1094495670428696791),(1512,175928370495513),(1513,117654254436385),(1514,120960977617053),(1515,118761685827735),(1516,14497276102),(1517,101167351947414),(1518,1783485382936592428),(1519,35062427860563494133268512),(1520,1085494518957662409),(1521,1058460275534569670),(1522,1089999768255258822),(1523,8966203116541158547657),(1524,436900847075950617),(1525,972895730301067417),(1526,4206317070399367184467),(1527,16617195862012337906097615701350277143),(1528,8966176069101918019757),(1529,133605160050838),(1530,1711418441908846649),(1531,127008090284233),(1532,118761684885527),(1533,1094477526137757862),(1534,972878685320454280),(1535,16617317571325240029249762260622311458),(1536,7896048737845357756440),(1537,1026942225773822109),(1538,1085496717980852429),(1539,14765744330),(1540,175925820325920),(1541,175925820260384),(1542,14462706747891402465286),(1543,522480785271013458),(1544,102816619479190),(1545,65288783422205408773849233),(1546,133605831172274),(1547,125908511481958),(1548,3652689537967054733318),(1549,1094478076094898330),(1550,72846340713725073318977568),(1551,2129908053351400781242214140706850),(1552,1080993118353580239),(1553,70730683825120790760251596),(1554,1044962122311327951),(1555,8486479672687237652682),(1556,1058466323519676623),(1557,120960977592525),(1558,1044962121573064870),(1559,963828601018040368),(1560,8634098642579275219111),(1562,67962582286409492337299852447543697422),(1563,8412701696994047139994),(1564,6937391252185562137352696987500616),(1565,127008090284239),(1566,123159866687693),(1567,1026938926232305817),(1568,1085495067505197165),(1569,1441184319505956881),(1570,819708464603004982),(1571,100066027610166),(1572,1058448728716075162),(1573,53332421115929),(1574,1094503917571096746),(1576,8929233021562488848416),(1577,123615100291544634567647238),(1578,21475270688),(1579,14315123789751940145186),(1580,122407096840658888262115334),(1581,1026944424931295389),(1582,14905419600110645796898),(1583,102816485294234),(1584,819754099772031030),(1585,203417369460818),(1586,208914927550523),(1587,1058449279075868826),(1588,1094503917571219669),(1589,1035927981598785678),(1590,124807925784691),(1591,94902890714777104454901799),(1592,1044962122311000233),(1593,517962339619110944),(1594,27506309415048039130251290),(1595,8670987648019868508330),(1596,8670987648019868377263),(1597,128108541165735),(1598,133605831172283),(1599,1040428282691272873),(1600,66498447071048940483936400),(1601,10551947455322220896270),(1602,8523422699330979070151),(1603,203421664567378),(1604,128658095923411),(1605,175934544412704),(1606,118210788769881),(1607,8486511180284925698087),(1608,16376553623),(1609,126458401571015),(1610,1085497266527871025),(1611,10469482526),(1612,16443408553),(1613,1103430291244384288),(1614,13651113095330943262770),(1615,129207784546474),(1616,79170139185167),(1617,113259361722383),(1618,100949106390486919353589774),(1619,423364206314962958),(1620,3468343696068628963350),(1621,28723388447),(1622,123155772080189),(1623,131953878859803),(1624,12986944728738331623453),(1625,1085496717980573866),(1626,1441237646423883806),(1627,51681006338090),(1628,19949416053143706691256326),(1629,98967590600734),(1630,133605830893746),(1631,120410080772283),(1632,1040455773099507878),(1633,1094503917571063974),(1634,102816753819818),(1635,134156727582907),(1636,101716571013289),(1637,837765749569536142),(1638,842269349196808334),(1639,1080977166776803345),(1640,702645111263797276),(1641,981868288160776281),(1642,282281160255261575416230772770),(1643,100949253964441708053258310),(1644,1094501167718318230),(1645,12323321309246175920142),(1646,119857237205085),(1647,133054732345422),(1648,7600878270131204579382),(1649,8486321992267675230262),(1650,1058470170803527855),(1651,121510666248348),(1652,1026944424327389329),(1653,103366643630231),(1654,1085496717980590253),(1656,1053944579802652841),(1657,65289410570967669760229521),(1658,96768768688143),(1659,981843547941068830),(1660,104576031423286146071388186),(1661,990912328639144093),(1662,1035946675981107400),(1663,119853277749278),(1664,1094503917571219657),(1665,1008921775722152029),(1666,2711851),(1667,65288783476248604570755208),(1668,7600878243190485016591),(1669,133605830852786),(1670,120406858768467),(1671,73450914556265487358607560),(1672,13208386729564038815782),(1673,96768767614991),(1674,119860794867915),(1675,851281496925184150),(1676,133605830836379),(1677,4219253764885110406635521900691482),(1678,1080990919329906854),(1679,8707921672960638042284),(1681,1062225701984066208323351543830),(1682,133055269216342),(1683,13355924648408021327914),(1684,129205234262191),(1685,1058442681200779430),(1686,130307833028780),(1687,968375087236792473),(1688,1094498966815842487),(1689,73450877460089516103991465),(1690,13651113095330339184727),(1691,8412728729038313152669),(1692,1089970077414260853),(1693,124806650757288),(1694,8412557571359201657000),(1695,16242311285),(1696,1099011914909573335),(1697,123615100178952994481725446),(1698,990912328102273181),(1699,1089995916675719335),(1700,1085463728873414798),(1701,8412710711340798935190),(1702,102816283967639),(1703,1080993118353236138),(1704,120410617364555),(1705,118209849516210),(1706,1040432681274720431),(1707,69823878640316744065187990),(1708,63228227584060),(1709,73448811005867911578877978),(1710,927798153926205470),(1711,11437499272096421175318),(1712,8375664084311025746090),(1713,1974367),(1714,66801232180508277658476742),(1715,9003105611335123484846),(1716,828762948495548566),(1717,927840490828922958),(1718,8486430115490425069607),(1719,981870484633411611),(1720,8265123242997524987979),(1721,963870386016215063),(1722,8264979098121628237856),(1723,6862891406993494630427),(1724,69518842685763405895426071),(1725,1008905284121591904),(1726,1035926881885814886),(1727,1094495120404390089),(1728,411077715929231053555777641852316439298054),(1729,8264983619319548870680),(1730,8966176086144348250290),(1732,8892393620597305114769),(1733,1441184869798633497),(1734,129207784317098),(1735,134156727550135),(1736,8265069139324829949967),(1737,4543799557155107736773363735101585),(1738,1621353597059670056),(1739,28411823007966817828388881),(1740,114910240563337),(1741,747786514375139103323181146126),(1742,1080965627274182828),(1743,126454038577185),(1744,1099011913835569335),(1745,232760536037143348928926007322),(1747,132505513148449),(1753,1058463571920994365),(1755,1711431634102132781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563224,get4 s2563224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ce32084cb0b65 0x29260cb8a491429 0x2f4c19c82c113da 0x213c45e86591166) (w 0x5fc5b983131172 0x22f46d38c54989f 0x20dc45a8c4f18ae 0x30bc0bf856d0d56)) (q (w 0x65c4f64c4f96e6 0x78c6d9822d0672 0x2f4c62a8c57109e 0x21f445e86591166) (w 0x20dc45a8b73189e 0x15b435588bb1172 0x30be617823502fe 0x15a40cb82730df1))) (q (q (w 0x335237cc17f1172 0xce2627c6230c5e 0x213c5e986f913da 0x18bc2b786ab18ae) (w 0x20dc45a8d250c46 0x35544f646f982fe 0x33565e983390582 0x249c677c3890c7d)) (q (w 0x3174585881b0996 0x20dc45a889104b2 0x1d5c13c866c9a43 0x348445f856f1a16) (w 0x94c66a884f0472 0x24d465b87450f0a 0x194432985c503ee 0x22e42b48837116a)))) (q (q (q (w 0x1be46b18c2f02fe 0x22f432c88b30b1e 0x2d545b9887d0626 0x27b22c7c8bd1ac6) (w 0xce43f182c11456 0x19644598bd317a2 0x1be62c78b73117a 0x87410f800b031d)) (q (w 0x27b416b8c00843b 0x19644598b8b0582 0x2d565b9858f117a 0x2d9a5b9c5b718e1) (w 0x2dcc3548c0181e6 0x22e42b486ad03ba 0x1d946194c2f82fe 0x313c33687851296))) (q (q (w 0x30bc4278239126a 0x22f432c8d631166 0xc7c3ff8b55065e 0x1be4185831d0642) (w 0x5fc41b88b50b1e 0x636007818c82ff 0x163e33286af0439 0x97237cc07f1891)) (q (w 0x1194546484f93ce 0x2d5601a8b7e93cf 0xc8418180f30ffd 0x1db42e64b7f8616) (w 0xb5418f884e985f 0x2e2c19d8c550c1e 0x2ccc59a86ed0ef6 0x5fc41b88b5126a))))) (q (q (q (q (w 0x9c45bf484f9ac6 0x2cd437688670676 0x2d2c5e98d63126a 0x219e45e86591166) (w 0x2d2c5e982e5109d 0x349445f86591166 0x1f8a427c8bd10ce 0x2f4416089ed12c6)) (q (w 0x358c49a86ed0672 0x22cc5e9887d0626 0x2a223f1c8bd0cb2 0x19445c181a903ee) (w 0x143428b8c550672 0x356437687950ef6 0x22fc69289351666 0x20dc45a8bd30fc6))) (q (q (w 0x19644598d6302fe 0x22f443e8313109e 0x1e545fa8b028fc7 0x19b42e18867926a) (w 0x1d1462a833912e6 0x9d45bf4a89926a 0x24d44338a4e9697 0x24d43768a8890cf)) (q (w 0x27b41208cfa949f 0xce445887ff0582 0x1bb4283850d0a3e 0x2f4c6b1893510ce) (w 0x22f432c88b30fc6 0x9045a587e28483 0x192452d8c1c8483 0x219e6b189350f0a)))) (q (q (q (w 0x110c4588cfb0ffd 0x3564283850d0a3e 0x1f8c6b1817f181e 0x22fc69286591166) (w 0x5aa0bfc8bd0482 0x2d745858641035a 0x24d443384cb0f0a 0xc7418f832f1296)) (q (w 0x2f4c1208d2502fe 0x22d4448884f046a 0x19644598d63106e 0x3314171417f917a) (w 0x39432e42419992 0x1a963528bdc8fc7 0x2e72427c5ad0b49 0x266a4f6c5410282))) (q (q (w 0xeec2ef4a89846a 0x141c5204b4b8bde 0x17bc1de85de96ff 0x2e2e00a835a8bdf) (w 0x2d5a5eec41b1281 0x8c25abc9f5140e 0x2c2c0b54c1d806a 0x3356054865c9867)) (q (w 0x2952690c01518b5 0x7423e8009070e 0x156c2ae865307ae 0x40c0808127024a) (w 0x1a4c33989b50f2a 0x147c17886e70dbe 0x762a0831901be 0x8b2080c2c113d9)))))) (q (q (q (q (q (w 0x1b821ebc1c702f6 0xc4c080454184b6 0x1b7e48a8a5a8203 0x2b72373c7e30cc9) (w 0x7240e7818302fa 0x73e26585588393 0x15b252dc1d11539 0x189c3074a9d8d56)) (q (w 0x361e3aa816b0ada 0x369602480430cd1 0x2d5a6d3cd731035 0xae26d4c50d01d2) (w 0x2c2c62e4cbd997a 0x3a44ee8da89b57 0x36a61d68ab893bb 0x177a6d6c1df0bbd))) (q (q (w 0x10fa6d7c1fd0412 0x744177443f8876 0x2d1e5a382ee9b63 0xaea6d9c02d00e1) (w 0x2d1c19c4db582f6 0x2ccc3b485d29b73 0xa4415b4dbb8ad6 0x13c4c242b7851a)) (q (w 0x36fe6d28c5c9b7b 0x341a5aacb550b9d 0xe7c0684dc185b2 0x370e311880c873f) (w 0x9826e2c2c90fed 0x192c3214dc7944e 0x1bb46e4c7850672 0x373662c816a9b97)))) (q (q (q (w 0xc226e7c4bd1329 0x3c23c9c3030f26 0x31726e8c6630d1a 0xd0c2504dd38cd2) (w 0x8c400b4dd5867e 0x8d401a817b0432 0x371e0b28dc69baf 0x1c9a6ecc23f0679)) (q (w 0x194a5a1c0ad1686 0xc843fe4ddb8a1a 0x377e00980d49bbb 0x37426f0c2c30cc9) (w 0xc226f1c0450096 0x13ee0f1830509f6 0x14f26f2c28518b9 0x14f61af84bb0832))) (q (q (w 0x1f3a6f3c0250445 0x1bb41704ccf999e 0x14345ca42e1926a 0x37a6121822e972b) (w 0x1f6a684cd091025 0x37426f5c2c905ae 0x29c3ea4ded9072 0x32ca6f7c4931ae6)) (q (w 0x13c0944cb383c2 0x8c26f9c0a51be3 0x13c26fac2470322 0x27aa6fbc72b092e) (w 0x1c1c1b549eb830a 0x93412781789bf3 0x24b46fb8b409bf7 0x288c4744df79606))))) (q (q (q (q (w 0x37fe47481789bfb 0x10611d804112a5 0x2e724a9c2c90f71 0x14343e14e018592) (w 0x3816190880a9c07 0x381e40580e11195 0x1c0a704c41b08e1 0x12ba28cc51d0a32)) (q (w 0x2c1c44c451d99b6 0x265a66dc3431126 0x204a360c2230d82 0xb543e04e019c02) (w 0x38361908d589c17 0x32926fbc0e91bed 0x2a0a202c185080a 0x1b82371ca970dc6))) (q (q (w 0x6545364e0f84a6 0x384e1c081a49c23 0x2d4c33982171309 0x3a4189892d1772) (w 0x160c2bf863e9c2b 0x351e6a38a6c9c2f 0x38660bd82c10579 0xcf2175c2eb043d)) (q (w 0x21a270cc2211c32 0x2eb270dc8b1015a 0x2eb6327865307aa 0x36ca70ec9db15d5) (w 0xf2c2794db3849a 0x142c5998941140e 0x38863e085c29c3f 0x842147c28f02f1)))) (q (q (q (w 0x3a44304e238616 0x389e01781129c4b 0x38a6294809d0225 0x2ca609c2db1825) (w 0x58411140b38d02 0x99c697468182c6 0x1abc0c74e2b85b2 0x294c1574e2d98ae)) (q (w 0x7842f8821094a7 0x1a340764211805a 0x54c3d840ed8cc6 0x10640e7468d8296) (w 0xb2425e8644839f 0x38c61b1859c9c5f 0x32ea719c0210cd1 0x219271ac3250646))) (q (q (w 0xb246304e378592 0x20e4449894898c3 0x226c4a44e399186 0x1c271dc84311c6) (w 0x66a71ec235006a 0x82c0894e3f836a 0x31bc54f4e41864e 0x111c52a4c6f84b6)) (q (w 0x39c1d984f49c87 0x39160fe81788767 0x252a723c1851a21 0x37c5194e49897a) (w 0x222c0e888f09467 0x21ec02788149c97 0x393e391844e9c9b 0xae2098c1311005))))))) (q (q (q (q (q (q (w 0x2b44244e51816a 0x394e0a887ee9093 0x39560a081510fa9 0x395e09d81350fa5) (w 0x395c3ea81450fe5 0x395e4728178828b 0x1f8272cc36311d9 0x23140bc4e5b899e)) (q (w 0x397e26787dc9cbb 0x156a730c51f0ff9 0x1f52731c54f120e 0x1eba0a7c13f029e) (w 0x53e0a787b30276 0x33e2732cd250ca5 0x29c2733c1270e6e 0x16842594e69877e))) (q (q (w 0x39b63db84b09cd7 0x1f42737c35709cd 0x23d2738c8af0836 0x305c7364e739602) (w 0x1edc07f4e6d86ea 0x3fe2c68375182e 0x168a736c58d1cd9 0xdd42584e758b0e)) (q (w 0x393407488a09cef 0x39e60948125009e 0x12b4259839509cd 0x1fe4070887e9cf7) (w 0x2bf605a8afc9cfb 0x2e4697807b01a5 0x66e0cd8a6c9cff 0x23d44788d3f1939)))) (q (q (q (w 0x2cac3d18800993b 0x1fbc25f88bc9d03 0x19ee1ef867a897f 0x30021cbc587072d) (w 0xa7c6f74e838646 0x32962a48ca49bdf 0xeca66bc54519ad 0x20448543b38a8e)) (q (w 0x2e061318b809217 0x36124b9c53f12e5 0x9341084d8584ea 0x345e1488d168423) (w 0x313a5d5c5811755 0x9d46b34c4f82ce 0x1a962c086a49acf 0x37ca0e4c1650391))) (q (q (w 0x152c4f14df38a92 0x37b64498dec93c7 0x726cbc13d1b2d 0x59456e401d826a) (w 0x32a62a68ca895bb 0x2c7a699c16f1a65 0x152c61a4b1f8a8a 0x277629d89dc986b)) (q (w 0x8420e7c53f039d 0x151467c4211864a 0x15162c18c4e8a7f 0x164a29dc53b1729) (w 0x152435945938296 0x1ace20d83fe8a93 0x2b3a5cacc9d11d9 0x2b3e3f788bd1a7e))))) (q (q (q (q (w 0x79a101c20302f1 0x1dec5cf4c4f83fa 0x9643c14b9f940e 0x183c2f385e9088e) (w 0x188c2b5891f181e 0x260c3be8b1d0eda 0x32766ae8824923f 0x202a67cc0a51655)) (q (w 0x231a6aec829025e 0x3a1624f884d06c6 0x2202743cdd51121 0x1f6243ec87d097a) (w 0x33e440547d98006 0x370a67cc7ef1052 0x3a2632a86510a3e 0x1a343e28131103d))) (q (q (w 0x22f467c888a8263 0x22045ad87f88d1b 0x35766ae87ee99f3 0x2e92097c12f1005) (w 0x3fc7364ba586ba 0x29ae535835a81ff 0x23ca745c4b5176d 0x28ce406888d1466)) (q (w 0x3a3635484bd1af5 0x3a3e45e84bd11ad 0xd743098ac50b39 0x2b1625684b10886) (w 0x5e2748c26f1aa5 0x9cc6a94e9383ba 0x3a5e05d89fe9d2b 0x3a662a78a2f1605)))) (q (q (q (w 0x3a6e2ba8b811a15 0x2546138895115c5 0x3a7613780bb15b5 0x2d45158ad91821) (w 0x3a7e0a0882895b3 0x2c2c3e08c5d1209 0x376a750cb030b86 0x22325bcc50d16f2)) (q (w 0xafa751c3390626 0x153c32d4ea58112 0x377e16d8dde9d4f 0x27b2754c26f0605) (w 0x1e442804eab8616 0x24c0aa80ce9d5b 0x12f4256817e9d5f 0x1e8c6694eb1896a))) (q (q (w 0x27c05c87d51cbe 0x3ad605d8c109d67 0x78c75bc26f0611 0x52c0a087f29d73) (w 0x3af60a088189d77 0x33a75fc1411049 0x3aea532c0d314ca 0x540374ec181e6)) (q (w 0x5ac0048e329d87 0x30561398c149c67 0x64414980cb05c5 0x3a545b282bf0116) (w 0xa4e05d827308c6 0x3b160b281670c25 0x2d7430783d51389 0x1df47328d25063a)))))) (q (q (q (q (q (w 0x224449a87951306 0x5fa732c8bf116a 0x3b264ca8ec7897a 0x27b4765c63b0a75) (w 0x28bc7064ecd932a 0x39944a04e0d9002 0x22fc45d850d0ad6 0x12f426284cb1172)) (q (w 0xb9414f8e65932a 0x2502768ce9d1d9f 0x3494769c50d175a 0x13142658891116a) (w 0x24d43ca8995097a 0x3b4674e8ed10b82 0x3b3e7688eb91d9d 0x261c19c830b1d51))) (q (q (w 0x261e7678e910582 0x9c418481e31d35 0x188425e8b789d37 0x254474e8c9102fe) (w 0x9c4181830b1d36 0x16bc7504987930e 0x2c0462a863f05aa 0x1bb44c189150c46)) (q (w 0x22c425e8ecf926a 0x230c44988511d3a 0x261c46688c71072 0x183c2d789c49da3) (w 0x188c62a85170c7e 0xb9414f8b03178e 0x24542b588c31126 0x24d437689830efa)))) (q (q (q (w 0x27164638b330ed2 0x334c45880b51589 0x1df44e284b5097a 0x23242b58983156a) (w 0x231c4668ed11d72 0xb5c4f649c5930e 0x2b6418587e5103a 0x261c4e28e9b10b2)) (q (w 0x271616a8dd8930f 0x58c0b287a51061 0x2414705833c958b 0xeac381870118ba) (w 0x24d43768c551612 0x206458388268757 0x18ec62e833c9bb3 0x25041e58bad0e02))) (q (q (w 0x1bb42868c551612 0x132c26289350f2a 0x3acc3c88eb09c17 0x373c0bf892d0ce6) (w 0x3ace4c38995099e 0x1d3412285f10c0d 0x268439c82d91112 0x2214443888d1cbe)) (q (w 0x1e54769474d86ba 0x1bb460449a1926a 0x1bac3a682c1126a 0x3a946a9817b0322) (w 0x3ac425884570112 0x3b2405d8995096a 0x1d367538eb3130e 0x3acc3a682931d91))))) (q (q (q (q (w 0x19440fb87828527 0xc4c5dc8c550c7e 0x1e1437685170c46 0x2c0c1e989350f2a) (w 0x20e4449874d9286 0x397e466887f118e 0x3ace12481910459 0x38e2764c2d90571)) (q (w 0x1314265851b05aa 0x356419c865103ee 0xc4c5dc874d18aa 0x1bb441c88930c46) (w 0x233446389350f2a 0x261c149887f0e9b 0x3a843858e129da3 0x145c62a823918ba))) (q (q (w 0x12f44a18b031772 0x24b439889350dda 0x3a861c0859a9c27 0x2f4416089630fc9) (w 0xc4c49a86ed0672 0x261c1498ed110fe 0x22744228a4e8527 0x31024c3c62319be)) (q (w 0x18fc3288a4f8b5a 0x173c1378aa49883 0x3104311864711e6 0x1e143ca8769046a) (w 0x24d45998905082a 0x140c1d38b031286 0xa4c754830b1d4e 0x141c7564aa5969e)))) (q (q (q (w 0x261a5a7c62317be 0x8e42818c41077e 0x1e143ca8235046e 0x24d44828507082a) (w 0x2d3c4738b031286 0x3ae4754830b002e 0x261e1498ea7154a 0xc2c3298dab1209)) (q (w 0x224445a8d2518aa 0x132c25e8ea9106e 0x3a7449a87950dda 0x303a41bc987002e) (w 0x35642b5850716d2 0x22e445f8d251176 0xa4c754830b1d2e 0x22e64c384bd096a))) (q (q (w 0x20de45c8eb9106d 0x22e632f81651d9d 0x221c6058c551b55 0x21147094987907e) (w 0xe044c388b9111a 0x2c0c0bf849b067e 0x24b439886ed1286 0x1e1470b89830efa)) (q (w 0x14042218461126a 0x5c2748b030a0e 0x5fa45cc293106e 0x261e25a84bd1d2e) (w 0x241245cc2931172 0x170c3e0866d1b6e 0x110c6078167068a 0x18fc70b85010712)))))))) (q (q (q (q (q (q (q (w 0x1e5428382d105aa 0x2c0c4a18b010f0a 0x2c2a552c623126a 0x8b40b5817b1d42) (w 0xe9c2e781c7039a 0x140c16a86470c72 0x105462a83391882 0x1e5455a87690a0e)) (q (w 0x250c11a86ed0f0a 0x24d44c18b331606 0x211447983131772 0x223447788e7113a) (w 0x2e2c7574b4f954a 0xefc738808308b6 0x140428187f10582 0x141c4068bd10672))) (q (q (w 0x2c0c4a18b5b0dda 0x223418988e9126a 0x2d3c2bb8bc5154a 0x2d3e0448b7c954b) (w 0xa4c41b8aa51171 0x20de14989871d4e 0xa4c41b84650a01 0xa4c4c38b02906f)) (q (w 0x1032149c8370a0e 0x3cc74c483794de 0x23344e58e0c9173 0x2a96172854f1cca) (w 0x2a925b4c8b90525 0x12d4149829f1762 0x2a96149808716d2 0x2a9655289951cbd)))) (q (q (q (w 0x2da603f80871d61 0x3102552c293154a 0x6a40f689090c46 0x2d4c19c827b046a) (w 0x385c18986e1120a 0x1bb43c28795082a 0x153c49a8cf91286 0x3e406d829f01ea)) (q (w 0xa4c7538aa5130e 0x12cc205822e954b 0x1fc0438d8d0bc6 0x2df674e81e318f2) (w 0x349444888b51341 0x12f426284cb1162 0x2a942e08b7d1172 0xa4c07c82930aee))) (q (q (w 0x26543a689ca9163 0x1d3614988b101f6 0x1d3245cc1ed1211 0x3a223a6c29316d2) (w 0x7b413d82d50d4a 0x2d4c48286e10672 0x1bb43ca83d30626 0x24d4581894319f2)) (q (w 0x3d42e0854f158a 0x22c43a6898701b6 0x34623a6c293154a 0x255c4a548b1810a) (w 0x1874310807f1d62 0x1d341498085010e 0x1d3620a86068527 0x303a4abc4bd17a5))))) (q (q (q (q (w 0x286422589878c46 0x50440e88251056 0x5e24d0c29317a6 0x119c1ac847f1826) (w 0x9bc754808b0646 0xd6604980b50422 0x205431183130a75 0x2a960a0881d1056)) (q (w 0x4b475389a106b2 0x3aec2a789911caa 0x3a7455243598526 0x2a921acc29306b2) (w 0xd6614983591d82 0x13d24d0cad91ca9 0x103400183a701d6 0x2c440c8683086a))) (q (q (w 0x50440e880f102a 0xcfc1ae836906c6 0x5fc25e849b093a 0x24c045844308c6) (w 0x277c5038273016a 0x2f44d089831666 0x39544c88ebb1d7e 0xa4c753854f053e)) (q (w 0x38fc06740eb86b2 0x1fc03c878b0576 0x4b40758e55010a 0x7ac68f40eb8526) (w 0x145c28d85e51756 0x247c6ac8651104e 0x188c31f83130b5e 0x1e543c2880f102e)))) (q (q (q (w 0x12f440a8017126a 0x2aac1dc84fe8577 0x118474b891d0a0e 0xaec189817f1ab2) (w 0x504411882b102a 0x39542bb80b51342 0xaee14980eb1d7e 0x119413980b516e9)) (q (w 0x3ac75d8e550576 0x3ac75d80f50526 0x15ac69340eb8526 0xd6657385308577) (w 0x5044158a19130d 0x3ae4137808b0886 0x395404980b51d7e 0x3ac55283699d76))) (q (q (w 0x16f430346838526 0x44c298835307ca 0x364c193802d041a 0xae422e819105b2) (w 0x3a6c139808b057e 0x92c05a80930d06 0x153c72a89911d76 0x3a9c0758293025a)) (q (w 0x1e9c1e587828d07 0x281c317862d0ab2 0x2ccc4a589370e8a 0x35223c5c50d126a) (w 0x7ac3c5491f80a6 0x207440b880f1976 0x64416082d90282 0x21c75882bf0572)))))) (q (q (q (q (q (w 0x395475f808500fe 0x3ac149868301b6 0x1e2e0a088228d07 0xa4c0758e9b06d1) (w 0x14c21a841086d3 0x19440f88c1e930f 0x32dc16884471ab2 0x392431f86110626)) (q (w 0x1e1440788170c46 0x260c3be89350f2a 0x310421a8aaa8c23 0x188c308831302fe) (w 0x2d4125808b04a6 0x24d43ca87850126 0x3aec0a088151056 0x3ac72a854f1322))) (q (q (w 0xa4c75f83691d4e 0xd8c4c3881886d3 0x11840bf849b06ba 0x260c4ef83690886) (w 0x153c4c88ebf0282 0xa4c3418ea701d6 0x12d474b895686d3 0xda6149868306d2)) (q (w 0xda423282730115 0x3aec72a80b50126 0x3aec07a82930d06 0x2772149c2930d06) (w 0x275a1b4c9c70626 0x12d425646118176 0x255e1df87588d07 0x5fc2a58d631051)))) (q (q (q (w 0x5fc2a58828930f 0x268613889888a97 0x27760a488e51585 0x1536414854d1159) (w 0x3a4a50cc1390fc1 0x2a9611882330372 0x232a562c3210ff1 0x10322a3c8290a8e)) (q (w 0x11545544ad98946 0x1d6a554c42513a2 0x2b4427e4b6989a6 0x2df6472835a95a3) (w 0x262a5c5c3e1180d 0x39d43db498b8176 0x2dde05d8b768f6f 0x15325e9c4611519))) (q (q (w 0x358c2a3454d9ac6 0x28fe51f86508a8f 0x239460fc3b91585 0x2b6427e4c418292) (w 0x2b662a68d631882 0x261c56c84611765 0x114c47289d095b3 0x109421889dd15a2)) (q (w 0x10960a4854d15b2 0x52456c84310a95 0x10962a384250a9a 0x369a2a5c3bb1585) (w 0xdbc5be49dd9bde 0x149432c85611aca 0x10942a681490a46 0x5242b184248a4b))))) (q (q (q (q (w 0x308a0a4c9870a4a 0x151a212c9cf07be 0x17fc5d041498292 0x265a292cae7171a) (w 0x151e43a88ed030a 0x153619086231481 0x1cc4c3c2070065 0x151c42e4ad180de)) (q (w 0x2b663108a4090bb 0x24d25bec3c50825 0x13c44654bb38292 0x3802620c149140e) (w 0x4cc3d84cf98292 0x376440e47b1827a 0x52407484f09a33 0x358e1898be89a4b))) (q (q (w 0x1f525eecbdd0f85 0x358e0a4881f1ac6 0x53c3f38137103d 0x53e02789ea826f) (w 0x228a6b2c31319f1 0x50446a4d8d9d7a 0x27c5db8c409b4f 0x36ae0a0881c9883)) (q (w 0x2ee26dbcda7104d 0x5244974bb98292 0x20026ecc53f125f 0x1f4a6f7c81d0266) (w 0x5245814e018272 0x232c6d488289c1b 0x5247078d5a9b53 0xfac57385369c1f)))) (q (q (q (w 0x2402709c6fd0ae6 0x24060a48d8b0146 0x14c271fc3131c1d 0x38fa724c35306aa) (w 0x3a47074e5f81d2 0x27b44fa8bf49c1f 0x2fd60a48b331606 0x329e0a48185194d)) (q (w 0x39960e785e71785 0xd62738cdab1181 0xd6637e857307d6 0x2c2237ec50717b9) (w 0x35941d680b9176e 0x207c40c88271ac6 0x19525dbc3131c1e 0x27d44da862d1cca))) (q (q (w 0x2ccc4968d190a76 0x52441388210c12 0xc4c249881f17bb 0x383c2838bb71b1a) (w 0x34925dbc5070626 0x266a491c0e91246 0xd9c0fb85970c72 0x19540e789451756)) (q (w 0x27d44da8ab50c5a 0x260c29d8b090dea 0x209432b8b33125a 0x208440b880f1032) (w 0x5241898923103e 0x177c2b481c71247 0xf241f583df0bb6 0xad422184810a62))))))) (q (q (q (q (q (q (w 0x141c5db85c106b2 0x2fd25dbc6591c92 0x230440e8dab0626 0x19642838bb71ac7) (w 0x29aa732c829176f 0x9e431a4a239446 0x141c72f8e6494d7 0xab25dbcbb71196)) (q (w 0x2062732c2cb0302 0x5244a04e5f9cbe 0x3a262b08bb69ceb 0x2f72700c1331c01) (w 0x376a5eec81f0626 0x36345fa4e998f2a 0x3a6e18988a31032 0x2f7671f80e917b9))) (q (q (w 0xd642838e9b0926 0x3a242838d631d12 0x38fe72f88a09ac7 0x397e4608dab1605) (w 0x12d42498e3f17ba 0xda45ac4bdd8292 0x141c45188191b1a 0x383c40f43698292)) (q (w 0x73c5e1892296b3 0x14ec4da85830c5a 0x5243048b59125a 0x15a40e384930626) (w 0xda42e085db0bbe 0xfac1e484b50a0e 0x141c5ee8e5f07be 0x2edc2428531096a)))) (q (q (q (w 0xda60a48d631d12 0x1efa491cda911e1 0x2b4a5acc819027a 0x2ede2c281710b0e) (w 0x3aec4018133103d 0x358e125823097bb 0x36a604980b701a1 0x2872707c2d10cc9)) (q (w 0x241271fc57306e6 0x196429949058292 0x3a260a48b9c9cbf 0x2e760a48deb1739) (w 0x38043ea81430fe5 0x1ff458388088287 0x2ccc50384f101c2 0x380622181491a32))) (q (q (w 0x397c5b28e051739 0x3a6e0a185330ac2 0x2d02700ce010569 0x381c0a48b331882) (w 0x31062838e0519f2 0xafc25885a11979 0x136462082710172 0x13646738e010a66)) (q (w 0x397c1b4888b1d36 0x20a2620c5070a66 0x3104700c80b0266 0x118c15a4c419cbe) (w 0x31046738e131d37 0x2922299c5330ac2 0x397c4654c418582 0x196446545338a66))))) (q (q (q (q (w 0x20a470389a29c27 0x329a4d1c14911e2 0x9ac7494e5f809e 0x2e4e20d8b9284d7) (w 0x3a4e0a48941103d 0x3b2361c1490d85 0xffc29f801f0076 0x15743a287151382)) (q (w 0xee0a483ad0836 0x2f0a076c1491725 0x2c1c26284cb082e 0x2e4e0a489951282) (w 0x220c30485070926 0x222432c88811d43 0x3af60a088149d5b 0x196443d88811d5a))) (q (q (w 0x27c28e4ead86d2 0x2c745a284431372 0x1f141d6803f160e 0x52445188d5103e) (w 0x132c20e89488a3b 0xc7418f823f098a 0x2fd459a89951282 0x20d440c88650f7e)) (q (w 0x3b3e0a488a5111e 0x205c407803b0f65 0x1f1c5c9403b904e 0x3b3c01d8e090f9a) (w 0x18bc6e6853e8077 0x8f411f8a070152 0x2ccc5a284b51296 0x21ac34f851d166a)))) (q (q (q (w 0x228c46a881f0f8a 0xec46788951076 0xc0a01dc1490926 0xea135c30504d6) (w 0x196407e86090a0e 0xafa01dc3690a66 0x9c40cb851d8176 0x2f0a01dcead0076)) (q (w 0x208468c87cd898a 0xbdc231861c968b 0x2fd46bd4b9398fe 0x141c38f8b931c6a) (w 0x216419283230616 0xec6e6c24b01e6 0xee2998ead0cb2 0x2e4c0bc878b1af5))) (q (q (w 0x216419183250e3e 0xec4c8824b01e6 0xee29986591d5a 0x52445086fd1181) (w 0x21fc4608dab1b9a 0x14cc1b486590076 0x1bf60a48e668077 0x220443d8ea11111)) (q (w 0x1e625c9c3690cb2 0xa146e94dcd84ea 0x27d437680a901ce 0x2ccc49a8ca90dfa) (w 0x207c435804f166a 0x225441d88a311aa 0x315a6e9c149119e 0x132c18e83ab1c9e)))))) (q (q (q (q (q (w 0x2c0c4f68b35098a 0x22ac40c8e3710ca 0x124c452888f106a 0x52400b8dd30c12) (w 0x10645a28b028757 0x2d160a48e93082e 0x2c1c20184431709 0x382a5c2c149075a)) (q (w 0x2e1442088df0f9a 0xe1c20b89b9013e 0x2c746548cdb096a 0x18242498b031282) (w 0x79a5c2c149009e 0x2e145a24cdb805a 0x374c30484930756 0x141c01d8659002e))) (q (q (w 0x3cc60d43ab8292 0xc940f38308968b 0x2e161388b450212 0x2e4c01d85330756) (w 0x1bb41428e388757 0x1314265841713ea 0x2ccc49a8239046e 0x21a459a8b031282)) (q (w 0x2fd440e4b938292 0x21fc5c98b450616 0x228432c88c110a2 0x14cc1b485070756) (w 0x3af444043ab8076 0x371c2428a6a9727 0x94c0c184a90c3a 0x100c4bb82ad06ba)))) (q (q (q (w 0x207c027811d01ce 0x19bc4dc84430a7e 0x260c58e8b07140e 0x21ac34f83ad1666) (w 0x141c44a88a311aa 0x52400b86590c12 0x29ae5bd8e548953 0x24744a583c90aa5)) (q (w 0x110c0e78a6b096a 0xb2449a8b070e8a 0x50441388211026 0x12a40a48e550926) (w 0x36343048507176e 0xec1d583690cb2 0x19641d58b93170a 0x39c41b485330076))) (q (q (w 0x2e3201dc3ab0cb2 0xec2ba8ae708c6 0x21ac0a7881e8077 0x23c20a7c14911a6) (w 0x110c28388ad160e 0x14b42b08a230757 0x3cc42c44a98a5e 0xec254865a8a5b)) (q (w 0x12a601d88cb0a66 0x2e32076c13f01d9 0x12a42ba8ae70756 0xee01d88cb0076) (w 0xcf42b881a10b31 0x1c0c31d86ab0f82 0x13143c18bad116e 0x2c0c62a8417063e))))) (q (q (q (q (w 0x2ad44a0897317ea 0x5044fa89b50dda 0x2ccc49689351306 0xd644408887102a) (w 0x170430485070cb2 0x220c43d88310076 0x222c0a4836910f2 0x196444543ab86d2)) (q (w 0xce418586ac8953 0x14b4084879a8aa7 0x166601d81e30a66 0x24d61f583df1401) (w 0xad624084850569 0x14922ccc5990755 0x14962b98bb71c7e 0x71c18481090601))) (q (q (w 0x61402782530446 0x23b443a88290a8e 0x19bc00b83ab115a 0x149458e86711306) (w 0x14cc01d85990cb2 0xb2457041098292 0x151e69b8b648a4b 0x14cc084827113f6)) (q (w 0x3afc0a741098756 0x2a4459a8d6d030a 0x24dc2d68607046a 0x21aa0a7c1490592) (w 0x3a6c25a814f188a 0x1b0412986be829f 0x71c0a746bf8446 0xf941f583df0bbe)))) (q (q (q (w 0x5c72482b50a62 0xec08483590b32 0x35e4412414f8292 0x53c32d46c1830a) (w 0xd6474e414f8212 0x122c6d049418076 0x25040a74a018902 0x53e1d585990212)) (q (w 0x21d21d5c13d0dad 0x20a22ccc8ed030a 0x1b5e47688751cbe 0x20746d5804f0d7d) (w 0x177c42881c7030a 0x14c41f583df126a 0xd6446088c7056a 0xec16481091c92))) (q (q (w 0x21a41b4887f1142 0x151a084c149029e 0x24d44a04359918a 0x280429983590a62) (w 0xec1b4887f0212 0x5244c1403b829e 0x53e0a48b348213 0x1ec43f981470f65)) (q (w 0xd6637d8770828f 0x1c5a1b4c47710d5 0x34dc5fb44778292 0x29e4374453198b6) (w 0x52459c453385e2 0xb041298a508a8f 0x1afe0cb8a15057e 0x4a2092c1490249))))))))) (q (q (q (q (q (q (q (q (w 0x52424d41298292 0x157e0a4855e8937 0x49a2adc1490ab5 0x52409541278292) (w 0x13ce0a484f28257 0x13ba278c14909e1 0x5242ae44ef8292 0x15660a485588abb)) (q (w 0x128224fc149093d 0x52424e44a18292 0x13d60a484f4893b 0x10021ffc14907fd) (w 0x5241fe44018292 0x100e0a4840287fb 0x24ca37dc1491359 0x52448847178292))) (q (q (w 0x1ec60a48a108ee3 0x2c0233bc1490ced 0x52459548518292 0x24ce0a489769223) (w 0x252a36ec1490db9 0x52432b49358292 0x25060a48b328caf 0x2c72496c1491259)) (q (w 0x52459b494b8292 0x1b160a486c492ef 0x6923d2c1490f49 0x5245a041a58292) (w 0xe460a483909307 0x5a4d6c14917d1 0x52461c40178292 0x250e0a489429403)))) (q (q (q (w 0x27f2508c149196d 0x52407149fd8292 0x1ce60a4873881c7 0x2492511c149181d) (w 0x52419549258292 0x29460a48b5c8657 0x1b82535c1491ab1 0x5246d146e18292)) (q (w 0x2b860a48d5a94f3 0x2d5a52dc14914b5 0x5246dd4b018292 0x2a460a48a909607) (w 0x27aa58ec1491bed 0x52420249eb8292 0x164e0a48592880b 0x387a595c1491bad))) (q (q (w 0x5245a94b338292 0x2cde0a48dd4966b 0x398a59cc1491b2d 0x52470a4b418292) (w 0x28b60a48a2c96a7 0x39ca2a0c1490a81 0x5247424b578292 0x1ace0a486b296bb)) (q (w 0x1a325c2c1491d01 0x524658468d8292 0x24de0a48936976f 0x2d6a5f4c1491cf1) (w 0x5247434b5b8292 0x2e7e0a48b9e97ef 0x3aa4d7c149135d 0x52414940eb8292))))) (q (q (q (q (w 0xb860a482e08527 0x2f7a5bcc14916f1 0x5244984bdf8292 0x303e0a48df09263) (w 0x2c8a0a4c1491385 0x8bc00b492f925e 0x2c8e398849e9387 0x27766b989dd1025)) (q (w 0x2fca61cc231002d 0x27842504c45816e 0x31ee63d822c9963 0x32de09287a31aed) (w 0x273a6acc03f0251 0x2e942004d5b8772 0x24ae495855c974b 0x133626384cd0e05))) (q (q (w 0xb046b9ca49002d 0x33040ef85789aef 0x28926bcc243045a 0x142c2ae4a258176) (w 0x37c0934d97882e 0x36ae2368a549b47 0x26ca23dc47b14a9 0x87c012800f0346)) (q (w 0x1b1c09481270442 0x2cb20d1c28112da 0xb6c05f421f88c2 0x2aaa05fc1950b6e) (w 0x68c19d49b38f22 0x38620d1c6f5067a 0x1d126ddc6f50d8e 0x37562ac8dd39766)))) (q (q (q (w 0x37526ebc1411055 0x23e406c4dd5897a 0x37de20688ae9be3 0x382606888f900e9) (w 0x195a705c10f00e9 0x38660958e1592da 0x23d270fcd9901a1 0x392646c8e3f8cb2)) (q (w 0x2ecc3764dd79bae 0x250272fc3371c9f 0x32403a4e6393ea 0x2c84733c02f0226) (w 0x8d44824e738ace 0x39e608d80710616 0x1042740c1d10f49 0x14c11985dd15f6))) (q (q (w 0xe545784afb83c6 0x1434277439b8736 0x3a1e51b86129d0b 0x13d26a6c26f1a99) (w 0x20c51e4e93940e 0x3a1c3a24e9b81f2 0x3a860cb85aa9d0f 0x11da756c3a709e9)) (q (w 0x1cc442a4ebd8896 0x3b4620a83fc9d9f 0x1d2769c44b09e9 0x5a76ac2050416) (w 0x1cdc27a4ed78492 0x3b661ef83c08e6f 0xbca76dc233002d 0x37ca0f8c1f903e2)))))) (q (q (q (q (q (w 0x2efc2784edd8272 0x3a439b8984977f 0x2dbe5d98b6e9dbf 0x366c44389eb10c1) (w 0x3b8622584f09b37 0x2046446881110fd 0x2dba771c44b0941 0x32dc43f4ee58582)) (q (w 0x28844804b85970a 0x2bd265bc86b0fce 0x3a22773c5db07ba 0x1df40844ee98616) (w 0x240609c89009dd7 0x165a776c1e30aa5 0x29424e4eef86c2 0x1cc44964ef18986))) (q (q (w 0xed468281d89de7 0x13d40f78029079a 0x1cac17a82f11a4a 0x184c3c0877f0cea) (w 0x3bac30941d981d2 0x96c49942f58ad6 0x2c02682c0ad076b 0x77c6f44d258a2a)) (q (w 0x2bde09c8af69bd3 0x195a77acef30941 0x398c3284ef78daa 0x3bee05689829df3) (w 0x1c6409584990805 0x2a3e54789408933 0x144c28883b314a9 0x2c1c1b2835f140e)))) (q (q (q (w 0x3bf61d687511282 0x3bfe2c1857d1445 0x3c060b181670ba5 0x1d4477f833f1df9) (w 0x25043b48f010896 0x13c0954751875a 0x3bfe4dc894a9dfb 0x214432087651b29)) (q (w 0xb047444d958f82 0x3c1677680169e07 0x156a783c52f1c4d 0x27c4c14f098a1a) (w 0x3c3647f81249e17 0xc12076c3ad01d9 0x10ec03a4f0f99b6 0x24c089443b805e))) (q (q (w 0x3c4e25a8e0c9e23 0x3c560b7817304a1 0x8b278bc76d1295 0x37466a4f19833a) (w 0x10441dc8c849e37 0x199a642c961081e 0x6b45d74f1d84fa 0x3c7e1648e88975f)) (q (w 0x49a790ce4f1629 0xef46a24f239c2a 0x3c9e2868e749e4b 0x3ca6192832302f1) (w 0x112c795c3ad09e9 0x21a443288731e5b 0x209c796882a9e5f 0x366a796c819103a))))) (q (q (q (q (w 0x398c32a4d9b8d8e 0x3cce1ef840c9e63 0x295a79ac035024d 0xbcc0108009039a) (w 0x24b43398983024e 0x1c0a179c941138e 0x1cba25bc4b70976 0x147c73a472f9dfe)) (q (w 0x2c8e591892c9e6f 0xfa40894f3986c6 0x7cc1438a569e77 0xcf406081ab000a) (w 0x3cc20d5c1290186 0x188c52842878626 0x8f411f8e0e94a3 0x2e2252bc33b0672))) (q (q (w 0x3cc62078411072a 0x235a79ec56b11d9 0x4cc3ba4f3f8282 0x3a9e75388d68eeb) (w 0x34f472b82910571 0x3c827a0c19111ca 0x20a409982b90582 0x3d04192880b05f2)) (q (w 0xae41298b9485f3 0x1df437a83390582 0x380418581090cae 0xbe457285770bba) (w 0x3d0410681ff064a 0x3c8675482f9832e 0x290a7a0c2f9128d 0xa546ae8cc71a7e)))) (q (q (q (w 0x28a440582c105b2 0x395c07c88cb0a2a 0x202c17c81911e82 0x241217ccf2101e6) (w 0x4e44144f21827a 0xb6416d8e569e83 0xbe617c8c109e87 0x1bb40d5c1ab0671)) (q (w 0x260c00f86890ce6 0x4e438b892d1766 0x238c421889b1052 0x130c28e88bc9e8b) (w 0xacc160809f1e8a 0x3d0c3f782f90562 0xace78683388563 0xbe415881dd1a99))) (q (q (w 0x130c16b8f448563 0x2d474887ef117a 0xac617c82b1013e 0x1ec217cc7511195) (w 0x34840394f0d8266 0xc4c53c4d219ce6 0x31ac74181c71116 0x541b888cb1b82)) (q (w 0x159c2838c5b0a4e 0x395c04d8f071642 0xe9c69082470486 0x10cc24180530822) (w 0x4cc3e787ef1016 0x2394096813d0272 0x3a4525888a94f3 0x149c00a88cb1a0e))))))) (q (q (q (q (q (q (w 0x3c1c590856718b6 0x4cc53c880b0136 0x29e621988291cae 0xf7c00a803300dd) (w 0x34c145808a9a43 0x314040829c9b83 0x2c3c57d83291b82 0x10441e287a106f6)) (q (w 0x3bcc24d429d80a6 0x2bee28a88088653 0x34a2e9cf170ba5 0x243c0f18b21198a) (w 0x187c5648b26921f 0x13cc6eb8afb0c3a 0x31d4395876d0896 0x13640bf892d1296))) (q (q (w 0x243c33d8567096a 0x5e40428079010e 0xe9c6f780fb00fe 0x14c208835d0906) (w 0x159a564c43301b6 0x13e41dc8afb9642 0x127c70d881c98eb 0x375c7798cc590aa)) (q (w 0xa6457e80870c3a 0x1bc08d80cd051a 0x1364590817f005e 0x10441ae84b50ac2) (w 0x10cc2418c7500a6 0x3b0c62d4dc18136 0x37042b38107820e 0x29e463a8ac902f2)))) (q (q (q (w 0x29e602984830866 0x3ec03f8079121d 0x159c33d8179020e 0x41e21980530906) (w 0x53c4828e79188d 0x334064817915fa 0x2c8479883e300de 0x10cc0298483020e)) (q (w 0x1ec43fb410794f2 0x2bf4783867b829e 0x1bc06680c902f2 0x14c2418b2107c6) (w 0x243e0838a790866 0x122c246829d00dd 0x348429b80330bfe 0x341a019c3df00a6))) (q (q (w 0xcc62d80151dca 0x159c1ef81790bf6 0x10cc2418107121e 0x91c121824b14f2) (w 0x34845654033846a 0xee459085670a4e 0x14c12180330866 0x4cc3fb40338906)) (q (w 0x41e25a87410cf6 0x28cc78688551001 0x24b432b87310cea 0x1ab441481071b1e) (w 0x81406680c90236 0x6ec037835d03fa 0x5fc25a82350822 0x3c5431a84d90866))))) (q (q (q (q (w 0x195a083c01709ba 0x2d411485a91b36 0x88214ec035046a 0x120e15f817b0d86) (w 0x6e416e8b5704e6 0x8d414e80cf0582 0x243e01a8acd096a 0x15e432b85ab1b35)) (q (w 0x1f415c861d0452 0xa74487807b0196 0x18d456682350d5a 0x3c1a065c03509ba) (w 0xc9c196809301e6 0x1a459080cb040a 0x5c083840b189e 0x19641dd83e31e2a))) (q (q (w 0xcc26f8b211712 0x204418883368197 0x200455c87f8820f 0x13bc46642298fe6) (w 0x37bc4be429d8c26 0x38c446490f90fe 0xa7424b890f10aa 0x3140458253020e)) (q (w 0x1df439880fb0582 0x8a45d986ed0212 0x2412062c92d0e56 0x204418880e31bde) (w 0x8a406280d3013e 0x1ab42b4892d0e56 0x8240fe82050bba 0x2c3c4c381bb00de)))) (q (q (q (w 0x12343d0817f06f6 0x316c2ff835b0916 0xf1428383a7046a 0x3161ae856707be) (w 0x1bc06c82071b39 0x31467380150126 0x159c32c80330816 0x28ea062c4330196)) (q (w 0x3640688d9d016a 0x1234049853681c7 0x314208806901c6 0x32c32c856707be) (w 0x13ca062c0330866 0x281c487822901c2 0x32e32b89410dea 0x2d4071807b0905))) (q (q (w 0xd46ce8a3b002e 0x261c00a806f17fa 0x19642b385271596 0x10cc06283b91642) (w 0x1412062c033046a 0x2d43c882bf010a 0xdc46ce8a3b16a2 0x19642b08acb17fa)) (q (w 0x103c2068069180e 0x41e06280330866 0x3abc049807f1e0d 0x2c841f882091b3a) (w 0x24c07141bb8ace 0x1a403181bb0ac2 0xcc2198659081e 0x120c51d41bb818a)))))) (q (q (q (q (q (w 0x1dc03d80d71b3a 0x196411a856101c6 0x33146eb40e3802e 0x12d4496867b0e62) (w 0x16942b98d4709b2 0x9446ce85f70362 0x5fc64983f10412 0x159c26c8b21159a)) (q (w 0x1a4031835d01c6 0x1964207840d006a 0x31401982350866 0x222a019c1bb020e) (w 0x5a031c8cb01d2 0x360c34f40699892 0x2572062c2c105ae 0x230469387510ad2))) (q (q (w 0x8c402988a31d36 0x5fc4358aeb02f6 0x4e43f380b5016e 0x2354041881f1322) (w 0x1b5418481c70f32 0x8d419c894b0eda 0xc0c18580c5066e 0x195c37a808100fe)) (q (w 0x195c0628b9681c7 0x20403f83030616 0x2d43f3881f0272 0x6ee1ec86a4820f) (w 0x29ac12b81fd8ca2 0x234c50588d90c46 0x312400b8185046e 0x20c41d80e30b82)))) (q (q (q (w 0x684499894113ea 0x21ac04f86d5055a 0xc2c0628337020e 0x1fc18186570dea) (w 0x38e44080c58102 0x183a083c1d10ba5 0x96c3d242078c46 0x8a64e48a588413)) (q (w 0x302214ec24918fd 0x1142241cd5f13b6 0x14de24f84a108d6 0x1c5a33dc76b117d) (w 0x335443b47a5815a 0x243e70a89849023 0x1f8c62b830d1b71 0x49c11b8239001e))) (q (q (w 0x7444c687170446 0x25b43638bb30dda 0x49a4aec6570cea 0xb0c162830f0dce) (w 0x2dbc482896d0152 0x19ea373c6570e2e 0x19ee474809f015a 0x3354178830d0cc9)) (q (w 0x1f8c6f0497d8246 0x2b744be89831266 0x6ea4bec6570cea 0x12c4be498783ee) (w 0x1b9c18782c5008a 0x2ecc376833b067a 0x1b9e0518930858b 0x1dc24bec15519e5))))) (q (q (q (q (w 0x25ba3b8c2c70146 0x6c60f1822f0362 0x276e16381391459 0x33c06983a31579) (w 0x35403380d29467 0x10fc537805880cf 0x356079811080b3 0x28ee16d82d91cb9)) (q (w 0x2ed253cc04f0805 0x98c15c4abd874e 0x32c45094ac985b2 0x9140bc4acd815a) (w 0x98c759822d16a3 0x2ed61d685d2972f 0x207a4d1c9a31195 0x2ff672a87e70272))) (q (q (w 0x376a50dca1b11a5 0x12724ddc33b1376 0x4244ef8e0d1a1a 0x313e1b18ee2988f) (w 0xcea25fc4bf11ad 0x33fc40f4c759c0a 0x324e28688a098ff 0x235a3c5c78b11a1)) (q (w 0x78c2ee4cb1999e 0x33ce1338ec8999f 0x268a076c50d01d9 0x22b44058829009e) (w 0x2c762868b1c9347 0x2be4574875b169d 0x5e257cc2711676 0x127a683c1b31496)))) (q (q (q (w 0x6546084d21814e 0x104c1ee84109a8f 0x8a611489109abf 0x26064c189810dc1) (w 0x9c468580f91701 0x306c1488afc9b07 0xb6c6994d9b81f2 0x306c0ff8d9b1a76)) (q (w 0xa4c07c857315ca 0x360e6c186591146 0x34ec3fe83251689 0x366e16082db0b26) (w 0x227c25e8d8d1c19 0x360c450850d1146 0x126a6c1c6591146 0x36841ae8d9d8886))) (q (q (w 0x1bb4310898913ca 0xc8c5e889d91ad6 0xa4c5a2830b064a 0x164c3fe815104e2) (w 0x12f46c187e105ae 0x262632c88a3113e 0x1434450845f19f5 0x2d1418589ad0a0e)) (q (w 0x133c16b85930ffa 0x366c2d08c8c935b 0x34bc05c8d0b057e 0xa4c4d687e11c56) (w 0x196413888a31312 0x12d45b28ec69313 0xb043108546935b 0xae466e8ebb1b42)))))))) (q (q (q (q (q (q (q (w 0x1fc07c80f3010e 0x395464d4bd184e2 0x2fec05a8c910582 0xc2c138819713de) (w 0x15cc57c4c8d9836 0x9c464687991937 0x2dde1ba8b76991b 0xa4c4d68bd11919)) (q (w 0x2f7456c8da0935b 0xc2c07c8087145e 0xb044a38c49064a 0x2b242ba81b302f2) (w 0x32f415f82b912a2 0x1f9c05a827113f6 0x28bc5214ad9935a 0x3e4310880317ba))) (q (q (w 0xb043cc8d6701e6 0x27bc65e82b90ae6 0x26b43f38ad9016a 0xa546bd49ad84e2) (w 0x25446d08195158e 0x1fc04382bf0572 0x3144a84ad984e2 0x2b6656c8dcd1936)) (q (w 0x1884185813913b1 0x25fc648890b103e 0x2f41388b7713de 0x78c1204c8d85ae) (w 0x31465e82b90aea 0x2f41388ad9191a 0x341c15f40c5935a 0x1884120cc911b1e)))) (q (q (q (w 0x306c0ff830b13b2 0x133c16b8bd115ca 0x2b660a8827113f6 0x2b940ff82710481) (w 0x2b644d642419836 0x21c12040c5818a 0x3144c442419b42 0x7fc48540c58cb2)) (q (w 0x286440c49899a9a 0x286606288ac935b 0x7fc6838d3b13f1 0xa440d9827115ca) (w 0x282c2d08b7c93f3 0x34ec30a8a9312a2 0x27e407c81b3052a 0x9043ad8357057e))) (q (q (w 0x2b6613882b90b0a 0x282c02a843315fd 0x34943f94b7d93de 0x1bbc47e8127103a) (w 0x159a5e8c3390dda 0xd45e8812d1c3e 0x196c3ad848715b2 0xc9406d80f900f2)) (q (w 0xb0418589f90e3e 0x90414a8d3b05c6 0xafc15c81b30b0a 0xd5c5be4ad984e2) (w 0x168451a865b0eb6 0x251c5f880f912a2 0x185469d8ad91836 0x6cc2c28241052a))))) (q (q (q (q (w 0x34c413882bf0572 0x15230ac2710572 0x17644b587470866 0xd5415881e70ae6) (w 0x262414c86350cb6 0x161405d82411a9a 0x286430a890b0d96 0x27e460d4055818a)) (q (w 0x31613882b9057e 0x157a0f3c4bd0ab5 0xd8c6ce4241897a 0x80e2c482028c2b) (w 0x26a422f8e6b0ae9 0x254616c8afc8d97 0x3c1a05fc24f017d 0xfac5c5424f82b2))) (q (q (w 0xce0ad803287d7 0x1a323b8c1390ee1 0xd5415a468d9aba 0x1ae60b186b8856b) (w 0x36aa4c4c57f175d 0x55473349f98686 0x2b662498cc49433 0x8ba57ec3431c85)) (q (w 0x2ec4d94b7d83c6 0x2e2e10685f89367 0x207c5d7c4bd0a8d 0x2fc6164881297a3) (w 0x79a646c2371311 0x207c19c89b7936e 0x33165958aea9937 0x103a60ec2351839)))) (q (q (q (w 0x1dba416c8fb105a 0xe9c7684317862e 0x23ee535882a8edf 0x1f9a692ce630ca5) (w 0x3a22097c145025e 0x3afc4694145858e 0x1f9405188689a9b 0x2b161898ac49abb)) (q (w 0x21ea6c1ce410229 0x363e40c88a101d2 0x187a6cdc0e91e55 0x39d26d5c46304ea) (w 0x371a09fc13f0836 0x11ac5e14db984f6 0x378679f88289b83 0x21d270fc2c910c1))) (q (q (w 0x121c31a4e2b8592 0x390e1648c089c83 0x36a2731c0b71d5d 0x39540098e67923a) (w 0x364440f4e55825a 0x219419587e09b23 0x20a402788ac9cd7 0x39e605b808a9ce7)) (q (w 0x2d42761c7831311 0xd8c24d4b518492 0x176c10185e29d8f 0x159c76c85da8407) (w 0x64c12481c49d93 0x396672c88ac838b 0x3b4643880ad1049 0x100a729ce530ab5)))))) (q (q (q (q (q (w 0x33847684ed9806a 0x327424e849b170e 0x10642e14ce18936 0x1992768c55b0abe) (w 0x6a432a828503ee 0x1ae2771c33b0672 0xbbc01286b983da 0xb5c3ea4ee585e2)) (q (w 0xa0e1c382829e0f 0x19b404781f50209 0x23e1a887030cfe 0x32ea058c0010161) (w 0x33a082c243048e 0x20403d82f71992 0x100c6608c9c83eb 0x24b42e987190ad2))) (q (q (w 0x206c40c80350456 0x31fc47d4243838e 0x23e46188a8d1a16 0x5b441180730462) (w 0x90a123c1050026 0x14c40c8e9b19ee 0x398c06c8083048e 0xc2404980131d5e)) (q (w 0x91e0798c49104e 0x19421f8e291039 0x17e41218607075a 0x14c21d88191caa) (w 0x6cc0e08aa50cb6 0x31241848827048e 0x5b441180f303ea 0x4145ee881f0026)))) (q (q (q (w 0x3462032c30b025a 0x206c65f881d0896 0x141c0178e550786 0x20ac04981150222) (w 0x208c0298ec10a5a 0x34a40968bdd103e 0x6cc6f8811483eb 0x208c11880f30126)) (q (w 0x7d4082801300e6 0x1960968bdd00ca 0x194082c6591051 0x1940828bfc80cb) (w 0x7d62a285cc80cb 0x192121c3d90e7d 0x4145ee406582de 0x91c71a8c00848f))) (q (q (w 0x251c65d43c380ca 0x91c0328e350786 0x91e04980d480cb 0x274a1e1cef31099) (w 0x10ee139846316ee 0x3af2426c32114d5 0x141c42648fb81b6 0x20ac4118c5b0fe6)) (q (w 0x274e3108d24909b 0x201641181331009 0x2a964a589b90805 0x39f2600c3ad07fd) (w 0xdf41d24c319ade 0x1266339849886fb 0x5a64ec1d11669 0x15b45114cc99bea))))) (q (q (q (q (w 0x344041849099ef 0x1ec0894491813a 0x38944344d19810a 0x35be69480169a4b) (w 0x2a8c3e7813d0345 0x37c642188e31136 0x3a4a712ce2b0671 0xeb44a0892d0932)) (q (w 0x130c3ea4499809e 0x82c10089749c53 0x1f4e16b87d28403 0x39561e583d50b95) (w 0x39f6139807f13dd 0x12b2749c5731161 0x1fd278ac45509aa 0xa844cd47f588aa))) (q (q (w 0x2ecc52d8a910dda 0x35ea150c31303a2 0x221a78bc291041a 0x21ca795c8890ad6) (w 0x12f44a14ce399c6 0x3d160e889709e63 0x3d1e614839b06b5 0x2f8a7a4c38b08f5)) (q (w 0x1aec0ed4f4b884e 0x3d3606d8f228d77 0x31227a7c0351e45 0xe0c2ac4f5184ea) (w 0x26e44da811f0802 0x10644a5892d1cea 0x1b840e48b349ea7 0x1f3c09e88288393)))) (q (q (q (w 0x137c21585669eab 0x3d5e3118a828857 0x31a66348d0106b5 0x2f527acc50d1ba9) (w 0x68a7adc45b1806 0x201a7aec23b007a 0x34d445a4f5f8642 0x160c2be88c311ce)) (q (w 0x34d625e849a916b 0x3d863e7803d1051 0x348e49689431a45 0xaf415f81c11a79) (w 0x3d043f74d3d8b0e 0x3d8e32c8bfc9e83 0x2a427b2c50d14a1 0x29c27b3c1c7046a))) (q (q (w 0x3d7432b4f698776 0x18c57b87ee9ebb 0x23fc3d14af79052 0x1bd46214f6b9812) (w 0xce411a8e229887 0x3e475b4e23867a 0x351e6a385769d6f 0x20c7b6c07f1541)) (q (w 0x188c22589769edf 0x21347918dd71bde 0x2c842b3850719ce 0x5fc563815b006a) (w 0x56e0ba86d90822 0x51c21e8439187d 0x2136402814317ba 0x2243c98c3108ed))))))) (q (q (q (q (q (w 0xb642218507010e 0x2b2c6f784ad1cfe 0x213440285670172 0x2f74096814309b2) (w 0x339c1b9898a92ef 0x13642b3897706de 0x4b442680b9167a 0xdf2426c14317ba)) (q (w 0x16e02d81970b76 0x102c1d286df0211 0x18746eb862300b6 0x1f415f850515a2) (w 0x1ec03c82c10eb6 0x159c06880d719ce 0x196426f80151826 0x2f74096835306aa))) (q (q (w 0x16e42681470286 0x168c06d856902b5 0x1e656d8a0b0116 0xb0403c826f0195) (w 0xd6c57f848d01a6 0xe9c2ff83df00a6 0x2b2c283840d1326 0x16c32c85bf0ace)) (q (w 0x51c609895102f2 0x2f7409688050286 0x30c45df4079909a 0x32e129826f0cbe) (w 0x32c06bc8fb0115 0x12344b38dd70896 0x37bc283817f0902 0x4b45ee85671596)))) (q (q (q (w 0x16c03c837b100a 0x31c06b415b909a 0x119c22580cb0572 0x50c426817f1bae) (w 0x1dda063cdef0a0e 0x1d4063827312ca 0x56c1ad863507da 0x2b2c4a8807906f6)) (q (w 0x16c426812d0ace 0x50c5ee81470066 0x33415c4079900a 0x1e459083ed00ea) (w 0x2d4219812d04e6 0x50c5ee81470066 0x28ac07d40c7900a 0x32406680cb0116))) (q (q (w 0x119c6f780750896 0x2c8426e8acb07da 0x5fc096807900b6 0xcc05a8433109a) (w 0x51c0a1880517ba 0x31e0638dd70a0e 0xb043bd8c870571 0x112c42a89690e5a)) (q (w 0x5fc6eb8c2b1bde 0x9cc4b28cbc8193 0x2d41ae837b0192 0x2f940cd40c98286) (w 0x4c06685bf12c6 0x2f8c1f1805300ea 0x1964064840d1326 0x16c06384b51642))))) (q (q (q (q (w 0x4b405a803300f2 0x10cc42688050286 0x202a02dc14717ba 0x31e5ee80798cb2) (w 0x3a22064c0ad1de9 0x32445f940cb958a 0x3ee25e8e0c81af 0x56e7448ecb1c19)) (q (w 0x66e18583051589 0xdee1ae80351599 0x2e321bec6050b49 0xe96458846515de) (w 0x37121f6c97b1005 0xfb2246c2c1169e 0x188423187ff00f2 0xfb624680890c36))) (q (q (w 0x2f7425e8ac516f1 0x1ffc40586591006 0x9d413686350fea 0xfb430c861f0c42) (w 0x34721d2c3a51002 0x10020e0c5a50382 0x1e440143ed9dfe 0x16a42d6893689bb)) (q (w 0xcf46628a1289bf 0x16ee37a896d0daa 0x17fe2838c07145d 0xb043e989631b89) (w 0x3344622817e8c0b 0x12ca36fc4b5097a 0x2eba402c46312ce 0x340c5ee87ff0c42)))) (q (q (q (w 0x39f404180bb1922 0xa4c302827313de 0x213640586591006 0x18846b38bdd0195) (w 0x15cc302884d126a 0x200c1d282930dbe 0x2b12302c80b0cb2 0x27642838a2f13ce)) (q (w 0x21c30e86210a8e 0x371432c88030dbe 0x2022426c80b0c0a 0xe9c2ec81c70ba2) (w 0xc2c3b384fd0602 0x1e142838a2f0c9a 0x15a4321854713b2 0x371432c8803074a))) (q (q (w 0x1874310880b0c0a 0x16ec3998b868ba3 0x2004517899c8c9b 0x19343ff47679006) (w 0x19643b3845f0fe6 0x202c3028dc50fee 0x2132326c44301b6 0x29840654767818e)) (q (w 0x31c3028dc51d12 0x21468140cb8ece 0x32c30b880b0cb2 0x185c7588e0d074a) (w 0x200c1d280c70196 0x65c80b0cb2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(11,1425454),(13,515043509127709532471063355532),(14,247617326743437667335059791901),(21,386605299826214757733571640212996262854666),(25,8412728721339046895761),(29,1094496220117393614),(32,2914855805465093472273),(40,193138595101796550231355113478),(42,133603213631566),(44,8892357580805304074383),(45,932345738648887327),(49,1080983769818849307),(50,842269347316768798),(51,65288783350142316842197135),(52,1058448728715903022),(60,15100772380),(71,1740989771712052234733328252064278093857697229139922362392),(74,7859258829188887683222),(75,990894734506721437),(88,10256632915856673923083),(89,14462634693044667080710),(95,8892371075658583056529),(98,1094477526070411414),(99,10469253148),(100,391858252256043039),(101,133601132986396),(106,6936818032816577216652),(107,134156727812311),(113,123155436535866),(117,126456119541857),(118,3948040130970779901969),(125,53332488675360),(127,1080990919330291919),(128,101711335612447),(130,1843230),(131,481939041164943407),(132,420),(140,127001244287006),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,1288046537603203086),(151,1008892088638775327),(152,123155772473377),(155,123155504037921),(159,436899746691670033),(161,10470228001),(162,32989040082969),(163,10470162465),(164,29319845736440270149992480),(167,3691380768),(173,436899747497213984),(180,155186539809360768382819225098628385595426),(181,14905419600110310195234),(191,1753174),(197,13873572903073956429896),(198,10847144907794660253719),(199,10847144912192706764806),(205,93468958605373),(209,8782530966338077492384473463119886),(210,846853145309220565352855535686),(213,29233222134314316329596796922178171858345584148490),(215,1378133375638200343),(216,1058448728514699406),(221,32947139713105627036581922),(222,128104850071694),(224,1080990919330046118),(225,119861063303371),(226,72846340961464289745772680),(228,247607957346974727824092749850),(231,1585320401323024457),(235,10994520702001000833034),(236,19109802617489906538005272892369387551),(237,10994736881380184383498),(243,1585320401323089952),(248,1414190210337841178),(250,896303953507817708089764036648),(254,7707602883516714553753683089489954),(256,1094477526070567053),(257,1058470170803470504),(259,203417369460786),(260,517946396431958042),(263,72544072590563283458965672),(264,8892389092256384262289),(270,747804643539490373091471999016),(271,1040451924875927702),(275,109411771653782901061181479),(276,2176940998273362272278),(288,1585320400987488288),(289,2211030263823540322784191168659484),(291,6936818032816577257612),(295,8301958157414907936913),(302,1378133375436881971),(303,1378164161762459699),(304,1378164162030895155),(309,73450656103665879947215002),(321,25942769225122153660669548427196984680334556897306),(322,1711543786435682336),(323,7248511035),(327,1103507265045233832),(329,15436537953),(333,1058466322915647630),(334,1085494515534741673),(336,481917599413043247),(344,131953946189999),(345,2213861508018545573910),(346,1035949424760234190),(347,103916131229862),(349,109412029908202684592807978),(354,2028436574840827119644608366379039),(367,12416630936),(368,30789479956497),(373,91276150149420264703877134),(377,145657469730896578290034604044681839108122),(378,517972787932577842),(380,72543592475266674705686559),(382,133605428519069),(394,1414162722278776874),(395,1711431637256331309),(404,48384350765126),(405,53330005327897),(424,14794739153262386675778),(428,2990435),(436,123157516566561),(437,12027736546106405347334),(438,127008761258150),(445,60149335686491133622616095),(446,1085494518957351078),(456,1504253408134668358),(459,1094502817254269082),(461,1058466323519627465),(463,65289705903524282327285908),(469,1288072926217846801),(472,7626473243893440432978681079103554),(473,12765628834200420605963),(474,517946396499173398),(475,12175328519691929477130),(481,517963990832963606),(491,96768767647783),(501,15906595021),(502,43985767284750),(503,16174022686),(510,1504246261309063238),(511,1504246261309063182),(512,1504246261309030414),(513,1504245711217672206),(514,255041945181199821217651351566),(530,70730683838633239379574991),(533,8302025738900263403673),(541,1094503366741582007),(543,1085492868750647441),(550,1522266157846528083),(551,1522279351986061395),(552,1522279352254496851),(568,436899197002973215),(571,50583642456090),(573,2028471240184721324206693374050310),(577,4243016880121228558358),(582,116008946180124),(584,604181238061297173290005241992),(588,32342123373969347006685210),(589,1540279456911474758),(590,1540279456911474710),(591,1540279456911376406),(592,1540278906820018198),(596,15101018170),(597,8412683686993852940441),(603,123314123386405015691821122),(607,1080987070233772121),(614,123314123386405014953541657),(619,8412728729038447386839),(622,10469769244),(623,1040440376714526776),(625,123159866687640),(626,990895282853224588),(631,1558296054712647754),(632,1558296054712647706),(633,1558296054712582170),(634,1558295504352788506),(637,8670811983992618975386),(652,123314123386407213708361757),(654,118209782366374),(658,15533252941954410799142),(662,133603280773277),(664,8523422706478744264861),(665,4243165501108223623194),(666,1094495120471548054),(667,103375628089504463476801558),(669,63778184716348),(670,3579060206902842753046),(671,12765628834750780792858),(672,517946946456313882),(673,1022601344229814078840305811543),(674,526977238139502632),(675,4280081524847911829536),(676,3813882065134531181969828853543102339344777250),(677,71032804631086303169601739),(678,517964538440843293),(681,1441254696504721440),(684,1585320401323098192),(685,1585320401323098144),(686,1585320401323032608),(687,1585320401054597152),(694,194620672491619),(695,194621209362531),(696,194621209395299),(698,15705358563),(699,16242229475),(700,16242262243),(711,411078048925814595148352666896638757109794),(713,53332219985949),(716,1080990366620311591),(719,128106460790951),(729,1621353597059530792),(733,15975272211790069760031),(734,128108541313192),(735,131957033337000),(737,15052993577442286829634),(744,601702334598108591701503508508),(745,58830449360938),(757,1080993118353318063),(758,1639370194860736556),(759,1085496717511073962),(761,1085481323207401670),(762,8892375592454766067885),(763,131957302050988),(764,130307833036972),(765,131957301805228),(767,123158859579485),(769,1612345298024587305),(770,133602944974876),(776,8966144560948835704986),(778,12618523262569463603279),(793,16443654324),(794,16443408564),(798,16443408573),(806,73450028770234587720974364),(811,432),(814,1751936541212622854),(815,203417369329714),(816,1769950939722104838),(817,1787965338231586822),(818,14315123789751604543522),(819,282280554242613596177798856738),(820,1823994135250550790),(821,1842008533760032774),(822,15089887040847405711394),(823,3449143),(824,3481903),(825,3514655),(826,3547451),(827,3984911101120263831612),(829,599232802117798418224710410263),(832,166029410197518),(833,118211594076249),(834,3318039),(836,3514649),(837,3547417),(838,10552618591732660142232),(839,3318043),(840,3416349),(841,3514653),(842,3547421),(843,3121439),(847,123157516910649),(848,1085494518957596873),(849,14499591230488700059682),(850,32947139636544433371283490),(851,14499591248083033849922),(852,963869287847886934),(853,3187043),(854,12617998506),(855,3186983),(857,12322861933837510909966),(859,3186987),(860,262473513392673069347169959946),(861,14905446625006609326090),(862,3350827),(863,571983612963129055019895357466),(864,8486186851289478258711),(865,303),(866,522465391034163225),(867,3547439),(868,247603725700719154157431570448),(869,73450877604221746274427030),(870,3186995),(873,3350835),(874,3547447),(875,8855473083355740102698),(876,936862535235518608),(878,47832447205401),(879,1094460477868285980),(880,32989308665882),(881,287236849089221411937397956634),(882,1630433364417462314),(883,3357573164031870754841),(884,208914927550524),(885,15637995687),(890,3547457),(891,3187015),(892,1058448728716075159),(893,2213825479221526577166),(894,264946977058585738679398121486),(895,3285329),(896,14942313105852063088706),(897,15052993570294320398402),(898,3318091),(900,252563344724350999822212349958),(901,3318099),(902,262473514573395310948597170186),(904,3318109),(906,3383631),(907,17594266599438),(908,3514703),(911,16443482301),(913,3187027),(915,10551929453568162258970),(917,3514715),(919,3948067152569081397327),(920,3514711),(922,3579064710499651502097),(923,1292583126337929242),(924,517972787932479526),(925,8892398125847945208020),(927,2028478672963555933725056765018140),(928,396364600662482975),(929,14942313108601580388418),(931,8486466158589753508040),(933,1040450275608510671),(934,1085497268139065425),(936,4243233072146943696927),(937,594282251772298576948570202283),(940,8412701699742960402574),(941,16443408569),(942,3481959),(943,11437373169657520209951),(948,3416427),(949,8523422700980246069390),(950,3481963),(951,1504317188130594886),(952,247724369865023502),(953,1819514179955556396),(954,1441184320109928477),(955,16376553698),(956,203967125225532),(957,3416435),(958,3449203),(961,259998541189180248672323338274),(963,127008023109787),(964,10551974489564368805902),(965,15369764897),(968,126457998663854),(969,842272098311438490),(971,207261968826400),(972,1053945129088696474),(973,133603213525146),(974,194071050813500),(976,14430150809),(977,10551947470165694996502),(978,391843406298734606),(979,1558298803491651610),(980,10551974509357457203214),(981,4243215057748501389391),(982,128657021952174),(984,3221487645),(987,1080990919330308294),(992,1842027227269890082),(998,282280555681626286357427617864),(1001,85772107980828),(1004,163425616602537183590800769030),(1009,117570471193471488694116358),(1018,133605831139541),(1026,1094501717473943702),(1032,7890456553809844866339234337972234),(1046,8744783628215493673102),(1051,8892357580805170086086),(1060,11437787517865735675935),(1063,127008760971369),(1064,7718240312),(1065,517962339686219808),(1066,12618090910408166268998),(1067,1094493471136932041),(1068,133603280773274),(1069,963870386016690230),(1070,11438062316066543353906),(1075,72844274376641043329646624),(1086,1008923976758140986),(1112,16309305499),(1114,1666464917665529957),(1115,14315123807345938333762),(1116,282280554095039643588458012712),(1147,1094495120471548102),(1148,125359158403281),(1150,3383583),(1151,2629919),(1152,270246216292581401),(1153,1035951069798907993),(1154,4026925088),(1155,131956428963929),(1156,34458075451054643992690728),(1157,12617998487),(1158,1058459725644046478),(1159,409860003831472142),(1160,10551803340134145040406),(1161,102816283074587),(1162,3449209),(1163,32039412254177977467748358),(1164,8264979067335235330075),(1165,1094503917638443206),(1166,1026940026482163865),(1167,1085481321395208337),(1168,3088737),(1169,104580938887782969943646267),(1170,4280081522648351703072),(1171,1585320401054597151),(1172,8486484160886587252763),(1173,1292586425543950368),(1174,428),(1175,481935193209561117),(1176,409860003831472150),(1177,30790016974870),(1178,7785349176),(1179,6980042808),(1180,3088695),(1181,2892087),(1182,29319698112917294823981078),(1183,264949393987766175309473579014),(1184,416),(1185,53332220182560),(1186,247615514018881117783834509318),(1187,103366643802285),(1188,2028448957264014187371642338213922),(1189,424),(1190,522465939045089312),(1191,131957033410728),(1192,12282405017),(1193,100065222270992),(1194,1058466873409683663),(1195,8670996655768945770638),(1196,8855477612254001168582),(1197,1094495670428688586),(1198,155186539768795948873099921362946657345550),(1199,8412692695292820635790),(1200,1026937277300465809),(1201,133603012305049),(1204,4243161012903638253624),(1205,1035945575932575886),(1206,3547423),(1207,1058448728514674830),(1208,11142297321521979711530),(1209,1585320400450560032),(1210,1094478076094898346),(1212,131951864815675),(1214,65289410557456870878118033),(1215,123159664853081),(1216,55617339480852335115362330),(1217,17594266632214),(1218,10551947470165694996494),(1219,32947139713105627372126242),(1220,31738066224962816346259490),(1221,1035948325248549047),(1222,11142315338119512449038),(1223,91280762051611474205589518),(1224,15033565217),(1226,53332421574688),(1227,170427993702438),(1228,2028466291749516060052333485178886),(1229,175925820325936),(1230,29319845736440270149648410),(1231,8634058129426230091926),(1232,8966158060200966676649),(1233,72544183235002225486323744),(1234,2629947),(1235,3578934093467349237791),(1236,1094498968963571890),(1237,1044962122311065775),(1238,113259898847265),(1239,4243188036700492759072),(1240,8929233021562488823895),(1241,1035946125621125294),(1242,3514721),(1243,1445708812874604576),(1244,3481935),(1245,4280081524296276901920),(1246,517963988148158493),(1247,83569393999902),(1248,3383643),(1249,96768432914478),(1250,175924612169745),(1251,3416379),(1252,2580767),(1253,86322065391674),(1254,522467590057222173),(1255,1040449725382910154),(1256,1026944424327389391),(1257,16442425404),(1258,3383607),(1259,8966144560948835467414),(1260,522465939313590304),(1261,247725469376651278),(1262,117659959230487),(1263,3449175),(1264,2810143),(1265,26599578080272879938953242),(1266,3383639),(1267,133605428519099),(1268,2547999),(1269,463901001410535438),(1270,53330340937759),(1271,1040432131183337622),(1272,1008923976489705526),(1273,2892119),(1274,3416445),(1275,69823878784448976383066262),(1276,247616118444883924500302872582),(1277,16309330098),(1278,53332219920413),(1279,120411020517526),(1280,846849518089030855946956030024),(1281,1094504467595583658),(1282,1950152650922614834),(1283,3416411),(1284,2842967),(1285,1094503917571162290),(1286,1085494517078286505),(1287,8486484121853924925523),(1288,3959832618),(1289,10551929453568162258958),(1290,1040432681274695830),(1291,1053905541636317214),(1292,4462667441652123926058495919726737),(1293,8634112177563386011744),(1294,1040455772025569454),(1295,8892339564757392293904),(1296,8265123215508995563547),(1297,63779392733266),(1298,118761685950647),(1299,1382641371768242182),(1300,102816686727318),(1301,102816686727321),(1302,16926990841650492131713038),(1303,123159933321309),(1304,129206173802669),(1305,564567458592767445992035500180),(1306,1053962173465280654),(1307,3383667),(1308,3039553),(1309,8043613682685285965914),(1310,1053962723422486682),(1311,522476934429868064),(1312,522468138336845856),(1313,522468138068213789),(1314,1630427866859126826),(1315,3039543),(1316,127005942538415),(1317,102816753819802),(1318,522476937382690872),(1319,1085481871217631337),(1320,7718404188),(1321,16624574905800796888285198),(1322,247613398103517356855681695750),(1323,117277610869219154427379729),(1324,1414162721943052317),(1325,481918149437308975),(1326,1693416687716180024),(1327,1693417238075727897),(1329,11142315338119445266446),(1330,55616786528941771532173456),(1331,23879015370781403396653070),(1332,1053944579131490446),(1333,7718273084),(1334,12349530278),(1335,1085492868750647503),(1336,1058470170803519662),(1337,1040450824827379878),(1338,1062978719844098255),(1339,13208332681418425950255),(1340,12322780866295170981919),(1341,1040455773166624934),(1342,8523413693780991590574),(1343,1058470171944542378),(1344,255045873673483133110347685898),(1345,111829918476942290041921591),(1346,13651108582383788974135),(1347,120410953302203),(1348,175933739196472),(1349,129204025663563),(1350,120960977617083),(1351,63779392602162),(1352,26391433527334),(1353,103915594293390),(1354,96218677321870),(1355,11585073225236054728730),(1356,13355929156954310008879),(1357,788222854663643278),(1358,213862125977699),(1359,11437499272096421175334),(1360,1058466323049865370),(1361,131951059410991),(1362,43435675926542),(1363,1630397080533745738),(1364,73450656270314461604733078),(1365,1035946125889749142),(1366,972895730905194646),(1367,1013428127551529110),(1368,134702590918808),(1369,1094495120404332698),(1370,3449191),(1371,8412692696942356586638),(1372,12765561280205473407007),(1373,129207717552333),(1374,120402764980251),(1375,8412710711340798976150),(1376,120410617782426),(1377,1026944424662982860),(1378,12483526717),(1379,12416557208),(1380,842273747780182166),(1381,1026944424931451080),(1382,26297162157928485549760526),(1383,13873041546495164350520),(1385,8560329705972183711912),(1386,1914056233065988110),(1387,1085491219147604166),(1388,103371201177185291808202822),(1389,1035928531555958934),(1390,2028404386284037923462673126735878),(1391,8486488679886492393677),(1392,8965919311140156309530),(1393,1094477526070509718),(1394,1094477526070542490),(1395,133605831188693),(1396,133605831123122),(1397,11437373169657520111647),(1398,111611974123661),(1399,1094498968963555482),(1400,1058466322915647686),(1401,6715263390866586460175),(1402,8707921672962785788108),(1403,10552618593931683364951),(1404,133605830910135),(1405,68917073743773313178796185),(1406,2332724718724998253256490438705158),(1407,8634058125577939419334),(1408,126039482614136231619428378),(1409,517972787932512298),(1410,8296213655892576140887563882840074),(1411,481935743771099215),(1412,53332421525578),(1413,14942313113000029519938),(1414,127007620407462),(1415,1099011915513651410),(1416,1053963273782280396),(1417,1085491219280551951),(1418,175925618802717),(1419,8670992143371883397274),(1420,62871485144761566481203340),(1421,129208119345182),(1422,3579078225698459222047),(1423,409871001766641678),(1424,1026944424662892697),(1425,48384350666774),(1426,1103513866007642316),(1427,134702725243050),(1428,2028456387322359838346025126608906),(1429,3288653839),(1430,1040449725517127830),(1431,8966158070098450620623),(1432,8892389116998953074861),(1433,436899196801646618),(1434,32989308600346),(1435,188022327369750),(1436,252227419736555537),(1437,1099011914909311159),(1438,1013428126947156118),(1439,175933739204640),(1440,12987588775371487281184),(1441,26296202859679909463449626),(1442,1094478076094898333),(1443,52174511276858908223245567086349860904),(1444,1085494518957400233),(1445,1085496716705767594),(1446,1526756559844098054),(1447,14161477815),(1448,1085492866602901679),(1449,409860004838113311),(1450,109415461452963107158966287),(1451,133057013809208),(1452,113259361976353),(1453,53332219789341),(1454,846820508149126327687409426454),(1455,194071587815516),(1456,6309308941347003523098),(1457,8302025743848535433361),(1458,133605160050871),(1459,103366643851418),(1460,1103505618328281273),(1461,14497276083),(1462,120960976576539),(1463,3758489632),(1464,73450729886136926427529384),(1465,1085494518957334697),(1466,7748434238013682426006),(1467,1094501717474140343),(1468,4280081524298156048416),(1469,118761685926041),(1470,1058448728581857422),(1471,995359293350281248),(1472,8966135536155247419546),(1473,916177787583101432530488442964),(1474,86446239720617418101612566),(1475,12617969311018801094687),(1476,1026942225639629000),(1477,130307833036989),(1478,133605831114962),(1479,129207382008015),(1480,129207314800733),(1481,123157785034785),(1482,13651680617611992547378),(1483,596756014607177867081553363110),(1484,8670987648019868516461),(1485,32947139645564276338409478),(1486,100065759166496),(1487,126034796857422979273547858),(1488,1080993118353596618),(1489,8966198612941531087050),(1490,100953275899579284265820174),(1491,2028466291749552967052931537059846),(1492,247615514129584102423453556770),(1493,32947139672586426409041964),(1494,7707602883516972952303497768403010),(1495,4280081524847844720672),(1496,118761685926043),(1497,413),(1498,481939042305957930),(1499,1585320401054203933),(1500,3959816224),(1501,1396146124410445865),(1502,103366642786331),(1504,208914994790459),(1505,34458075595187426402336840),(1506,1085496717980950733),(1507,1630361895557636173),(1508,8966176092744169717970),(1509,133605361270971),(1510,1094504467595583690),(1511,1094495670428696791),(1512,67704125957423332631773214),(1513,120960977658043),(1514,120960977617053),(1515,118761685827735),(1516,14497276102),(1517,101167351947414),(1518,15033663521),(1519,4280081524847911862304),(1520,1085494518957662409),(1521,1058460275534569670),(1523,8966203116541158547657),(1524,708167596529302768272017711126),(1525,972895730301067417),(1526,4206317070399367184467),(1527,16617195862012337906097615701350277143),(1528,12214280222),(1530,436899745416609823),(1531,188030850195478),(1532,118761684885527),(1533,1094477526137757862),(1534,15033630753),(1535,16617317571325240029249762260622311458),(1536,12322906976431257542670),(1537,1026942225773822109),(1538,1085496717980852429),(1539,14765744330),(1540,175925820325920),(1541,175925820260384),(1542,14462706747891402465286),(1543,10551893420373096783894),(1544,102816619479190),(1546,133605831172279),(1547,125908511481958),(1548,3652689537967054733318),(1549,1094478076094898330),(1550,96218407903247),(1551,68917073739274662092333259),(1552,1080993118353580239),(1553,70730683825120790760251596),(1554,1044962122311327951),(1555,8486479672687237652682),(1556,1058466323519676623),(1557,120960977592525),(1558,1044962121573064870),(1559,1914089222441812010),(1560,981886983817388059),(1561,2028481148842970340620963707944994),(1562,8296213655892576140887563882962958),(1563,8412701696994047139994),(1564,96768164479022),(1565,127008090284239),(1566,123159866687693),(1567,1026938926232305817),(1568,127005875363897),(1569,1950091077398822929),(1571,66194370657973198062354454),(1572,1058448728716075162),(1573,53332421115929),(1574,1094503917571096746),(1575,103367400792108542871592982),(1576,8929233021562488848416),(1577,123615100291544634567647238),(1578,21475270688),(1579,14315123789751940145186),(1580,122407096840658888262115334),(1581,1026944424931295389),(1582,14905419600110645796898),(1583,102816485294234),(1584,819754099772031033),(1585,203417369460818),(1586,208914927550523),(1587,1058449279075868826),(1588,8966176092744169758924),(1589,1035927981598785678),(1590,124807925784691),(1591,6369444173129812637842476311650351),(1592,1044962122311000233),(1593,517962339619110944),(1594,1441283832623267872),(1595,8670987648019868508330),(1596,8670987648019868377263),(1597,8597218666330316988586),(1598,133605831172283),(1599,123159932805150),(1600,66498447071048940483936400),(1601,10551947455322220896270),(1602,69823878784447326914224270),(1604,128658095923411),(1605,175934544412704),(1606,31738066224962816346284066),(1607,8486511180284925698087),(1608,16376553623),(1609,981897974974750798),(1610,1085497266527871025),(1611,10469482526),(1612,16443408553),(1613,67703240491174953029468190),(1614,481918149437284378),(1615,129207784546474),(1616,79170139185167),(1617,113259361722383),(1618,12322888959833724805134),(1619,463901001343385614),(1620,355810211233259542),(1621,28723388447),(1622,123155772080189),(1623,131953878859803),(1624,1080987069696835665),(1625,1085496717980688557),(1626,1441237646423883806),(1627,4543799548086983461980589080707103),(1628,19949416053143706691256326),(1629,98967590600734),(1631,120410080772283),(1632,1040455773099507878),(1633,1094503917571063974),(1635,134156727582907),(1636,824251650273296430),(1637,837765749569536142),(1638,842269349196808334),(1639,1062978719843836079),(1640,702645111263797276),(1641,981868288160776281),(1642,117570471175457090184601610),(1643,12322906976431257542726),(1644,1094501167718318230),(1645,8633859946850014077069),(1646,119857237205085),(1647,133054732345422),(1648,103371644007166285533864018),(1649,8634112154473641828406),(1650,1058470170803527855),(1651,121510666248348),(1652,1026944424327389329),(1653,103366643630231),(1654,1085496717980590253),(1655,1693417237471961161),(1656,1053944579802652841),(1657,1094475326912929942),(1658,96768768688143),(1659,13060817284972170494034),(1660,100059584921630),(1661,990912328639144093),(1662,1035946675981107400),(1663,119853277749278),(1664,1094503917571219657),(1665,1008921775722152029),(1666,4243142982560129671199),(1667,8412557572458243481754),(1668,927841582420713487),(1669,133605830852786),(1670,120406858768467),(1671,73450914556265487358607560),(1672,13208386729564038815782),(1673,96768767614991),(1674,119860794867915),(1675,103916131229846),(1676,990890335050899596),(1677,4219253764885110406635521900691482),(1678,1080990919329906854),(1679,8707921672960638042284),(1680,12617969311017995788313),(1681,599230686903766707126462054422),(1682,8043618185727237677083),(1683,13355924648408021327914),(1684,129205234262191),(1685,1058442681200779430),(1686,130307833028780),(1687,968375087236792473),(1688,1094498966815842487),(1689,8966171564952333508777),(1690,1540284404713799750),(1691,8412728729038313152669),(1692,1089970077414260853),(1693,124806650757288),(1694,8597025012095827361942),(1695,16242311285),(1696,1099011914909573335),(1697,123615100178952994481725446),(1698,990912328102273181),(1699,8929246551607455588502),(1700,1085463728873414798),(1701,8412710711340798935190),(1702,126458870415393),(1703,1080993118353236138),(1704,120410617364555),(1705,118209849516210),(1706,1040432681274720431),(1707,69823878640316744065187990),(1708,10551893412126692392977),(1709,8523382168583667310797),(1710,8043600154838469697559),(1711,113813212414094),(1712,8375664084311025746090),(1713,1085463728604979342),(1714,100059517812766),(1716,828762948495548566),(1717,927840490828922958),(1718,8486430115490425069607),(1719,129205234262062),(1720,8265123242997524987979),(1721,127005942538286),(1722,8264979098121628237856),(1723,127005874397230),(1724,599232802376341099175820443793),(1725,1008905284121591904),(1726,1035926881885814886),(1727,1094495120404390089),(1728,411077715929231053555777641852316439298054),(1729,66497783078335928956305556),(1730,1094503916765667511),(1731,67133518563449852033142546417290903586),(1732,8892393620597305114769),(1733,1441184869798633497),(1734,123159127375905),(1735,981897980947316763),(1736,1008919572671488015),(1737,4543799557155107736773363735101585),(1738,7626473247822523187733070201815074),(1739,12986944727088460570656),(1740,114910240563337),(1741,104576031409769848825667615),(1742,1540347076943732806),(1743,126454038577185),(1744,1099011913835569335),(1745,10551803340134145040398),(1746,14942159963120948469775),(1747,1053965465220816927),(1748,7969961801733878521992),(1749,133605831139515),(1750,1062978718233125037),(1751,129206173704365),(1752,11585037196439035723823),(1753,72845455256526777952116878),(1754,828762948696719399),(1755,128657893703713),(1756,34456821090474779031453702),(1757,130872972157180921396854798),(1758,86441553765684210439553055),(1759,247607957051781782249547227151),(1760,34458075608699324796076104),(1761,133051376902172),(1762,100066027577372),(1763,34456821090472030252384262),(1764,15201558319750625820704),(1765,1855534179673374752),(1766,1094503364862263450),(1767,53332421566496),(1768,222849156487367541195838406662),(1769,353),(1770,53332488675408),(1771,16241279009),(1772,481935743771074586),(1773,1711431636585504828),(1774,113260167282749),(1775,65288746528713412862705809),(1776,16107962401),(1777,1825612478804273427332050008104975),(1778,8195034411022887072626795648139296),(1779,11142045110595588571147),(1780,1058442131310518414),(1781,12215058489),(1782,65889777844154731103076358),(1783,119857237147681),(1784,15975961310911032188942),(1785,86441406191725022686732313),(1786,824254950418817166),(1787,8929160991461878939726),(1788,14462706763836066160646),(1789,1085492866602901649),(1790,15369650290),(1791,1089970077414260850),(1792,16107405345),(1793,981863890114289680),(1794,16107405373),(1795,1080983767805583387),(1796,37887480728195765903539943364824760456),(1797,547232368480420023590592848008),(1798,53332488683552),(1799,14315123792500383612962),(1800,127005942538409),(1801,15101280346),(1802,287),(1803,25233760344),(1804,17044175241230),(1805,8043744286519219970071),(1806,11843201539279130247199),(1807,102266795671609),(1808,247617327739620402908436430882),(1809,96722773211589328304013344),(1810,1441283834368196640),(1811,66498483964537087903039633),(1812,83568857112606),(1813,16107618361),(1814,16949685320931284633034605010952142854),(1815,1693410641006223415),(1816,13208332681419566997542),(1817,2028404384168011874736454016098319),(1818,851283145185796126),(1819,113261912113209),(1820,539769061058762446553242501160),(1821,72538648572195291275821096),(1822,7674566190327541407759),(1823,16242188402),(1824,16443449524),(1825,175925820317728),(1826,1026919682966642856),(1827,108203104088588605979025455),(1828,16241279072),(1829,1080992565912002603),(1830,927843781712404495),(1831,321),(1832,101167352135833),(1833,12987588775371487281240),(1834,1630361895557537869),(1835,131953476337832),(1836,1080990368231252039),(1837,927825092632322126),(1838,981883686357368922),(1839,4026990640),(1840,927827291655610446),(1841,7932928700348474990728),(1842,1396172513025007638),(1843,68916704736807853516595336),(1844,8670987648569691291822),(1845,7600878297069910605872),(1846,8855477611153751400598),(1847,1008925627301560472),(1848,123159932780577),(1849,131955220144143),(1850,53332488618016),(1851,1040450275608486038),(1852,7933045805483725889684),(1853,8265109735504090431638),(1854,1094501715326394523),(1856,481917599077490714),(1857,12550840477),(1858,1558298803491717194),(1859,1589833896957722674),(1860,4026990624),(1861,118207567044691),(1862,8265105214309727010905),(1863,131956429471833),(1864,118210050850999),(1865,133606435250331),(1866,133605092688055),(1867,120411020517559),(1868,1855546824661360700),(1869,1053962723153895575),(1870,1035946124346056878),(1871,16106922017),(1872,1040455772025577647),(1873,11807006180546168946720),(1874,116010759012502),(1875,1966304),(1876,103366643867802),(1877,103910358843423),(1878,1558357077607989274),(1879,6789108968389319205000),(1880,115458788040793),(1881,1085468127255675049),(1882,118210050842790),(1883,120409074098346),(1884,1058448729051619482),(1885,10469777441),(1886,517964540790104090),(1887,126450683093025),(1888,102814739865633),(1889,2129861005282272539491378930221090),(1890,203417369329699),(1891,12618036865563303231567),(1892,4787230566592869173743951543910560),(1894,436899195660795935),(1895,15827824379233628250182),(1896,1010265461218782103974638534688),(1897,12765664862997775466522),(1898,7674696810111240904840),(1899,132503030800430),(1900,1504280895925338182),(1901,93469629595694),(1902,10551929466763308425241),(1903,27506087995559712257204238),(1904,12765664863547799822362),(1905,960756330244685100811729256480),(1906,52174349017582079009859655311515041832),(1907,8707921672962785812686),(1908,12684034080),(1909,371),(1910,11806974655902626807840),(1911,13208337187768711700553),(1912,1540278906819698713),(1913,343),(1914,47834259308566),(1915,311),(1916,7785513020),(1917,391843406298734618),(1918,10551893420373029634070),(1919,335),(1920,199018785882147),(1921,12415631392),(1922,11806974655894640771104),(1923,10201014302),(1924,1585320401255989280),(1925,83015275634714),(1926,3221479453),(1927,579412764798945852448534831245),(1928,8117288054694580789388),(1929,119303521927200),(1930,1094492921246458006),(1931,8744765601171123798112),(1932,8486322025807343861928),(1933,963137299869344482792659181591),(1934,282280554353321082217820389410),(1935,4026982432),(1936,32988570312721),(1937,17594266632206),(1938,8670960626971792859293),(1939,53332421509152),(1940,1026924631440031901),(1941,8634112156672665083962),(1942,856727655831627959765636988954),(1943,7018293144695921571928420030791706),(1944,53332153073696),(1945,995409880751382726),(1946,1288108110657085466),(1947,53331682918429),(1948,463919145969901590),(1949,66498631741153310279942292),(1950,1080990362124509283),(1951,131956427989023),(1952,16107372577),(1953,1080965627676819609),(1954,91277847448039477437923375),(1955,8670996655769617293516),(1956,16617236411973846406574649498386112518),(1957,1085496716705767622),(1958,85214298890254),(1959,78617229123610),(1960,1094503914618085530),(1961,3579082724900979597339),(1962,16107307041),(1963,13651108578535833821239),(1964,53332421566544),(1965,1026941125859541149),(1966,30225580672271335360290833),(1967,126454307012669),(1968,131951059394575),(1969,16174481441),(1970,63229167149147),(1971,97318255058982),(1972,8670987641972487307438),(1973,3357573164581626568726),(1974,1058466323049865367),(1975,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f744ea8dcb1c19 0x196440182530556 0x202c3028dc50fee 0x37221d2c0cb013e) (w 0x185e39989e50dea 0x2b14181864d0ba1 0x1ffa2e8c3a50616 0x28bc30b845f093a)) (q (w 0x110c065809f0cb2 0x17444ec86210c3a 0xe9440586051b8a 0xce437989b50ab6) (w 0x371432c88030ba2 0x31c36f880b0c0a 0x32e40586591006 0x290418583031589))) (q (q (w 0x21c6e18a2f091a 0x153c5b580cb08c2 0x33440bf80b71d62 0x31c26e84b5097a) (w 0x2b1468189ae874b 0x200c1d280cb101a 0x123405a82b9010a 0x1e46e287d30582)) (q (w 0x1e451587d280f3 0x20344288dc50582 0x1e606383a50196 0xa8c436886305e5) (w 0x260c11f827b02c6 0x2ee47448b350dc2 0x34045c440c78626 0xdd42068c3b084a)))) (q (q (q (w 0x23e459740cb8076 0x32e01d80cb14de 0xe963a2871507f9 0x25143aa862919ed) (w 0x10961d783ad0cd2 0x58c0b38d271081 0x23546ec88a2891b 0x14442228b0689bb)) (q (w 0x174625e8bb6888b 0x252c38b876d16a9 0x11e41c48ec28c0b 0x24d449b828903e6) (w 0x157c1e98e8916de 0x22744228dd30ab6 0x185e26782d702a2 0x11e41c484171d85))) (q (q (w 0x24dc4a1828903e6 0x3a246288b6f126a 0x5442a7889d108a 0x5463f884cf05ae) (w 0x2dba30bc6170fe1 0xb82169c23905a6 0x185c7244629829a 0x3dc78781168c2f)) (q (w 0x43406c464d82aa 0x258400a84b500de 0x141c2948c031c1a 0x3dc0aa89570c9a) (w 0x193625e88be80df 0xa6c4468a9911e5 0xf6440688cd00de 0x227445b85190a16))))) (q (q (q (q (w 0x185c42f88e911ce 0xb044a5876d11b2 0x375c482830b16de 0x197433584cb1c7e) (w 0x23642ae894308e6 0x103c1d3892d136a 0x12402188f5086a 0x375c32b889d0346)) (q (w 0x217c47388451c7e 0xb24149887680df 0x38fc46c88bf06ea 0x375c46c855103ce) (w 0x1b7e49689b51c7e 0x156c398850d0349 0x375c49689b511b2 0x7e42e747159c7e))) (q (q (w 0x165c10d8a810ae2 0x22fc1ba88ef0b36 0x10841a583890e2a 0x1c9436f855b07a6) (w 0x197400187550e36 0x26d402e88d91b4a 0x1db40848ab5125a 0x103c1d383f31296)) (q (w 0x23d421a841106ba 0x10c5b789050502 0x195c44e81a30092 0x239c4228e3f1bae) (w 0x2232037c06f10be 0x30d44ae880d19f6 0x1ca447980030086 0x2334228829b0e4a)))) (q (q (q (w 0x217c473889d108a 0x11b428684431bae 0x1d0424f849b0156 0x10441ae87310ce6) (w 0x26d446c855b0a0e 0x86e71f8dd7125a 0xa0671f850d11b1 0xa0446683b9187d)) (q (w 0x156c10d88bf06de 0x26d46eb88d911d2 0x38fc208840f125a 0x86e47a84350c2e) (w 0x185c474836f187d 0x103c46c83b90c9a 0x15c621a8e3f0822 0x1cc0098e831bfd))) (q (q (w 0x38440681551b66 0xa0455c84f3111a 0x8d410d8571119a 0x185c20783a700de) (w 0x23d421a892d0e56 0xb0477480d480df 0x24c068806700c2 0x320c446880d02aa)) (q (w 0x19cc46c86170f52 0xd438b809f125a 0x86e71f8dd700de 0x25f40308c030225) (w 0xa060aa809301a2 0xc6c754881118ad 0x239c44e88450616 0x2a843cc457190be)))))) (q (q (q (q (q (w 0xb04033807b00fa 0x368c446857113da 0x2334140880d01ba 0x185c46c88e90436) (w 0x195c42f889d0346 0x1c5c04f88e7108a 0x1bc01a812701b6 0x24b43398e3f1bae)) (q (w 0x236425a8bb680cf 0x3aba10dce3f1bae 0xc2c03089ed0582 0x55404981150226) (w 0x156c283821b101a 0x27c06d8067096a 0x1bc01a8717024e 0x38fc6eb88d90c2e))) (q (q (w 0x19e49689b50ce6 0xd6a037c0930c2d 0x317400a870108d2 0x27b416082d1019e) (w 0x286403781150616 0x8d4654809f11d2 0x211432b889d0346 0x13c09380db11ce)) (q (w 0x185c0aa867310be 0x250c20c8417082a 0x156c2838067115e 0x375c49689b511b2) (w 0xb04774406f9c7e 0x24c10dc0d3022a 0x23642ad850700de 0x36c654809f136a)))) (q (q (q (w 0x19c457804f024e 0x19cc71f8dd710be 0x1be30b8155125a 0x1f046c984690e05) (w 0x39d47a9830b082e 0xb042838c031d12 0x24c4be80d30436 0x23a40aa806f096a)) (q (w 0x32a404f88d90c2e 0x195c44e81a30472 0x49c06d88e7108a 0x217c03388af009e) (w 0x24b43398e3f1bae 0x23418d802a80df 0x1c0c28c8c5d0cf2 0x105c6a186690cba))) (q (q (w 0x29e41ff83810022 0xae06e8237009e 0xc843298475011d 0x39d47a98417050a) (w 0xe9c28185071c1a 0x203407088cd0056 0x49c11c80db00de 0x22bc0278ca90346)) (q (w 0x1c644fa86ed00ce 0x2ecc32b86930ce6 0x2274422892d1282 0x236405e885f11ce) (w 0x17430b8e3f1bae 0x22744228f5c8057 0xac3e88dd711ce 0xa0a015c82b10be))))) (q (q (q (q (w 0x2d6c79b8e890d26 0xaaa033c51f125a 0x1b54051898305d2 0x322c17f406f8cae) (w 0xd411782350102 0x260c38b86ed01b6 0x23604f802b1766 0x26640aa80390fa1)) (q (w 0x11ac5e181131362 0x179c58483df07c6 0x103c30283a7078a 0x23cc2a788e7108a) (w 0x105438b801f006a 0x20344ca8471070e 0x375c4c188cd01c2 0x2c1c4cc8dc0811f))) (q (q (w 0x23c457804b1b2e 0x11c44ca850d070e 0x23cc4738845119a 0x1c5c00f8bb30e8a) (w 0x1082047cdd71306 0x1a9c335871d0072 0xe1c2f384750e06 0x383473a85cf0ca6)) (q (w 0x33ac28383a70616 0x3a6c54683f30eb2 0x239c44e8845011e 0x2340e388f311d2) (w 0x1e5403b808300fe 0xd44a5876d1766 0x27c4c18717003e 0x1be201ccdd71056)))) (q (q (q (w 0x392401580390102 0x1de16682ac8073 0xb041648a4910ed 0x2234189802b1d12) (w 0x27c094882a811b 0x9840228a26811f 0x19ec15488af04fa 0x49c05480351656)) (q (w 0x25b444e88451306 0x368a06ec6570daa 0x348210dca591392 0xa2c4f742818986) (w 0xac7768ea28507 0x140217fc2c91bae 0x12f445f80f508c2 0xf163e08f1e8637))) (q (q (w 0x1434406831b1199 0x39d428389431e6e 0x2854149431b9bae 0xb04015814f10ee) (w 0x302c446803916de 0xe66eb8bb30dda 0x37da238c3891311 0xe9c20a835d07ea)) (q (w 0x1314144894888eb 0x24dc32081f3070e 0x1bb408489150672 0xeb46e845719766) (w 0x2a44798b151812 0x227442282ff0592 0x3042302c0271bae 0x21dc149808d032e))))))) (q (q (q (q (q (q (w 0x49c38b808f0c0a 0x14c457882b0806 0x2ecc3768dd70056 0x24b4339894b1372) (w 0x1314706408f806a 0x10740b58b0b0e02 0x31544e2823d083e 0xa4a302cbb30dda)) (q (w 0x3744774617832e 0x20ac0d6859b177a 0x223418581f30d92 0xb244cb8c090672) (w 0x8c40bd861710ee 0x2ad43378213011e 0x315401582350212 0x18143e88bb30dda))) (q (q (w 0x239c6eb831b0072 0x32e2047c845113a 0x2ef42e781270042 0x265c15680a90c92) (w 0x6b40d0882b0c82 0x223418581f30d92 0xb244798c090672 0x239c44e884505fe)) (q (w 0x19bc48a802b0426 0x19cc4a5876d0212 0x1bb46eb8c55125a 0x304404640dd9766) (w 0x22bc1498151016a 0x21dc30b823100a6 0x1f44047847501ba 0x239c44e88450c0a)))) (q (q (q (w 0x8d418d8dd70056 0x167c208402b8072 0xdc42f940398462 0x23e77f8cd6811b) (w 0x23d4015865911b1 0x3761028d608057 0x260c74482e91265 0xbfe394853682a3)) (q (w 0x8b46aa80dd0601 0x2d456340dd832e 0x3a409541e983d2 0x11d62618b228637) (w 0x5a29bcab10c39 0x19643f7459f845a 0x19361298d548be7 0x19e601f8ba51ab1))) (q (q (w 0x2a3a33dc3190dc1 0x96c535854109da 0xf5c17744ed8c46 0x96c36a8675153e) (w 0x1a4e661802a87af 0x1b7e1fe855509e5 0x1426284850b116d 0x2c621d2c3a50ab1)) (q (w 0x10a62148d5f005e 0xaa2acc5e5050d 0x2db454746f99352 0x2f3a104c25b0412) (w 0xfc432471598d2 0x250c40f471b8f72 0x1ea605185f28ecf 0xa3a2fcc5f90c0d))))) (q (q (q (q (w 0x187c015428f8b16 0xbbe56e82ee8c3f 0x18f218dc04f0635 0x191c51147d1890e) (w 0x252c3b685cb160e 0x1e6c0154647875a 0x1f4e66c802a8f37 0x186c574863d10b1)) (q (w 0x156a3f8c2751162 0x380448247ff9d62 0x1e2401c88b12f2 0x196470048098266) (w 0x3c8a408cbdd101b 0x2d4c43d482b809e 0x1f2a422c82b1142 0x266c40a484d827a))) (q (q (w 0x20a417c88f090bf 0x21de0fb86a485f3 0x1ebe3d981390f5d 0x1ebc0a6813d0fa9) (w 0x5940b08a52829b 0x13c1f647af82c6 0x22363118a2287db 0xc4c178489d8896)) (q (w 0xebc27a48af81d2 0x2ea41ff43af81ce 0x23361918d3a917f 0x23665e48631161d) (w 0x6a412d82c31dc9 0x23a61228d2a91cf 0x23be20d892b1ab1 0xaa479ca030055)))) (q (q (q (w 0x99c015445f88be 0x9b6136802a84cf 0xaa318c6310055 0x1864015461b8c36) (w 0x187630e802a8c33 0xaa2b9c5730055 0x18242bc427584ea 0x115622a802a8af3)) (q (w 0xaa22cc4590055 0x1824233445d88ba 0x1196232802a88cf 0xaa231c4630055) (w 0x1824319427184e2 0x9de30482768c67 0xaa139c2730055 0x18242bb48f59566))) (q (q (w 0x23ee577802a8aef 0xaa495cb8d0055 0x2f24015494995c6 0x25965f3802a92bb) (w 0xaa48dc91b0055 0x2ba4015496795ce 0x25ee5e6802a92ef 0xaa47bc8f70055)) (q (w 0x2d9401547778eee 0x26a65b8802a9327 0xaa4d8cbcb0055 0xbf4015485790ae) (w 0x27265d1802a85fb 0xaa42cc8590055 0x34c401549d5998e 0x2866685802a9407)))))) (q (q (q (q (q (w 0xaa513cd0f0055 0x182469f4a539a82 0x2a663048d3894c3 0xaa558cb3b0055) (w 0x2fec015497592ea 0x2ae6699802a9567 0xaa568cda10055 0x2e040154add95c2)) (q (w 0x14d629a802a95c3 0xaa1cbc3970055 0x275c0154ae39afe 0x2b9e6c2802a93af) (w 0xaa574cc7d0055 0x2c040154aef9922 0x2c66626802a9603 0xaa4f3c9e70055))) (q (q (w 0x1824567496392c6 0x2cbe3048b56959f 0x2e52587cb0f0055 0x30540154b3b8c12) (w 0x2d5e74a802a96ab 0xaa554caa90055 0x22c401546118c22 0xee01d802a9163)) (q (w 0xaa296c52d0055 0x2d14015495b92b6 0x9ae135802a968b 0xaa292c5250055) (w 0x182466f4b659b9a 0x2b96572802a96db 0xaa5b8c6091af1 0x306c0154a0b9416)))) (q (q (q (w 0x2e363048f2c9703 0xaa02ac0550055 0x1b2c01540c5818a 0x27ee4fd802a8d97) (w 0xaa5bbcb770055 0x2f3c01549a19342 0x10ee21d802a972b 0xaa5d1cdab0055)) (q (w 0x32c01542018402 0x2e96749802a8197 0xaa402c8050055 0x182445a4ba998d2) (w 0x2ede3048d46916b 0xaa06bc0d70055 0x1fd40154bbd9ea2 0x2efe78a802a8feb))) (q (q (w 0xaa5e1ce7d0055 0x18246914af995f2 0x14de29b802a8c13 0xaa38ac7150055) (w 0x33cc01547f18fe2 0xae46c802a9793 0x376246cc9791115 0x117c51e4bcb8a2a)) (q (w 0x1536164854c979b 0x2dba5e7c6230c81 0x15ac6174be59bd6 0x12f44604be79296) (w 0x2fee0bd8a9097e7 0x9646d88289151d 0x12b2609c6570cea 0xb1c1da4c159d4a))))) (q (q (q (q (w 0x3a0260dc7ef10ea 0x12c0954c2f84b6 0x30fe6f58850986b 0x1fdc25a814b16b5) (w 0x31160e385d28297 0x181a626c3531cdd 0x8d42f28875086e 0x16b41908f0d0ca2)) (q (w 0x12d461f44379642 0x21ac4098437187f 0x1e54311863f0296 0x21bc3fb8bb30f0a) (w 0x196443a414b896a 0x1ba41218650886f 0x325443a42438c46 0x188c0a089050c7e))) (q (q (w 0x2ecc08b87850616 0x30dc1ee83e107c6 0x21bc48e84db0a56 0x3dc21b886b096a) (w 0x214208bcc3f0296 0x24c1d180cf0582 0x27c67d847f09c2 0x12d47068c470a0e)) (q (w 0x52c07b843710d6 0x10dc435814102fe 0x3b4a08bc117187e 0x39c09383a38046) (w 0x38341c085090cba 0x19cc1e180ab1286 0x21aa1eec92d0e56 0x12d44ca84370282)))) (q (q (q (w 0x21a4409843710d6 0x45e409811707c7 0x170c32881f70cd9 0xb5431c83131772) (w 0x218c417886d05a2 0x38345d9879510c2 0xe2425a843710d6 0x18e6311863e89c3)) (q (w 0x1bb44308c0909c2 0x249c25a8bb30f0a 0x12d45d987450282 0x45c409843710d6) (w 0x13861278b20822f 0x18721b4c43706d1 0x33a42b34927810a 0xb7204ec09d021a))) (q (q (w 0x1b457d410d8522 0x1b600a8c5b005e 0xbc590809d01a1 0xb76129861c813b) (w 0x302257dcdeb0355 0x3a22628c3691bd6 0x21841b48c698626 0xe4696860698fb)) (q (w 0xe60298435081e 0x27aa3a6c74d07f9 0x15bc2e94c83806a 0x5b40ee8f18990f) (w 0x1e5e3cb86409917 0x6341544c918592 0x2044eb418d8556 0x21bc64ac6f91162)))))))) (q (q (q (q (q (q (q (w 0x34245348846997b 0x21943658a67006a 0x121c1ad83b9077a 0x14d430e835d072a) (w 0x1fc04288130966 0x14041d380db13ce 0x117c437836912b6 0xb7631082dc872b)) (q (w 0x218418c8bdf05e2 0x352c29587f706d2 0x36c4098125013e 0x1d3c33a896d08be) (w 0x21bc26b886b0ab6 0xe5428384b506d2 0x2b0448e8c50890f 0x1bd422f8861090e))) (q (q (w 0x135c435855b0e9e 0x141c25a836910de 0x7c57d4487872a 0x27c3ed81250252) (w 0x13e41ef89d7123a 0x1bd4431882f10da 0x156c3a7868b12da 0xda443784d710d6)) (q (w 0x204c1ca8507096a 0x15d2243c4871362 0x32f422f874b1eda 0x2eb227cc4870a6a) (w 0x1e542ae855b098e 0x21b45d984c78e8a 0xe54283836910c6 0x15cc1bc837f0b82)))) (q (q (q (w 0x2dc3ed84f911ee 0x20430e8621197a 0x1b2e22f84870a6a 0x1b2c3a5c43710d5) (w 0x25b448888128d97 0x141c1b486530f3e 0x1fdc18c8535013e 0x32f42ba83731806)) (q (w 0xe54437848711ee 0x94c00e8812908f 0x218442386210c3a 0x117c431882f10da) (w 0x2b2c4358c030fee 0x23dc65e857506e6 0x1b2c1ca886f090e 0x121c29a86cb1d36))) (q (q (w 0x2784093401d89f2 0x19ac3918045034a 0x2ac38188b718a6 0x157c1e98517072b) (w 0x20bc43681e712e6 0x5fc274836910c6 0xd545134487803a 0x188431f892b0b5a)) (q (w 0x245424d8443161e 0x121c3a2874913ca 0x740bf857313e2 0xe52243c54f07e6) (w 0x27c47988973082e 0xda4431882f10da 0x153c00e817f09d2 0x3b1a1cac92d136a))))) (q (q (q (q (w 0x27c41ca81e708da 0x153c00e817f06d2 0x21c449689b50e62 0xe563a58861090e) (w 0x2c3c1478ced1439 0x16d41ad845912ee 0x246c0db8875178a 0xd8c43885730d26)) (q (w 0x5fc437839506ba 0x247461f4395803a 0x1d8c0c5448790de 0x145c48a83b089f3) (w 0x3834084894307a6 0x218c436858d0c46 0x10dc43584b506d2 0x111c23c8a228d97))) (q (q (w 0x11e61c48eee888f 0x9ec3c1831704b9 0x2144368860f0c7e 0x111c23c87010c46) (w 0x20bc436887119c6 0x250c70683d310c6 0x10dc43584b506d2 0x4243be8ab5122a)) (q (w 0x111e439894113ea 0x21b428b86230761 0x10dc43584b510c6 0x112c50043b187a6) (w 0x2c2c31184f88e97 0x111a27cc86310da 0x106c43286cb1e8e 0x138c08b81550f72)))) (q (q (q (w 0x52c437848702fe 0x12d41b4894307c6 0xec208bc43710d6 0xd443928b830ad6) (w 0x250c48a863f0712 0x1df443183c910da 0x188c70685170212 0xda425a886b132a)) (q (w 0x10dc08b8c3d0926 0x21cc5e288748297 0x1c945c185690296 0x1df431f838906a2) (w 0x250c4348517122a 0x124c4ca8e0d0212 0x21b425a8c3d0c46 0x10dc435836910c6))) (q (q (w 0x5e208bc1170792 0x1ec08a414b837a 0x11fc23341bd8606 0xf2614682768763) (w 0x195c3768a8907ad 0x3d5a1ebc3131766 0x54c5b743e38ef2 0x119e2408466888f)) (q (w 0xce2243c09f1b75 0xd642f644e38592 0x13044c443598ada 0x1b2e4db84e28bdb) (w 0x5a3bcc5b10c81 0x19644724847999e 0x8840bd85a491ef 0x24462c38585009e)))))) (q (q (q (q (q (w 0x26de4cd8b2b1c31 0x33ea4c0c2c11301 0x1d7c41149e18a4e 0x289e20a85669047) (w 0x299e2c4858514e9 0x94c6308ef71045 0x5d452986a913f6 0x2ac4437817102ee)) (q (w 0x1aa2411c5850b16 0x1fac04f80b9093e 0x214416082d70572 0x277c0ba817702e2) (w 0x3a5c74646a98212 0x5c40bb86a9096a 0x3aa53ac8f702ea 0x161453a835d0b46))) (q (q (w 0x9bc47b88d10b0e 0x39443f540eb9046 0x1faa53ac2c105ae 0x3a3426784ad016a) (w 0x94c53a8851096a 0x288c3be84430c1e 0x35f4470856b0212 0x2a6407589ab199e)) (q (w 0x23442c485870b0a 0x5d40b8882311ee 0x219c5f340eb82ee 0x71c18f82351312) (w 0x154c19c8c5516de 0x1bb426586410f16 0x4245d98851122a 0x208c47b88d1107a)))) (q (q (q (w 0x16242c28ccf11c2 0x5dc63088231532 0x219e0ba80eb02e2 0x3d9c1d3874d114d) (w 0x23842ee820314ce 0x27c258835d0e72 0x26e425a8e8d055a 0x252c42881850cde)) (q (w 0x5c5698d7d0212 0x161c2c28c6110ce 0x3ac43788f70b12 0x5dc0ba81711046) (w 0x92c22387c881d7 0x80e47b88d1046a 0x181c20a878b1e4d 0x3ac46285870406))) (q (q (w 0x31842c488f711a2 0x5d40bb8171053e 0x23dc14988d08407 0x1614101886f1356) (w 0x244465d42038b0e 0x305c32088a71312 0x132c18f831d122a 0x29ac08486c71d1a)) (q (w 0x5c441e865710a2 0x2344286817502ee 0x111e00b88dd11ee 0x1e0c3c583d51ce9) (w 0xc7c18e89150c82 0x29ac5288109098a 0x20f454c844710a2 0x3ac462850d112e))))) (q (q (q (q (w 0x5d40b888f711a2 0x1faa075c20302ee 0x5c463082d71456 0x3ac160817502ee) (w 0x3ac13a89fa81d7 0x27ec0448dfc81d7 0x111e149886e8407 0x29ac283858d0412)) (q (w 0x2344189853b118a 0x96c223420991ee 0x1774470856b0c1e 0x4243be8209038e) (w 0x16242c282031532 0x3ac44288f711a2 0x16340bb817502e2 0x13142658bfe8413))) (q (q (w 0x186c3548a6b04b2 0x2a441298239046e 0x15ec2c5858514b6 0x23dc4688897107a) (w 0x2b4c47081d10626 0x22142c480171a3e 0x5ec0ba817101d6 0x23742d1835d0b4a)) (q (w 0x111e2c285870412 0x21bc63083d70405 0x82446e84471356 0x3ac44285870b0a) (w 0x23940bb817502e2 0x5c66f8865681d7 0x5d63d180e90e6d 0x2d8a0bbc4431de9)))) (q (q (q (w 0x320409842038866 0x82665789828263 0x1572098c12d0261 0x104a1ebc7c51c06) (w 0xb240a84413874e 0x129426a895e888f 0x3ac1ad44a581d6 0x15ee075891c86b7)) (q (w 0x12aa2c2c0eb157d 0x3ac4e844ab81d6 0x16260758ac28b0f 0x257a2c5c0eb12b1) (w 0x3ac59045a381d6 0x1cde075895c8d53 0x23e20bcc0eb02f1 0x3ac601474d81d6))) (q (q (w 0x1dae075876a8f17 0x27da3acc0eb0eb1 0x3ac55b47c981d6 0x208e0758ce88fd7) (w 0x2e2241ec0eb14dd 0x3ac6a5486781d6 0x22160758d5690df 0x30da44bc0eb13ad)) (q (w 0x3ac41b48a781d6 0x23160758aa8906f 0x307a308c0eb0c21 0x3ac2a548d181d6) (w 0x9ae075826a8a97 0x2b2a46ec0eb1bf5 0x3ac69b48e181d6 0x23de0758c5a91cb))))))) (q (q (q (q (q (q (w 0x382221fc0eb087d 0x3ac79448f981d6 0xce07580329223 0x28ca48ec0eb1c89) (w 0x3ac4b0495981d6 0x257e0758b9692bb 0x1624b0c0eb1a0d 0x3ac416405981d6)) (q (w 0x27460758b50905b 0x255a4ebc0eb1909 0x3ac065495781d6 0x27de0758ba88197) (w 0x3d1a4fdc0eb1eb5 0x3ac38a4a3381d6 0x14c607585308e2b 0x1382015c0eb0055))) (q (q (w 0x3ac03644e181d6 0x276075809c80db 0x3252533c0eb1ccd 0x3ac26b4a6f81d6) (w 0x3ae075814a89af 0x114203bc0a700ed 0x3ce477a846b169a 0x260c00f804b06c6)) (q (w 0x188430e40a78e2e 0xcc442483028297 0x1a7c3af446b8616 0x3047a480c29093) (w 0x1f0419c4a7587a6 0x100645f84009513 0x318a45fc2a516dd 0x5a54cc343068a)))) (q (q (q (w 0x21e41a28341020e 0x71c67a8402820f 0xcfc49685d30e32 0x53a554c3450682) (w 0x1c6420183fd00be 0x1ef41a0833f125a 0x17e55482350496 0x24b438c8a79102d)) (q (w 0x17c00b8341067e 0x30ec448405f911e 0xc04755889487fb 0x71c40b82c90cb2) (w 0x9d41a083450ba6 0x2ac638f861c9553 0x190c25a84bd07f9 0x188c54c8a370f0a))) (q (q (w 0x17c32c88950592 0x2b440b43fd9552 0x184c3bf8731166e 0x1dfe1a1834504b6) (w 0x50439382e90671 0xb243af8659112a 0x1ccc37a896d0daa 0x205c554c0ad166e)) (q (w 0x224a55bc3fd10f2 0x5046ad80351dbe 0x15ec44a84271abe 0xdd41a1834109b2) (w 0x24543224abf9876 0x95411e869b1312 0x276c3b887890f7a 0xd1c419803500a6))))) (q (q (q (q (w 0x30ec25a81070b1a 0x224455f87df058e 0x17c1fe8879156e 0x37c64087fa820f) (w 0x10d449e815f01b6 0x10442428489082a 0x225408385a31abe 0x28c61d84b506ea)) (q (w 0x224455f87df0272 0x17c1fe8879156e 0x41c4688ad6820f 0x4e405181751126) (w 0xd0c1a08abf0fbe 0x30ec1ba83fd10f2 0x205c02f8ab71122 0x41e4888d2880bf))) (q (q (w 0x57e3c580f50229 0x282c6768b73051d 0x5d622f8573161e 0xa3e7768c0910f1) (w 0x2a640ba8e851125 0xa3c37689c1146e 0x22641a183410592 0x239c605417580be)) (q (w 0x22521a3c3131812 0x2a120bac65902ea 0x21e21fec343068a 0x1ef41258b7d1c86) (w 0x1ccc01a803f0dea 0x22440568b37159a 0x196444a814102ea 0x17c44c8343067e)))) (q (q (q (w 0x30ec55488908913 0x15cc60289f68ee3 0x234661488369067 0x22444498375077e) (w 0x20cc12d877f03b2 0x22641a183450ee2 0x1224447821300be 0x78c14e810683b3)) (q (w 0x17c44c81d910f2 0x2b340ba8890820f 0xd0c19f8b7d006a 0x22420bac05f1132) (w 0x12d43ef89e3157e 0x37c3b883111202 0x1fec099817510f2 0x1224447833f020e))) (q (q (w 0x2a6451c828e820f 0x78c30088f30592 0x1ef409e805f1132 0x21e2083c1070496) (w 0x2fda083c10703b2 0x3a405684f51412 0x39a461d88931122 0x41c1a183411066)) (q (w 0x17c44c857305ca 0x76677f8a7882eb 0xd0419f8175111e 0xff20bac1071096) (w 0x22520bac1751dd6 0x238456687fb026a 0x273c1b888910f16 0xd4240883d106e)))))) (q (q (q (q (q (w 0xefc4ab8aa10a06 0x17c44c8343067e 0xd6c2458714826b 0x15cc4b28bc514a6) (w 0xd0419f81d8851f 0x30ec1ba88d083b3 0x3e409a43fd877e 0x41c42581d9111e)) (q (w 0x32209ac17510f2 0x5220bac343067e 0x162444a8bfd0a1a 0x12d41a183410af6) (w 0x22441ba8c3b1e96 0x224c02f889902ea 0x764447405f826a 0x205c083884b00be))) (q (q (w 0xd0c1a2888c80bf 0x224c05b8534820f 0x12d426787df1612 0x196444a83430682) (w 0x237420d87bc826b 0x223c62f8607074a 0x2b8c49585d90baa 0x14a41cb88f51542)) (q (w 0x33ec07b85070f16 0x52622f8341067e 0x21e418989ed102d 0xd0458488930292) (w 0x4d42c987fb0686 0x224a09ac659112a 0x4d42ba8b0914de 0x196444a83430682)))) (q (q (q (w 0x224425e83288293 0x225416481070292 0x17c1a1833f0cb2 0xd0c19f8d3480bf) (w 0x5d62b98a7c8293 0x25ea02fc05f1135 0x196444d41d98ab2 0x1f7c16b81348653)) (q (w 0x226c5ca83bd0af6 0x20144c5413592b6 0x4d419fc43b0176 0x218a09ac05f10c6) (w 0x2d821a2c05f067e 0x1fec31085ef0622 0x187443780db10f2 0x184407c80f5068a))) (q (q (w 0x4d428382730176 0x117c44d805f10c6 0x4d64f981e680bf 0x34ea1a2c5f11b59) (w 0xd161a285e31d66 0x17c4488ef30291 0x225202fc329112a 0x92411841498cb2)) (q (w 0xd0458481488653 0x226c02f88930686 0x49406d8aa080bf 0x273a0a4c09f0106) (w 0x17a1a0cc3b0e9a 0xb0450a405f820e 0x12d42d680bb0c8a 0x41e0cb8c3b185a))))) (q (q (q (q (w 0x25b419e8c1d0251 0x134c2d143438dea 0x273a1d2c3751876 0x3e475c443b8a96) (w 0x177411584108903 0x27243bb83c1164a 0x16fc4a7835306aa 0x1a4c48d81b70cb2)) (q (w 0x28620dbc573143a 0x2be40f2827302e6 0x1a4c0db81970ae6 0x152e13989768913) (w 0x327c39d8b250eed 0x6dc2a5848911e6 0xf020dbc5731236 0x327c58c835b06e2))) (q (q (w 0x83a244c1b70ae6 0x17ec6a7822f02da 0x9cc1e0840b0cb2 0x6dc64f8b1911e6) (w 0x15cc244897706aa 0x12261dd835a841f 0x118c1bb454b86e2 0x2bd41a985a38e6e)) (q (w 0x25ec0db85730a96 0x5e40758c708bab 0x9cc136875303ca 0x2bd432c840b04ea) (w 0x17541aa835712ee 0x83c0db857312f6 0x175632c89c881d7 0x83c07585d706ae)))) (q (q (q (w 0x17bc2d181b68bdf 0x175c1a985d4836f 0x6622d1c20f01d6 0x8ac7b48af91932) (w 0x20b42b9877706b6 0x3ac2eb85a3036e 0x3472075c5ef041e 0x301407587771932)) (q (w 0x17bc2d1835b036e 0x39c09340eb8ae6 0xc8c5b34199808a 0x83e0c98328836f) (w 0x942194c8cd04d5 0x5e200dc01b040a 0xac4445420585b2 0x190c313898884a3))) (q (q (w 0x149c2b345a38c8a 0x8dc11c866c8bab 0x118405d87c88baf 0xad428045ef9366) (w 0x208c2b342b588a6 0x180627b886e8bf7 0x6764b781b10339 0x6c46668c5f02f1)) (q (w 0x10cc64041b183c6 0x123c38f83570ace 0x23d2247c6351c82 0x115c04a4635877e) (w 0x12b42428e7a812b 0x12164fc849c88af 0x36e238ac343002d 0x284c1578aeb003e))))))))) (q (q (q (q (q (q (q (q (w 0x17c4b686d50e4e 0xc2c2968cac8e77 0x14345af8f088e9b 0x1dc64f889948ea7) (w 0xd741ba874102fd 0x30ec1d08c248eef 0x87e05d821e8743 0xe9c603477f94fa)) (q (w 0x232a3dec56b0ba6 0x1cda287ce0d0a1e 0x1f7e2b984630fea 0x1fd643a8e431115) (w 0x1fee5d986ed1c49 0x58445f886d0345 0x195c654804f0442 0x205e02f894b0ce2))) (q (q (w 0x36941118025024d 0x315c62e882919aa 0x19cc42e82ad04fa 0x1fec0a7866f0ce2) (w 0x1664084894b125a 0x21d442188e30426 0x3222416c05f1c56 0x11fc2bd895d17c6)) (q (w 0x39b43f78e7706ea 0x27c051817f165a 0x19cc43a87171426 0x9f4332447f925a) (w 0x10c15682a919aa 0x2a8c11c847f0432 0x1fec0a7866f046e 0x21d442188e30212)))) (q (q (q (w 0x11fe02f882d1c56 0x5fc3fdc09f0ed5 0x12410c873a9097 0x2b438b865716de) (w 0x7c00687088e77 0x1c5c4c18ef50976 0x12ee02f844b0786 0x1c2645e80ad0785)) (q (w 0x16bc2cb83830c7d 0x7c1c88a5490bb 0x251458f84ef09ea 0x17c22584c10972) (w 0x59c718883e90c7 0x2604744416182c2 0x147c18c89ae90f3 0x66466a8508911f))) (q (q (w 0x250c70686730832 0x2ca2448c05f125a 0x9242fc489380be 0x36c0d8424982da) (w 0x17e65098727006a 0x225615589e90249 0x55c6d481bf01a5 0x1ab20dfc09309b2)) (q (w 0x195244cc32503c2 0x380470281270d2e 0xf6c35246979052 0x1a5c1edc103050a) (w 0x27d43488e051086 0x202c58a81a90d32 0x49c47e86ed18ea 0x31d434b81f71052))))) (q (q (q (q (w 0x20a409388fd0dda 0x7ec33487728d2f 0x195400483cf0046 0x27d409284f30206) (w 0x1bbc47e89c10d22 0x7ee02f85150dda 0xf3e28a8b9b09e5 0x270434a879507b5)) (q (w 0xf3e28a83cf0e7a 0x40c27983d1122d 0x1e7c3ca86951382 0x10c28a83cf0caa) (w 0x5c11b804f0092 0x31d40d4823516fa 0x1a5c01a81fb162a 0x17044218e050a2a))) (q (q (w 0x40e465880b1052 0x368a1e7c8d91d11 0x200c59a8673042e 0x202c4458829125a) (w 0x3e406d8e0111b2 0x22b21e8c01701ea 0x36bc3e783bf0756 0x368c01a822f1bd2)) (q (w 0x1dd40ef86ed11fa 0xb0414a81b302f2 0x18741e882b9057e 0x1fc06d8b550aea) (w 0x222c4148087010a 0x3d4700880b01f2 0x6a47198da283bf 0x200c339825903da)))) (q (q (q (w 0x260c3708b35079e 0x20a44718843125a 0x380446c880b1116 0x36c0ef83ab80be) (w 0x19ea0efc0f501f2 0x3e444580db04b6 0x77c43a80f51016 0x25541f2829a87b7)) (q (w 0x14d43e985751466 0x21c042807f0df2 0x1a4677d88bc8cf7 0x20a406d80350cf6) (w 0x3c8c1ed81df10ea 0x3d4408882901b6 0xf3c15186e083bf 0x21d446c888b1306))) (q (q (w 0x1fc06d83d113de 0x77c41480f9010a 0x5a0efc0f51c02 0x6a45a343cf9c96) (w 0x1bd433a833b0672 0xf6e158879887a3 0x235c166813b0a8d 0x135e28384b509ae)) (q (w 0x19ee46b89070a8d 0x4ec34ac52711ad 0x1a5237cc8291c02 0x260c5d98caf098e) (w 0x215c51e85c10df2 0x122c1ad837f09ae 0x20a43f7861d0c42 0x225c04f80b70102)))))) (q (q (q (q (q (w 0x14042838ac111c6 0x131e02f846503be 0x2b42938e010411 0xc4c36542099052) (w 0x20a410488d70282 0x11940ef85010a0e 0x82626388bd1116 0x1d3c263c6f50fe9)) (q (w 0xc4c4e944d783ce 0x1a5623282730c3a 0x222a104c20910e9 0x77c28085070d2a) (w 0x187a104c4650412 0x14141048275162e 0xc1a34ac1df08ca 0x122c31e8569188a))) (q (q (w 0x187c34a88f10c3a 0x14041d3820904ea 0x82623281df0a0a 0x250a34ac7650b65) (w 0x12fc1fccb2307f2 0x22f43f780a50e2e 0x1b8237cc8d70282 0x1cf644588d9195e)) (q (w 0x360c3b9c5271d4d 0x77c132807b02aa 0x29940ab8cb08eeb 0x3a2438c82c1194a) (w 0x1fd645688ed125a 0x5b43fa81971995 0x35a23fac08100f6 0xfc3fa8e571e86)))) (q (q (q (w 0x1dd43e78f5500ae 0x204129873d0626 0x99445e88ad1116 0x141c535473d9052) (w 0x5546c183130eeb 0x271c6f88a591016 0x5c73989410cae 0x94c0ef88290e7a)) (q (w 0x994104888b00f6 0x20a401f821a84cb 0x1f3c456888b1016 0x8fc619473d825a) (w 0x1bec29e88ef047a 0x235c056803f0626 0x4b439e81571052 0x238c42187cf14ca))) (q (q (w 0x17c43a88ad1116 0x554114880a8a7b 0x380411446fb825a 0x540af82299016) (w 0x1ec12986fb019e 0x20a405688290102 0x20403d82530a7a 0x5bc1e488751116)) (q (w 0x82413b828b04f2 0x394a0afc8bd04ca 0x1a32132c8d7097e 0x140428382650a4e) (w 0x2ecc49687450ce6 0x57e0af808903be 0x2aaa132c7c91315 0x2040af81df0f92))))) (q (q (q (q (w 0x21bc280415f8112 0x2240ef80811582 0x25043bd8b3a84ef 0x2241048aa104a6) (w 0x65c0e0428b83be 0x392c50841c1942a 0x2a8444581c1002e 0x8a611488288793)) (q (w 0x149c46b814109ad 0x1404283888b0452 0xf2443a8829015a 0x204129828b117a) (w 0x77c0af8aa10af2 0x57e13b82090112 0x12aa145ccaf0755 0x19ec2a38e8f06de))) (q (q (w 0x202c4f0878b11ae 0x77c56082090a9a 0xeae1648a8d0a0e 0x38040a089e111ad) (w 0x29841d543c99052 0xf2413788750412 0x202a1d5c08902be 0x42c09387171e36)) (q (w 0x1fbc62e89591b4a 0x362c4828ee30582 0x238c421830b1d12 0x2ecc3768795050a) (w 0x202a142c05f0a0e 0x12ae43a85070a9a 0x35844ac86f91051 0x12ac4f088990216)))) (q (q (q (w 0xf245608c670bd6 0x1ab414288288957 0x1e92142c01710ea 0xa1225fc8291ce6) (w 0x824255892d0ce6 0x9bc5608a8d00f6 0x9dc1e48a3d115a 0x204044815f0756)) (q (w 0x12fc00b428583be 0x21d41e4828503c6 0x2241d58a3d04de 0x9dc45e815f03be) (w 0x1044115836c84ef 0xd6c1ae8e8f0b0e 0x110c22d8b870942 0xa161dc88bd015a))) (q (q (w 0x10542c3855d11ad 0x235c0a987ce8957 0x2bc42c3842f0956 0xc6450244ab86e2) (w 0x202c1f587810bbe 0x15a4453835b0c26 0x8244458e690956 0x13dc22d84430a0e)) (q (w 0x19242e7431983be 0x60c60c802707d7 0x298c30981f302fa 0x19c43b6877b131a) (w 0x252c4a08a8f1826 0x23c47258c2f14b6 0x13dc3ac80350632 0x222c12d81df0886))))))) (q (q (q (q (q (q (w 0x2872255c0170412 0x102c1048aa10af2 0xf6a26bc1df0a0a 0x298c445853d84de) (w 0x102c26b85ab02f6 0x23c42828017006a 0x2a844a586710af2 0xa2a26bc20903be)) (q (w 0x29a22a6c2090ee6 0x19ee75081970816 0x2a84280853d0a99 0x1e2c4bc454d83be) (w 0x161c6ea88d68d1b 0xd541b88411082a 0x140428384d70d1a 0x1dfc45e888b03be))) (q (q (w 0x140c1d383ea89af 0x135c22184ab151e 0x2ecc4a587450eda 0x23c42bc8e4b14b6) (w 0x824445825b03be 0x15a474343eb802e 0x2a8473484430632 0x96c0ef83eb171e)) (q (w 0x23b218cc2091116 0x13dc3ac43eb8b4e 0x5ec1ce83ea8957 0x184c15784110ad6) (w 0x3bd43bd866f06ba 0x110c05689410212 0x23c44148461117a 0x8240ef89570af2)))) (q (q (q (w 0x70417a88ec87d7 0x20c22183eb10ea 0x77c4ab857911e2 0x116c1dc835b0412) (w 0x8d4790805085eb 0xb9c39c822f001a 0x2c0c0bd81c703aa 0x70412888ed14d2)) (q (w 0x84c1f988430a7a 0x15e447880831052 0xe9c10481df12ae 0x70602f803505ea) (w 0x235c0988e8f0abd 0x279420a85870e8a 0x275c1b882850822 0xc240e38b0311da))) (q (q (w 0x70443a825b1116 0xe9c1dc835b05ea 0x22403e845b08c2 0x15e447884ab1052) (w 0x8240ef803512ae 0x77c01a84ab0a06 0x12ac17a85028383 0x4c450941d583be)) (q (w 0x1044399858712da 0x23b44eb8371050a 0xe9c1ad81c71606 0x222c2818c2b0612) (w 0x22403e845b04b6 0x7044148461117a 0x255c2bc88f10956 0x4c60ea820903be))))) (q (q (q (q (w 0xd747aa895d0821 0xbb43398739024e 0x29a43de892d02f6 0x27bc158825111da) (w 0x23c40ea813110ea 0x116c10489570956 0x20c0ef88290112 0x298451141318382)) (q (w 0x23c20eac8ed0ad6 0x27bc2bb81d51842 0x20c04484430412 0x7047aa871683ab) (w 0x21d4056813100a6 0x118445e882903aa 0x20a47b081708263 0x2bc20b8c131002e))) (q (q (w 0x110c3d6895706f6 0x395c5db8ba08383 0xefc75b8b8f03fe 0x77c1ed8ea91a2e) (w 0x75604480830412 0x149c12786a90405 0x3a7c7008f4111ae 0x77c4ae88290382)) (q (w 0x118445e807d08b6 0x5c40ea88750262 0x756361898c8383 0x275c117c03514c5) (w 0x20c15f879102f6 0x94600b808908b6 0x19c45318dbf1521 0x5c2142c05f1296)))) (q (q (q (w 0x19c444588f104a2 0x9460e081311296 0x96c18c8f3d0c25 0x25043bd825110ea) (w 0x222c098844311e2 0x1a5a128c2090382 0xdc44538e01195e 0x2bc401a85770a0e)) (q (w 0xefc4ab8e69171e 0x5c44ae82510b82 0x77c22d81310382 0xa7c71541318412) (w 0x82404f888b076a 0x28c09c848282e3 0x22c04987ef058e 0x20a4445820902e2))) (q (q (w 0x57e0ef813102be 0x5c67478a610c85 0x57e104815f0515 0x4c40af854d10e9) (w 0x57c09883c882bf 0xc0c1858e2b1d12 0x77c0988aa10a7a 0xc0a098c3ab02be)) (q (w 0x1b5a0afc1df04ee 0x1f242f78309038e 0x84c09888ad03be 0x1fbc04987928383) (w 0xa5c0e088bd1be6 0x20a4654809f0116 0x22b4496867302be 0x7061e481df0262)))))) (q (q (q (q (q (w 0x70400b8c491479 0x284a0e0c1df0262 0x5c2128c8751c02 0x3abc06882c109c2) (w 0x8240ef832d02aa 0x5c6009816d02de 0x2ecc3c2807d0106 0x3b743f786571be2)) (q (w 0x5c414815f1ce6 0x70423088bd1892 0x4c4456892d0ce6 0xc8c12842f583be) (w 0x22f4041815f1a2e 0x24b433981c108c2 0x4c400b8e731052 0x395c0f0830884a3))) (q (q (w 0x77c62482f504a2 0x5cc192879285eb 0x17a40f685ce82e7 0x35640d486c907f6) (w 0x31d41098b150e2e 0xc8c128880b1c02 0x210c0b98e5704f2 0x2ecc376815f11c6)) (q (w 0x23c44a5876d0ce6 0x14f443a80ad0942 0x22f4221882905ea 0x24b439881c108c2) (w 0x5ce0ef8131115a 0xd43e781931535 0x12fc38b8d59002e 0x2b44968673115a)))) (q (q (q (w 0x362c3f742519052 0x5cc1288f5502e2 0x21d405684a11cb2 0xc2c41482f50a7a) (w 0x1f4041844302be 0x1bb40e08461117a 0x24b43988bb30f0a 0x57e13b81df0262)) (q (w 0x22b447684c31e71 0xd0c3c78ace82e3 0x2940cb8d550582 0x5ce3f78139117a) (w 0x22f4052813102e1 0x5c0b988290fde 0x1fbc05281391952 0x20a41048131115a))) (q (q (w 0x2d3a0b8c8bd04ee 0x22c08a8d830522 0xa2c04981570a4e 0x9dc0af820903be) (w 0x1b404e4173816a 0x5c60b98170813b 0x82c04e8aed0a05 0x55c29381150226)) (q (w 0x20c28041738126 0x77c114852702e6 0x1b72041c15f1116 0x20c3f7887504b6) (w 0x5c443a825b015a 0x20a4104815f1116 0x992041cea7117a 0x118409881df0176))))) (q (q (q (q (w 0x28c60d41318106 0x5c643a88290fde 0x5c473c80930515 0x57c44581df0262) (w 0x20c23082770412 0x4c653086c48107 0x5120afc18500ed 0x5ce09c81718616)) (q (w 0x70641480f310b2 0x70444581390dcd 0x70641480831196 0x2dc23184d90959) (w 0x16ec32b41df917a 0x20a47aa8e2b0413 0x7043f781df053e 0x190c043814a8417))) (q (q (w 0x52e04984b509c2 0x38644458b2b1335 0x2ecc37680db01e6 0x222c03189b68453) (w 0x1002128cbb30dda 0x159c23488ad082a 0x2bbc38f875b091e 0x4c59580d901a2)) (q (w 0xc9423581791cbe 0x8a41288e8310b2 0x24cc57582530296 0x1e1436a85bb0e32) (w 0x2ecc32b892d1c56 0x24c0ef80ad0416 0x238c42181c10fde 0xa7c41480831196)))) (q (q (q (w 0x138c47f8a128297 0x1cc03680708383 0x1872019c4330066 0x2b1c2318e57052a) (w 0xae415f88bd0366 0x9cc414809f014a 0x2da430e40738fde 0x9cc231899316ae)) (q (w 0x1ccc4b68af68417 0x110c0438ef1018a 0x24d43108aef0c3a 0xb5c10588bd0986) (w 0x9cc41480830fde 0x1bba105c14b10ea 0xc4c60485071602 0x31444580631b06))) (q (q (w 0x232c30e8951010e 0x24c13988290106 0x82c0a58875016a 0x13844be835a8453) (w 0x1874043845d049e 0x9cc11480931eaa 0x21d44b182c1016a 0x2cd2114c20b0296)) (q (w 0xc2c5188a93079e 0x10cc272888b0782 0x1b46cc80db01e6 0x34404585670032) (w 0xd541ab845d0916 0x24c139875b1c82 0x8a416d82d9016a 0x52c43a89631e86)))))))) (q (q (q (q (q (q (w 0x2402036c0830416 0x34644580630626 0x52e079817110b1 0xac40398b39002d) (w 0x1cc4c141719052 0xb7c0b880631052 0x4b441480830582 0x1b40ac87cf02ae)) (q (w 0x18c78582b882e3 0x1b409688290106 0x5a0b8c27302e2 0x15418581c70082) (w 0x3cc5c08ae50562 0x5643e7812d02e2 0x4b40a5404180da 0x55c02088750fde))) (q (q (w 0x1bc480414b80da 0xb1c0a5888b00c6 0x55c3f7804110ea 0x20a4041806d025a) (w 0xc4c5a2888a8083 0x18c43c406d8616 0xc4c44580831052 0x130c1e1406f9116)) (q (w 0x27c05a87ef1196 0x44a0a5c0410106 0x24c04e808b08ce 0x1f3c0ac8ef10fde) (w 0x52c4968f5d0e62 0x238c42184930896 0x9bc15880171196 0x104041806f01e6)))) (q (q (q (w 0x4520a5c05f1052 0x24c0ab8f43064a 0x25c171417181e6 0x56431487ce812f) (w 0xb040b887ef012e 0x2b6c74881950a62 0x52c45e80bb1d6a 0x1bc13782b1002e)) (q (w 0x2cbc34188bc80df 0x3b5204bc8ad05f2 0x3362198203019a 0x177c25a8d150acd) (w 0xb040668097165e 0xc9c10681ff0572 0x1394042808701e6 0x24c02080830226))) (q (q (w 0x254409680b5013a 0x3d5441481390fde 0x15844be409780de 0x24c7aa809711ee) (w 0x1bc09c87ef016a 0x1dec541406f9052 0x3cc3968a611116 0x20a425a84e1170e)) (q (w 0x112c049806f10ea 0x25e04188cb0082 0x208a066c5631c15 0x6e406685670922) (w 0xc9472b801301b2 0x27406a40cd82ae 0x3340ab80931216 0x10407981b70c66))))) (q (q (q (q (w 0x1e842fd409d8126 0x1b8c29988bd0a0e 0x222c031831304b6 0x20a404188cb013a) (w 0x55c530806f10ea 0x25c45e409d8082 0x1c2204bc09d09b2 0x20c46584b509b2)) (q (w 0x10403788751052 0x14bc79d8566813b 0x251c01880d4819b 0x2ce452080170616) (w 0x20a47158f5514c2 0x141c3e7806f0082 0x24c04e80cd1902 0x2b40ab80f3012e))) (q (q (w 0xc6414806f10ea 0x222c7158f550905 0x10441480ad0062 0xc604b806f10ea) (w 0x6fc00c83991679 0x22f405b80199b52 0x55c04b809d0062 0x2dac0b983028063)) (q (w 0xc2c0de40979052 0x25c25a88e510a6 0x4c204ec0d101e6 0x35645e80cd8896) (w 0x10404180cd1195 0xc43f7806f10ea 0x38ac09c809c819b 0x20c41480cd117a)))) (q (q (q (w 0x1fbc020806f10ea 0x3cc04b409d8062 0x1fbc041856501a2 0x27403788750062) (w 0x96c44a40979052 0x35204ec88b00c6 0x21d401887ef012e 0x20c465804100de)) (q (w 0x38045308a428063 0x202c46585151c56 0x10614f80830062 0x3a742bc80ff1345) (w 0x381c1588103002e 0xa2c70080831052 0x1be018804110ea 0x22f42258a611399))) (q (q (w 0x20a440588cb00de 0xaca037c0310106 0x1cc43a4097815a 0x2f416b89010566) (w 0x204404188291c0e 0x1ce0188e0500de 0x25a066c27315b9 0x33404bc8751c56)) (q (w 0x145403987ef03be 0x381c03788111c0a 0x20c46580311016 0x1b470240319052) (w 0x1ce01a890e80db 0x3b32066c0311d4d 0x50404188cb00da 0x1b601888d71052)))))) (q (q (q (q (w 0x34647e87451e11 0xc446b81410d21 0x1b6414806d10ea 0x21d40a080d10e4d) (w 0x34409240d59d1e 0xc428688d681a3 0x235a06cc0831196 0x50406c80311c1a)) (q (w 0x36601888d71052 0x36425a8b7b120d 0x1b603684630062 0x1d0a06cc05f127d) (w 0x17c331410380be 0xe02f80028263 0x19aa0a5c05f0cd1 0x17c582415980be))) (q (q (w 0x5ce02f835082e3 0x22da0dbc05f0e01 0x17c38141bd80be 0x77e02f86a6837f) (w 0x1982101c05f0cb9 0x17c39f420b80be 0x93e02f8c588453 0x32e2128c05f18a5)) (q (w 0x17c540426580be 0xa2e02f878284ef 0x2eaa0b4c05f02d1 0x17c585429580be) (w 0xbd602f8d8085c7 0x170a17cc05f0a91 0x17c6d2431980be 0xdee02f8cd486a3)))) (q (q (w 0x14621d5c05f0fc5 0x17c6e843c980be 0xf6e02f8bac879f 0x378a1f5c05f1b8d) (w 0x17c0d143fb80be 0x119e02f84cc8347 0xbca234c05f08f5 0x17c0d542f380be)) (w 0x357 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220454363152390),(11,1425454),(12,557138307605500927637458174096),(13,39881059109978179613914924384286548108),(14,986406528108871734),(21,1058472920119418994),(24,1966305),(25,68009715026031669142495374),(28,596757828733772546724802691217),(29,995415378846400626),(32,131956495769655),(40,193138595101796550231355113478),(42,102816619053134),(44,1085484072456011919),(45,932345738648887327),(47,67),(49,1080983769818849307),(50,842269347316768798),(51,2028481140682278259793357674094618),(52,1058448728715903022),(54,16107061274),(55,16107970675),(57,644064778452729887),(59,1396163716931960857),(60,1277980),(65,1966299),(70,1085494517682487497),(71,481935193277063238),(74,7933059316282608001174),(75,72542264183566735836962842),(78,4868318102952822942996223997763606),(83,18943588250979731433760804757630607382),(88,10256632915856673923083),(89,14462634693044667080710),(95,8892371075658583056529),(98,842273745968218226),(99,55010072661427373574668305),(100,391858252256043039),(101,8892371096552592826482),(102,240),(104,29319808829410534100254742),(106,4868332966698247153235183712591898),(107,134154915864690),(108,32342455257719094366240774),(110,69823841746828046554751146),(113,123155436535866),(117,1058472921126355058),(118,3948040130970779901969),(125,53332488675360),(127,1080990919330291919),(128,101711335612447),(129,1824012830639841356),(130,1843230),(131,13872991993154898419887),(132,420),(134,103916265455784),(139,119309226369078),(140,127001244287006),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,1288046537603203086),(151,1008892088638775327),(152,218255339896838),(154,1544788004676755488),(155,123155504037921),(159,436899746691670033),(161,10470228001),(162,32989040082969),(163,10470162465),(164,86446867058562757462065183),(165,222653386407942),(166,10201727009),(167,3691380768),(168,2176968032515577339926),(172,224852409663494),(173,436899747497213984),(175,11437445244293988343833),(176,1612415116274950179),(180,18943669410320545996094440448819847202),(181,14905419600110310195234),(184,1012721393541430119660534218762),(185,1805998431794724936),(186,71032915266509249380204658),(187,116004315774998),(188,12081004712),(191,1753174),(197,13873572903073956429896),(198,767611684168065468537604784168),(199,10847144912192706764806),(204,10551947481160811274251),(205,93468958605373),(206,8671005645374336917646),(209,1072086298937728802744458010638),(210,846853145309220565352855535686),(213,3568508561317665567574710873074544053856681994),(215,1378133375638200343),(216,1058448728514576526),(219,1824012830304206920),(221,32947139713105627036581922),(222,1747451636638908488),(223,1837523629186318408),(224,3210003715041821712398),(225,119861063303371),(226,72846340961464289745772680),(228,247607957346974727824092749850),(231,1585320401323024457),(234,481917598943272974),(235,10994520702001000833034),(236,8671010157215737413691),(237,10994736881380184383498),(239,1769969634775760968),(243,1585320401323089952),(244,8633913997743868960919),(248,1414190210337841178),(250,896303953507817708089764036648),(253,53337423491610958769086355416348311567),(254,7707602883516714553753683089489954),(256,842273747243212914),(257,213857293385734),(258,833266547921584281),(259,203417369460786),(260,391843957598060575),(261,216056316641286),(263,1085494515534733454),(264,8892389092256384262289),(269,2176940998273362272270),(270,747804643539490373091471999016),(271,1040451924875927735),(275,109411771653782901061181479),(276,247617025508246573941046968348),(279,11142477494095115051046),(288,1585320400987488288),(289,63140662524504949302568670600498741276),(291,6936818032816577257612),(292,72846414752957380297089193),(295,14942272545964605792262),(296,15089702383366206349318),(302,1378133375436881971),(303,1378164161762459699),(304,1378164162030895155),(306,2140029502325308604422),(307,100617462112370),(309,6936818041063652671602),(310,12148170866),(312,102816619585650),(313,12282388594),(314,12550824050),(315,31133529438104465258635274),(320,1540278906014588953),(321,8523229028602338467990),(322,2170465433432160323809056613744671),(323,7248511035),(325,31738103172507353634668578),(327,8892389116448727556210),(329,15436537953),(330,4021867635813772754988),(333,1058466322915647630),(334,1085494515534741673),(336,481917599413043247),(344,131953946189999),(345,2213861508018545573910),(346,8486488680436583743642),(347,103916131229862),(349,109412029908202684592807978),(354,2028436574840827119644608366379039),(361,25841274978329),(366,115456573587507),(367,12416630936),(368,30789479956497),(369,1824012831176761416),(373,91276150149420264703877134),(375,427411269541433626037819477481425268195334),(377,17780452833154253255857309269333631002),(378,50180385232885341968731617219062284294),(380,465561775529117575924051373723523234783266),(382,120960977182834),(383,123323051687098434535866390),(394,1414162722278776874),(395,1711431637256331309),(396,1837523630058872904),(397,86441553765684210439544854),(404,562081301574764766021884788850),(405,53330005327897),(415,1053962723757842546),(416,1040453024387555530),(417,130872677081337733121826838),(418,72846451511323793389117610),(419,6491148534273734228532374280716320),(424,1823983689890258959),(428,4021867645710920941612),(429,14228750536),(436,12214255649),(437,12027736546106405347334),(438,127008761258150),(445,14351814606019314769930),(446,1085494518957351078),(456,1504253408134668358),(458,4766908530817115286564888622915607),(459,1049459124130234482),(461,1058466323519627465),(463,65289705903524282327285908),(464,1040455773166624969),(465,104576326557677773400432651),(466,1040455223410811022),(469,14351832620417824284678),(471,12765556771658379026443),(472,981904030141407347),(473,12765628834200420605963),(474,517946396499173398),(475,12175328519691929477130),(481,517963990832963606),(482,15089887042496404668448),(484,15052993577442286829597),(487,27202970916779489044283398),(488,8782565638935489725668479102959648),(491,106393737249296278226206736),(493,940869492616817987341735567432),(494,156546506101198067882503672122308911431711),(497,34760011924705550203838519),(501,4206118886174890213382),(502,360331405596942367),(503,16174022686),(508,29319698144468330805903375),(509,222853085496281290389990891535),(510,8892389116448727556303),(511,1504246261309063182),(512,6774572423133787505701355407032334),(513,1504245711217672206),(514,255041945181199821217651351566),(521,113812742193227),(530,156546838469044241108743050036491812356102),(532,62569475050789542951002254),(533,8302025738900263403673),(539,15100985398),(541,71032915311550745426919631),(543,132505379938449),(546,481935193746874447),(547,265742616732360726),(550,1522266157846528083),(551,1522279351986061395),(552,1522279352254496851),(554,118211795902578),(555,8265136758751122096278),(556,120410819158130),(558,14295916658),(559,120410953375858),(561,14430134386),(562,14698569842),(563,15052993577442018426905),(564,247616118186611472178266324998),(568,31738066265495212992593954),(570,47833453633558),(571,50583642456090),(572,13208332681419567013961),(575,8855369500562162974751),(576,1058466321506164911),(577,4243016880121228558358),(578,465522895184273126349768142905643779571718),(579,130872971697813208642543630),(580,1058462474557808840),(582,1630431714076123171),(588,32342123373969347006685210),(589,1540279456911474758),(590,1540279456911474710),(591,1540279456911376406),(592,1540278906820018198),(594,8006855315719552426126),(596,15101018170),(603,123314123386405015691821122),(605,19109721485375612037220243545558081558),(611,1950190592530497568),(622,70730425516595134570651674),(623,1040440376714526776),(625,175925887426592),(626,990895282853224588),(630,517963988953686071),(631,1558296054712647754),(632,1558296054712647706),(633,1558296054712582170),(634,1558295504352788506),(636,7626636655907708844436152337891382),(637,8670811983992618975386),(644,117269494288334069109948482),(647,8855418993431571333149),(654,118209782366374),(658,15532671977602480005158),(662,103366643654770),(664,1040455223813529757),(666,986407080079573106),(667,7748465774756885626994),(669,63778184716348),(671,12765628834750780792858),(672,517946946456313882),(673,1022601344229814078840305811543),(674,526977238139502632),(675,4280081524847911829536),(677,8671010162719537586375),(681,1441254696504721440),(684,15905554491),(685,1585320401323098144),(686,1585320401323032608),(687,1585320401054597152),(694,194620672491619),(695,194621209362531),(696,141574081956652013061777192131489945632800),(697,129208120270962),(698,15705358563),(699,15436898419),(700,15705333875),(701,119311441690777),(706,995413729243439254),(708,123709622509772),(709,1080990919330169030),(711,411078048925814595148352666896638757109794),(713,53332219985949),(716,1080990366620311591),(719,96768433111086),(721,7626470768012919068287372903153698),(729,1621353597059530792),(734,128108541313192),(735,131957033337000),(744,1585320400987095069),(745,58830449360938),(746,8302021240248908120221),(747,15089887040847741313058),(757,1080993118353318063),(758,259998239142242317651243532322),(761,15100739608),(762,8892375592454766067885),(763,131957302050988),(764,708172733763010338040922243103),(765,8302025743848803926161),(767,123158859579485),(768,8154447287109207810198),(769,1612345298024587305),(770,247617327296871514193982128145),(772,554663031952743786333545431062),(776,986406528176308338),(778,12618523262569463603279),(779,100617059360865),(780,134155586912370),(781,134155586650226),(782,134154512908402),(783,124258908258418),(792,134704470073458),(794,8670956121173276180594),(796,206715904393304),(798,16443408573),(803,4243233075995502854223),(806,1040432681274695731),(811,432),(815,203417369329714),(818,14315123789751604543522),(819,282280554242613596177798856738),(822,15089887040847405711394),(823,3449143),(824,3481903),(825,3514655),(826,3547451),(827,3984911101120263831612),(828,6775032974612055878588697816588305),(829,579425762190501391540126408879),(832,166029410197518),(834,3318039),(836,3514649),(837,3547417),(839,3318043),(841,1058472919313989746),(842,1837526379173314600),(847,123157516910649),(848,1085494518957596873),(849,14499591230488700059682),(850,32947139636544433371283490),(852,123709622419609),(853,3187043),(854,12617998506),(855,3186983),(857,12322861933837510909966),(859,3186987),(860,262473513392673069347169959946),(861,14905446625006609326090),(862,3350827),(863,571983612963129055019895357466),(864,8486186851289478258711),(867,3547439),(868,247603725700719154157431570448),(869,3579082729298153889824),(870,3186995),(873,3350835),(874,3547447),(876,936862535235518608),(879,7018540696129529389610611375349786),(880,32989308665882),(881,287236849089221411937397956634),(882,1630433364417462314),(884,208914927550524),(885,15637995687),(890,3547457),(891,3187015),(894,264946977058585738679398121486),(895,3285329),(898,3318091),(901,3318099),(902,262473514573395310948597170186),(904,3318109),(906,130872344544542949781004310),(907,17594266599438),(908,3514703),(909,7600878292668978028559),(913,3187027),(915,10551929453568162258970),(917,3514715),(919,3948067152569081397327),(920,3514711),(922,3579064710499651502097),(923,1058472920253874290),(924,517972787932479526),(925,282276625233717865230715060255),(928,396364600662482975),(931,8486466158589753508040),(933,6937391256114866212516770131591240),(934,1008909128519385149),(936,4243233072146943696927),(937,4280131067192793563168),(940,986402131404865678),(941,16443408569),(942,3481959),(943,11437373169657520209951),(947,1008854700411584542),(948,3416427),(949,1040449725315334286),(950,3481963),(951,1504317188130594886),(952,67707741924591246074363936),(954,14832001084),(955,8523328116583991533599),(956,1693417238478389289),(957,3416435),(958,3449203),(963,127008023109787),(964,10551974489564368805902),(965,121510733349021),(968,126457998663854),(969,842272098311438490),(971,522474735406612512),(972,1053945129088696474),(973,102815746965618),(974,194071050813500),(976,14430150809),(977,10551947470165694996502),(979,1558298803491651610),(980,1013393482733314071),(981,4243215057748501389391),(982,128657021952174),(983,247723820377620494),(984,3221487645),(987,1080990919330308294),(992,1842027227269890082),(996,8523382168583801094294),(998,282280555681626286357427617864),(1000,16443449533),(1001,1035946125620854898),(1004,163425616602537183590800769030),(1007,129208120172658),(1013,977399330801049742),(1016,15168135282),(1021,1040449725315268631),(1023,12987453666283154538528),(1026,1040449723704721522),(1028,10469253151),(1030,15100772385),(1032,1277985),(1035,6714970653592272502815),(1041,123709286916241),(1045,355810211233259546),(1046,1080990366620311584),(1049,8892389116448593272946),(1051,1085484072322023622),(1054,132505379938511),(1058,65894058065251029718655002),(1059,1062978719843835950),(1060,767590530917881425898192125983),(1061,1040445322906222615),(1062,1035907085977788447),(1063,127008760971369),(1064,7718240312),(1065,517962339686219808),(1066,12618090910408166268998),(1068,103366643630194),(1069,963870386016690230),(1070,13873563895874768879689),(1071,1441254139098431518),(1073,471006293420127573605149673973784644960262),(1075,121510599155912),(1083,32947139636544433706827810),(1084,6751778579393078878234),(1086,1008923976758140986),(1090,8523238036351483216022),(1094,7718322258),(1095,4243188034499523117085),(1096,16617317566374689056132723329823137815),(1097,247614305093061503704348508170),(1098,16926990841650492131721238),(1099,986406526230118514),(1100,129205167038621),(1102,63228496011351),(1107,986399382491603098),(1111,1414180314733232159),(1112,15167873138),(1114,1666451723256750181),(1116,282280554095039643588458012712),(1119,247724370401951767),(1122,8302003222002040750194),(1138,1013431426757615773),(1140,1085496714558021798),(1145,1062978720179241074),(1147,123709890822301),(1148,4482848325663525781442146834940040),(1149,1017933926604423282),(1150,3383583),(1151,2629919),(1153,1035951069798907993),(1154,4026925088),(1156,34458075451054643992690728),(1157,12617998487),(1158,1058459725644046478),(1159,409860003831472142),(1160,103916399558813),(1161,102816283074587),(1162,3449209),(1164,8264979067335235330075),(1165,1058473471284658290),(1166,98967926169768),(1167,1085481321395208337),(1168,3088737),(1169,104580938887782969943646267),(1170,4280081522648351703072),(1171,134154512719986),(1172,8486484160886587252763),(1173,124259042738290),(1174,428),(1175,481935193209561117),(1176,409860003831472150),(1177,30790016974870),(1178,7785349176),(1179,6980042808),(1180,3088695),(1181,2892087),(1184,416),(1185,53332220182560),(1188,842273746773524594),(1189,424),(1190,522465939045089312),(1192,12282405017),(1193,100065222270992),(1194,1058466873409683663),(1195,1058466322848104590),(1196,66800678634040638034854036),(1197,990912328974811250),(1199,72844680538322124993282214),(1200,842274846687944858),(1203,124259646742642),(1204,4243161012903638253624),(1205,1035945575932575886),(1206,3547423),(1208,11142297321521979711530),(1209,1585320400450560032),(1210,846779546565165170),(1211,124259109585010),(1214,65289410557456870878118033),(1215,123159664853081),(1217,17594266632214),(1218,10551947470165694996494),(1219,32947139713105627372126242),(1220,31738066224962816346259490),(1222,11142315338119512449038),(1223,91280762051611474205589518),(1224,15033565217),(1226,53332421574688),(1227,170427993702438),(1228,2028466291749516060052333485178886),(1229,175925820325936),(1230,29319845736440270149648410),(1231,8634058129426230091926),(1232,8523287577596651708530),(1234,2629947),(1235,3578934093467349237791),(1236,69520134538887693346340978),(1237,1044962122311065775),(1238,113259898847265),(1239,4243188036700492759072),(1240,120410080764018),(1242,3514721),(1244,3481935),(1245,4280081524296276901920),(1246,517963988148158493),(1247,83569393999902),(1248,3383643),(1249,96768432914478),(1250,175924612169745),(1251,3416379),(1253,86322065391674),(1255,1040449725382910154),(1256,132503232192687),(1258,134153036587122),(1260,522465939313590304),(1262,117659959230487),(1263,3449175),(1266,3383639),(1267,120960977428594),(1269,463901001410535438),(1270,53330340937759),(1271,1040432131183337622),(1272,1008923976489705526),(1274,3416445),(1275,1058472920589369458),(1276,247616118444883924500302872582),(1277,120410819068061),(1278,53332219920413),(1279,120411020517526),(1280,846849518089030855946956030024),(1281,1017916332539568242),(1283,3416411),(1285,1058472920119394418),(1286,1085494517078286505),(1287,8486484121853924925523),(1288,3959832618),(1289,10551929453568162258958),(1290,1040432681274695830),(1291,1053905541636317214),(1292,124256894992498),(1293,8634112177563386011744),(1294,1040455772025569454),(1295,8892339564757392293904),(1296,8265123215508995563547),(1297,63779392733266),(1298,118761685950647),(1299,1013430876934242385),(1300,102816686727318),(1301,102816686727321),(1302,16926990841650492131713038),(1303,123159933321309),(1305,1058466323519627468),(1306,1053962173465280654),(1307,3383667),(1309,8043613682685285965914),(1310,1053962723422486682),(1311,522476934429868064),(1312,522468138336845856),(1313,522468138068213789),(1314,1630427866859126826),(1315,3039543),(1316,127005942538415),(1317,102816753819802),(1318,522476937382690872),(1319,1085481871217631337),(1320,7718404188),(1323,117277610869219154427379729),(1325,481918149437308975),(1326,1693416687716180024),(1327,1693417238075727897),(1329,11142315338119445266446),(1330,55616786528941771532173456),(1331,7933018773990558343304),(1332,1053944579131490446),(1333,7718273084),(1334,12349530278),(1335,124259512541298),(1336,1058470170803519662),(1337,1040450824827379878),(1338,25577393817150391245302906748612852971103158616070),(1339,13208332681418425950255),(1340,12322780866295170981919),(1341,1040455773166624934),(1342,8523413693780991590574),(1343,1058470171944542378),(1347,120410953302203),(1348,123624471422193758974001184),(1349,129204025663563),(1350,120960977617083),(1351,63779392602162),(1352,26391433527334),(1354,96218677321870),(1355,11585073225236054728730),(1358,213862125977699),(1359,11437499272096421175334),(1360,1058466323049865370),(1361,131951059410991),(1362,43435675926542),(1363,1630397080533745738),(1366,972895730905194646),(1367,1013428127551529110),(1368,995410979054829682),(1369,842274297670320242),(1370,3449191),(1372,8633918500793740501106),(1373,129207717552333),(1374,120402764980251),(1376,120410617782426),(1378,12483526717),(1380,842273747780182166),(1382,26297162157928485549760526),(1384,1098993770350174322),(1386,1914056233065988110),(1388,103371201177185291808202822),(1389,1035928531555958934),(1391,8486488679886492393677),(1392,8338770595064497520754),(1394,842273747041992818),(1395,1058466321506164850),(1396,124259512311922),(1397,11437373169657520111647),(1399,16375799922),(1400,1058466322915647686),(1401,6715263390866586460175),(1402,8707921672962785788108),(1404,124257364795506),(1406,2332724718724998253256490438705158),(1407,8634058125577939419334),(1411,481935743771099215),(1412,53332421525578),(1414,127007620407462),(1415,1099007517198532722),(1416,1053963273782280396),(1417,1085491219280551951),(1418,175925618802717),(1420,1058472919582457970),(1421,129208119345182),(1422,3579078225698459222047),(1423,409871001766641678),(1425,48384350666774),(1427,134702725243050),(1429,3288653839),(1430,1040449725517127830),(1432,8892389116998953074861),(1433,436899196801646618),(1434,32989308600346),(1439,175933739204640),(1440,12987588775371487281184),(1441,26296202859679909463449626),(1444,1085494518957400233),(1445,1085496716705767594),(1447,14161477815),(1449,409860004838113311),(1450,124259512279154),(1452,113259361976353),(1453,53332219789341),(1454,846820508149126327687409426454),(1458,1053945128820097138),(1461,14497276083),(1462,113257550340174),(1463,3758489632),(1464,571992983282041853086264336499),(1465,1085494518957334697),(1466,7748434238013682426006),(1467,1040449725315604594),(1468,4280081524298156048416),(1469,118761685926041),(1471,995359293350281248),(1472,846779546565034098),(1473,916177787583101432530488442964),(1474,86446239720617418101612566),(1475,12617969311018801094687),(1477,130307833036989),(1478,856725237389638826925274415130),(1479,129207382008015),(1480,129207314800733),(1481,123157785034785),(1484,8670987648019868516461),(1486,100065759166496),(1487,126034796857422979273547858),(1489,124259243876466),(1490,129208119681138),(1491,2028466291749552967052931537059846),(1495,4280081524847844720672),(1496,118761685926043),(1497,413),(1498,481939042305957930),(1500,3959816224),(1501,1396146124410445865),(1502,1058448728514576498),(1503,968391028141899890),(1504,208914994790459),(1505,1040432130981847154),(1507,1630361895557636173),(1508,824258247879999602),(1509,481935193209544730),(1510,8634062633025789968498),(1511,206715904393272),(1512,67704125957423332631773214),(1513,120960977658043),(1514,120960977617053),(1515,118761685827735),(1516,14497276102),(1517,101167351947414),(1518,15033663521),(1519,4280081524847911862304),(1520,1085494518957662409),(1521,1058460275534569670),(1522,100065759068192),(1523,517973337956999210),(1524,708167596529302768272017711126),(1525,972895730301067417),(1526,4206317070399367184467),(1527,16617195862012337906097615701350277143),(1528,12214280222),(1529,1008926169338945623),(1530,436899745416609823),(1532,118761684885527),(1533,91812442529834),(1534,15033630753),(1536,12322906976431257542670),(1538,1085496717980852429),(1539,14765744330),(1540,175925820325920),(1541,175925820260384),(1542,14462706747891402465286),(1543,10551893420373096783894),(1544,102816619479190),(1546,972895729294295190),(1548,3652689537967054733318),(1553,70730683825120790760251596),(1554,1044962122311327951),(1555,8486479672687237652682),(1557,120960977592525),(1558,1044962121573064870),(1560,981886983817388059),(1562,10551893411576601034759),(1564,96768164479022),(1565,127008090284239),(1566,123159866687693),(1568,127005875363897),(1569,1950091077398822929),(1571,66194370657973198062354454),(1573,53332421115929),(1574,123159866613912),(1575,103367400792108542871592982),(1578,21475270688),(1579,14315123789751940145186),(1582,14905419600110645796898),(1583,102816485294234),(1585,203417369460818),(1586,208914927550523),(1587,1058449279075868826),(1588,3959881760),(1589,1035927981598785678),(1590,124807925784691),(1591,6369444173129812637842476311650351),(1593,517962339619110944),(1595,8670987648019868508330),(1596,8670987648019868377263),(1597,8597218666330316988586),(1598,102266795655222),(1599,123159932805150),(1601,644071375254192175),(1603,13060808273374600577066),(1605,8486344547104082747565),(1606,31738066224962816346284066),(1607,8486511180284925698087),(1608,522474735406604320),(1609,981897974974750798),(1611,10469482526),(1613,67703240491174953029468190),(1614,481918149437284378),(1615,129207784546474),(1616,79170139185167),(1617,113259361722383),(1618,12322888959833724805134),(1619,463901001343385614),(1620,355810211233259542),(1621,28723388447),(1622,123155772080189),(1625,1085496717980688557),(1626,1441237646423883806),(1627,4543799548086983461980589080707103),(1631,120410080772283),(1632,1040455773099507878),(1636,824251650273296430),(1638,842269349196808334),(1641,981868288160776281),(1645,8633859946850014077069),(1646,119857237205085),(1648,103371644007166285533864018),(1649,8634112154473641828406),(1650,1058470170803527855),(1651,121510666248348),(1654,1085496717980590253),(1655,1693417237471961161),(1656,1053944579802652841),(1660,100059584921630),(1662,1035946675981107400),(1663,119853277749278),(1665,1008921775722152029),(1666,4243142982560129671199),(1668,927841582420713487),(1670,120406858768467),(1672,13208386729564038815782),(1673,96768767614991),(1676,990890335050899596),(1677,4219253764885110406635521900691482),(1679,8707921672960638042284),(1682,8043618185727237677083),(1687,968375087236792473),(1693,124806650757288),(1694,8597025012095827361942),(1698,990912328102273181),(1700,1085463728873414798),(1702,126458870415393),(1704,120410617364555),(1705,118209849516210),(1706,1040432681274720431),(1708,10551893412126692392977),(1709,8523382168583667310797),(1710,8043600154838469697559),(1712,8375664084311025746090),(1713,1085463728604979342),(1714,100059517812766),(1717,927840490828922958),(1718,8486430115490425069607),(1719,129205234262062),(1720,8265123242997524987979),(1721,127005942538286),(1722,8264979098121628237856),(1723,127005874397230),(1725,1008905284121591904),(1726,1035926881885814886),(1729,66497783078335928956305556),(1731,67133518563449852033142546417290903586),(1732,8892393620597305114769),(1734,123159127375905),(1735,981897980947316763),(1736,1008919572671488015),(1738,7626473247822523187733070201815074),(1739,12986944727088460570656),(1741,104576031409769848825667615),(1742,1540347076943732806),(1743,126454038577185),(1747,1053965465220816927),(1751,129206173704365),(1753,72845455256526777952116878),(1754,828762948696719399),(1755,128657893703713),(1758,86441553765684210439553055),(1767,53332421566496),(1770,53332488675408),(1773,1711431636585504828),(1774,113260167282749),(1775,65288746528713412862705809),(1776,16107962401),(1778,8195034411022887072626795648139296),(1779,11142045110595588571147),(1780,1058442131310518414),(1781,12215058489),(1782,65889777844154731103076358),(1783,119857237147681),(1786,824254950418817166),(1788,14462706763836066160646),(1798,53332488683552),(1799,14315123792500383612962),(1800,127005942538409),(1801,15101280346),(1802,287),(1803,25233760344),(1804,17044175241230),(1805,8043744286519219970071),(1806,11843201539279130247199),(1807,102266795671609),(1808,247617327739620402908436430882),(1809,96722773211589328304013344),(1811,66498483964537087903039633),(1812,83568857112606),(1813,16107618361),(1814,16949685320931284633034605010952142854),(1815,1693410641006223415),(1818,851283145185796126),(1819,113261912113209),(1820,539769061058762446553242501160),(1821,72538648572195291275821096),(1822,7674566190327541407759),(1824,16443449524),(1825,175925820317728),(1827,108203104088588605979025455),(1830,927843781712404495),(1831,321),(1834,1630361895557537869),(1837,927825092632322126),(1838,981883686357368922),(1839,4026990640),(1840,927827291655610446),(1841,7932928700348474990728),(1842,1396172513025007638),(1845,7600878297069910605872),(1848,123159932780577),(1849,131955220144143),(1850,53332488618016),(1852,7933045805483725889684),(1857,12550840477),(1860,4026990624),(1861,118207567044691),(1864,118210050850999),(1867,120411020517559),(1868,1855546824661360700),(1870,1035946124346056878),(1872,1040455772025577647),(1874,116010759012502),(1875,1966304),(1876,103366643867802),(1878,1558357077607989274),(1879,6789108968389319205000),(1881,1085468127255675049),(1882,118210050842790),(1883,120409074098346),(1884,1058448729051619482),(1885,10469777441),(1886,517964540790104090),(1887,126450683093025),(1888,102814739865633),(1890,203417369329699),(1891,12618036865563303231567),(1892,4787230566592869173743951543910560),(1895,15827824379233628250182),(1896,1010265461218782103974638534688),(1897,12765664862997775466522),(1899,132503030800430),(1900,1504280895925338182),(1901,93469629595694),(1903,27506087995559712257204238),(1904,12765664863547799822362),(1905,960756330244685100811729256480),(1907,8707921672962785812686),(1910,11806974655902626807840),(1914,47834259308566),(1915,311),(1916,7785513020),(1917,391843406298734618),(1918,10551893420373029634070),(1920,199018785882147),(1921,12415631392),(1922,11806974655894640771104),(1923,10201014302),(1924,1585320401255989280),(1926,3221479453),(1928,8117288054694580789388),(1929,119303521927200),(1931,8744765601171123798112),(1934,282280554353321082217820389410),(1935,4026982432),(1938,8670960626971792859293),(1939,53332421509152),(1941,8634112156672665083962),(1943,7018293144695921571928420030791706),(1944,53332153073696),(1945,995409880751382726),(1946,1288108110657085466),(1948,463919145969901590),(1951,131956427989023),(1954,91277847448039477437923375),(1957,1085496716705767622),(1958,85214298890254),(1959,78617229123610),(1962,16107307041),(1964,53332421566544),(1966,30225580672271335360290833),(1967,126454307012669),(1969,16174481441),(1970,63229167149147),(1973,3357573164581626568726),(1975,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12da162c05f0589 0x17c028446b80be 0x11ee02f8ed080a3 0x722245c05f1eb9) (w 0x17c21241c980be 0x123e02f87d8884b 0x15c2033c05f00cd 0x17c302449180be)) (q (w 0x12de02f8e208957 0x1422177c05f05dd 0x17c12144bf80be 0xf7602f83dc8487) (w 0x29d2053c05f014d 0x3cc572405f80be 0x133647b88108987 0x24ca26bc4631659))) (q (q (w 0x3a2216ec93505ba 0x2ec40244e19226 0x4be0978cb68177 0xcea284c4d91d4d) (w 0x1b1c09382eb85d6 0x24b432b86730dea 0x14ce32c89908a33 0x326a29ec5bd0be9)) (q (w 0x390c444454997e2 0x2b443a454d90e6 0xa240f989888ac3 0x24dc4f68b6f0832) (w 0xa260a08f31126a 0x6f22b1c45f0a01 0x15c652e85658406 0x14f22c3c2530115)))) (q (q (q (w 0x273c0f2816d1b5e 0xeec1a984271696 0x14f60d1865683cb 0x9c6138890b0571) (w 0x27e22d3c1c71669 0xaaa2ddc38107a6 0x16f616486430c16 0x358a1fcc3f90e2d)) (q (w 0x19922e1c19700a6 0x24145b7831f05aa 0x173e5d986ed18aa 0xa8e37082a31305) (w 0x96c04e8b431095 0x156a04ec0631116 0x27944da849d1a1a 0x11a22efc6ed0de6))) (q (q (w 0x157c1c580050a16 0x26d406180c10ab6 0x225400f86db0d12 0x28c09d8a2d0556) (w 0x14073805e8717 0x4943c4855b0abe 0x1a2433989b50186 0x2672002c0a30276)) (q (w 0x984073850b0c16 0x19fc366820302e6 0x1c23e80910cfa 0x4ec06180c1071e) (w 0x15c41f5400784fe 0x39c005850b0712 0x4943c4855b0abe 0x1a1c34588fd0e9e))))) (q (q (q (q (w 0x1914156827f000e 0x143c686db14be 0x133c09d80a30716 0x1e1018664800b) (w 0xda202fc3b10115 0x214417c408b8a82 0x1c64398880f17e2 0x12f47ac892d0e82)) (q (w 0x141c75e409186c6 0x77c38e84228183 0xc8403389048187 0x4ee1b18aa480cf) (w 0x28520e2c1c5002d 0x269427141df8506 0x26243204283952e 0xa94270812685f3))) (q (q (w 0x24b433988bf1656 0xffc1e68e74854b 0xe2e4968719082e 0x35ca1c7c6f70379) (w 0x82c05943b198ba 0x26143d1804b0167 0x13140de44698332 0x19cc0cc837b1122)) (q (w 0x684364447d925a 0x53c4cb830d061e 0x20ac00b44cf89c6 0x142e2f987e689c3) (w 0x30ea2b8c20b0e0d 0xd6a252c76b094a 0x75444045ef86e6 0x118c49341d591aa)))) (q (q (q (w 0x8cc0dc891c8beb 0x10fc32d42318462 0x299a119c99109aa 0x56295878b002a) (w 0x5408a828d1b05 0x4b404984611cf2 0x3d44c88bdd17fa 0x13645bd401597ba)) (q (w 0x2f52146c4610286 0x118414686058a4e 0x12d461d4015802a 0x182e1898a6a851b) (w 0x10e441185891449 0x1fc3188d828c53 0x12b4040861d0132 0xec411858908aa))) (q (q (w 0x204421c8015025a 0x18a402083688133 0x3d52020c0990882 0x10602080998cb2) (w 0x10e61f283e91e21 0x4b421c8a2506b5 0xe4c0438bfd17ba 0x23a21cc4a30082)) (q (w 0x363400a8e71082a 0xafa220c04106ba 0x36dc77385a11a32 0x15ec1f483e70882) (w 0x2e421c84ad0b0a 0x545ee8bfd025a 0xf9e1c983790082 0x23c6db84ed0fbd)))))) (q (q (q (q (q (w 0xde41ae8d8d082a 0xf9c1b483130726 0x1045c980151ce2 0x1041198bfc811f) (w 0x8cc05b84b08467 0x1060208bfd011e 0x1044c884351bc1 0x10cc2188f54811f)) (q (w 0x2f5a020c08f0082 0x23dc047caaf06de 0x51c26c82338ace 0x51e096814d1322) (w 0x4b42b3808f0999 0x247c00b408f8082 0x14ec31080d686f3 0x34bc34f43e794d6))) (q (q (w 0x14c00b43e98582 0x188431180d68873 0x1944527864081af 0xfa472f823501ae) (w 0x235c18988af04a6 0x25044fa89c70282 0xf9a06bcbb30f0a 0x207c7388cff0626)) (q (w 0x39c45c9804101ae 0x3272047c08f002a 0x3a406bcdb70626 0xf9c0f2850887cf) (w 0x39c45c98293103e 0x136c26a835b002a 0x79604784d9002e 0x16740e38569193d)))) (q (q (q (w 0x2f8c01a835d194e 0x6140848ab5121a 0x3d1471e8a6287cf 0xda40c283e71b6e) (w 0x5c32b86c703ca 0xbc6a68b93025a 0x51c26d84d506b6 0x23c26c8bdd0082)) (q (w 0x1c4125865a83cb 0xbc09681e500a6 0x51c26d84d506b6 0x23c26c8bdd0082) (w 0x5bc0b6832680e3 0x10a427280530036 0x6e1a9852f005e 0x196400d85890465))) (q (q (w 0x51c0388bfd0286 0x2142038c041025a 0x141c491408f85ae 0x23c25a85671116) (w 0x1964096892d0e56 0x134c231892a828f 0x15d40a3803b0ace 0x1042f989ad002a)) (q (w 0x51e0388bfd025a 0x13940f2c63d15dd 0x134c2c4802f0fa6 0x1c400a803b0ace) (w 0x5340a1812d0082 0x1794528432797fa 0x12d42b38ec90a0e 0x51c1938577011e))))) (q (q (q (q (w 0x540968bfd0be6 0x299a047c0710082 0xd4c6738bd90732 0x4b426c856719fa) (w 0x23c0388041002a 0xc9e3118bc0828f 0x15dc57a835319f9 0x2ecc3ca83270bca)) (q (w 0x51c5c9801500e2 0x14ec1f486408733 0x94c12c82e70516 0xaec323860f0892) (w 0x12342b585e70bd2 0x25043bd87691b6e 0x93468f42e78c46 0x16b432d86070496))) (q (q (w 0x1041cc84b50c7e 0x179431189910aee 0x1e143ca832705ce 0x1c46c68d4d1766) (w 0x51c5c980151ce2 0x19b40df4147811e 0xe6605b87d285cf 0x1c6038808f028e)) (q (w 0x12b41ad80871c4d 0x23e05b80930f42 0xf7c1a0860b0075 0x5447b835b1726) (w 0xee28380710f42 0x2fb20a3c4db12f9 0x13cc27a85cb08da 0x24b44a0872b0ed2)))) (q (q (q (w 0xf1c1d683f10bca 0x36c2c68ba51b6e 0xc9a1a0cd8d1ce2 0xf7e2f2894113ea) (w 0x1c6439586df1b21 0x22a1f3c92d163e 0xe9c1f3801713de 0xd741a083df07e2)) (q (w 0x2e4c73884b31b1a 0x21c04287870616 0x44c08d84d901b6 0xd6c01d802f011e) (w 0x540968493028e 0x1c43d080b70082 0x136400c403b8126 0x2dc096803b1322))) (q (q (w 0x14c440640199022 0x1c4020812d0ace 0x22e12580168077 0xf1c1f8820d0bed) (w 0x139416b885101d6 0x239401786590036 0x17cc01d8589096a 0x645fe8143029a)) (q (w 0x4b400a804100e2 0x26c1918110802b 0xb419282468033 0x2f745fe8015025a) (w 0x6e447c401b9322 0x44c0bc80131cc6 0x3cc05b80930032 0x2f745fe8015025a))))))) (q (q (q (q (q (q (w 0x25200cc01b1322 0x4c1ad817904d2 0x3cc05b809312fa 0x64017857b14ce) (w 0x2ff45ee89910036 0xc2009c015025a 0x4e00980158cb2 0x2fc200cc4331ea9)) (q (w 0x12ca00dc953027a 0x11da01dc4b10fd6 0xeda020c98317f2 0x157a038c1310e1e) (w 0xc64235849f0702 0x1bdc1b5408f8a36 0x1d8c2d94095837a 0x3439c409b836e))) (q (q (w 0x9c2e9400b8016 0x93c62e411b804a 0x50e12280168263 0x5a0a3c1dd002d) (w 0xc4c43c41b7999a 0x24d43258e888373 0x3420eec2d71c1a 0x23fc2fc40d181d2)) (q (w 0x5a106c0171dda 0xc9413541b18362 0x3bb440a426b8652 0x277c2de849c8653) (w 0x3b3a1a0c9150cde 0x49a1e3ccab07ba 0xf4c24243dd8236 0x1cc41c0800d003e)))) (q (q (q (w 0x2c8c4c187171c1a 0x230c30488c1125a 0x16ea1efc3c31072 0x38344a188a5106a) (w 0x1c5c00f800d07f2 0x24b4398849d1306 0x3ce439888a3093e 0xfe446943e7925a)) (q (w 0x12fa1f3c3e71152 0x21541c0874b0dee 0x24b470689430e62 0x69439181bc87d3) (w 0x26e41c885170832 0x252c706894313be 0x339400b43f18212 0x11060a586b48853))) (q (q (w 0x295a242c9191181 0x52c101816b061e 0x25b44e281290156 0x157c072874f0dea) (w 0x1c6c3dc841b0e6a 0x128e432882f10da 0x16b43228939153d 0x133643e8994897f)) (q (w 0x12f478444d390fe 0x11ac055815889cb 0x11ae1f484bb1666 0x1efa122c2451915) (w 0x1bb41a344ed8916 0xd1e4a089c71766 0x1426439875110d1 0x159a297c20b1bf1))))) (q (q (q (q (w 0x3bd425a811d0182 0x24b4398812d10aa 0x188c37140c18896 0xca672183288a63) (w 0x349423583a3121d 0x24b4395886b10c2 0x112c4a0877b1d8a 0x1c9c25d84848747)) (q (w 0x22d476283a3015a 0x24b44a086730ef6 0x3cba1d1c17f0896 0x8c450a44bb8e4e) (w 0x157e13989ee8463 0x27c425141e983d2 0x2052251c17f10c2 0x1e740f345859aca))) (q (q (w 0x16ee07a8b748b13 0x16f62328273016a 0xe56056839510c9 0xf9a2e5c4bd07f1) (w 0x8dc1e843e7897a 0x2ee40e886570bef 0x182662a8c568bf3 0x8c2314c33515d5)) (q (w 0x13ca0efc19703be 0x77a118ce7507ee 0x260c093809f006a 0x3052318c92d0ce6) (w 0x26546ba84b50172 0x65c07484d30a1a 0x3022269c631090a 0x134c43f86339882)))) (q (q (q (w 0x11f2269c6570dea 0x365c441886112e6 0xbe2323c92d136a 0x2dbc4b982f9863e) (w 0x387c271862318aa 0x12140748d251062 0x195c37a892d136a 0x8c232ecbb30f0a)) (q (w 0x24b433981270a1a 0x1986721886a8463 0x1974331c2311102 0x1bd44a08a070b1a) (w 0x19e232ec4d30cae 0x386c20d8669896a 0x7cc1da84cf0b46 0xb244b9825b09c6))) (q (q (w 0x230443f8869058a 0x134c32e88391186 0x26d438c86730b1a 0x195c36a86f5125a) (w 0xb161098bb30f0a 0xc9c44e81f106b1 0x3a46cd84f50752 0x5fc7388b930896)) (q (w 0x271c2c682c50026 0xb164a089f5140e 0x1f041acc4c5037d 0x8e4286899502b6) (w 0x220c6cb89730346 0x19cc4158985090a 0x13c340892d136a 0x195c36382c5002e)))))) (q (q (q (q (q (w 0x1d5c2b6889c82b7 0x366c1d780ab02b2 0x5fc5c9844b0636 0x281c2c6815b0026) (w 0x1a0449686731282 0x1b1c1628017009e 0x32440c7415b8cae 0x1ac42d98625061a)) (q (w 0x82c3b281bf18ae 0x8e400781590406 0xedc0088a788637 0xbb46c387050296) (w 0x8dc18d8a630446 0x2fa417580e50472 0x21fc4b9838b1056 0x56c46188c11ce2))) (q (q (w 0xb1400b804f0d02 0x1c644da86f50d8e 0x24b432b877b0ce6 0x56e1f9858d1282) (w 0x3a841b687df06ed 0x2202162c573032e 0x1f7c43e42ed8c8e 0x12140748f090753)) (q (w 0x198c0ad892d136a 0x281c0ad83f3058a 0xed632b86f51282 0x79c0e787cd160d) (w 0x143478488831112 0x73e24280e91b2e 0x18c4118866105d9 0xed424681cf1306)))) (q (q (q (w 0x25043b48a0702b6 0x195c37a892d136a 0x73c1d48994876b 0x5c4158dbd090a) (w 0x24b433989b5076a 0xfdc7ac41cf82b6 0x303415643a98f4e 0x1a7c10583131cbe)) (q (w 0x30d402283a91076 0x3a41b480ad1c32 0x250450386570daa 0x4c0bf892d0ce6) (w 0x8b418985a68417 0x84c125820b032e 0x82e07485330b1a 0x2cd40e38c771631))) (q (q (w 0x12646db85730626 0x2e4c074820b002e 0xfcc0e7801302fe 0xb8c1d8415b82b6) (w 0x31541608869039f 0x27b42718bf512e6 0x2ee418989b50dea 0x39c443f892d0cae)) (q (w 0x56c41c88c31182 0x82e43686b882b7 0x2e141d4c09f0d7d 0x19640ad43b19862) (w 0x22bc160864c82b7 0x1e8c34c89c71ed6 0xa0e1898282876b 0x2fc5248b710409))))) (q (q (q (q (w 0xea41da4205832e 0x7a21d4c0e90626 0x65c524822d058a 0xb5c42941e98496) (w 0x2922116c7e519a6 0x3f41d843b59476 0x132447e89f50486 0x276437686ef09a2)) (q (w 0x1f9411682d71812 0x23a43118313076a 0xec643f88c3032e 0x1fea1dac6591ce1) (w 0x287c20743f7806a 0x3b4c76283a708d6 0x1dac0bf88b50896 0x27c01a8043007a))) (q (q (w 0x24c44878a070ef6 0x11ae074858d1282 0x363c3188845002d 0x41c43e448d82b6) (w 0x18c40748485132a 0xa52083cbb30f0a 0xe1c1ea84c503f2 0x3c9c4ca8f651bb6)) (q (w 0x5c23588810c46 0x56c4a089f5020e 0x30ea083c5c1091a 0x41a0fcc4310876) (w 0x133424241078cb2 0x65c3188a7b01d2 0xa36146817e8863 0x2204272850d1c1a)))) (q (q (q (w 0x26d4218801708d6 0x15e4246815b125a 0x2192083c659020e 0x2142218c87b1c86) (w 0xfdc487443b9c3e 0x30ec25a843b1262 0xfdc32c83a287ef 0x41c32b86f50862)) (q (w 0x1042083c15b0b1a 0xea400b43a39a36 0x3ccc57f43f796a6 0xfdc71b8e8888d7) (w 0x12360ad887b0626 0xd6c1b885b51235 0x15cc602827312ee 0x133632c88808993))) (q (q (w 0x133e0838b770919 0x65c1a1809f0abd 0x220443e8f088687 0x2ecc3a2865909a3) (w 0x181a267c3f7099e 0x16b441e883707c2 0x191426a857b046a 0x1bd448a87dd067a)) (q (w 0x164c3a78749000a 0x20c444184b51e12 0x164308e1f099a 0x3b7c22180b71659) (w 0x104462683a7006a 0xdd461d8c23139e 0x2cb404f8f6a87c3 0x20f42bd84551bd6)))))))) (q (q (q (q (q (q (q (w 0x30ec41983e1084e 0x30ec1ba80050cb2 0x16267848d020e 0x1d7c71781ad0ccd) (w 0x1b5448a831f067a 0x1d24365862f0dea 0x13442868baf0e9e 0x20c4441817f1102)) (q (w 0x41c4308e1f0cb2 0x17f44794107899e 0x1a4c48d84110456 0xac5b9817887c3) (w 0xdc41ad802b88ba 0x15cc6028ced07c2 0xf84015883c87c3 0x21aa015c57319da))) (q (q (w 0x2b47b543e1963a 0x5fc32c83e10592 0x160028107099e 0x16ac208817b045d) (w 0x29241608852820f 0x29ec32c817f17e6 0xc4c0cb83b10af2 0x1645f1422f90fe)) (q (w 0x8b4252857b09aa 0x30ec1ba81f91182 0xae40308d1880b3 0x1b6405a8eaf02aa) (w 0xc4c42982c10822 0x25445988e5c83f3 0x38445368c6d0dd6 0x223c400822d03f2)))) (q (q (q (w 0xb0446089af0a0e 0x1640bf8bf310a6 0x1d3a0fcc87f0626 0x10d412087c31886) (w 0x5c46081f9082a 0x21fc189805902fe 0x3c09440598cb2 0x315c14283510756)) (q (w 0x327412c896d18ba 0x74452d86571772 0x8bc00b80591192 0x21fc18988c31072) (w 0x1c8c2288a0080b3 0x107c28b81bd0dee 0x2fcc12081e7083a 0x5fc32c88c31182))) (q (q (w 0xd0c399874f16ee 0x170c52487c30582 0x6f645080590b1a 0x7e632b85f71771) (w 0x23240de85f9002d 0xa7c18980590992 0x21fc0ad88a11186 0x5ec25f4059800a)) (q (w 0x30ec53d8c25096a 0x21a41648c68837b 0x16002887f00b2 0x2e4a02cc6591b19) (w 0x144c770422d8cb2 0x29343c282951382 0x9346c485ad179e 0xb640bc81eb0be2))))) (q (q (q (q (w 0x130425c80d30582 0x2d42e08623096a 0x25645ed8112845f 0x33c0698061187a) (w 0x3ab2030c093016a 0xd743c2840d1382 0x18416089690c86 0x4b4049822f0746)) (q (w 0x4c0bf844b086a 0x1863118bfd017e 0xc4c0308c9d1b6d 0x3a432c85c3002e) (w 0x16c29983b5045a 0x16e002815b00b2 0x1964030c0d7002d 0xed411680e90992))) (q (q (w 0x16402d85330b86 0x14c202dc15b000a 0x5fc5c984850626 0xed432c81410026) (w 0x33e002805b06d2 0x259c4bb826d1b05 0x29c45d280930a96 0xae2b9802b143a)) (q (w 0x14c1258db30071 0x2ff4015806101a7 0x16c4088435025a 0x33c32c8b9301d2) (w 0xed4299815b00b2 0x10d40694005800a 0x3a41d484e08057 0x18c400b405b915a)))) (q (q (q (w 0x16c46540cf9056 0x8c202dc0051116 0x34e074892d0e56 0x3a4069828310c9) (w 0x235c002805b1116 0x16e00288cb000a 0xfdc069c0051115 0xc4c2a0843681af)) (q (w 0x16c06b888b01d2 0x16e00288cb000a 0x56e25a8c3b10f9 0x12d425e8c3b02fd) (w 0x1406b88ca845f 0x38ac039809c81af 0x16c00288751116 0x16e00288cb01ae))) (q (q (w 0x71c3288c9f1731 0x227459a87950ad2 0x27c6da40739766 0x5c6c88efd0442) (w 0xcd437082531aaa 0x1b1c0a082c10662 0x30204ec65712da 0x12e404a4231882a)) (q (w 0xf0c0958383001a 0x195c4b68efd1dea 0x24b439584f5079a 0x3cfa006cebd0896) (w 0xc402d8095800a 0xe940bf405b800a 0x243c4988035015a 0x93626386568497)))))) (q (q (q (q (q (w 0x144568063019e 0x77e0ef80168687 0x135a1d1c14b0da1 0x30ec25a80d1013e) (w 0x3540bf40d191ae 0x16c00288d701a2 0x34c07480d70686 0x16c125843680b7)) (q (w 0x232c06b834301a6 0x65c534405b800a 0x34e05a89ee81a3 0x16a068c05301a1) (w 0x160028031012a 0xfc09f8abd0d65 0x21ec44087bb019e 0x157202dc92d0e32))) (q (q (w 0x11ea04ac4170a36 0xb3c33680d588ce 0xbe419c40d7812a 0xb043118c55067a) (w 0x92e418858d1492 0x317435282e314a1 0xe2c11c823718aa 0x92c00b8e4d0346)) (q (w 0x20c443d888112e6 0x195c37a85c11106 0x92e5d987850e8a 0x2cd2167c6f50c65) (w 0x18245dc4217842e 0x12445288350756 0x7f45354343809e 0x8dc189862318aa)))) (q (q (q (w 0xd0c34082eb0472 0x1e5432b86c70dea 0x85c5dc41fd9766 0x5c0fe81270626) (w 0x195c4b6824b059e 0x3a5c43e42178b82 0x15b45c1424b896a 0x194c62a81ba859f)) (q (w 0x23f44fa86ed0ca2 0x8fc25b41bb8d32 0x53c4f6813f0996 0x218441888830876) (w 0x2484320413f9c3e 0xc7425b89890aba 0x21ea175c9250996 0x85c3dd8881027e))) (q (q (w 0x25b438c8668827f 0xe9632b892d1286 0x1ad46c38a470319 0x27c41688852831b) (w 0x356404f89ff0946 0x1ee411e823f0376 0x1704002882f022e 0x188c09f8313042e)) (q (w 0x7b4171818c847b 0x15fc0d6838d02c6 0x32444d388531482 0x188c11e825b0592) (w 0x4fc5dc858d0626 0xd1c432418d8b82 0x85c2e0818d114a 0x27d4121418d827e))))) (q (q (q (q (w 0x8f63778473071a 0x86c4298a411922 0xc4c311825b1c86 0x1f14435869f007e) (w 0x20aa01fc8cf1146 0x20d427641fd83fa 0xfc0c681fd114a 0x170400284e9027e)) (q (w 0xc7417c403f842e 0x10ec74487850996 0x188c70f88311766 0x4fe4308881029e) (w 0xb3a0c6c2170b1a 0x5cc25e87550e4a 0x25cc28b84f905c6 0x24544da86e9012a))) (q (q (w 0x1bc43798a3713ea 0x188c43686ed0dde 0x1b240fb8ef88437 0x31546058c090352) (w 0x20bc18986230436 0x1704274858d10da 0x15fc0ac83188437 0x3940b180a90996)) (q (w 0x120c4298c911482 0xc4c3118283134e 0x7f410d825b0592 0xfc02e818d0b82) (w 0x27e201fc005042e 0x2a432f84cb0a36 0x28dc4298a4101ca 0x96c18982830906)))) (q (q (q (w 0x219471b8b6d0dda 0xfc45288350862 0x8f201fc217031a 0x214c6488a4101be) (w 0xc4c31182831c86 0xfc467886b0d3e 0x142748217031a 0xb0416881ce807f)) (q (w 0xa2470684190346 0x58e2c68f310cae 0x58a0c6c18f1bcd 0x220c16280171c9a) (w 0x387c14441cf9062 0xa3c0bf887d039e 0x20c401f80050b1a 0x2d520e7c88b1102))) (q (q (w 0xeac70742178ae6 0x1b1c70b86810512 0x2ac11c82370f0a 0x20ac28c8bb30cae) (w 0x86e25e804f07f2 0x85e01f82170009 0x5fc10b83950b95 0x196c01f8005051e)) (q (w 0xeac1688c56842f 0x20ac28c8e890156 0x3a2211ec04f1952 0x5c162823f8d3e) (w 0xa3c0bf8313047a 0x20ec0e7803f000a 0x85c46b8217119e 0xb8c1c081a4839f))))))) (q (q (q (q (q (q (w 0x145c62b8c5d0e46 0x2ee45fa82d10e62 0xc4c79889ed1956 0x229441a8217897a) (w 0x2802141c4e904b7 0x110c1c483d3071e 0x2c3c322824103ce 0x18b44f28915136a)) (q (w 0x1bb437886f30c42 0xc4c2c68c0913b2 0xb1400b4241897a 0x5fc1208e370506) (w 0x21ec4528005051e 0xfc0e788a3115a 0x3a940428aa0807f 0x26ba0e7c19713de))) (q (q (w 0x2e3c283878b158a 0x2341fe817f097a 0x1dd46034241877e 0x2e3a141c8810626) (w 0x904141428f8f16 0x20c01f8005077e 0x12f44d74241800a 0xb1605683408507)) (q (w 0x9042328ba51541 0x20c32c8005007e 0x3f41fd403f800a 0x2b422340fd8e2e) (w 0xb3e2838c648483 0x3bd424e84b91125 0x36c07285010886 0x24b439886731dfa)))) (q (q (q (w 0x190412c85ec85f3 0xbc40f88851066e 0xf6417c811d013a 0xc4c3118a6b0ca2) (w 0x1e143ca8675059e 0x5c5d986570dda 0x5fc002858d040a 0x4c4c88b9317fa)) (q (w 0x36340a088cf1076 0xfc0a088d7007e 0x96634f8d04813b 0x5fc04e82f186d2) (w 0xfc0a080131726 0xefc046828e813b 0xdc4217840c811b 0xa3c3c58c06851f))) (q (q (w 0x1404e83bf05f3 0x27601f899117ba 0x14a439b84f703b1 0x1417e8bdd0a0e) (w 0x27401f8bdd1726 0x27404c803e813b 0x196409c87ee8133 0x208a0ecc03f013a)) (q (w 0x1aa42b3843d13f6 0x4b404c81d90a4e 0xfc55d813300f2 0xbf201fc09d000a) (w 0x1e541ed40998a4e 0x146c3118bb31baa 0x29aa04ec349069a 0x22020ecc507158a))))) (q (q (q (q (w 0x3644531434783ce 0x1b1c1a381e711aa 0x5c5d986570e8a 0xdb40bf89ab02f6) (w 0xd1e2bc8be10b6a 0x19821a4c87d0875 0x2ecc376874503ce 0xd1c0bf834906db)) (q (w 0xd1e01f857917c2 0x235c5a084db17d5 0x79c46b437386e6 0x2ecc3a2837302fe) (w 0x7643c58347049a 0x2e4a0ecc507000a 0x76628381d90c16 0x936440824b1c19))) (q (q (w 0xb8c3b1824b0315 0x2204441858d049a 0x25cc5d987850c46 0x21ec4408cab136a) (w 0x9362538ea48497 0x3a8430b80db0a02 0x63a1a3c5790c62 0x1a040d0800f0882)) (q (w 0x32a453180e5131a 0x16340fe80cf009e 0x7f632b86c7053e 0xeac142800f0e2d) (w 0x315459a8c570686 0x22ac0e883131772 0x1bb40fe88a5106a 0x3b6453441fd9766)))) (q (q (q (w 0x93445184ff074e 0x65c1a380db06ba 0x7f400b86311d42 0x1c6400281d90af2) (w 0x3a82126c03f125a 0x9340fe801706ee 0x1401f824b0af2 0x7f41a98b1083fb)) (q (w 0x7660ec803f000a 0x1b220fec41b0749 0xc5c436882f05aa 0x188c7218c0918aa) (w 0x15f41a78b828497 0xc18d87250b06 0x1a041c5800f01ca 0x13c6548a631056))) (q (q (w 0x1bb44b981fd0496 0x1df45d987950e8a 0x124c32b86c70212 0x153409f86611772) (w 0x14274858d0862 0xfc0ec8bb30dda 0x3cc420d824a827f 0x2ecc3ca86ed0436)) (q (w 0x15341a486611772 0x1bb409f817f0862 0xfc2c681d91766 0x7660fb8294827f) (w 0x213c5e7424b8a2e 0x754531833502f6 0x15e41028017009e 0x1b1c5d987850282)))))) (q (q (q (q (q (w 0x5fa126c0130cae 0xbc60098b9305e2 0x504178824d11ad 0x2e4c4c88db71b1a) (w 0x4fe01f813f17fa 0x25cc0df84c508f5 0x1ad40c7424d812a 0xbd6024835105ea)) (q (w 0x18fc16a83890135 0xf4c31188510a2e 0x22040ad8e0d1286 0x2ecc3c2858d1106) (w 0x146417a89048137 0x19441c481d885eb 0x188c5dc85170c7e 0x2ecc3ca87850626))) (q (q (w 0x367427f41d987a6 0x18c433d835d01b6 0xc6e49687311d42 0xb4417a8e2d0509) (w 0x2842142c1d105aa 0x302417ac28502ca 0x7441ae8b230156 0x76418d8017020e)) (q (w 0x79c70b84150a0e 0x1bd42c684bd1e62 0x1e143a286570d8e 0x5fc04d829f1766) (w 0xfc2bc813f043e 0xd2c0c541d9800a 0x40c3b080df0a42 0x5ac35182f30e22)))) (q (q (q (w 0xc5c32882d507b2 0x188c6048c5514d6 0x235441d88cf0626 0x26c10f817f03b2) (w 0x1bd400284e90b1a 0x2ecc3ca87850cae 0x11c204dc03f027e 0x24d449b81f30c4e)) (q (w 0x387c4a1814f09c6 0x20c4440815b10c2 0xb240de41038b1a 0x13e20adcc3b022e) (w 0xb14311818b99de 0x163479881e7097a 0x2ecc3c287450212 0x6f62bc815b02fe))) (q (q (w 0x5fc0de825910d5 0x1bd404d810302b6 0x4fc01f85790cae 0x40e04180048137) (w 0x161a0adc0ab0755 0xbc1ad8a5b08b6 0x45408983710616 0x1e5436382cf020e)) (q (w 0x2d400b8bb30cae 0x2e4c096857901a2 0x3d45fe80931b6e 0x44e5ee8991086a) (w 0xfc09f800505e2 0x50446b809b0282 0x34c29b409b8136 0x2924678846504e6))))) (q (q (q (q (w 0x2b1428f8bf481a7 0x6f6440813f8ff2 0x76627489cb1799 0x7a40918163002d) (w 0x21f402d80cf07f2 0x26c0de81d902fe 0x21ec4188883000a 0x16e445803f1102)) (q (w 0x5a05dc09b0175 0xc4c4f640cf83d2 0x4060808a4882c7 0x40400b821b04b5) (w 0x26c00284e90b1a 0x40605d817f00b6 0xc4c604823d1aed 0x233c4518bb30dda))) (q (q (w 0x2ec0bf81011076 0x2f1c114405b80b6 0x130450c86530ad2 0x9e413f89350972) (w 0x8dc52d82531212 0x75419983350472 0xa7c0f480171b22 0x2ecc3ca88cf02fe)) (q (w 0x25043b488d70026 0x26446db81410266 0xfc274805b1726 0x265a02dc0050136) (w 0x9340d086d304c2 0x7cc4da866f0d92 0x32ac08481fd063a 0x20c4441814f13da)))) (q (q (q (w 0xa2205dc86110f6 0x387c05d817f10fa 0x16c2c6883110f6 0x58a05dc2130136) (w 0x4a2080c01d0592 0x94417941638152 0x315418c882f05aa 0x2b405583131812)) (q (w 0x153470b83f90832 0x2ecc37687850862 0x12f402d836d1e62 0x406080803f02fe) (w 0x16c04d80050176 0x6f644b817e8177 0x20ac39d809f01b6 0x21ec4308e1f1952))) (q (q (w 0x1405d80170202 0x31a205dc05b0136 0x16c05d88810d3e 0x4062b4861a8177) (w 0xc5c2f486210b9a 0x60c1d541d5839a 0x75436486650392 0x4f4189899b0342)) (q (w 0x1bb40a088cf1076 0x25043b48bb30f2a 0x2b4499825504a6 0x2e4c084866f15d6) (w 0x1a7c1b4801302fe 0x2ec0d0cdb70282 0x16e04d803f00b6 0x383428382fd027d))))))))) (q (q (q (q (q (q (q (q (w 0x2ee10f817f097a 0x4fe4c180db188d 0xbd20e4c841042d 0x292400b81c903a2) (w 0x1b1c14f858d0582 0x4fc0558c090cae 0x2ecc37687851c2e 0xfc05d84bd09d2)) (q (w 0x2ee002821f02fe 0x5c11b81d107a1 0x195c06983131772 0xfc46a8005053e) (w 0x16c05d88cf1102 0x16f45ee40bb8136 0x1404d80bb17fa 0x2cb404f82dc8177))) (q (q (w 0x7422f84b50592 0x55401541c99876 0x12ac00b87f70f72 0x31f45dc82850ba2) (w 0x2ac4ee8861105e 0x4fc7988e17015a 0x15340e4817f097a 0x1bb43a287850d8e)) (q (w 0xfc2c68bb30cae 0x2ec02d80050136 0x724120817e83ab 0x7540ecc88110d6) (w 0x1404d80bb00b6 0x156c49d82ac83ab 0x158c616850702f6 0x2cb404f8787072e)))) (q (q (q (w 0x7422f84b50592 0x75443a41e99876 0x12f409f41d58176 0x7540fec0ad027f) (w 0x2ec02d81e902fe 0x16c0ec80050136 0x684002809b0176 0x196404d803f0176)) (q (w 0x5bc72040058206 0x16a422185bf0c3a 0x5ec5398777170e 0x1cc4337825315d6) (w 0x2b449681091266 0x1374460405b896a 0x2ee798817e8137 0x218470f87790789))) (q (q (w 0x21ec311824d0526 0x1d144418831110e 0x40e0028bb30f0a 0x19420d0c8770ca1) (w 0xc4c5dc86530496 0x17044b98623012a 0x7565d987950e8a 0x194416a851b10ed)) (q (w 0x30245dc8c550ca6 0x75441a8b6d0626 0x2ecc3ca86ed0b82 0xb544c341038206) (w 0x2ee462a86530ca2 0x20ec31183131812 0x1e5408181d59102 0x40e2e08bb30dda))))) (q (q (q (q (w 0x265426284cb07b5 0x2ecc3ca850d1e4e 0x29442d884b683b3 0x179426584e30c82) (w 0x176c21d88611c3e 0x76443f83bf0526 0x220c41888870c46 0x1e1437685c10aee)) (q (w 0x20e435241e99766 0x14ec16a851b03ee 0x302462a8bf50ca2 0x1bb431183131772) (w 0xc9a10bcbb30f2a 0x85c1df85db0bca 0x1e542e0857703d2 0x1e540ea80051766))) (q (q (w 0x40c2e08bb30dda 0x179c25584208207 0x9342e78a511cea 0x1b4c36686ff05c6) (w 0x39d20eac6cf0da2 0x12dc262828b1caa 0x180c21d8641063e 0x97414f82c909c6)) (q (w 0x315442e860f03aa 0x1e1455a877d0ed2 0x4244a086f5136a 0x195c311892d1766) (w 0x20c444488871e56 0x17a42e641d59106 0xb540d041e9839a 0x3a243ca851b05a2)))) (q (q (q (w 0xc4c5d98bb917ea 0xb9a10bc8410343 0x21c4436882f10ba 0xb4416a831719c6) (w 0x2ad428d85170592 0x3a2410b87850f2a 0xc4c5d9810917ea 0x40c0ea82930c46)) (q (w 0x11b417341d5800a 0x217418b81a9178e 0x1da47448a6b18aa 0x1bb43c28795156a) (w 0x25041898bb91446 0x234c3118bb30212 0x2354440883b119e 0x1408181d51436))) (q (q (w 0x210c35241038cb2 0xf6474482d10352 0x1e5432881f714d6 0x2ee431183131766) (w 0x21742368e3a83ab 0x754476856b1446 0xb4432883d903ee 0x1e143ca8ab50352)) (q (w 0x4245dc8e8914d6 0x222c18986231766 0x1402081c0050206 0x183c22182e90eea) (w 0x4243be86231446 0x145c14541d581b6 0x29ac2368242842f 0x86e07480df05d2)))))) (q (q (q (q (q (w 0x15742ad838707b5 0x9060c08996843f 0x542125c65911a5 0x54634f886b015a) (w 0x6f604f80ad0379 0x94622781590e51 0x18a12acb9103cd 0xa4c24280638cb2)) (q (w 0xa4c254888084b3 0x1412c81b904b7 0x2dc5b58b748373 0x26546ba84b508c6) (w 0x30c406d84850a1a 0x3494721806310fe 0xbb2031cbb30dda 0x966418887f0952))) (q (q (w 0x390c59a82d50415 0x9641898bb91812 0x31542e0882b008a 0x49c4c18bb30dda) (w 0x24b4339810300c6 0x3c9c440420b8372 0xeec2078415118a 0x28c3ee8bbf06b6)) (q (w 0xec1b7887f10c2 0x840594259813e 0x390c59a82d7105e 0x10c412c83131812) (w 0x49c01a80090416 0x1bb433980631306 0x124c0dc8bb3125a 0xc7c48240638206)))) (q (q (q (w 0x39c0c483ea8167 0x387c3938aeb0ebe 0x14443887f10c2 0x22e459a41898206) (w 0xb54692886d0dc2 0xc4c5dc8c091c86 0x19bc62a81b90312 0x24b408486ed0ce6)) (q (w 0x40c031817f1766 0x13d4288825080c7 0x1cac02283ad0a7e 0x24b433981270012) (w 0x1412d420b9306 0x399478e82aa84a3 0xfac120866484b3 0x39c12c80a906f6))) (q (q (w 0x265425a80408483 0x231411940418a1a 0x10444084d902ae 0x27c05184310fba) (w 0xc7c12089830416 0x387c62a84e3158a 0x20c4443887f10c2 0x1534084866f1106)) (q (w 0x18c0028bb30dda 0x55e08184930372 0x21a2119ce431a49 0x84004805108d2) (w 0x49c64e82a302ca 0x31c4c186e1166a 0x30246f580bd0466 0x19cc24981570626))))) (q (q (q (q (w 0x2ecc376854d125a 0x622010c1b900c6 0x10dc1f0405198aa 0x144119872710d2) (w 0x19cc337802102fe 0x2ecc49681090dda 0x31742e740218372 0x315402183510406)) (q (w 0xcea028cbb30dda 0x9c038406398ba 0x1c665284030796 0x1c205ec0db0c21) (w 0x15d45aa40718156 0x29c1f388d2818f 0x55e0848ab502c2 0x5ac2c181a1119d))) (q (q (w 0x1b3c12f8a1103da 0x55c05580030296 0x2ad45dc81a902c2 0xc4c74482d10212) (w 0xc14988a28007 0x56c7714003853e 0x233c01a85070252 0x9544ab85031076)) (q (w 0x13a42e08003077e 0x1bb407280db0626 0x19cc5d987950e8a 0x2f40bf80c7125a) (w 0x160c2c086508007 0x13a405388ec818f 0x29e0848ab502c2 0x99c33281eb02f1)))) (q (q (q (w 0xaf415c83ab0322 0x1964053809f0156 0x6a40b0823d002e 0xb040848ab51772) (w 0x1e540638e8905a2 0x22b2053c3131766 0xf6411441578cb2 0x12e431d86510ca6)) (q (w 0x110c77a849d0706 0x255c2ba88fb1256 0x1cc42748717006a 0x2ecc3ca80c7125a) (w 0x27c13982b882b7 0x153c053815702b6 0x5fc74482c10006 0x1406d80df017a))) (q (q (w 0x94418980210206 0x7b406389088007 0x2cd40d4879504f6 0x2ee45d98e890dc2) (w 0xa7c12883130006 0x3f429c40038206 0x12a443d809f1062 0x2b042ba8635056a)) (q (w 0x117c53788970ac6 0x40c01084e9000a 0x399478e40a781b6 0x3a24499866f063e) (w 0x29c0bf80ad0212 0x221c41888830206 0xc70f8861000a 0x1fe205ec983014f))))))) (q (q (q (q (q (q (w 0xef42c9895b0a56 0x12d426c857b1102 0x27c05185350fba 0x145378575017a) (w 0x387c43080210206 0x3bec0bf40bd8006 0xc43080a7017a 0x36c05b8896814f)) (q (w 0xc4c744801d0546 0xc641c0849a817b 0x48c28081710886 0x79c7988c470a0e) (w 0x20bc21b815113e2 0x1bb406d80e51c86 0x24b439886730e8a 0x5fc5d98795018e))) (q (q (w 0xc4c7448deb017a 0x40c0108003014e 0x2cd416888b88007 0x31c00182a30dc2) (w 0x2ecc74481a90f2a 0x40c05383131772 0x13c47458f088007 0x1a6447e8a070e8a)) (q (w 0xdbc24440218a1a 0x15ec556835a814f 0x313c0558862817b 0x1cc438c87ab06c6) (w 0x29c206fc92d0e56 0x2644009896b00a6 0x3f650d889c81cb 0xe9c06f8d8d01ca)))) (q (q (q (w 0x15dc496872b1da6 0x233c41d80051a9a 0xc009817f0282 0xc0a08e71090a) (w 0x21fc189824281cb 0x130425c8929189e 0x5fc08e8d8f16ba 0x2ecc3ca81410266)) (q (w 0x1df445a892d0e62 0x1ca081c0130212 0x366c47583130c46 0x5fc44388c7141e) (w 0x40c009892d0e56 0x384a039c0050006 0x5fc0b0807301be 0x4243be88b5156a))) (q (q (w 0x1400180e50026 0x1cc02c88ac80e7 0x8b444540738006 0x40c0748e128207) (w 0x159a0a8c00301ca 0x4b40a68433184e 0x643a341578026 0x4b40ab842b0cb2)) (q (w 0x3b4c28383a70026 0x1cac009817f1d7a 0x1cc0a88e13125a 0x660728003000a) (w 0x1ce2798a8b0ca9 0x11479c84c11331 0x13d409d81210096 0x2fba072c01302fe))))) (q (q (q (q (w 0x13ac7638ef50982 0x1cc4289851101ca 0x5fc1b1892d0e56 0x1cc04d41518026) (w 0xc4c59a81c702a2 0x1e54467883b1ce2 0x228c496872b1766 0xe4407241518282)) (q (w 0x5fc1b1853f075a 0x7c414a40e58026 0x18842b4865110ba 0x1e14221861d0c3e) (w 0x195c33a8109156a 0x1cc28885130b82 0x24b43958b35038e 0x1c320abcbb30f2a))) (q (q (w 0xe9c014874706fe 0x144c288815709ea 0x1e5400985c100e6 0xfcc496872b1766) (w 0x182039cb35038e 0x94c0e38073123e 0x10d418988af166a 0x50446789911ce2)) (q (w 0x35340a886570cea 0x2204002801911ae 0x1ce0018141090a 0x546002865911d9) (w 0x3a600180e90205 0x64074865900d9 0x660398e1300e6 0x130425c83cb0185)))) (q (q (q (w 0x5fc79c8ca50276 0x1b649687190026 0x288c307885d0435 0x188c1678b8f1436) (w 0x2ad45d987950f0a 0x1b46c681090efa 0x3534467811d023e 0x1862039c13d0282)) (q (w 0x194c3108aa10aea 0x141c1898bb30f2a 0x36c03984650a02 0x47408f806d1b1a) (w 0x4f40a08d4d119e 0x1142608afc80db 0x4ac79c8c350942 0x17846db407386c6))) (q (q (w 0x48409d83a70b8e 0x19441ec85e500e6 0x5fc2bb862314d6 0x19cc5d987950026) (w 0x71c6a6892d0e62 0x1140ac82fe80e7 0x1cc4339812b186a 0x108c2e48478808b)) (q (w 0x5643898721076e 0x329409d83cb0052 0x1cc02281210156 0x4f4009817f06c6) (w 0x42455a892d0e32 0x504467883b1a9a 0x235a014c313166a 0x141c5c78061123e)))))) (q (q (q (q (q (w 0x2cd40e3899114d6 0x1b40148d8d0626 0x1427481411102 0x182022c0190006) (w 0x264421a829b1a92 0x4ac04f85ba80c3 0x2ff42328061006a 0x363402288d717ba)) (q (w 0x2cd412981c70052 0x220403683130dc2 0x19cc00c84e90282 0xa60028003125a) (w 0x1dbc27e404582a2 0x128425a84430baa 0x1852030c527093e 0xe9c2ea84fd096a))) (q (q (w 0x484652813b082a 0x5fc096836300c2 0x24b439887190026 0x196402288ad0a4e) (w 0xc014813300f2 0x1aa43f740458032 0x3d5421985d515be 0xa403c8659008a)) (q (w 0x4cc0028013025a 0xe00c80030272 0x1636386810345 0x5e200cc04b02c5) (w 0xf6a014cde91bea 0x114c2f740458aa2 0x137a025c4ad0962 0x15ec025406182f6)))) (q (q (q (w 0x1b626c87a88097 0x2bc409b807d073d 0xdc41cd828f1542 0xefc096878b01ea) (w 0x11bc22640739ede 0x231a03ec6130c1e 0x10445040c38082 0x1c5c68982ae81d3)) (q (w 0xfaa095c1090cde 0x12415782ad04f6 0x1aea09bc01f030a 0x27ac01281ed0296) (w 0x4e60548123194e 0xdbc2bd8bd70179 0x4dc09440bd86b6 0x4de4b686d5024a))) (q (q (w 0x14c232857714e1 0x14e1df8aa112ae 0x26d470681e70519 0x188c0ec413d925a) (w 0xee41f2895a82a3 0x27c470641579ab6 0x131410f415b90d6 0x5c62308b7a82c7)) (q (w 0x321a0c4c5b906b5 0xb8c1fa83630eaa 0x3cc425e81e707e2 0x64649689b512e6) (w 0x240a0d0c99507e1 0x174a0d4c4b51876 0x1df430984431aa2 0x6a44bf41b98212))))) (q (q (q (q (w 0x78e0f180168353 0x5a0cbc197002d 0x64c00b41ed8456 0x86e11280168327) (w 0x1eb210fca95002d 0x84c3c842258426 0x8ae10989a88453 0x5a116ca0d002d)) (q (w 0x84c56d423398d6 0x9461098a1c847b 0x5a12ac21314f9 0x33b400b425b98f2) (w 0x99e4d5801684bf 0x5a13dcd61002d 0x84c68f428596e6 0xa361098e9c8513))) (q (q (w 0x5a147ceb3002d 0x84c3cc42a39d72 0xabe1098b648557 0x5a15ac21319b5) (w 0x319c00b42cf98f6 0xb764f7801685af 0x5a158c2b1002d 0x355400b429d853a)) (q (w 0xbb64af801685d3 0x5a032c065002d 0x358c00b42f193a2 0xbd65de801685e7) (w 0x5a17ecbc3002d 0x13ec00b42ff8bd6 0x37606e8016862f 0x5a18dc8e9002d)))) (q (q (q (w 0x91400b43278c2e 0xe601c8016848b 0x5a0bac21302e9 0x120400b4213868a) (w 0x83e10780168687 0x5a135c26b002d 0x92400b419d833a 0xca619480168493)) (q (w 0x5a095c12b002d 0x73c00b40298052 0x8161028016839f 0x5a069c0d3002d) (w 0x34400b402b8056 0x346009817e802f 0x342030c35d00c1 0x207463f8a4107c6))) (q (q (w 0xc2c243458626 0x264407a8052868f 0xc40f83471d76 0x16bc1ea829480a7) (w 0x24dc14381f70c5a 0xc4c72f853b1eb2 0x31fc6b280d1097a 0x207c2e08053103a)) (q (w 0xc40a8bf1104a 0x15542ac860680a7 0x24d42378091082a 0x38bc25e8ec70b5a) (w 0x1e1439880d1046a 0x2ecc4968e891cbe 0xc4c41480531032 0x205440f882517e2)))))))) (q (q (q (q (q (w 0x1592029c003053e 0x2efc05e40f58982 0xc7c11b8e5e817b 0xa562328b7483ef) (w 0x14a1a3c29f068d 0x183a029c003020a 0x20a2082c5830afa 0x28c38a43498006)) (q (w 0x10e4179434b858e 0xe9c2f2867685e7 0xfa21a7c5e30bba 0xfc414436d897a) (w 0x1cc5c7436f80a6 0xd16311834480e7 0x31cc25a8171137d 0x207c14f8bf1068a))) (q (q (w 0xd1625e8c7282e3 0x2fc41a2817102fd 0x21420b8c81f053e 0x5c40688345897a) (w 0x196414f8bf1103e 0xdbc029803f102a 0x19d4637899a82e3 0x195c18986f50daa)) (q (w 0x6ce0d9817886df 0x14c01f81711635 0x14e0c182ac807f 0x14a030c0610501) (w 0xdc41ad4053815e 0x406129810082e3 0xa060e5823712e1 0x195c4b6803707b9)))) (q (q (q (w 0xdce32c8348806f 0xaa418e82390ccd 0x2ecc376833916de 0x68219cc6570daa) (w 0x2e4c1a341a186c6 0x17a42aa828686ff 0x18bc31686c90122 0x266c6c681ad126a)) (q (w 0xac02e8e2f097a 0x207c5f8880f1042 0xa7c40889911a9a 0x4b45d987850dda) (w 0xfc1a48db701a2 0x1761bf8003068e 0xab4004801f0405 0x6146538c9d18ae))) (q (q (w 0x208418982a1062a 0xa7c6a68bf1101e 0x74432b86750daa 0x36dc001837f00ba) (w 0x7e1b98347007e 0x7340f481011421 0x190c310862f0d92 0x38bc25e81ad10a2)) (q (w 0x1da45d9878502a6 0x217c1f780d11282 0x2fc4413880f1042 0x1bb4001829f0206) (w 0xd1c01f83491766 0x24dc0d68a9080bb 0x1da048c2cb02fa 0x195c36a82cd00c2))))) (q (q (q (q (w 0x692030c92d0e62 0x31744c4870b070a 0x1f0434a4077846e 0x46c02982ee8203) (w 0x59433687570ade 0x8dc11c8c9d018e 0xa841898a11062a 0xb241bf81d106de)) (q (w 0x2ecc3ca801f0b1a 0x34432b86750daa 0xd1c01f8db700ba 0x207a00fc3490cb2) (w 0x3dbc0e7403f8526 0xa416c8d7280a7 0xa64c88bfd0872 0xda401480171321))) (q (q (w 0xc4094017803e 0xfbc1498029803e 0x14c02ec3490006 0x196463f40538052) (w 0x35dc1898a410207 0xc40a862300a6 0x14e014805d0692 0x35cc18982c10f2d)) (q (w 0x15e413385ad0c46 0x205402e802900a6 0x3c241f740538006 0x9cc16e80b51c52) (w 0x302437989b5103a 0x5fc6b982c1102a 0xc58d80d316ee 0x174014834900a6)))) (q (q (q (w 0x14e32c803e8053 0xd2402e8659002d 0x2e4440e40178052 0x8bc1898995135e) (w 0x17440a8b1b103e 0x2912014c3730006 0xdd44e78107074e 0x2c407740d383a2)) (q (w 0x19b4342868f011e 0x327411b823918ba 0x7747848b5b18aa 0x34c0bf83131772) (w 0x1bb43638769082a 0x4f44a18731136a 0x24b45d986571282 0xa44138821101e))) (q (q (w 0x8bc00f8017102a 0x20a41f7800300ba 0x150c74c40298006 0x207467f86230626) (w 0x207c21a808d045e 0x34440a8bdd1322 0x20a402e8b1b0052 0xc41486590006)) (w 0x11b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1523743),(2,130869909538296972857040910),(3,30225064149929771279663110),(5,517972787932028935),(6,2332729674414459505956166010355734),(9,1761313),(10,225),(11,13893058606),(12,10551893424771143294983),(13,100065222271009),(14,986406528108871734),(15,1523767),(16,86748360332894614919053338),(20,13893058592),(21,596757828733772537927501488174),(24,1966305),(25,68009715026031669142495374),(27,3948044602131592912907),(28,596757828733772546724601143342),(29,968387732626915470),(31,126458871078942),(32,7932536850888888934426),(34,7707602883516972974824244885725256),(37,8523382168583398432918),(40,30224879637448639662645254),(41,132506587684894),(42,102816619053134),(44,132504976212001),(45,4868350298766413927032682220806175),(46,1884346),(47,539807449250148082442568892531),(48,1040379898273128473),(49,1000352269497775491762478137376),(50,842252847998574622),(51,3689785682599610654746),(52,1058448728715903022),(54,8302012232489628852247),(55,16107970675),(56,3724368744993824620565539639631365104503808014),(57,71032915307048244773888033),(59,31240868783359909914327059339065503328946188836898),(60,1277980),(62,111838108831314865575084082),(65,1966299),(69,132503030603822),(70,15772278970),(72,396347006932828201),(74,1585320400450592800),(75,72542264183566735836962842),(76,123709756252274),(77,70730425570698803507068954),(78,4243228573495789805645),(83,8670938105125499658439),(89,3221594144),(93,117654254387232),(94,7933032308978427805810),(95,8892371075658583056529),(96,557135886064202096774431907871),(97,569518312461003295929179299866),(98,842273745968218226),(99,25502195772),(100,391858252256043039),(101,8892371096552592826482),(102,240),(103,596756922002532365850288996398),(104,704545),(106,1010265461218782099026634604569),(107,58488060295680909584238072413102014489),(108,32342455257719094366240774),(110,69823841746828046554710062),(111,284757342565251230070105980959),(113,123155436535866),(114,471006293257875727136328867919527997071386),(116,539806844491725536589450043418),(117,1058472921126355058),(118,3948040130970779901969),(122,247614909666674293456846798854),(125,53332488675360),(126,70730646958599258006839383),(127,1080990919330291919),(128,31738066351074601834184738),(129,132505781641246),(130,203417369485362),(131,6125859696912937899834266526113839),(132,420),(134,103916265455784),(137,40047740028863851238456749259437793313),(139,119309226369078),(140,127001244287006),(141,58830448975883),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,53194765430097064021450774),(151,554663030772336848386302378015),(152,2028466281170160629202035841130502),(154,1544788004676755488),(155,8782565639842110285384908540207126),(156,2150190451166623591223145204506647),(157,463918595677175822),(159,8080110801279542091798),(161,132503030833198),(162,32989040082969),(163,102815948431406),(164,86446867058562757462065183),(165,222653386407942),(166,10201727009),(167,3691380768),(168,4243228573495789838368),(171,8523382168583600185458),(172,224852409663494),(173,8265105215403868995616),(175,11437445244293988343833),(176,1612415116274950179),(177,7708187194238051597794652189302816),(180,18943669410320545996094440448819847202),(181,14905419600110310195234),(184,1040448076048335047),(185,1805998431794724936),(186,71032915266509249379713071),(187,116004315774998),(188,12081004712),(191,1753174),(196,1085495617529675945),(197,62477407487675760125590925932080275510),(198,50184320121860138040179832348880232454),(199,10847144912192706764806),(200,2312459644211422063796644600954912),(201,127004935774254),(203,127005875298350),(204,10551947481160811274251),(205,93468958605373),(206,8671005645374336647214),(208,282281462486707491668365008928),(209,1072086298937728802744458010638),(212,1008920126185848921),(213,3568508561317665567574710873074544053856681994),(215,1378133375638200343),(216,1058448727105191982),(217,101716906573991),(219,842268248410013742),(220,66194370739048437453832234),(221,710612645309557085834171400224),(222,8080367521303252688919),(223,1837523629186318408),(224,3210003715041821712398),(225,119861063303371),(226,72846340961464289342849070),(228,8523382168583599997042),(234,986351546889887771),(235,10994520702001000833034),(236,4280122061643208941600),(237,10994736881380184383498),(239,1040432129304018990),(241,129205167022126),(242,116560917356658),(243,1585320401323089952),(246,94019452526638),(248,1414190210337841178),(250,896303953507817708089764036648),(251,3758481453),(252,282280554316432099319497441312),(253,53337423491610958769086355416348311567),(254,8080110801281085603871),(256,842273747243212914),(257,213857293385734),(258,4888632707463334650042174317420590),(259,203417369460786),(260,391843957598060575),(261,2312459641490933091725371234312218),(262,581888338956181413760757661727),(263,1085494515131858990),(264,8892389092256384262289),(265,72846451511323793389076526),(267,259998541668872161279995117602),(269,97318256042030),(270,747804643539490373091471999016),(271,93469830922286),(274,128657021952047),(275,109411771653782901061181479),(276,126457998663727),(277,69520134538887692943245359),(278,1085494517078237230),(279,127007485337689),(280,557107777653434323411017146399),(281,1035927981263011886),(286,1035928531555762223),(287,1008906378532061216),(288,231979954224951399652882347734848739412110256556466203),(289,7707600405823358069161214672863260),(290,8892366574258851520558),(291,6936818032816577257612),(292,72846414752957380297039918),(293,132506587021408),(294,15054128486197920129056),(295,14942272545964605792262),(296,1040455772025569327),(298,8523413693780991590447),(300,421969078570239425368011345855012162256918),(301,8670987648019868377134),(302,1378133375436881971),(303,1085496717980573742),(304,1378164162030895155),(306,2140029502325308604422),(309,68613440102104832433602606),(310,12148170866),(312,846779546632380530),(313,12282388594),(314,12550824050),(315,31133529438104465258635274),(317,8375664084310824402990),(320,11142315362309238022189),(321,4243188036700425650208),(322,1085494518957285422),(323,7248511035),(324,8707921672960638025775),(325,31738103172507353634668578),(326,1035946124346056751),(327,1085468126920122414),(329,15436537953),(330,66195256371941002076930162),(333,1058466322915647630),(334,1085494515199189038),(337,1058448729051447342),(338,56523849355593576647745559),(341,1053945129088532527),(343,1053945127477592111),(344,131953946189870),(345,2213861508018545573910),(346,8633846428353745231919),(347,103916131229862),(349,109412029908202684592807978),(354,15532676472404940611615),(359,8597218666330316947502),(361,25841274978329),(363,1058449279075696686),(367,12416630936),(368,30789479956497),(369,1824012831176761416),(371,247613398103517349159771635746),(372,1040432681274720302),(373,1293582073337797424234011810648152173581713440),(374,72844680538322124657705006),(376,132503232192558),(377,1085481320791023662),(378,1058448727104962606),(380,8523382164185217736849),(382,1040432129639333934),(383,1080993118353317934),(395,8670811982342277775406),(396,1837523630058872904),(397,1085496714423746606),(403,100616521916462),(404,96722735791116796255535134),(405,53330005327897),(412,18943527324513387903853903513211125792),(415,1053962723757842546),(416,15532676472404940611606),(417,1058466321506164782),(418,63228428869688),(420,1966266),(421,130872344540039350153633817),(423,71032730596343301026758716),(424,1823983689890258959),(428,15052993577442018426952),(429,14228750536),(436,12214255649),(437,12027736546106405347334),(438,284757040333823350210137014304),(444,1085481321059459118),(445,14351814606019314769930),(446,1085494518957351078),(453,436892599731879950),(460,1035946125620879474),(464,1040455773166624969),(465,168777316646918),(471,12765556771658379026443),(473,12765628834200420605963),(474,132505781616673),(481,517963990832963606),(482,15089887042496404668448),(483,2332724721747608004249684594130975),(484,15052993577442286829597),(487,27202970916779489044283398),(491,106393737249296278226206736),(495,4543799557756877097648252462030870),(502,360331405596942367),(503,16174022686),(510,8892389116448727556303),(511,1504246261309063182),(512,6774572423133787505701355407032334),(514,255041945181199821217651351566),(521,113812742193227),(530,19109721492803252088469610600157429766),(532,1058470170803527726),(539,15100985398),(540,113809185431598),(543,132505379938449),(544,162180246880262),(546,481935193746874447),(550,1522266157846528083),(554,118211795902578),(555,8265136758751122096278),(556,120410819158130),(559,120410953375858),(561,14430134386),(562,14698569842),(565,8634071641874446803142),(570,47833453633558),(571,50583642456090),(574,136129065503719168921065051837188958052375),(575,8855369500562162974751),(579,130872971697813208642543630),(581,3689560502618242146321),(583,17531416866987304116371462),(584,17281992426349122688160183803695087648),(588,32342123373969347006685210),(589,1540279456911474758),(590,1540279456911474710),(592,1540278906820018198),(594,1040449725315358862),(597,30226724523534539154522129),(605,470998320466051795553780915749505871372314),(609,842273747042017394),(619,1040449725315334258),(625,175925887426592),(631,1558296054712647754),(632,1558296054712647706),(633,1558296054712582170),(634,1558295504352788506),(644,579421831557859770564293869599),(645,10201333784),(647,8855418993431571333149),(654,118209782366374),(658,15532671977602480005158),(662,103366643654770),(663,30830486416546750760304646),(665,16174415905),(666,986407080079573106),(669,63778184716348),(670,30224916589484681816432654),(674,526977238139502632),(675,4280081524847911829536),(676,67706560927641062561021982),(681,1441254696504721440),(688,1080963971965771799),(694,194620672491619),(695,194621209362531),(696,179772432924678),(697,129208120270962),(698,15705358563),(699,15436898419),(700,15705333875),(701,119311441690777),(708,3984933619668491927584),(709,1080990919330169030),(711,411078048925814595148352666896638757109794),(713,53332219985949),(716,1080990366620311591),(719,96768433111086),(744,1585320400987095069),(745,58830449360938),(746,8302021240248908120221),(747,15089887040847741313058),(751,794823699591872109683300106262),(761,15100739608),(762,134154848264306),(765,8302025743848803926161),(767,123158859579485),(768,8154447287109207810198),(769,1612345298024587305),(770,123709756686493),(782,134154512908402),(788,93694961001327506592374815),(796,206715904393304),(798,16443408573),(811,432),(815,203417369329714),(819,282280554242613596177798856738),(822,15089887040847405711394),(823,3449143),(824,3481903),(825,3514655),(826,3547451),(832,166029410197518),(839,3318043),(847,123157516910649),(848,1085494518957596873),(850,32947139636544433371283490),(852,123709622419609),(853,3187043),(854,12617998506),(855,3186983),(859,3186987),(862,3350827),(864,8486186851289478258711),(867,3547439),(870,3186995),(873,3350835),(874,3547447),(882,1630433364417462314),(884,208914927550524),(890,3547457),(894,264946977058585738679398121486),(901,3318099),(907,17594266599438),(908,3514703),(915,10551929453568162258970),(917,3514715),(919,3948067152569081397327),(920,3514711),(924,517972787932479526),(925,282276625233717865230715060255),(928,396364600662482975),(934,1008909128519385149),(936,4243233072146943696927),(937,4280131067192793563168),(940,986402131404865678),(941,16443408569),(942,3481959),(947,1008854700411584542),(948,3416427),(950,3481963),(952,67707741924591246074363936),(958,3449203),(963,127008023109787),(965,121510733349021),(969,842272098311438490),(973,102815746965618),(976,14430150809),(979,1558298803491651610),(980,1013393482733314071),(983,247723820377620494),(984,3221487645),(987,1080990919330308294),(992,1842027227269890082),(996,8523382168583801094294),(998,282280555681626286357427617864),(1000,16443449533),(1007,129208120172658),(1016,15168135282),(1023,12987453666283154538528),(1028,10469253151),(1032,1277985),(1035,6714970653592272502815),(1041,123709286916241),(1045,355810211233259546),(1046,1080990366620311584),(1059,1062978719843835950),(1060,767590530917881425898192125983),(1061,1040445322906222615),(1062,1035907085977788447),(1064,7718240312),(1066,12618090910408166268998),(1068,103366643630194),(1069,963870386016690230),(1070,13873563895874768879689),(1071,1441254139098431518),(1075,121510599155912),(1090,8523238036351483216022),(1094,7718322258),(1097,247614305093061503704348508170),(1099,986406526230118514),(1100,129205167038621),(1102,63228496011351),(1107,986399382491603098),(1112,15167873138),(1114,1666451723256750181),(1119,247724370401951767),(1147,123709890822301),(1149,1017933926604423282),(1150,3383583),(1154,4026925088),(1156,34458075451054643992690728),(1157,12617998487),(1160,103916399558813),(1162,3449209),(1165,1058473471284658290),(1174,428),(1175,481935193209561117),(1177,30790016974870),(1178,7785349176),(1179,6980042808),(1184,416),(1188,842273746773524594),(1189,424),(1190,522465939045089312),(1192,12282405017),(1194,1058466873409683663),(1195,1058466322848104590),(1200,842274846687944858),(1206,3547423),(1209,1585320400450560032),(1210,846779546565165170),(1211,124259109585010),(1214,65289410557456870878118033),(1215,123159664853081),(1217,17594266632214),(1223,91280762051611474205589518),(1224,15033565217),(1226,53332421574688),(1227,170427993702438),(1231,8634058129426230091926),(1232,8523287577596651708530),(1239,4243188036700492759072),(1240,120410080764018),(1242,3514721),(1244,3481935),(1245,4280081524296276901920),(1246,517963988148158493),(1248,3383643),(1249,96768432914478),(1250,175924612169745),(1258,134153036587122),(1262,117659959230487),(1263,3449175),(1267,120960977428594),(1269,463901001410535438),(1272,1008923976489705526),(1274,3416445),(1275,1058472920589369458),(1276,247616118444883924500302872582),(1278,53332219920413),(1281,1017916332539568242),(1283,3416411),(1285,1058472920119394418),(1288,3959832618),(1289,10551929453568162258958),(1291,1053905541636317214),(1292,124256894992498),(1293,8634112177563386011744),(1296,8265123215508995563547),(1297,63779392733266),(1299,1013430876934242385),(1300,102816686727318),(1301,102816686727321),(1303,123159933321309),(1305,1058466323519627468),(1306,1053962173465280654),(1307,3383667),(1310,1053962723422486682),(1311,522476934429868064),(1312,522468138336845856),(1313,522468138068213789),(1317,102816753819802),(1320,7718404188),(1325,481918149437308975),(1330,55616786528941771532173456),(1333,7718273084),(1335,124259512541298),(1339,13208332681418425950255),(1340,12322780866295170981919),(1341,1040455773166624934),(1343,1058470171944542378),(1347,120410953302203),(1348,123624471422193758974001184),(1350,120960977617083),(1351,63779392602162),(1352,26391433527334),(1358,213862125977699),(1360,1058466323049865370),(1361,131951059410991),(1363,1630397080533745738),(1368,995410979054829682),(1369,842274297670320242),(1370,3449191),(1372,8633918500793740501106),(1376,120410617782426),(1380,842273747780182166),(1382,26297162157928485549760526),(1384,1098993770350174322),(1386,1914056233065988110),(1388,103371201177185291808202822),(1391,8486488679886492393677),(1392,8338770595064497520754),(1394,842273747041992818),(1395,1058466321506164850),(1396,124259512311922),(1397,11437373169657520111647),(1399,16375799922),(1401,6715263390866586460175),(1404,124257364795506),(1407,8634058125577939419334),(1412,53332421525578),(1414,127007620407462),(1417,1085491219280551951),(1418,175925618802717),(1421,129208119345182),(1427,134702725243050),(1430,1040449725517127830),(1439,175933739204640),(1444,1085494518957400233),(1445,1085496716705767594),(1447,14161477815),(1452,113259361976353),(1453,53332219789341),(1462,113257550340174),(1463,3758489632),(1468,4280081524298156048416),(1469,118761685926041),(1471,995359293350281248),(1472,846779546565034098),(1477,130307833036989),(1478,856725237389638826925274415130),(1486,100065759166496),(1487,126034796857422979273547858),(1489,124259243876466),(1491,2028466291749552967052931537059846),(1496,118761685926043),(1497,413),(1498,481939042305957930),(1500,3959816224),(1501,1396146124410445865),(1503,968391028141899890),(1508,824258247879999602),(1509,481935193209544730),(1511,206715904393272),(1512,67704125957423332631773214),(1513,120960977658043),(1514,120960977617053),(1518,15033663521),(1519,4280081524847911862304),(1522,100065759068192),(1523,517973337956999210),(1528,12214280222),(1529,1008926169338945623),(1530,436899745416609823),(1533,91812442529834),(1534,15033630753),(1536,12322906976431257542670),(1538,1085496717980852429),(1540,175925820325920),(1543,10551893420373096783894),(1544,102816619479190),(1548,3652689537967054733318),(1554,1044962122311327951),(1557,120960977592525),(1564,96768164479022),(1565,127008090284239),(1571,66194370657973198062354454),(1573,53332421115929),(1578,21475270688),(1579,14315123789751940145186),(1582,14905419600110645796898),(1583,102816485294234),(1585,203417369460818),(1588,3959881760),(1590,124807925784691),(1599,123159932805150),(1601,644071375254192175),(1606,31738066224962816346284066),(1607,8486511180284925698087),(1609,981897974974750798),(1611,10469482526),(1614,481918149437284378),(1615,129207784546474),(1616,79170139185167),(1617,113259361722383),(1619,463901001343385614),(1620,355810211233259542),(1622,123155772080189),(1625,1085496717980688557),(1626,1441237646423883806),(1631,120410080772283),(1632,1040455773099507878),(1636,824251650273296430),(1646,119857237205085),(1648,103371644007166285533864018),(1649,8634112154473641828406),(1660,100059584921630),(1663,119853277749278),(1665,1008921775722152029),(1668,927841582420713487),(1672,13208386729564038815782),(1687,968375087236792473),(1693,124806650757288),(1694,8597025012095827361942),(1698,990912328102273181),(1702,126458870415393),(1705,118209849516210),(1710,8043600154838469697559),(1717,927840490828922958),(1718,8486430115490425069607),(1719,129205234262062),(1720,8265123242997524987979),(1721,127005942538286),(1723,127005874397230),(1725,1008905284121591904),(1726,1035926881885814886),(1734,123159127375905),(1736,1008919572671488015),(1738,7626473247822523187733070201815074),(1739,12986944727088460570656),(1743,126454038577185),(1747,1053965465220816927),(1755,128657893703713),(1767,53332421566496),(1770,53332488675408),(1774,113260167282749),(1775,65288746528713412862705809),(1776,16107962401),(1778,8195034411022887072626795648139296),(1781,12215058489),(1782,65889777844154731103076358),(1783,119857237147681),(1798,53332488683552),(1802,287),(1804,17044175241230),(1806,11843201539279130247199),(1809,96722773211589328304013344),(1812,83568857112606),(1813,16107618361),(1818,851283145185796126),(1819,113261912113209),(1820,539769061058762446553242501160),(1827,108203104088588605979025455),(1831,321),(1834,1630361895557537869),(1837,927825092632322126),(1839,4026990640),(1840,927827291655610446),(1845,7600878297069910605872),(1848,123159932780577),(1849,131955220144143),(1850,53332488618016),(1852,7933045805483725889684),(1857,12550840477),(1860,4026990624),(1864,118210050850999),(1875,1966304),(1876,103366643867802),(1882,118210050842790),(1883,120409074098346),(1886,517964540790104090),(1887,126450683093025),(1888,102814739865633),(1890,203417369329699),(1899,132503030800430),(1901,93469629595694),(1904,12765664863547799822362),(1914,47834259308566),(1915,311),(1917,391843406298734618),(1920,199018785882147),(1921,12415631392),(1922,11806974655894640771104),(1923,10201014302),(1924,1585320401255989280),(1926,3221479453),(1929,119303521927200),(1931,8744765601171123798112),(1934,282280554353321082217820389410),(1935,4026982432),(1938,8670960626971792859293),(1939,53332421509152),(1944,53332153073696),(1946,1288108110657085466),(1951,131956427989023),(1957,1085496716705767622),(1958,85214298890254),(1959,78617229123610),(1964,53332421566544),(1967,126454307012669),(1969,16174481441),(1970,63229167149147),(1975,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563224 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e442a835d020d 0x34440a8113103a 0x195c363892d0e62 0x204c00b808d104e) (w 0xa44c88435003e 0x17440f822f0692 0x2d414a408f8006 0xb5411c885e8163)) (q (w 0xa1c13f85e91212 0x2c440e8cff0a76 0x327412980db011e 0x2f7440f83131422) (w 0x20540e8882117fa 0x2344138bb30dda 0x7c4098029002e 0x5e1a486590006))) (q (q (w 0x31a2014c31303f1 0xb8c62e408d9e0e 0x315418986e9011f 0x1ec08840b19772) (w 0x7fc28e802d010a 0x167c10282d902f2 0x5c193808b1ae6 0x7c0018813017e)) (q (w 0x25cc058402d8692 0x2ecc4da86ed0f2a 0x203c40a802d125a 0x207c00b88191042) (w 0xd24001805d0cb2 0x205400f8028805b 0x33c0e880031042 0x205400b802d0232)))) (q (q (q (w 0x7c001881300ba 0xc40a808d0692 0xa40aa808c8053 0xb9a014c003102a) (w 0xb5418784cb098a 0x15c0ef402d85a2 0x7c40980170172 0x196440f841b0176)) (q (w 0xa43d980171032 0x1ee02e80030692 0x3c1c7278c091029 0x241203dc00300f6) (w 0x1d9c5b7838b005a 0x106c40f8821101e 0x20541a48659103e 0x8ec00b8ca31032))) (q (q (w 0xc01487b300f6 0xc446bb8e888053 0xa43f9805d102a 0xb600f80031026) (w 0x39d4706841706b1 0x196440f89730792 0xb4416a82370cda 0x24b47448905136a)) (q (w 0xc44410880f0692 0x5c0018819102a 0xc01680290fe6 0xb67b183488053) (w 0xd2400b8205019d 0xd24016805d0a66 0x4c00f80031026 0x2fec660402d8052))))) (q (q (q (q (w 0x5c6db857903a2 0x15a40ea407b8026 0x17940f581f10512 0x2743288c7f0d4a) (w 0x1ec2e0862314d6 0xd1419a82d105aa 0x344410880f102a 0x195c33a8bb30f2a)) (q (w 0xd1203dc003103e 0x34440f807b0662 0x8e4484407b8006 0x296c0b4827f046e) (w 0x163c0d38a90811b 0x234187830d0666 0x195c3638935126e 0x134220408d83a2))) (q (q (w 0xb544c7821d008e 0x4640e8808d066a 0x7c40f84bd00f6 0x344410880f102a) (w 0x206432b86c70b1a 0xd2432c80170006 0xe02e802d0052 0x141200bc09501a9)) (q (w 0x2d6c3fe401f8452 0xb9400140299146 0xc1df89b0805b 0x1ee2bb82fe80bb) (w 0xefc214857700b9 0x1ec001408d8006 0x27617a800280f7 0xc18480891479)))) (q (q (q (w 0x2ee13180028163 0xa067c2690005 0x78400140d38646 0x41e0f1800281df) (w 0xa088c2750005 0x3dc00140f981f2 0x3ce079800281ef 0xa089c3010005)) (q (w 0xc1c001413d860a 0x5a6181800282a7 0x76a0d2c3090005 0xb413041a7805a) (w 0x736016825c835b 0x3c20e7c02d03ad 0x51c00140f1805a 0x7461378002828f))) (q (q (w 0xa0eac2f70005 0xbec00141d7864a 0x776515800283b7 0xa0efc9490005) (w 0x89400141e1964e 0x7a6115800283c7 0xa0f5ca8d0005 0x1ab400141f18f36)) (q (w 0x7fe016826483f3 0xa102cc110005 0x2754001421d84b6 0x6be01681ae844b) (w 0xa0dbc1b70005 0x280c001422b9496 0x96e4858002845f 0xa12ec9750005)))))) (q (q (q (q (q (w 0x2ae400142619566 0x99665f800284c7 0xa133cad10005 0x2b840014269910a) (w 0x9d613d800284df 0xa13dce830005 0x2ba4001427f95ce 0xa264f38002850f)) (q (w 0xf3a14ac02d1bd9 0x84400142a1805a 0xb2e71a80028423 0xa146c28d0005) (w 0x3aa400142cd9d22 0xa8e151800285a3 0xa16ecec10005 0x154c00142e58a5a))) (q (q (w 0xbbe3c9800285cf 0xa155c2ab0005 0x351400142af855e 0xbde75a800285eb) (w 0xa17dcae50005 0x35bc00142ff9452 0xb5e16b80028603 0xa034c0690005)) (q (w 0xb407143039222 0xac6158800281c7 0xa182c8470005 0x3c1400143079702) (w 0xc365e980028613 0xa02ac0550005 0x258400142ed85da 0x3160628002861f)))) (q (q (q (w 0xa188c02d0ccd 0x2b2400143139966 0x1960328002862b 0xa191c9a10005) (w 0x80400143259746 0xc9e69e80028403 0x123a198ceb70005 0xc5c0014333805a)) (q (w 0xd1e57c8002862f 0xa1a4c7f10005 0x317c00140dd81ba 0x916122800286b3) (w 0xa1b7c8590005 0xd0c00143739e4a 0x9ae13580028687 0xa1bfc4c30005))) (q (q (w 0x6740014381950e 0x6c60d88002833b 0x1cea1c3c74d0005 0x2264001438f805a) (w 0x9c613880028723 0xa123c2470005 0xa94001420d841a 0x96601682588007)) (q (w 0x90209cc02d0271 0xb478e4241805a 0x4de0168136854b 0x5e2016c02d0671) (w 0xd640db821f843e 0xce62e887f6836f 0x20bc43680670fed 0xe5e07c81a4872b))))) (q (q (q (q (w 0x1e2c21685b90491 0xe6e230830d1582 0x30ac124845b0311 0x3cc4283841503d6) (w 0x5e41cd817f03ce 0x1d14083824501a6 0x39e45ce41899766 0x138c19c439b88c2)) (q (w 0xbbc14b839b02fe 0x2ecc37687450312 0x62604181690616 0xbbe0bf84bd19c1) (w 0xbba19ccce318c5 0x110c496873108c2 0xc2c11f8189147a 0x19a0c4c10702d2))) (q (q (w 0x1c9c03c880f1042 0x62607c818880cf 0x2240f5850701f5 0x2b409540fb82fe) (w 0x5fc07d886b103e 0x7ac56082f10c02 0x20404480cf04ca 0x75404282530106)) (q (w 0x286c0dc40858312 0x42c03a40fb91aa 0xc5a03ac32d021e 0x6d403a843f0a52) (w 0xbc40bc81eb0b3e 0xb5c1ac80570112 0xe5c07c80758362 0x2340428083048a)))) (q (q (q (w 0xb3c20382488217 0x5e410f85051582 0xd640d2808905e2 0x20c07c82450162) (w 0x1a2042c10b010a 0x2345ee80f700ea 0x1d60418245020e 0x5da01cc08b0071)) (q (w 0xe46c68a3d06c6 0x353407b8065015a 0xda403a8bdd1322 0x20c122808501a2) (w 0x25b4033839480eb 0xc3c16640678cae 0x2ac1d1408585ee 0x1c5c74481af006e))) (q (q (w 0x286c07d87c51166 0xa4c40f883b11aa 0x1541798c39006a 0x311c071403787e6) (w 0x77417f897f013e 0x71c01b830f02fe 0x51c04282d10616 0x1d404183430662)) (q (w 0xc0c21c8cc8806f 0xb4401b8bdd1322 0x2644482403780ea 0xc2c01b82350116) (w 0xde041807505a2 0xb441858f03169d 0x2862041c343147a 0x2232042c27304de))))))) (q (q (q (q (q (q (w 0x35342b58a3d0886 0xdc04280831b6e 0x3e403a83430aea 0x21a415d8864806f) (w 0x53c409407590e2 0x2162b087168107 0x25b409380350465 0x36c01a81b0811b)) (q (w 0x85a071c1250252 0x245432786410a36 0x1bc418f831d13ea 0xb241848a3f0dde) (w 0x21a441c88c70c46 0x12bc20581b081f7 0x13bc279844301b6 0x2704071809f074e))) (q (q (w 0x1e7c3ca817f12da 0x1d4c32784b5097a 0x179407d86230a1a 0x41c2bb85dd0bc6) (w 0x27c05e8d5c81f7 0x1bb40bf88fd01c6 0x21a41648309041a 0x672085c1071696)) (q (w 0x36c03f80211e6a 0x1d3a010c10703e2 0x840bf81e7011a 0x7c406d810b0a1a) (w 0x41c01b80cd01f6 0x2fc437a83288043 0x188c2f2864f0f3e 0x204c08385770bba)))) (q (q (q (w 0x12d45d8817e811b 0x13c478481e70886 0x1bb437989c1136a 0x7c406d8bf10652) (w 0x204c40e8cff011a 0x8601b81070042 0x190428985110515 0xc744fa89150c9e)) (q (w 0x28fc37786f1063e 0x188c2f2869f0612 0x20ec46985770bba 0x1f9a046c1071182) (w 0x38c04f80a3017a 0x834376817f11fa 0x2d2c046869f0612 0x8440f886b020e))) (q (q (w 0x2642010c037019a 0x41c066802106f2 0x2362bb821c8043 0xb24071c6f50611) (w 0x18ec17340fb8cae 0x195c4ca81d90dea 0x170407d886d10d2 0x195a07dc037020e)) (q (w 0x38e07d869f01c6 0x38c5ee80f30139 0x8601b8021011a 0x1f0442e83191ce9) (w 0x15ac31189c50956 0x23243e1814f09c6 0x1bd441c88c3118e 0x1d745d987850cae))))) (q (q (q (q (w 0x14343ff408d9296 0x1d1407981690112 0x138c185825b1766 0x1e204ec6570dea) (w 0x1bd4271809d0642 0xe4046809d8cae 0xdc01080cd048a 0x31544e2866c811b)) (q (w 0x132c26281bf0dea 0x3c9c20e86570bd2 0x21a43dc8f65132a 0x234417886d10e6) (w 0x8406682450072 0x79c0bf408d806e 0xc2c1728cdd064a 0x1d1432b86f509c6))) (q (q (w 0xdc01085751766 0x27143e0408d811a 0x13145fa81bf0dea 0x3c9c20e86570996) (w 0x21a43dc89950a1a 0x234417886d1026 0x8406682450072 0x94c0b4408d806e)) (q (w 0x286c311860f01c7 0xc2c656838701e6 0x234084877d047e 0x91401c89910042) (w 0x1f02046c021019a 0x138c2b5824d0c06 0x20e446188c71192 0x195c37a88691142)))) (q (q (q (w 0x252c3ae8bb30e8a 0x73a04ec09d01f7 0x93429d81ef0d7a 0x219431180750332) (w 0x3ec04e886d10e6 0x2ecc3a2865712da 0xf1203ac94b0eda 0x206450b824d0c06)) (q (w 0x204c4078821104a 0x1d745d9874500ea 0x8404680371296 0x6040d6899680eb) (w 0x93462a87c10da6 0x20e446188c709c6 0x195c36a86f51142 0x5fa04ecbb30e8a))) (q (q (w 0x15d44ca84bd064a 0x12f43e6409d813a 0x365c4b989951612 0x21cc4348865075a) (w 0x2ecc3a2809d10da 0x84046803700ea 0xc74120820a80eb 0x7fc15d8259015a)) (q (w 0x53c00c819903e6 0x1a7c4b686d50eda 0x235411f86571296 0x233c41d88c11146) (w 0x1d4435881f11a6 0x66010808d006e 0x47c0b088cf01c9 0x1c64395875d0aae)))))) (q (q (q (q (q (w 0x24b44a587410276 0x1cbc0328363075a 0x353473889911b1a 0x6406883691b6e) (w 0x6601b8021011a 0x354c1a7844b1165 0x1ec1478f17145e 0x74407981130616)) (q (w 0xc1408380190546 0xa4c01b88c10aee 0x70c10940218032 0xae413382910eb6) (w 0xfcc32d807f010e 0x15413982fb04ba 0x6401b81070042 0x144c2f38a508043))) (q (q (w 0x11240e686cf02e6 0x3154511860f10ba 0x195c37a829f0c46 0x252c3ae8bb30f0a) (w 0x233c46981090efa 0x1d650d88d51182 0x286c03a889d01a1 0xdc01082931182)) (q (w 0x12f41e340378032 0x15d401b834680eb 0x140200cc0190042 0x20a2010c52308b2) (w 0xc400c4037810a 0xda00cc0190cb2 0x2fc465a4037806a 0x260c056843680f7)))) (q (q (q (w 0x3cc408408582fe 0x49c0048982811b 0x30e2004c92d0ce6 0x112c064409d967e) (w 0x5fc56c8bf313e2 0x272064c92d0e62 0x27632b80370dea 0xdc04e85a11469)) (q (w 0x2760ac824c806f 0x21aa072c4651479 0x219c18640fb9092 0x42e61d83a10702) (w 0x102c0e085ff0a91 0x43e61c85ab006a 0x44e27182c91c39 0x207c5f884bd0b25))) (q (q (w 0x1e4087817b0226 0x15e4142817904f6 0x43e1858147020e 0x27c4435851f135d) (w 0x86c1be412b8fee 0x43c09541618032 0x15e4142817904f6 0x5fc1858147020e)) (q (w 0x15e408581610cb2 0x43e00c80cd020e 0xdd453d81ed1469 0x28841594161820e) (w 0x2b451782830592 0x28bc095854902e7 0x51c142817904f6 0x15e40b0817f0616))))) (q (q (q (q (w 0x5a40878659020e 0x5e406780cd0032 0x51c0668019050a 0x44a087c1070af2) (w 0x4ac2bc8cc102f6 0x5e4069830b19f2 0x51c0838579050a 0x28f4230865902fe)) (q (w 0x41c08780cd0032 0x19645178a6a821f 0x5de28488648227 0xc2c08780d30225) (w 0x15e4142817902d2 0x51c00c80cd020e 0x21a449787f6821f 0x606409887310ca))) (q (q (w 0x15e414280cf02f1 0x43c0a38019019a 0x1d441da40cf820e 0xa1413d8178821f) (w 0x15e4067865917ba 0x33400c8107028e 0x6260e08548819f 0x2f74681812b02fe)) (q (w 0x97c32c85a10966 0xc2c0bc83910636 0xd6401a80890102 0xa740d8806905ae) (w 0x1a60678019019a 0x2060bf81730255 0x188c3f985151481 0x6920b9cbf1103a)))) (q (q (q (w 0x624095419d819e 0x75c0bf85070cb2 0x5e401a810b0a02 0xd640db830b0112) (w 0x15e414e80b1027a 0x5e40eb81128217 0xa7409e83590616 0x1d4435410b8216)) (q (w 0x1d6436882f02fe 0x64066810b0339 0x43a085c069019e 0x19401580590162) (w 0x19646db8bdd1322 0x1a4085812d01a2 0x1872032c0cd019e 0x1a62318c3b0fa2))) (q (q (w 0x2c62328ab10511 0x6a409781350939 0x2bbc2218a6513ba 0xa5c517815d0c3a) (w 0x5e4086826b0532 0x5fc1858349028e 0x21ac2868588819f 0x18742218acd10d2)) (q (w 0x181c1ab85e50c7a 0xd41ae84090492 0x83c2db8ed7045a 0xe432c858d019e) (w 0x5fc1858147020e 0x152201cc0b100d2 0x5fc058803918fe 0xdbc088830b00d2)))))))) (q (q (q (q (q (q (q (w 0x33400c80650cb2 0x19408380e50073 0xa64231861c80d3 0x181c03581c48163) (w 0xd5c3d08b8b05be 0x15c231861d0c7a 0x5e410785b71dae 0x51c06680190162)) (q (w 0x1ae083806502d2 0x181a058cf1f0301 0xddc1a98b0d1716 0x64c2db8ed7045a) (w 0x1ac05880d302f2 0x640b4830b00d2 0xe40a38107019a 0x15a45da83b48073))) (q (q (w 0xac50c805901ca 0x20446db899101a6 0x4440b48039025a 0x19432c81c7020e) (w 0xae03281f1019a 0x207401cc5151d79 0x19477d887480cb 0x3cc07c806580f2)) (q (w 0x15e400c80ff02fe 0x1a601580db020e 0x260a035c0f90055 0x143c41488d700da) (w 0x1e425684b5022e 0x36c03f80f3010e 0x2e32036c06b0056 0x1ac036817f0976)))) (q (q (q (w 0x1a449686730e56 0x1a6083802b01b6 0x3cc03c80391bdd 0xe606880db01f2) (w 0x2fca034c02b00d2 0x1a6c1a08a071dc2 0x1b639380ad0d32 0x28bc036807510d1)) (q (w 0x325c2a4406d82fe 0x3cc32c8a2f00da 0x36c00c816102fe 0x1a408385790056) (w 0x3c4c04d406d80d6 0x3cc0438a2f095a 0xac06d865900fe 0x1b40358069020e))) (q (q (w 0x2c677d817680eb 0x2c45f88c7f17a1 0x1d40bf86590c46 0xac06d806b00da) (w 0x2f72036c069020e 0x1a4036865901e6 0xc8401b40698056 0x22c403c817f020e)) (q (w 0x76c17280f90f0e 0xde00c80690056 0x1d140f3838709c5 0x1b639388fd0dda) (w 0x27c4435832116f1 0x2fc4521407590d2 0x5fc310807500da 0x1e1c1128079145e))))) (q (q (q (q (w 0xdc32c82e501f2 0x1a401581db01b6 0xd2c0c040378032 0x13642f988290cae) (w 0x12b425985a10cb6 0xb94458807f010e 0x41c01581db01f2 0x1b603480370032)) (q (w 0x20a4058c0850cb5 0x1b601580db00da 0x1a401581db05c9 0x26c1648546819f) (w 0x188425a8a2f0302 0x1fc0438225095a 0xac0ed80db019e 0x1b432c8037020e))) (q (q (w 0x26a072c06b00d2 0x5fc0678a2f00ce 0x1b432c806b01ca 0x41c01580db006e) (w 0xdc1728810806f 0xde01581db00d2 0x5ca033c7870031 0xc2c033817f012e)) (q (w 0x36c07c80f30602 0x3d3c76d40698056 0x1fc04384b280db 0x36c0368c6d012f) (w 0x3cc034821d02e6 0x1ac185802b006e 0x36c18581730162 0x7e401580f300d6)))) (q (q (q (w 0x3cc0324069806e 0x36c00c80ff02fe 0x1ac03485790056 0x3cc786807880cb) (w 0x49c01a89c3046a 0x19cc01b802b01b6 0x3cc3f9406d925a 0x209c40e88191796)) (q (w 0x1a4035806500da 0x5ca032c02b01b6 0x1a618586590102 0x19c036c0f30602) (w 0x19e032802b01f2 0x3b6c2cf808b00ad 0x1b410e809718da 0xdc032806700d6))) (q (q (w 0x1a40fc40578056 0x1e1c079806501f2 0x1960158019006e 0x60478f830b03f1) (w 0x15c01b802b01e6 0xaa02bc06b00ca 0x21201cc0570072 0x196c2d08cf9012e)) (q (w 0x167c0fc88b10616 0x36c00c8039006e 0x8d43d840578056 0xac079807900ae) (w 0x1d202bc02b011a 0x33e4310817f0382 0xc2c2d0861d0966 0x44403f808700f2)))))) (q (q (q (q (q (w 0x3cc0fc80351162 0x196407c859f1386 0xdc01c801900ae 0x21c30e40658056) (w 0x50c0bc826d03c2 0x6402b829d00ca 0x23401580370072 0xd540f2402b8056)) (q (w 0x8ac0bc832306ee 0xfcc13081df060e 0x9cc28e814700aa 0xac40154037832e) (w 0xc9c15b825a8073 0x15e45a485a502f2 0xe40cb8107028e 0xdf202bc0190056))) (q (q (w 0xbb40a182e904ea 0xe40cb80570b3e 0xda01cc0190056 0x35cc11780dd05fa) (w 0x64015803904e6 0xaa436089328033 0x2baa015c1090cde 0xde41485991c56)) (q (w 0x19bc41680d106d2 0x49a01cc0190212 0x54a02bc7170272 0x93c0b5406584a6) (w 0xb0c1544067918e 0x71c032406984ae 0x19cc340805680cb 0x15e4a58671125a)))) (q (q (q (w 0x16742bf816700a1 0x27c01d835d0b36 0xd40c2894b0eba 0x15c16482ad0092) (w 0x42433781850b82 0xdec156403b8032 0x20d4034814f18ae 0x4243378e37114a)) (q (w 0x2baa035c043009e 0x1ac01d817f0592 0x15c0c281090cde 0x40201dc0190b82) (w 0x67c6ca406d871a 0x35f431182c909c6 0x1e1401d883f11b6 0xe41898bb30dda))) (q (q (w 0x1b4321403b8aee 0x1bb43c284e30c82 0x38c4cb406d8592 0x3a24084830b0cde) (w 0xec4128bf1030a 0x2a8471b403b8032 0x9c320886914f2 0x9dc2c88595049e)) (q (w 0x9e436882f030e 0x9c1118025034d 0x734547860f0886 0x317462b86b70d9a) (w 0x17040938005046e 0x19cc32b886d105e 0x2ecc3c2892d0e32 0x4243be894b0ce2))))) (q (q (q (q (w 0x1d60248050804f 0x2ecc3768c55004e 0x21b443888130c46 0xee00c803b105e) (w 0x52c301857f02d5 0x74c0e5856b1c8e 0x1a0465380570152 0x252c3ae86710e2e)) (q (w 0x424337818500d2 0x2062bf864080ff 0x2ecc3c282c900a2 0x59403f80490c46) (w 0x42433782c90552 0x8e4036407f830a 0x20fc46d8623029e 0x1fe00c8bb300fe))) (q (q (w 0x2c2f48023000d 0x1e6538be70ba6 0x3640088bf10559 0x180c53b8069000e) (w 0x20944138a17030a 0x1d7403f880f1042 0x1e084866f1296 0xf644fc400b8032)) (q (w 0xccc13e8a6b0ca2 0x61c00887388047 0x1c5c093811b0046 0x183c3ca892d0ce6) (w 0x1d7442e81090efa 0x8e5d987851296 0x21ac13e831914d5 0x10c32c833302b2)))) (q (q (q (w 0x183c42e80230092 0xce4671862310e6 0x20bc43688711026 0x1e143ae877d0016) (w 0xec5d9894b0212 0xf5a01dc0390032 0x104420a8b13086a 0xd400c895700ff)) (q (w 0x21e75f824a810b 0x614045c2c90559 0x19bc0688369015a 0xe404380190212) (w 0xd141f7408d8076 0x2340688bf1012f 0xd6201cc0390076 0x20b400c403b838e))) (q (q (w 0x26e0c28a90811b 0x19a058cad51295 0xc7c454812512ae 0x60c0be88bf006a) (w 0x2c448288170ce6 0x9e400c892d1522 0x209446d883f0072 0xa9c127807c80cf)) (q (w 0x86438b8a13024e 0x24b4339870b0306 0x88a03ec1090efa 0x252c338807d06a2) (w 0x317462b86ab0ada 0xe413c801900ce 0x209446d883f0b82 0x1aa033c0390076))))))) (q (q (q (q (q (q (w 0x30642ce835d010a 0xf40a78239046e 0x9e402b80490086 0x6142e0808d0072) (w 0x252c3ae892d136a 0x26a03ec01900ce 0x34c071403b8076 0xe403e807b132e)) (q (w 0x19bc5d986ed030a 0x19e00c80670212 0x34240a8895710d1 0x10dc013886b006a) (w 0x204c43685c104f2 0x21c401c86230032 0x2e005802780ce 0x103c1d38aa706b1))) (q (q (w 0xd46848af3086a 0x21cc409894b0eda 0xce4311802280cf 0x20bc084877d00ce) (w 0x338c409887110da 0x234013800b10e6 0x21a005c0390032 0x2c1b480190076)) (q (w 0x19bc31440278072 0x21c0c281090073 0x2c1b480d10032 0xec19a80968077) (w 0x9e013800b01a2 0x344084866f006d 0x64013800b06d2 0x14340b18f088017)))) (q (q (q (w 0x23f43a2869913ea 0xee7a6800a806f 0x3d7c1a881fb00c5 0xa6c46380f3100e) (w 0xd401e87cb086a 0x20fc2e082790076 0x6441588a911b6 0x1b201dc00b01b6)) (q (w 0x67c5d980638c46 0x20fc46d803b1afa 0x14201dc5770626 0x19e01e87b50f8e) (w 0x1f6452883500a1 0x29dc0b3857d00a1 0x19c21a841106ba 0x170402b80350012))) (q (q (w 0x1f400c894b0eba 0x20ac01d80570012 0x170400580db0032 0x207408184f28077) (w 0x178c53f8057874e 0x19e2bb800b01b6 0x10d414d8057081d 0x329c11d80350f66)) (q (w 0x6403381c70136 0x15e412800b01b6 0x178c1e080f700f5 0x2c65381c7193e) (w 0x15c5d986ed0aee 0x64412892d0e56 0x52c62e40678076 0x19c023804d0106))))) (q (q (q (q (w 0x19bc03480571032 0x61449681090e56 0xec4078821104a 0x1964435403b8032) (w 0x21a41d387a7008f 0x49c01a829b081e 0x1ee4339872b086a 0x20ac245892d10ca)) (q (w 0xec417886d1026 0xee00580db0032 0x39cc026c47f0031 0x19cc00580db024e) (w 0x20a400c803b125a 0x1e00c80070076 0x49c436882f00a1 0x25b400388130012))) (q (q (w 0x6400580db0cae 0x260c393884a800f 0x53a004c65712da 0xab201dc06b0432) (w 0x22fc11040578432 0x1a636a805680cf 0x1ae164865717ca 0x18a03dcca90031)) (q (w 0x1e1416486230102 0x1b1c03386810472 0x6438b86571766 0x8e403140678b1a) (w 0x140c6ee8b7e80c7 0x12c1a983bd114e 0x19e03380068097 0x208440780630105)))) (q (q (q (w 0x6403380639766 0x6203ec0070b1a 0x64031807d0076 0x2c5201dc0070b1a) (w 0x88a03ecc570586 0x1294035408181b2 0xd4003803b0032 0x136026803a80d7)) (q (w 0x12541b58ec50ae1 0x1df41ef80c90706 0x1ec2046c17f0212 0x20e414a820300fa) (w 0x22d40bf84a10896 0x2144ab806b06ba 0x1bd43be80db0246 0x4240048731136a))) (q (q (w 0xec026892d0cae 0x1240218035000e 0xf600c8067007a 0x1ec2033c13f11a9) (w 0x13a4150808b0432 0x1d641d380671e02 0x2436a876901b6 0x10c01a86571282)) (q (w 0x5fc05687170092 0x196400c857904aa 0x2b41f9808c8013 0x1964024804302fe) (w 0x1342c687170012 0x15e412a817f015a 0x64003803b007a 0x1c2c6801900c6)))))) (q (q (q (q (q (w 0x205c62a85d68013 0x20bc12686570dea 0x24b44da881310da 0x6443a804710ca) (w 0x2443a403b8012 0x3cc40c581e6807b 0x188c0bf886b13e2 0x2ecc3a287850cb2)) (q (w 0x45c01d8c3b007a 0x1e003858d0012 0x32a2004c0f305a1 0xee0278657090e) (w 0x8ac0ca80ef02f1 0xf615c82bf034a 0x4c2023c06f0cb5 0x1f0406a404998aa))) (q (q (w 0x18e16082cc809b 0x3a22011c0231445 0x26d404a80d7009a 0x35c544404d925a) (w 0x5e00b82370472 0x202033c6ed0e8a 0x8e462b86af031e 0x197c22187c880d7)) (q (w 0x183a037c03d04a6 0x31543118c57153a 0x1a0401e8253020a 0x1b1c3be809f01b6) (w 0x32a4415803b0dea 0x13c2c686570212 0x1abc0c6407d8b82 0x8e462e8c570296)))) (q (q (q (w 0x1f400c40818d02 0x29ac063808e80fb 0x25cc6468641065e 0x1e543c2892d136a) (w 0x195c37a8c551766 0x172430740858c46 0x3c0e68a790446 0x315c03586cd0022)) (q (w 0x21446788d50023 0x163414f8c550c46 0x1df437a892d0e32 0x1b1c3408ca90212) (w 0x1f401d804f0cae 0x88a03ec0070032 0x40078085834e 0x8dc62b80810d6e))) (q (q (w 0xaf42d083128117 0x12d416084b104d2 0x18ac18e8bdf1482 0x143428f80f0811b) (w 0x11c32c807c811f 0x24b438c801080fb 0x1b1c34081090efa 0x112008c04f0cae)) (q (w 0x190c17584cb098a 0x6ec4fa8915065e 0x4a2022c6990d36 0x8dc11c804500ea) (w 0x190c05c8e5a812b 0x1bc451b891500de 0x188c031833d0dda 0x26e18582d0812f))))) (q (q (q (q (w 0x227c25e85df0676 0x26c4dd40b1812e 0x25406d80b11142 0x229441a86230b82) (w 0x2c204dc0190b1a 0x49401b88a101f2 0x163400c80950136 0x1f43118835114a)) (q (w 0x396a01bc0070b82 0x3982025c6430096 0xcbc13486e90422 0x1e143ca804b0582) (w 0x1efc311806f146e 0x26ba025c0190476 0x3bc108819b1cc2 0x1f8405f83151ad6))) (q (q (w 0x1be04f80a5097a 0x9a40bc82db0fc1 0x1e412782110142 0x228404680e118ba) (w 0xf402580bb1926 0x229406d806f02fe 0x8ec3df809f106a 0x1d4093403d8032)) (q (w 0x8dc11c8045007a 0x20d4452858d0032 0x25a01ec5c10c46 0x75c168404581f2) (w 0x1e416080f704d2 0x227c25e89fd129a 0x22022c623008a 0x26f44dd80790616)))) (q (q (q (w 0x27c01e80451142 0x11c03e8623006e 0x1d438b4037800e 0x88c2e28a50807b) (w 0x4007860f011e 0x1df4091806b039a 0x1b3462e868f0212 0xd44093400198ae)) (q (w 0x601e8c5d0002 0x600080750a79 0x1bd4363896d18aa 0x6401b88ab0cae) (w 0x20d4452858d053e 0x3e003807d0c46 0x1f400786591145 0x3154045400f808e))) (q (q (w 0x1a0437a88db0346 0xa3400c40378d8e 0x12e1b18070808b 0xd3423686a514a1) (w 0x1b340e6865f089a 0x8e462e8c570e16 0x1b1c34081a3046e 0xea037c6f518aa)) (q (w 0x15fc0638641065e 0x1c6414f804b00de 0x2ecc3ca8785125a 0x13c34081090efa) (w 0x32a441586570d8e 0x1adc042403b8c46 0x68c11b8c5704ee 0xcca025c6c70d02))))))))) (q (q (q (q (q (q (q (q (w 0x15f4082859706ce 0xec0cc804b0afe 0x20ac340803718aa 0x19cc14f804f1952) (w 0x195c36386f5125a 0x64084877d156a 0x164431f40378b82 0x73432f860f092e)) (q (w 0x94366806f0446 0x68c0258c5701ce 0x1b1c4968673024e 0x4243be8bb30f0a) (w 0xf432b86f518aa 0x20d45b68075004b 0x170401b88a9114a 0x68a01bc019053e))) (q (q (w 0x1a0446d88eb0022 0x32a432b86c7009e 0x942b580228023 0x188c32b86c70d02) (w 0x46c0c383328047 0x15f446f81051a22 0x315400880230afe 0x13c41586810c46)) (q (w 0x2ad432b86c70dea 0x8a008c1090efa 0x22a4452883500ea 0x6400780370022) (w 0xfba007c007053e 0x8e4008c66d049a 0x96410880f046e 0x2dbc18f82d50021)))) (q (q (q (w 0x1bd462a8025120a 0x11c4968657136a 0x6440c8821101e 0x744155400f801e) (w 0x18c42840118032 0x81a01bcc3b096a 0xc3a01dc16502ce 0x3bc15c82bf01f2)) (q (w 0x18e0a4833103a2 0x14409380810a79 0x24b4339803d0156 0x195c37a8c550d8e) (w 0x18c45a803b00df 0x19cc3be803702fe 0xa7c00c892d0212 0x1e1431c40378b1a))) (q (q (w 0x16b461d84b51766 0xdc2bc8063984a 0x1f607c801080e3 0x1bc45d80011165) (w 0x3154363892d0ce6 0x22d431186570dea 0x1964084877d0076 0xa7c00c807100fa)) (q (w 0x11c00380370b1a 0x52411e4001801e 0x8a01bc1d10032 0x234c45980ab00a2) (w 0xa7c149803b007a 0x1964084877d116a 0x1144968673006e 0x64003800f0002))))) (q (q (q (q (w 0x40224023808e 0x22744594037800e 0x19641498a1b1182 0x4011803700fa) (w 0xae2000c007008e 0x3e47b78205061e 0x8e0e8833101de 0x151a01bc0011051)) (q (w 0x12d463f857b1e0e 0xdd461d83fd1e96 0x8c40e403b903e 0x207c01d881b1b9e) (w 0x401b86590c46 0x20a2011c00f000e 0x1c000802300a6 0x15e4031800e8047))) (q (q (w 0xdb41f7403b8046 0xec40d807d103a 0x3c1f9858d006e 0x401180071042) (w 0x3c0298036801f 0x2282000c0070002 0x17641284007801a 0x3bd41ae8089034a)) (q (w 0x1814293844305ea 0x2b403c80f70cb6 0x4cc00c80d106d2 0x141c513400d8002) (w 0xd9421284ef07fe 0x232c2258ef50706 0x1cac38c812d009e 0x644718843125a)))) (q (q (q (w 0x2b40848341096a 0x3e32d88ad01a2 0x16340008369001a 0x196c0f18604801b) (w 0x4cc006801900f2 0x41b4800f0002 0x404121400d8b1a 0x2bac25c84c102fa)) (q (w 0x233c34f82c5179e 0x1ebc09981410b1a 0x13c0688369015a 0x1e143ca865900b2) (w 0x195c5d981090daa 0x64006800109d2 0x10041e984ee801f 0x8e1b28893174e))) (q (q (w 0x39c77a88b50972 0xf0c38c872b0efa 0x24b40848e190896 0x13c3d7800f076a) (w 0x4c00c800d00b2 0x40688369015a 0x3e07b8078801b 0x13c6b68e3715d5)) (q (w 0x2b432b8e190daa 0x6400080d106d2 0x2e006800b01b6 0x10f430685690b15) (w 0xffa006cb5916da 0x175420a800d009e 0x3bd424e835d096a 0xe9c3028443025a)))))) (q (q (q (q (q (w 0x1cc438c852705ea 0x344084877d125a 0x17640e881a4801b 0x10542b387b70af2) (w 0x4b453c83ff06ba 0x3409088ad074e 0x149c17a892d0e32 0x4cc0078f3f00f2)) (q (w 0x3600c800b0002 0x13ba007c8090001 0xd94011842508e6 0x1c641e18ef50706) (w 0x8e225892d0e56 0x14441af82310801 0x2ac27a8477084a 0x112c1d78023023a))) (q (q (w 0x1cac38c858d1196 0x1df445a8843125a 0x3cfc00980d10212 0xde4568001001a) (w 0x13c090811f000d 0x4243be88b5006e 0x3440098019001a 0xb42003c58d0002)) (q (w 0x2ff407b80bf0606 0x5e2006c65917ba 0x369c04f8211062a 0x2ff405f87510046) (w 0x112c1d7858d17ba 0x24b439583b500b2 0x344084877d116a 0x19640098533001a)))) (q (q (q (w 0x13c32b86c70d02 0x400c800700b2 0xe9c00f40078016 0x363407b804f0276) (w 0x360688d4d17ba 0x3400782290c09 0x64003800b0002 0x363406f8e708017)) (q (w 0x4243be88b51a9a 0x23b2006c01301a2 0x1df445a88cb01be 0x34442180130212) (w 0x22b400080070016 0x1a04060800c801f 0x195c1f686c7082a 0xd8c027800b076a))) (q (q (w 0x1c007808700b2 0x1e00080d10032 0x1e2c1ad845b17a9 0x1cc000400b97ba) (w 0x13d401a8412801b 0x3e496872b1c32 0x200fcef506ba 0x11ac2b340239bc2)) (q (w 0x15e4350800a806f 0x14cc17c800d0772 0x45ee8047000e 0x39c0c1852e801b) (w 0x3b14164800f15d6 0x1b543be835d0706 0x195c08480c90786 0x2b422583f30026))))) (q (q (q (q (w 0x163400c80d106d2 0x11c00683b5000e 0x25440bc400f8002 0xee5fe8bdd0422) (w 0x3bd424d80ab01e9 0x91a022c92d0e62 0xd7457f8303005e 0x2e7c2888513008a)) (q (w 0x1cac0b3857d0766 0x4b44968941113a 0x3442258bfd17ba 0x2fc01d8da70c46) (w 0x10d400683b5001e 0x2ff402380070a66 0x112c00f400d8002 0x2b406d80f7076a))) (q (q (w 0x1c0688369004e 0x11c000800d17ba 0x2d4049897c801f 0x2b7c008800b1466) (w 0x2ff407984350026 0x2f7400680470a66 0x1e0008007001e 0x24c6bd805f1bbd)) (q (w 0xb440e880d3016a 0x3f414980f30422 0x3c1498007076a 0x4c5ee8bfd001a) (w 0x4023853301a2 0xd12003c0470cb2 0x2fc4428400b97e2 0x400580d0801b)))) (q (q (q (w 0x42005c007103e 0xb7400580bf0076 0x2ff44c88007103e 0x32005c0230002) (w 0x207c00584bd007e 0x6003800101a2 0x60008659008d 0x49c04f80db0189)) (q (w 0x402a8019181e 0x402a8019009e 0x2192005ce15000f 0x17ea006c7e1058e) (w 0x149c1b988fb13ee 0x4b4408814d01ee 0x3e00080eb0ae6 0x21b443580170fb5))) (q (q (w 0x4e09b86568023 0x2d3a00bc2370059 0x9cc2b98a0b045e 0x71c1bf401f8002) (w 0x5ec19682230047 0x984138816f02da 0x9e00c800103d2 0x1ec432800d071d)) (q (w 0xbe40b8018801b 0xbe0178e6b1145 0x39c3f387e90139 0x446ae80a30152) (w 0x36c04f8681112e 0x32a44da86f50d8e 0x13c49686571056 0x1c5a008c0010032))))))) (q (q (q (q (q (q (w 0x2194051802d0432 0x4445288350fc2 0x401782371bd6 0x32008cbfd0032) (w 0x5fc4ee80190002 0xb2006cbfd0022 0xcaa008c145063e 0x20844078bb300ce)) (q (w 0x1f5440c881f1026 0x5400c8bfd001a 0x224c2b78e54801b 0x2cc026402f8eaa) (w 0x1f5440f82d300ce 0x19cc003880f1042 0x15400c892d1766 0x545fe800d0002))) (q (q (w 0x42b98286801b 0x323c16380108077 0x20ec46787e710d6 0x397a008c0010032) (w 0x29c208403f8202 0x1540e44045881e 0x102023c00107e6 0x142c3eb87ed0272)) (q (w 0x11c006404d8146 0x3a241c28100808f 0x216c49b82d308ea 0x824417886d0fb6) (w 0x64023817f13ba 0x341f980551bd6 0x1fa023c58d0002 0x19642734053806a)))) (q (q (q (w 0x27c596899f08aa 0x1d1406680530e2e 0x30ec1ba8bb305c2 0xfcc02a801902ea) (w 0x25dc0b840538002 0x15400c811104a2 0x6aa02cc00107e6 0x1bb4343896d0086)) (q (w 0x20bc43687db10b6 0xe3c5d986570e2e 0x11c029817f13ba 0xfcc02a8deb0032) (w 0x89a021c001001a 0x1da401686490a8a 0x2ecc4a0823700da 0x4640418cf905a6))) (q (q (w 0x203c41087d51026 0x37ac00c858d0086 0x400683f300aa 0x2dbc0348716805b) (w 0xf2021c0190cae 0x10c01ec82f10da 0xfcc02a8deb0032 0x2552023c001001a)) (q (w 0x7422f87a908ae 0x14e04f83f300aa 0xc7409380e70095 0x14432b8e8912da) (w 0x21b43ed88710142 0x14c6ae804d105e 0x37ac00c85c1008e 0x341f98055005a))))) (q (q (q (q (w 0x312c43440478002 0x196415680110fb6 0x11fc5b787170432 0x15432b86d50032) (w 0xa92026c00107e6 0x28c01587e90fae 0x42015c0010032 0xac3ed84371896)) (q (w 0x8dc11c804d1aba 0x15d45378b6f1d12 0xb46f58019008e 0x400683f300aa) (w 0x2774104803c8023 0x37ac00c801102fe 0x400683f300aa 0x203c00b80828023))) (q (q (w 0x204c00080191042 0xae4128185002f 0x37ac01680111026 0x341f980550032) (w 0x404c40118002 0xdc1b888f6805b 0xb432c805b0ace 0x2044068812d001e)) (q (w 0x37ac0a6843306d2 0x341f9805517fa 0x2baa007c0110002 0x367c0c2802d9dee) (w 0xda40688019001e 0xfcc02a80111bd6 0x57a007c001001a 0x38a40308d9f1dee)))) (q (q (q (w 0x3441b4800f0faa 0xfcc02a80190022 0x22a2006c001001a 0x432b8ca9026e) (w 0x4c00c400f8032 0x14ac1b940118002 0x5fc056800e8027 0xde5f8802a801f)) (q (w 0xe6201ec01111a5 0x682023c00d0002 0x21ac432887113e2 0x11c0bf800f10da) (w 0x11e01d800f8002 0xec02380371025 0x9fc000805d0032 0x43ef40378002))) (q (q (w 0x21ac3b888688077 0x228c6e788a0808f 0xec0bf80ad1952 0x124201dc0370032) (w 0xe2c31d86370472 0x3c9c0ec8995102e 0x21ac43488651a12 0x6401d882f10da)) (q (w 0x16201dc0370b82 0x42b9803b180a 0x594152403b819a 0x61429289970afe) (w 0x3e01d800e809b 0xd408880030445 0x109c5a58045038e 0x10c04f80bd177e)))))) (q (q (q (q (q (w 0x644a586710592 0x12a001c001001a 0x195c31780e700ea 0x21a443881d90082) (w 0xc417886d10d6 0x33401b85c10032 0x231a001c00f0076 0x2b400888d31b9e)) (q (w 0xc0bf8047001f 0xaa001c0370076 0xc4098bf11636 0x388a001c0010032) (w 0x34ec10080ef0be2 0xb0416d82d9045e 0x23f433886ed004e 0x64003804f0d3a))) (q (q (w 0x400f8055001a 0xcf2003c003019a 0x1d14317863b004a 0x2ecc0ec8e0d0dda) (w 0x208440f8cff103a 0x3340018055000e 0x17040008019006e 0x342318b7a8007)) (q (w 0xc400140078002 0xd22001c0030cb2 0xb2008c0010ae6 0x5040088c8f0d3e) (w 0xc06883690032 0x265c0fb83108023 0x24d433785b10c5e 0x2fc425e8109126e)))) (q (q (q (w 0x2c6c40f8825030a 0xda4008880f1042 0xc06880010032 0x7e05a800c8023) (w 0x77c15c8bc90365 0x9cc1bf80ef003e 0x2132012c00d0002 0x2d646508aa3080a)) (q (w 0xe4c20a88231236 0xefc1ad85d5073a 0x4c17a80210d52 0x4b400c852701ee) (w 0x4432c836901a2 0xc408800d004a 0x3ac47640138002 0x4432c80130043))) (q (q (w 0xc0008811004a 0x42401c89ea804f 0x22b40c280d1009e 0x4432c8019004e) (w 0xc408802506d2 0x432c8020804f 0xcd464180328043 0x4243378aeb0036)) (q (w 0x4c0138021030a 0x4406883690032 0xc408812d004a 0x4432c8829001a) (w 0xe0018811004a 0x4008c0b709ad 0x15c0a74013801a 0x19bc65487171c6e))))) (q (q (q (q (w 0x20ac014401b8212 0x14d406d80f7096a 0x400d809f037a 0x55c2bd40218032) (w 0x3400080211876 0x96164838e8043 0x400c802102fe 0x1d403580048043)) (q (w 0x1bb433880ab18aa 0x2ecc4a58657027e 0x21ac439801d02fe 0x64010882f10da) (w 0x762c680030002 0x13142c1847d1c71 0x315464689370c82 0x1d14376838b12e6))) (q (q (w 0x8dc1648bb30f0a 0x19c4340814f0472 0x93c6f240219296 0x844508c93114a) (w 0x2ecc3768681024e 0x53c054894b0ce2 0x13c09180e88043 0x12410540218042)) (q (w 0x20ec46a88c11146 0x2a40a78021119e 0x27d437686730036 0x644a08bb3125a) (w 0xc00e80010b1a 0x400680110926 0x401280188023 0x452008c01102fe)))) (q (q (q (w 0x1ee406d81550126 0x342443280ed0dfa 0x4c286800d0032 0x56c43480010196) (w 0x2fd418583210fee 0x21ac43988690a1a 0xc066801d0022 0x2b40fe803c8023)) (q (w 0x126c1b082e28027 0x2f54002844318ba 0x141c3fb8c5500ea 0x38345ad87310dda) (w 0x27c44968bb30cae 0x20bc436886b10e2 0x4537817f0026 0x4400180190aea))) (q (q (w 0x4e02b8716800b 0x20fc46380490185 0x6e5d986ed11b6 0x19bc000804d0031) (w 0x7400d88d2803b 0x8dc11c80130152 0x5fc164814f09c6 0x19bc5d986ed001e)) (q (w 0x4400c80050212 0x12d400389f0801f 0x3c4358869132a 0x19240fa4005800a) (w 0x85411b876900da 0x25045d9817d030a 0x203c00b808319f2 0x2fc440980191042)))))))) (q (q (q (q (w 0x160028003104e 0x17d2003c001067d 0x34bc0628bbf0eb6 0x4139800d0172) (w 0x2e0058004801f 0x17440c880230fe5 0x1c40d8bb30e8a 0x2084000805509d2)) (q (w 0x3c40d4007904e 0x1c40e8995097a 0xc002800b103e 0x204407b82ae800b) (w 0x1400180190002 0x39c127802e800f 0x12642228c0114f2 0x46c68d911ae2))) (q (q (w 0x25043b48db701a2 0xc00c894b1372 0x20ec46780051ce2 0x54c15a82468017) (w 0x181a007c00d0032 0x8542b485b70dca 0xcdc50c8179046a 0x3c18581d701a6)) (q (w 0x3a9c005843501e6 0x94c0c18185191e 0x50416480fb15d6 0x1da4376866f000e) (w 0x4b44a08bb30212 0x26446db80011022 0x3441b480030032 0x1940484007800a)))) (q (q (q (w 0x37541c481011776 0x1dc72f830b0c96 0x400c84e901ee 0x4244ef866f126e) (w 0x12f449a862f0c5a 0x74c05783a28017 0x2eec04882ad035a 0x19bc000801902fa)) (q (w 0x323401f400f8212 0x2c7388f590712 0x3c49b88211022 0x207c25e89350c5e) (w 0xda4003880f17e2 0x3440018db70032 0xc444cb400b800a 0x3c00581850502))) (q (q (w 0x24d433786710c5e 0x2fc425e81091296 0x1c4078821103e 0x36dc068800106d2) (w 0x1e0018019000a 0x88c0bd801f03bd 0x19c40e380010032 0xb6c131400b9296)) (q (w 0xc003800d0002 0x13c16580088007 0x1541bf80030016 0x640028811000e) (w 0x150002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563224 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3951,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1108 82),(R Z1983 u55 55),(R u128 Z2900 128)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4056,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3424⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z926,(R u34 Z1800 34),(R u34 (R u18 Z2560 18) 34),Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3973 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2034 u56 56),Z2965⟩,⟨⟨Z517,Z4104,Z517,Z517⟩,Z1343,(R Z2196 u59 59),Z3467⟩,⟨Z729,(R u62 (R u32 Z1516 32) 62),Z2351,Z3696⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2636,Z3880⟩⟩,⟨⟨⟨Z310,Z4007,Z310,Z310⟩,(R Z1205 u56 56),Z2057,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,Z1394,(R u60 Z2231 60),Z3539⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1666 1) 34),(R u63 Z2392 63),Z3747⟩,⟨(R u82 Z1011 82),(R (R Z1900 u69 69) u97 97),Z2700,Z3907⟩⟩,⟨⟨⟨Z380,Z4034,Z380,Z380⟩,(R Z1260 u9 9),(R u73 Z2103 73),Z3319⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,(R (R Z1445 u96 96) u124 124),(R Z2270 u124 124),Z3591⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R u128 Z2473 128),Z3794⟩,⟨Z1058,(R u98 Z1937 98),(R Z2751 u125 125),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z1991,Z2912⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4060,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3437⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),Z2330,Z3651⟩,⟨Z937,(R u34 Z1811 34),(R u98 (R u82 Z2586 82) 98),Z3860⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3977 u56 56) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1161,Z2041,(R u62 Z2971 62)⟩,⟨⟨Z529,Z4108,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R Z749 u31 31),(R (R Z1549 u96 96) u126 126),Z2362,Z3706⟩,⟨(R u18 Z981 18),Z1854,(R (R Z2645 u119 119) u123 123),Z3884⟩⟩,⟨⟨⟨Z317,Z4018,Z317,Z317⟩,Z1215,Z2070,(R u62 Z3195 62)⟩,⟨⟨Z606,Z4128,Z606,Z606⟩,(R u60 (R u32 Z1401 32) 60),(R u60 Z2239 60),Z3546⟩,⟨Z792,(R u34 Z1719 34),(R u63 Z2399 63),Z3760⟩,⟨Z1025,Z1905,Z2719,Z3911⟩⟩,⟨⟨⟨Z385,Z4040,Z385,Z385⟩,(R u73 Z1267 73),Z2117,Z3325⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,Z1453,Z2276,Z3596⟩,⟨(R u18 Z891 18),Z1766,Z2488,Z3803⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1944 98),(R u62 Z2762 62),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3963 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4081,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u82 Z1325 82),Z2166,Z3452⟩,⟨Z718,(R u32 Z1503 32),(R u62 Z2335 62),Z3668⟩,⟨Z948,Z1824,Z2598,Z3866⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3985,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1180 u95 95) u119 119),Z2045,Z3001⟩,⟨⟨(R Z533 u9 9),Z4114,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨Z779,(R u32 Z1618 32),(R Z2376 u126 126),Z3722⟩,⟨(R u82 Z997 82),Z1868,(R u60 Z2656 60),Z3896⟩⟩,⟨⟨⟨Z323,Z4024,Z323,Z323⟩,(R Z1230 u96 96),(R Z2089 u9 9),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,(R u60 (R u32 Z1407 32) 60),(R u60 Z2243 60),Z3560⟩,⟨(R u32 Z796 32),(R u34 (R Z1729 u2 2) 34),Z2446,Z3765⟩,⟨Z1038,(R u34 Z1912 34),(R Z2725 u61 61),Z3915⟩⟩,⟨⟨⟨Z403,Z4044,Z403,Z403⟩,Z1274,(R u34 Z2126 34),Z3335⟩,⟨⟨(R Z643 u9 9),(R Z4158 u56 56),(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R Z1470 u31 31) u61 61),(R Z2299 u61 61),Z3616⟩,⟨(R u82 Z909 82),Z1778,Z2513,Z3813⟩,⟨(R u18 Z1083 18),Z1955,Z2783,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z3969 u79 79),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1135,Z2016,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u73 Z492 73),Z4093,(R u73 Z492 73),(R u73 Z492 73)⟩,(R u82 Z1332 82),Z2185,Z3462⟩,⟨Z722,(R u62 Z1510 62),Z2342,Z3686⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1829 98),(R (R Z2616 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨Z305,Z3997,Z305,Z305⟩,(R u32 Z1187 32),Z2052,(R u60 Z3086 60)⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),(R u60 Z2226 60),Z3521⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2381 u126 126),Z3737⟩,⟨(R u82 Z1007 82),Z1880,Z2692,Z3901⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4028,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,Z1242,Z2096,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z617,Z4138,Z617,Z617⟩,Z1423,Z2256,Z3575⟩,⟨Z818,(R u98 Z1742 98),(R Z2456 u64 64),Z3784⟩,⟨Z1046,(R u34 Z1922 34),Z2745,Z3922⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4051,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1288,(R u34 Z2134 34),Z3372⟩,⟨(R u73 Z663 73),Z1479,Z2311,Z3632⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1795 u67 67) u97 97),(R (R Z2539 u81 81) u97 97),Z3833⟩,⟨(R u18 Z1094 18),Z1965,(R Z2804 u126 126),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3952,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1109 82),(R Z1984 u55 55),(R u128 Z2902 128)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4057,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u18 Z1302 18),(R u98 Z2151 98),Z3427⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z934,(R u34 Z1801 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3974 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2037 u56 56),(R u62 (R u60 Z2966 60) 62)⟩,⟨⟨Z518,Z4105,Z518,Z518⟩,Z1344,Z2198,Z3488⟩,⟨Z735,Z1532,Z2356,Z3697⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨Z314,(R Z4009 u56 56),Z314,Z314⟩,Z1211,Z2064,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,(R u32 Z1395 32),(R u60 Z2233 60),Z3540⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1668 1) 34),(R u63 Z2394 63),Z3756⟩,⟨(R u82 Z1012 82),(R (R Z1901 u69 69) u97 97),Z2706,Z3908⟩⟩,⟨⟨⟨Z382,Z4036,Z382,Z382⟩,Z1262,(R u73 Z2106 73),Z3321⟩,⟨⟨Z628,(R Z4145 u56 56),Z628,Z628⟩,(R (R Z1446 u96 96) u124 124),(R Z2272 u124 124),Z3593⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R u128 Z2475 128),Z3799⟩,⟨Z1064,(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3957 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z1997,Z2922⟩,⟨⟨(R u73 Z455 73),(R Z4061 u56 56),(R u73 Z455 73),(R u73 Z455 73)⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3439⟩,⟨Z713,Z1500,Z2331,Z3654⟩,⟨Z938,(R u34 Z1812 34),(R u98 (R u82 Z2587 82) 98),Z3861⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3978 u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1167,Z2042,(R u62 Z2972 62)⟩,⟨⟨Z530,Z4109,Z530,Z530⟩,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3495⟩,⟨(R Z750 u31 31),(R (R Z1550 u96 96) u126 126),Z2364,Z3716⟩,⟨(R u18 Z982 18),Z1860,(R (R Z2646 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨Z318,Z4020,Z318,Z318⟩,Z1218,Z2076,(R u62 Z3196 62)⟩,⟨⟨Z607,(R Z4129 u56 56),Z607,Z607⟩,(R u60 Z1403 60),(R u60 Z2240 60),Z3547⟩,⟨(R u32 Z793 32),(R u34 Z1720 34),(R u63 Z2401 63),Z3762⟩,⟨Z1027,(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z386,Z4041,Z386,Z386⟩,Z1268,(R u34 Z2119 34),Z3327⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,Z1455,Z2281,Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),Z1769,Z2499,Z3805⟩,⟨Z1076,(R u98 Z1948 98),(R u62 Z2773 62),Z3933⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z3964 u79 79),Z184,Z184⟩,Z1129,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u73 Z486 73),Z4083,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u82 Z1328 82),Z2170,Z3456⟩,⟨Z719,(R u62 (R u32 Z1504 32) 62),(R u62 Z2337 62),Z3670⟩,⟨Z950,(R u98 Z1826 98),Z2604,Z3868⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3989,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R (R Z3013 u124 124) u126 126)⟩,⟨⟨(R Z536 u9 9),Z4115,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3503⟩,⟨(R u32 Z780 32),(R u32 Z1620 32),(R Z2378 u126 126),Z3724⟩,⟨(R u82 Z998 82),Z1872,(R Z2670 u56 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z336,Z4025,Z336,Z336⟩,Z1235,Z2091,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z614,Z4135,Z614,Z614⟩,(R u32 Z1411 32),Z2250,Z3561⟩,⟨(R u32 Z797 32),(R u98 Z1735 98),Z2448,Z3769⟩,⟨Z1039,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z404,Z4045,Z404,Z404⟩,(R u73 Z1277 73),(R u34 Z2128 34),Z3337⟩,⟨⟨(R u73 Z650 73),Z4159,(R u73 Z650 73),(R u73 Z650 73)⟩,(R (R Z1471 u31 31) u61 61),(R Z2300 u61 61),Z3618⟩,⟨(R u82 Z910 82),Z1780,Z2525,Z3816⟩,⟨(R u18 Z1087 18),Z1958,Z2789,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z3970 u79 79),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1141,Z2020,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,(R Z4095 u56 56),Z497,Z497⟩,(R u82 Z1334 82),(R Z2191 u59 59),Z3463⟩,⟨Z723,(R u32 Z1512 32),(R u62 Z2343 62),Z3689⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1836 98),(R (R Z2619 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨Z307,Z3999,Z307,Z307⟩,(R u32 Z1190 32),Z2053,(R u60 Z3087 60)⟩,⟨⟨(R u73 Z554 73),Z4119,(R u73 Z554 73),(R u73 Z554 73)⟩,(R Z1391 u123 123),Z2228,Z3524⟩,⟨Z784,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2385 63),Z3739⟩,⟨(R u82 Z1008 82),Z1881,(R Z2695 u124 124),Z3902⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4029,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1248,(R u73 Z2097 73),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1428,Z2258,Z3578⟩,⟨Z821,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2458 u64 64),Z3787⟩,⟨Z1048,(R u34 Z1924 34),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4053,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u18 Z1290 18),(R u34 Z2135 34),Z3385⟩,⟨(R (R Z668 u69 69) u79 79),Z1481,Z2320,Z3633⟩,⟨Z917,(R (R Z1796 u67 67) u97 97),Z2541,Z3835⟩,⟨(R u18 Z1095 18),Z1971,(R Z2805 u126 126),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z3954,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z1985,(R u128 Z2903 128)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4058,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3428⟩,⟨Z697,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z935,(R u34 Z1802 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3975 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2039,(R u60 Z2968 60)⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,Z1349,Z2205,Z3489⟩,⟨(R Z747 u31 31),Z1534,Z2357,Z3703⟩,⟨(R u18 Z973 18),Z1850,(R (R Z2642 u119 119) u123 123),Z3882⟩⟩,⟨⟨⟨Z315,Z4011,Z315,Z315⟩,Z1212,Z2065,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,(R u32 Z1399 32),(R u60 Z2235 60),Z3542⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R u63 Z2396 63),Z3758⟩,⟨Z1021,(R (R Z1903 u69 69) u97 97),Z2707,Z3909⟩⟩,⟨⟨⟨Z383,Z4038,Z383,Z383⟩,(R u73 Z1264 73),(R u73 Z2109 73),Z3323⟩,⟨⟨Z632,(R Z4146 u56 56),Z632,Z632⟩,Z1447,(R Z2274 u124 124),Z3594⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,(R u128 Z2480 128),Z3800⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1942 98),Z2753,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3445⟩,⟨Z715,(R u32 Z1501 32),(R u62 Z2332 62),Z3661⟩,⟨Z940,(R u34 Z1813 34),Z2594,Z3863⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2043,(R u62 (R u60 Z2977 60) 62)⟩,⟨⟨Z531,(R Z4110 u56 56),Z531,Z531⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨Z777,(R (R Z1552 u96 96) u126 126),Z2368,Z3718⟩,⟨(R u18 Z983 18),Z1866,Z2647,Z3886⟩⟩,⟨⟨⟨Z319,Z4022,Z319,Z319⟩,Z1224,(R Z2086 u9 9),(R u62 Z3197 62)⟩,⟨⟨Z611,Z4130,Z611,Z611⟩,(R u60 Z1404 60),Z2241,Z3553⟩,⟨(R u32 Z794 32),(R u34 Z1723 34),(R u63 Z2402 63),Z3763⟩,⟨Z1032,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z392,Z4042,Z392,Z392⟩,(R u73 Z1271 73),(R u34 Z2122 34),Z3328⟩,⟨⟨(R Z639 u9 9),(R Z4154 u56 56),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1464,Z2283,Z3614⟩,⟨(R u82 Z906 82),Z1770,Z2511,Z3806⟩,⟨(R u18 Z1077 18),(R u98 Z1949 98),(R Z2776 u56 56),Z3934⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z3965 u79 79),Z185,Z185⟩,Z1130,Z2011,Z2946⟩,⟨⟨(R u73 Z489 73),Z4085,(R u73 Z489 73),(R u73 Z489 73)⟩,(R u82 Z1329 82),Z2172,Z3458⟩,⟨Z720,(R u62 Z1507 62),(R u62 Z2339 62),Z3680⟩,⟨Z952,(R u98 Z1827 98),Z2610,Z3873⟩⟩,⟨⟨⟨Z300,Z3993,Z300,Z300⟩,Z1182,Z2047,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u73 Z541 73),Z4116,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1381,Z2223,Z3505⟩,⟨Z781,(R u32 Z1623 32),(R Z2379 u126 126),Z3733⟩,⟨(R u82 Z999 82),Z1875,Z2679,Z3898⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4026,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,Z1236,Z2093,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z615,Z4136,Z615,Z615⟩,(R u60 (R u32 Z1412 32) 60),Z2253,Z3572⟩,⟨Z814,(R u98 Z1736 98),Z2450,Z3773⟩,⟨Z1043,(R u34 Z1917 34),Z2732,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z405,(R Z4046 u56 56),Z405,Z405⟩,(R u73 Z1280 73),(R u34 Z2131 34),Z3339⟩,⟨⟨(R u73 Z651 73),(R Z4162 u56 56),(R u73 Z651 73),(R u73 Z651 73)⟩,(R (R Z1473 u31 31) u61 61),(R Z2302 u61 61),Z3619⟩,⟨(R u82 Z912 82),Z1789,(R (R Z2537 u81 81) u97 97),Z3823⟩,⟨(R u18 Z1088 18),Z1959,Z2795,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z3971 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1151 u31 31) u55 55),Z2026,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,Z1337,(R Z2193 u59 59),Z3464⟩,⟨Z725,(R u62 (R u32 Z1513 32) 62),Z2344,Z3690⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1837 98),(R (R Z2620 u55 55) u59 59),Z3878⟩⟩,⟨⟨⟨Z308,Z4002,Z308,Z308⟩,(R u32 Z1196 32),Z2055,(R u60 Z3091 60)⟩,⟨⟨Z565,(R Z4120 u56 56),Z565,Z565⟩,(R (R Z1392 u95 95) u123 123),(R u60 Z2229 60),Z3525⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2388 63),Z3741⟩,⟨(R u82 Z1009 82),Z1886,(R Z2697 u124 124),Z3904⟩⟩,⟨⟨⟨Z353,(R Z4030 u56 56),Z353,Z353⟩,(R Z1256 u9 9),(R u73 Z2100 73),Z3317⟩,⟨⟨Z620,Z4142,Z620,Z620⟩,(R (R Z1442 u96 96) u124 124),Z2262,Z3579⟩,⟨(R (R Z827 u79 79) u96 96),Z1746,(R Z2459 u64 64),Z3789⟩,⟨Z1051,(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4054,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u18 Z1293 18),(R u34 Z2137 34),Z3412⟩,⟨Z671,Z1490,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z922,(R (R Z1798 u67 67) u97 97),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u82 Z1103 82),(R Z1979 u55 55),(R u128 Z2896 128),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z1988,(R Z2908 u119 119)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4059,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u18 Z1305 18),(R u98 Z2157 98),Z3432⟩,⟨Z706,(R Z1498 u125 125),Z2329,Z3644⟩,⟨Z936,(R u34 Z1810 34),(R u98 (R u82 Z2583 82) 98),Z3859⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3976 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2040,(R u60 Z2969 60)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1355,Z2211,Z3491⟩,⟨(R Z748 u31 31),(R (R Z1548 u96 96) u126 126),Z2359,Z3704⟩,⟨(R u18 Z974 18),Z1852,(R Z2643 u119 119),Z3883⟩⟩,⟨⟨⟨Z316,Z4017,Z316,Z316⟩,Z1214,Z2067,(R u62 Z3194 62)⟩,⟨⟨Z605,Z4127,Z605,Z605⟩,(R u32 Z1400 32),Z2236,Z3543⟩,⟨(R u32 Z791 32),(R u34 Z1714 34),(R u63 Z2398 63),Z3759⟩,⟨Z1023,(R (R Z1904 u69 69) u97 97),Z2710,Z3910⟩⟩,⟨⟨⟨Z384,Z4039,Z384,Z384⟩,Z1265,(R Z2111 u97 97),Z3324⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,Z1452,(R Z2275 u124 124),Z3595⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,(R Z2483 u111 111),Z3801⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1943 98),(R u62 Z2761 62),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3961 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4079,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3447⟩,⟨Z717,(R u32 Z1502 32),Z2333,Z3665⟩,⟨Z941,(R u34 Z1815 34),Z2597,Z3864⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2044,(R u62 (R u60 Z2978 60) 62)⟩,⟨⟨Z532,Z4111,Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),(R Z2220 u123 123),Z3498⟩,⟨Z778,(R u32 Z1617 32),Z2370,Z3719⟩,⟨(R u18 Z985 18),Z1867,(R u60 Z2655 60),Z3895⟩⟩,⟨⟨⟨Z320,Z4023,Z320,Z320⟩,Z1227,(R Z2088 u9 9),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,(R u32 Z1406 32),(R u60 Z2242 60),Z3559⟩,⟨Z795,(R u34 Z1726 34),Z2435,Z3764⟩,⟨Z1037,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z401,Z4043,Z401,Z401⟩,(R u73 Z1273 73),(R u34 Z2125 34),Z3333⟩,⟨⟨(R Z640 u9 9),Z4155,(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R Z1469 u31 31) u61 61),(R Z2297 u61 61),Z3615⟩,⟨(R u82 Z907 82),Z1777,Z2512,Z3809⟩,⟨(R u18 Z1081 18),(R u98 Z1950 98),Z2782,(R Z3936 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3967 u79 79),Z187,Z187⟩,Z1132,Z2013,Z2958⟩,⟨⟨(R u73 Z491 73),Z4088,(R u73 Z491 73),(R u73 Z491 73)⟩,(R u82 Z1331 82),Z2174,Z3460⟩,⟨Z721,(R u62 Z1509 62),(R u62 Z2341 62),Z3684⟩,⟨Z961,(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨Z302,Z3995,Z302,Z302⟩,(R u32 Z1184 32),Z2051,(R u60 Z3085 60)⟩,⟨⟨(R u73 Z542 73),Z4117,(R u73 Z542 73),(R u73 Z542 73)⟩,(R (R Z1389 u95 95) u123 123),Z2224,Z3517⟩,⟨Z782,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2380 u126 126),Z3735⟩,⟨(R u82 Z1000 82),Z1877,Z2680,Z3900⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z4027,(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,Z1239,(R u73 Z2094 73),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z616,(R Z4137 u56 56),Z616,Z616⟩,(R u60 (R u32 Z1413 32) 60),Z2254,Z3574⟩,⟨Z816,(R u98 Z1739 98),Z2453,Z3774⟩,⟨Z1044,(R u34 Z1918 34),Z2736,Z3920⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4047,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R Z1283 u81 81),(R u34 Z2132 34),Z3341⟩,⟨Z654,Z1478,Z2307,Z3620⟩,⟨(R u82 Z914 82),(R (R Z1794 u67 67) u97 97),(R (R Z2538 u81 81) u97 97),Z3830⟩,⟨(R u18 Z1089 18),Z1962,(R Z2801 u126 126),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R Z3972 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2029,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1341,(R Z2195 u59 59),Z3465⟩,⟨Z726,(R u62 (R u32 Z1515 32) 62),(R u62 Z2345 62),Z3692⟩,⟨Z970,(R u98 Z1838 98),Z2630,Z3879⟩⟩,⟨⟨⟨Z309,Z4005,Z309,Z309⟩,(R u32 Z1199 32),Z2056,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z571,Z4121,Z571,Z571⟩,(R (R Z1393 u95 95) u123 123),Z2230,Z3536⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R u63 Z2390 63),Z3745⟩,⟨(R u82 Z1010 82),Z1892,(R Z2699 u124 124),Z3906⟩⟩,⟨⟨⟨Z362,Z4031,Z362,Z362⟩,(R Z1259 u9 9),Z2102,Z3318⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,(R (R Z1443 u96 96) u124 124),Z2267,Z3589⟩,⟨(R (R Z828 u79 79) u96 96),Z1751,(R Z2460 u64 64),Z3791⟩,⟨Z1053,(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4055,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u18 Z1297 18),(R u98 Z2145 98),Z3417⟩,⟨Z674,(R Z1494 u95 95),(R Z2324 u111 111),Z3637⟩,⟨Z924,Z1799,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u82 Z1107 82),(R Z1982 u55 55),(R u128 Z2899 128),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
