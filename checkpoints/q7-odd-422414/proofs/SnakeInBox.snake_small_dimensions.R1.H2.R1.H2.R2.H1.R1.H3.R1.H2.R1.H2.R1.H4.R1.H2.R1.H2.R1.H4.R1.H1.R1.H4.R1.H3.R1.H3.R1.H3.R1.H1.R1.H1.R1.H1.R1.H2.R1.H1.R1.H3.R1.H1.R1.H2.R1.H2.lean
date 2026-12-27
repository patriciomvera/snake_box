import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2514618 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15436914790) (lf 548875) (lf 548875)) (lf 96768768688270) (lf 119311441649815) (lf 3490059)) (node (lf 113809185431691) (lf 1126003273486450858) (lf 1008927826794610844) (lf 3473755)) (node (lf 10268893331) (lf 7047028807) (lf 136905372803303) (lf 95667175669776)) (node (lf 1400995) (lf 44535523123217) (lf 1117027413064843444) (lf 16644333688))) (node (node (lf 9597689991) (lf 3691405331) (lf 66526426882121) (lf 3408175)) (node (lf 82209907429036952849072140) (lf 4228341815) (lf 106390194929471083827036192) (lf 3457383)) (node (lf 84628054252200188107210760) (lf 5302231115) (lf 129207851638955) (lf 10200989720)) (node (lf 95668720124038) (lf 123709085573265) (lf 136905641238745) (lf 14362001462))) (node (node (lf 109961364504713) (lf 12416622741) (lf 136903762043033) (lf 3506491)) (node (lf 5570224147) (lf 1876169) (lf 893029) (lf 3285391)) (node (lf 12550643867) (lf 6241787981) (lf 1974385) (lf 102265050841116)) (node (lf 58827026554891) (lf 5839151123) (lf 16846266557) (lf 131953878499386))) (node (node (lf 13624270987) (lf 11511308765289616048152) (lf 1558297154291384346) (lf 3359055)) (node (lf 117108525670547) (lf 118211393167559) (lf 1108013067185963206) (lf 3375481)) (node (lf 10335993998) (lf 44535523139599) (lf 132506722107568) (lf 12483584058)) (node (lf 7315365933) (lf 14832836821) (lf 2048246) (lf 128656685744206)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 62125695688721) (lf 1108004270019068102) (lf 3522833)) (node (lf 11745239183) (lf 1548349) (lf 778327) (lf 3375457)) (node (lf 118207768879239) (lf 99135754527527676485877768) (lf 1117024664621465828) (lf 113259361976336)) (node (lf 1482915) (lf 62128917192781) (lf 136356019618006) (lf 113261375242286))) (node (node (lf 10134610055) (lf 98968060313746) (lf 66526963769417) (lf 3522863)) (node (lf 97316511015049) (lf 12617973936) (lf 15101296856) (lf 3309929)) (node (lf 972878684850667668) (lf 5302214667) (lf 1126029664986939562) (lf 117657945423896)) (node (lf 3825541159) (lf 132506252353737) (lf 1121531563521933528) (lf 15435874358))) (node (node (lf 2885804043) (lf 16443154581) (lf 136904298930377) (lf 3547567)) (node (lf 10403094675) (lf 125358554317000) (lf 1941733) (lf 3482023)) (node (lf 12550627467) (lf 14832738507) (lf 70926084153393) (lf 123155772080156)) (node (lf 129205167055019) (lf 117661972979858) (lf 16443482301) (lf 15033172035))) (node (node (lf 15944059559947) (lf 136351858458776) (lf 6510321749) (lf 3490127)) (node (lf 954862087250813074) (lf 118210990497927) (lf 1108013067185733798) (lf 3219847)) (node (lf 1228942) (lf 12322848423588720590862) (lf 203417436569682) (lf 14362001443)) (node (lf 26941189349391) (lf 14832803989) (lf 3162371) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 136354877866086) (lf 89070240874630) (lf 89070240874630)) (lf 131953275027600) (lf 1108003719927611542) (lf 3522841)) (node (lf 13892706443) (lf 12685107381) (lf 53332555800657) (lf 3514795)) (node (lf 1253401) (lf 13490512009) (lf 1925227) (lf 126453501706256)) (node (lf 30239724216359) (lf 62127843385361) (lf 70926621024313) (lf 15369355310))) (node (node (lf 13355901063) (lf 4094107701) (lf 123709622509781) (lf 3473719)) (node (lf 114910844559497) (lf 1507504) (lf 1859683) (lf 3441003)) (node (lf 32437539397651) (lf 129206509478091) (lf 62129722712109) (lf 126454038577176)) (node (lf 7046897705) (lf 8855378520966094717072) (lf 1121530463204868280) (lf 12482797626))) (node (node (lf 5033517067) (lf 11437260579666835947542) (lf 9150593986187843240136) (lf 3260741)) (node (lf 12013756563) (lf 56630687899719) (lf 57731273252903) (lf 3391859)) (node (lf 121508719730837) (lf 15906513101) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 1053937981793255562) (lf 6241820755) (lf 137455329837244) (lf 15704342595))) (node (node (lf 112710479126669) (lf 11584834534455804051498) (lf 6241755165) (lf 3424599)) (node (lf 47830433718291) (lf 127007486173319) (lf 62129454243913) (lf 3408255)) (node (lf 53328528777233) (lf 114912858267791) (lf 2007157) (lf 1335397)) (node (lf 11142049619144025096206) (lf 48934106488855) (lf 3326211) (lf 131955757547606)))) (node (node (node (lf 4764852231) (lf 3959857203) (lf 48934106603545) (lf 3326245)) (node (lf 113811198697607) (lf 12685107357) (lf 106390194929471084095537232) (lf 3342691)) (node (lf 48932092846103) (lf 15638143177) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 56628003266567) (lf 114912858316945) (lf 136905775554777) (lf 136351119769646))) (node (node (lf 22541666230281) (lf 12685058227) (lf 136904298930391) (lf 3359035)) (node (lf 936845489248256136) (lf 811075) (lf 128658163130530) (lf 3178861)) (node (lf 3959644179) (lf 1679437) (lf 132507057873101) (lf 10469269532)) (node (lf 58827026571307) (lf 5839167571) (lf 16846332141) (lf 12483076154))) (node (node (lf 11476770955) (lf 66524279136309) (lf 6241804363) (lf 3211591)) (node (lf 15944596496403) (lf 56630687883271) (lf 1612345298024710182) (lf 3277173)) (node (lf 990895282651873420) (lf 15906480269) (lf 132506789224625) (lf 11678277678)) (node (lf 7315234859) (lf 14564368595) (lf 1056831) (lf 123159127523406))) (node (node (lf 43433863553039) (lf 103916399648923) (lf 123709890863261) (lf 3178841)) (node (lf 47832446984211) (lf 1035945575462789254) (lf 66528037642281) (lf 3539327)) (node (lf 352291) (lf 113813011087502) (lf 16712114389) (lf 15704809578)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3482023) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768655502) (lf 118211661586583) (lf 3326221)) (node (lf 9731956871) (lf 1126003273486450842) (lf 794719) (lf 3490139)) (node (lf 118207768879251) (lf 5973352521) (lf 132506789404873) (lf 9664118800)) (node (lf 1466531) (lf 62128917192783) (lf 16712130791) (lf 11677384750))) (node (node (lf 10134560903) (lf 3959840787) (lf 66526426882073) (lf 3440943)) (node (lf 82209907429036952849072136) (lf 4228341807) (lf 106390194929469984315408416) (lf 3178857)) (node (lf 101715094462601) (lf 58829174317131) (lf 1126029664987136202) (lf 102264782405656)) (node (lf 126455515504802) (lf 132505178595473) (lf 136905641238713) (lf 15033172022))) (node (node (lf 1138699) (lf 16443187381) (lf 136904298930389) (lf 3522875)) (node (lf 3422773267) (lf 1745101) (lf 958565) (lf 3375473)) (node (lf 102814874558611) (lf 7315529805) (lf 70926084186217) (lf 10469531676)) (node (lf 58827831861259) (lf 5839151123) (lf 16846135485) (lf 136351925076026))) (node (node (lf 11476885643) (lf 12416622745) (lf 1558297154291318810) (lf 3408207)) (node (lf 117108525703317) (lf 127007486189767) (lf 1108013067185963174) (lf 3424633)) (node (lf 10335993998) (lf 44535523106831) (lf 1085497268139327664) (lf 1335363)) (node (lf 7315234829) (lf 16443449557) (lf 8658034801) (lf 131955220676686)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 11879702673) (lf 972895731106496662) (lf 3162391)) (node (lf 13892722831) (lf 33539064504349) (lf 778319) (lf 3440993)) (node (lf 14429642899) (lf 14027399367) (lf 1080992019110461640) (lf 117657408552976)) (node (lf 1876149) (lf 62127843418129) (lf 2039929) (lf 117659421818926))) (node (node (lf 11208351879) (lf 102266595197074) (lf 53332287234073) (lf 3359031)) (node (lf 114908697059465) (lf 12617973936) (lf 15101296848) (lf 3342697)) (node (lf 972878684850667656) (lf 58829174300683) (lf 1126029114627145898) (lf 123155503644696)) (node (lf 7046766631) (lf 123709085524113) (lf 1121531563521933496) (lf 15704342582))) (node (node (lf 5033287691) (lf 9002857885867424759956) (lf 123709622395033) (lf 3178821)) (node (lf 10403111059) (lf 1630279) (lf 2007269) (lf 3506545)) (node (lf 837755303000948874) (lf 15906480331) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 129204361715851) (lf 14228807826) (lf 15906611389) (lf 827459))) (node (node (lf 24740957921293) (lf 1531963) (lf 6510321741) (lf 3539279)) (node (lf 954862087519248530) (lf 127007083520135) (lf 1108012517094375590) (lf 3416479)) (node (lf 10335993998) (lf 12322848423038629232654) (lf 203417436569650) (lf 14362632278)) (node (lf 26941189316623) (lf 16443416725) (lf 3187075) (lf 15369683030)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 1777753) (lf 3178789)) (node (lf 113811198697611) (lf 12685107357) (lf 53332555800609) (lf 3539297)) (node (lf 31338296188951) (lf 14564335817) (lf 59930565173323) (lf 128652524994576)) (node (lf 56628003282983) (lf 62128917192721) (lf 13872528070710125199448) (lf 126455514972206))) (node (node (lf 13356032135) (lf 7852204085) (lf 136903762043093) (lf 3506487)) (node (lf 792713258540826760) (lf 581699) (lf 7181492323) (lf 3457387)) (node (lf 1946378259) (lf 129206509461643) (lf 13429720636300764741676) (lf 128653061865496)) (node (lf 7046766601) (lf 8855446076609772716176) (lf 2056427) (lf 113262180548666))) (node (node (lf 80396297311661228071944203) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 3293509)) (node (lf 14161240211) (lf 56630687948871) (lf 1612345848116297798) (lf 3424627)) (node (lf 846763051944411276) (lf 14027432077) (lf 132507057856721) (lf 131951865233436)) (node (lf 1053944578863022218) (lf 7852433491) (lf 137454792966332) (lf 16107044931))) (node (node (lf 112159850864778) (lf 11584834534455804051482) (lf 15101305045) (lf 3473751)) (node (lf 30238247673863) (lf 127008023044231) (lf 62129454243881) (lf 3441023)) (node (lf 53328528744465) (lf 114363102478534) (lf 8121131093) (lf 1876131)) (node (lf 11142112670088899674126) (lf 47834326425623) (lf 3350935) (lf 136353804124246)))) (node (node (node (lf 2617434119) (lf 3557187603) (lf 53332287348809) (lf 3162407)) (node (lf 13892968591) (lf 12685058205) (lf 106389051217826615441096736) (lf 3359079)) (node (lf 48932092911641) (lf 14564270217) (lf 1630362445917274154) (lf 10200834072)) (node (lf 56628540137479) (lf 123709085573321) (lf 136905775554745) (lf 12482723894))) (node (node (lf 40133852274697) (lf 12148170901) (lf 123709622509721) (lf 3391803)) (node (lf 1204243) (lf 11953940565911115726914) (lf 1876069) (lf 3244397)) (node (lf 3959644171) (lf 5436448843) (lf 15906726093) (lf 10940022812)) (node (lf 58827831877675) (lf 696403) (lf 16846332125) (lf 15369453626))) (node (node (lf 13624254603) (lf 66524279136297) (lf 6241738779) (lf 3342663)) (node (lf 46731190542357) (lf 98530627489893313900199942) (lf 135805324288227) (lf 3309941)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 132506990739664) (lf 442403)) (node (lf 4094042157) (lf 14832804051) (lf 778303) (lf 13825253454))) (node (node (lf 9961593089371192508422) (lf 103916399583387) (lf 15101304989) (lf 3359067)) (node (lf 47832446984199) (lf 1646665) (lf 108807456308923179341512744) (lf 83572547584016)) (node (lf 417827) (lf 1712209) (lf 16712114357) (lf 16107044899)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3514795) (lf 128657893703776))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 96218677297294) (lf 135804116164759) (lf 3326223)) (node (lf 96216999387271) (lf 1126003273486385306) (lf 6510338135) (lf 3539291)) (node (lf 10268893319) (lf 7047094345) (lf 136904835915977) (lf 102264245534736)) (node (lf 1859747) (lf 53331750412305) (lf 16712130775) (lf 102266258800686))) (node (node (lf 11208302727) (lf 102816485367955) (lf 66526963769429) (lf 3457327)) (node (lf 97316511015053) (lf 4228309039) (lf 123709890961617) (lf 3211625)) (node (lf 119309428007063) (lf 7181279307) (lf 1126029664987136170) (lf 10201096216)) (node (lf 126455045701766) (lf 132506252353741) (lf 136905641107641) (lf 827446))) (node (node (lf 5033271307) (lf 12685058197) (lf 123709622493337) (lf 3277117)) (node (lf 5570256915) (lf 1876173) (lf 1876195) (lf 3441009)) (node (lf 102814874558603) (lf 7315628109) (lf 62129722695761) (lf 113260167282716)) (node (lf 90067113590792198824411146) (lf 679955) (lf 16443613405) (lf 13825065027))) (node (node (lf 13624369291) (lf 16711622837) (lf 1558297153620230170) (lf 3440975)) (node (lf 117110136348821) (lf 113812943986823) (lf 1044962122311188646) (lf 3449251)) (node (lf 1261718) (lf 12322848423588720623686) (lf 7852548179) (lf 13825064995)) (node (lf 1433647) (lf 14564368533) (lf 8658034785) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 128658296356966) (lf 1335435) (lf 1335435)) (lf 16174686383) (lf 1108004270019068054) (lf 3277079)) (node (lf 113811198713999) (lf 33539064438813) (lf 6376054863) (lf 3473761)) (node (lf 14429642887) (lf 14564270279) (lf 1117020816129425608) (lf 123154966773776)) (node (lf 15302295714) (lf 62128917192777) (lf 66528306077785) (lf 123156980039726))) (node (node (lf 13355835527) (lf 1482805) (lf 66526963769369) (lf 3408183)) (node (lf 114910844559503) (lf 1540280) (lf 15101264080) (lf 3359083)) (node (lf 972878684850651272) (lf 7181262859) (lf 1941613) (lf 10201374744)) (node (lf 3825606697) (lf 132506252353681) (lf 1121531563521802424) (lf 16107044918))) (node (node (lf 2885902347) (lf 30239992635415) (lf 136904298930329) (lf 3195205)) (node (lf 12013723795) (lf 47834058006599) (lf 1892455) (lf 3539313)) (node (lf 1286173) (lf 13758980237) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 129205167022219) (lf 14363025554) (lf 137455329968348) (lf 1876035))) (node (node (lf 9887797121271134814221) (lf 33539064487963) (lf 6510321693) (lf 3359063)) (node (lf 1237015) (lf 127008023109831) (lf 1908841) (lf 3359103)) (node (lf 18143888220177) (lf 114912858300615) (lf 203417436438578) (lf 15033172003)) (node (lf 25841409253391) (lf 9003002018649834406036) (lf 3260675) (lf 126458199326806)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 53332287348821) (lf 3260709)) (node (lf 11745222791) (lf 1548475) (lf 53332555735073) (lf 3162467)) (node (lf 48930482233367) (lf 15638077641) (lf 59930565173291) (lf 131951059927056)) (node (lf 30239724199943) (lf 123709085573325) (lf 13872528070710125068344) (lf 128654538260526))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 119311441764505) (lf 3522871)) (node (lf 936828446616682632) (lf 614467) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 32437539397643) (lf 113263389532298) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 1400875) (lf 1728595) (lf 2056379) (lf 117660227125306))) (node (node (lf 9597722763) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 3342661)) (node (lf 7748434236364146507923) (lf 47834057990151) (lf 1612345848116297766) (lf 3473779)) (node (lf 990878240020267148) (lf 15906611405) (lf 132507057856689) (lf 136349911810076)) (node (lf 3288703019) (lf 6241853525) (lf 134156258083004) (lf 16643981379))) (node (node (lf 112160656171146) (lf 11584834534455803985946) (lf 123709890928797) (lf 3490135)) (node (lf 47830433718279) (lf 963883583378350214) (lf 66527500755017) (lf 3473791)) (node (lf 1335331) (lf 114363102478478) (lf 8121131061) (lf 15435874339)) (node (lf 11142112670088899641358) (lf 12617996333166656897094) (lf 3416479) (lf 15033213024)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 66526963769431) (lf 3162411)) (node (lf 7600842263877932630150) (lf 1548469) (lf 106390194929471084095537184) (lf 3408231)) (node (lf 84628054144109948558278664) (lf 15638012041) (lf 1630361895557480490) (lf 10939990040)) (node (lf 88859811120682653817520134) (lf 132505178595529) (lf 136905775456473) (lf 548918))) (node (node (lf 109960827576454) (lf 16443154611) (lf 136903762043081) (lf 3440955)) (node (lf 1812127763) (lf 1679561) (lf 827491) (lf 3309933)) (node (lf 10537361555) (lf 6241755211) (lf 16175177933) (lf 95667980976156)) (node (lf 32438747488267) (lf 5704933395) (lf 16846332093) (lf 126456320278586))) (node (node (lf 10403045515) (lf 66524279136281) (lf 5570650139) (lf 3375433)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 135805190037671) (lf 3342709)) (node (lf 990895282651824268) (lf 1695823) (lf 132506990739632) (lf 1335350)) (node (lf 7315267629) (lf 16443416787) (lf 210015311609918) (lf 15369617486))) (node (node (lf 9731956875) (lf 138001260044443) (lf 14832803997) (lf 3391835)) (node (lf 10256632912558071889926) (lf 5436416071) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 811043) (lf 53331750412365) (lf 136905641074869) (lf 16107462768)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3547567) (lf 131956428636256))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 135804116066455) (lf 3375377)) (node (lf 113809185431687) (lf 1126002723126591642) (lf 6510338127) (lf 3318163)) (node (lf 14429659287) (lf 7047159881) (lf 136905372803273) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 16577781975) (lf 11677491246))) (node (node (lf 13355786375) (lf 102266662445218) (lf 53332287332377) (lf 3506479)) (node (lf 114908697059469) (lf 12685090993) (lf 123709823844560) (lf 3228009)) (node (lf 119309428007061) (lf 7181295691) (lf 1062978719843958954) (lf 113259898847256)) (node (lf 3288670247) (lf 123709085556881) (lf 136904835801273) (lf 1876022))) (node (node (lf 1812062219) (lf 16443220149) (lf 136903762026649) (lf 3350935)) (node (lf 10134659219) (lf 1876181) (lf 1908965) (lf 3457393)) (node (lf 12550627475) (lf 14027432139) (lf 62129722695729) (lf 117658213859356)) (node (lf 102816082649227) (lf 118211795902611) (lf 16443613373) (lf 14362001475))) (node (node (lf 13624500363) (lf 16711622809) (lf 1810525) (lf 3457359)) (node (lf 954848893111279762) (lf 127008023060679) (lf 9076843046387410583718) (lf 3187075)) (node (lf 1261710) (lf 12322848423588720623630) (lf 7852417075) (lf 13825761358)) (node (lf 26941189349415) (lf 16443482325) (lf 8657969249) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 16174686353) (lf 1108004270018969750) (lf 3293463)) (node (lf 11745222795) (lf 1423171020843745308) (lf 1843297) (lf 3490145)) (node (lf 963853893275631750) (lf 15638012103) (lf 1117024664621449416) (lf 15369109520)) (node (lf 1368103) (lf 53331750363153) (lf 66528306077753) (lf 11677769774))) (node (node (lf 11208417415) (lf 7852171315) (lf 103972048137830297449857048) (lf 3424567)) (node (lf 114910844559501) (lf 1540272) (lf 123709823844560) (lf 3391851)) (node (lf 1269787) (lf 99740291179273090748661770) (lf 62129722712141) (lf 15369175064)) (node (lf 7046832169) (lf 8265082710607389065360) (lf 1121531562716496056) (lf 16643981366))) (node (node (lf 5033385995) (lf 11437260579666835947558) (lf 136903761928345) (lf 3227973)) (node (lf 14161207443) (lf 56630151028807) (lf 57731273482311) (lf 3359091)) (node (lf 51131384602653) (lf 14832771277) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 837765199679471754) (lf 1744981) (lf 137455329968316) (lf 15435874371))) (node (node (lf 86321394720907) (lf 32439015923739) (lf 6241820701) (lf 3408215)) (node (lf 30238247673875) (lf 118211393151111) (lf 66528037642343) (lf 3383707)) (node (lf 53328528777241) (lf 114912858300559) (lf 203416228479026) (lf 15033720928)) (node (lf 11142112670088899674150) (lf 1761367) (lf 3293443) (lf 128657222615126)))) (node (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (lf 3691421747) (lf 66526426882133) (lf 3309861)) (node (lf 13892706439) (lf 12685107381) (lf 53332287299617) (lf 3309923)) (node (lf 31337759301641) (lf 14027399305) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 56628540203047) (lf 132505178595533) (lf 13872528070709319761976) (lf 131953073193006))) (node (node (lf 13745036271623) (lf 12416622771) (lf 123709622509769) (lf 3277113)) (node (lf 936845489248256140) (lf 680003) (lf 126459139874978) (lf 3539307)) (node (lf 3959660571) (lf 128656552321162) (lf 16175177963) (lf 136349643374616)) (node (lf 32438747504683) (lf 5839167571) (lf 16846250171) (lf 123157785346106))) (node (node (lf 10403029131) (lf 1515577) (lf 9150593986187708924056) (lf 3162439)) (node (lf 1220629) (lf 56630151012359) (lf 1612345848116068390) (lf 3539315)) (node (lf 990895282651873428) (lf 14832738445) (lf 132507057660081) (lf 11677319203)) (node (lf 4094009387) (lf 7852466261) (lf 1056863) (lf 117661569302606))) (node (node (lf 1171471) (lf 11584834533905444192282) (lf 15101305037) (lf 3539287)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 66528037642313) (lf 3506559)) (node (lf 319523) (lf 114363102445710) (lf 13724918087123332661300) (lf 15436374118)) (node (lf 11142112669538808283150) (lf 12617996333166656897046) (lf 3449251) (lf 15369764960)))) (node (node (node (lf 4765048839) (lf 3959873587) (lf 53332287348761) (lf 3244331)) (node (lf 1187857) (lf 1548445) (lf 106390194929471084095471648) (lf 3424615)) (node (lf 84628054252200188107210772) (lf 1663051) (lf 130307900334251) (lf 95667712540696)) (node (lf 127005338427527) (lf 132506252353743) (lf 136905775456441) (lf 13825065014))) (node (node (lf 109961364447366) (lf 12685090997) (lf 119311441666201) (lf 3473723)) (node (lf 3422740499) (lf 1745097) (lf 860261) (lf 3342701)) (node (lf 10537361547) (lf 7315497035) (lf 1080994218402152652) (lf 10469425180)) (node (lf 58827831894059) (lf 712787) (lf 16846266589) (lf 128655343566906))) (node (node (lf 11476787339) (lf 66524279021593) (lf 1558297154291384394) (lf 3342667)) (node (lf 99516339626131) (lf 98531217821732469624815622) (lf 135805189808295) (lf 3252619)) (node (lf 10403111055) (lf 44535523139655) (lf 132506990543024) (lf 12482723875)) (node (lf 4094009357) (lf 14295916693) (lf 2056439) (lf 126457662455886))) (node (node (lf 96216999387275) (lf 846779546229620890) (lf 14832738461) (lf 3440987)) (node (lf 10256777027746147745798) (lf 5973286983) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 1368227) (lf 53331750412361) (lf 16443416757) (lf 16643981347)) (node (lf 96768768688294) (lf 135804250415303) (lf 3383707) (lf 136354475212896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206638682090f19 0xd9240dc4c10a65 0xb2240ec383090e 0x1bbc34d481f8626) (w 0x208e37286229043 0x10b439848258d3e 0x1ff42168734904f 0x209c3fc4829902e)) (q (w 0x1b9437148279022 0x1b8c37286c49057 0x20b621f82c88d8b 0x1b8c417c6e50d15) (w 0x164a418c4a10dc7 0x1bb42ee483389de 0x1bbc34448358bfe 0x20e637786ec906f))) (q (q (w 0x128441dc5dd0d12 0x20fe41086e0907b 0x1a8231cc6ef0c71 0x210e26c88418bf2) (w 0x177441cc8390dc1 0x211e0148376908b 0xddc424c347103d 0x213637786c29097)) (q (w 0x1b7c35d484f8dda 0x14ce15d85330c9e 0x7ba428c1c90409 0x11b43a94853832e) (w 0x215e37b85dc90ab 0x128242cc10502d1 0x1f9a42dc39302e6 0xde242ec4830912)))) (q (q (q (w 0x6fc0f9484b9096 0x96012803e90bf 0x21861858313081d 0x156a34dc84d0d35) (w 0xe7c2ad48638a6e 0x219e1ec884890cb 0x632434c5370a45 0x112c256486b84c6)) (q (w 0x21be1cf84ac90db 0x592438c5870bc1 0x41c0b44873820e 0x21de439878a90eb) (w 0x21e60b281070f41 0x4243dc09b02cd 0x26c3cf487d8ed6 0x23c008487f8f06))) (q (q (w 0x1a3a440c7830eba 0x1b2433348838d22 0x99c22685b08ccf 0x221626384cb1016) (w 0x19a2443c3a90959 0x222631386698d22 0x19ea445c5f70c5d 0x2236344867b8dde)) (q (w 0x18ea447c5fb0c81 0x223c34148918dd6 0x224e3b78010911f 0x4fc44ac7610021) (w 0x17cc32a4897827a 0xb2244cc6190576 0x226e23b84730736 0xdca44ec4a9095a))))) (q (q (q (q (w 0x1bcc2ee489f85da 0x22861ca84aa8de7 0x1114451c2c908ee 0xb22452c89d0896) (w 0x22a623b88a788e6 0x189221ac4351059 0x2443ec482d8bf2 0x26c3c648ab9126)) (q (w 0xe5416448ad8fb2 0x22c624487ea915f 0xb243b9c7730021 0x22d624187f69167) (w 0x18ca45bc6ef0c55 0x132c2e645fb8bf6 0x1b9433848b98992 0x19b6377866c9177))) (q (q (w 0xd442e648bd8dc2 0x4245fc2c90b02 0x1b2437a48c18eba 0x18962ee86251187) (w 0x17f431448c583ea 0x231e45d86648c53 0x1eba464c21f04a9 0x232e3d187a1083a)) (q (w 0x1fac3b582910319 0x233e0488166919b 0x22943cf48d18292 0x1d7443548d38f4e) (w 0x1eec43548d58f4e 0x234400848d78ec2 0x6323aec75d0f3e 0xaea3b5c7eb0ed6)))) (q (q (q (w 0x60c14048d18c96 0x132c2e748d98302 0x236443588db8992 0x1eec0c6486b8b6a) (w 0x17cc30c47618ec2 0x1b442b645f3830e 0x16d42f046198bea 0x2376047816691b3)) (q (w 0x51c46fc10102c9 0x238e14a828291c3 0xa12472c2950559 0x7fa473c2950b6a) (w 0x23c0b548e98392 0x5240a3801091d7 0x5ae04d816a91db 0x9cc477c8910c59))) (q (q (w 0x87c13948f184aa 0x23d6377866091e7 0xea445448f78d12 0x23ee375867c91f3) (w 0x23fe23088fd8cde 0x22a2480c3bf07f6 0x240e1cf83a90fba 0x24163d388f90f59)) (q (w 0x241e2f185e70ffd 0x24263d185e50f5d 0x242e3b787f70319 0x3aa411c8230c5d) (w 0x3ae12283e902a2 0x13bc26b4151818e 0x1a6e34d8550921b 0x42487c7590021)))))) (q (q (q (q (q (w 0x12cc3fd47678ece 0x1fe42f288109223 0x157418a850c9227 0x1a4437b49158abe) (w 0x1ff42f288168def 0x132c2d54907920e 0x17e43634917898e 0x1e2c20e87988d8f)) (q (w 0xafc16183b29233 0x90c2cd82689237 0x247e1788376923b 0x18f4490c6e50da5) (w 0x24961a383369247 0x16602c805f0165 0x9a2356c84d0d59 0x1b3a493c2af047e))) (q (q (w 0x14b42ae46cf8dde 0x24a617783768ddf 0xd2495c0070295 0x1bac316403585de) (w 0x592497c6d1125b 0x1b842cb4931827a 0x153c356851a9267 0x43408580108d5b)) (q (w 0x8dc11f8282926b 0x24e624587d8926f 0x184c49dc6e70bd1 0x70449ec1870006) (w 0x15cc2ca41b98372 0x24fe10382b08383 0x1b424a0c42d0b29 0x122c45649438dd6)))) (q (q (q (w 0x24bc12848ad8906 0x7da497c5db0ad6 0xa40b24945837e 0x20442c387f2928f) (w 0x160c2c287ec9293 0x17a400149499292 0xc2c17c45e98bd6 0x128e21684a28bd7)) (q (w 0xdda34ec8910d39 0x17ac1ba494b8062 0x1bac31045eb86f2 0x8124a7c63b129b) (w 0x87c128495183a6 0x5fc0c0820492a7 0x68a4a8c95112ab 0xc5c02041a382fe))) (q (q (w 0x1e6201ac1a3006a 0x24e2020c7c3037e 0xa2415641a38906 0x255e1ce82c89273) (w 0x25662ed821f04ed 0x190a4adc19703ed 0x4340b445fd8bfa 0x250612e89408c87)) (q (w 0x12da4aec19709b1 0x5a24afc185098a 0xccc1bc4961812e 0x43408589351156) (w 0x258e1ae876f080e 0x259603180650a55 0x14b429249678bbe 0x17c030852a92d3))))) (q (q (q (q (w 0xe4c104855092d7 0x25be29b852492db 0x7dc40c81b50ffa 0x18bc2fb862303ea) (w 0x177c3c68197049e 0x15c42b549718bb6 0x1986426866092e7 0x68c42e896302c9)) (q (w 0x6d4102484d8906 0x18ee31d895892eb 0x1eda4acc1c90401 0x25c4b888ed043e) (w 0x5a403b809b0116 0x161c3fc87a312be 0x2134032876f126a 0x632426c1a310ba))) (q (q (w 0x213412b82ad053a 0x1dbe241876f0fee 0x21362b882890ba1 0x1732477c8ef049d) (w 0xc742d849718a6e 0x25de2c287a0863b 0x59a4bcc21f0add 0x12da4bdc06300be)) (q (w 0x61425b497d8b06 0x26c47681ce92ff 0x5940b48063012e 0x68c24189631303) (w 0x161c4bf852b0302 0x1dbc2ef88b510ba 0x258e0c089808edf 0x5924adc5db12b5)))) (q (q (q (w 0xf8c2c0497f819e 0x1b464a686d09303 0x1732359c6c90d65 0x692364c5d3048e) (w 0x8124c1c205005e 0x5a24c2c95100c6 0x91c2c04987880e 0xd241a585d30b9a)) (q (w 0x177c45a83370586 0x22d603285850ede 0x1e8a4c4c1bf0a35 0x22d40b3498b8906) (w 0x1bae37586ae916b 0xde40d1498d8c5a 0x14fa45ac987116a 0x14b42e949878aae))) (q (q (w 0x22d645a885c931f 0x1ac636986e50d61 0x156a369c5fd04e1 0x253435749918a06) (w 0x253624187f88d5f 0x21744c9c10b02c9 0x1edc4768164932b 0x42c00780070906)) (q (w 0x120c45548ed90ba 0x265e0d1835d012e 0x65c1274999916a 0x23b647689989337) (w 0x26660a384830f6d 0x1fea4cec1bf11d9 0x1dbe3b7899d0906 0x17d631085f50c75))))))) (q (q (q (q (q (q (w 0x4bc4a6898b12b6 0x161c45a8077132a 0x18ee476876f10ba 0x265a3b7c3e70ba5) (w 0x22d445688b50c76 0x25c04d890e8c77 0x22d604b8858915b 0x153a476c2950ba1)) (q (w 0xc3417b498b840e 0x2676208840d132b 0xde234fc6e50d3d 0xf8416446e585da) (w 0x268604d8374933f 0x103a4d1c3db0951 0x14542a6486790ce 0x156a28ac1ef09aa))) (q (q (w 0xf8c16449a58a1a 0x26a60328336934f 0x26ae21884370591 0xb224d6c2ef0821) (w 0xc3416449af8892 0x19f6496867c9363 0x102a496c9ab0959 0x20fc26a49b39356)) (q (w 0x26d61ed82c8907f 0x1b0c31186a10a29 0x18c42ff85f70bf2 0x13bc129862b0c5e) (w 0x65c2ed85d704ba 0x17de1ed83ca8a2b 0x14522fcc50b0b51 0x72c10245158412)))) (q (q (q (w 0x18ae1cd88ae8bff 0x148a317c09b06f1 0x122443e48af8b6e 0x1c7638e8010936f) (w 0xaba4dcc48b0fb9 0x192a4ddc2b1047e 0x192e15d80031276 0x36c06c803b006e)) (q (w 0x3660b6811f0242 0x36e10a821d1279 0x13bc0cb869b09a9 0x48624587e4823f) (w 0x1d9a08fc5d7023d 0x9a415642158916 0x24ee1d482c88d37 0x1e7a4dec07d02cd))) (q (q (w 0x122c39349bf8916 0x270e1ec83ca9383 0xb44e2c411081e 0x1c0868169138f) (w 0x12b41a784a89393 0xaf416184551397 0x122c24487d6939b 0x27460658168939f)) (q (w 0x22640c349d382ce 0x12ac18984a89133 0x275e1f185cc93ab 0x12b24ecc3d90791) (w 0x4dc3a349db862a 0x277e244878a93bb 0x12824f0c4890e51 0x1a4436549e38726))))) (q (q (q (q (w 0x27961d384aa8d97 0x20e62ee88390b29 0x1bc24f3c83b0939 0x177422f89e991f6) (w 0x12de2c384b693d7 0x87c230867d04a1 0x192a33ec2a1077e 0x13a24f6c3210652)) (q (w 0x15ba4f7c3150616 0xfb24f8c51d04de 0xfa4f9c4030802 0x192a188c0270622) (w 0x16aa1e0c3c1076e 0x111416449f58b06 0x13b42b049f78896 0x26be22189ae93f3))) (q (q (w 0xa0249dc3a51275 0x165a4fdc23d048e 0x20c6277842d1062 0xdd24fec2ed0821) (w 0x12724ffc06500ba 0x197a500c461111a 0xc19785f10c8e 0x197e29d8522865f)) (q (w 0x22c0b44a038662 0x1a3e365868e940b 0x17ee12885fb0ce9 0x19c6338882f0939) (w 0x1cf2365c3830a95 0x1282417c16f027e 0xa7c1564a0786fe 0x177437b86749413)))) (q (q (q (w 0x1bc637885dc8def 0x282e23682990e79 0xaea506c4670ba2 0x230c35046558caa) (w 0x1e5c27784d30bba 0x230e2a985a88d43 0x1bb637688370931 0xd9233ac6910ce9)) (q (w 0x17f437c483786f6 0x28462ee8277141f 0x284e15082950f09 0x1be431ac6490c69) (w 0x97450ac5dd04a2 0xc42064a1781ee 0xb41b94a198812 0x95c1584a1b86ea))) (q (q (w 0x287e31a8254943b 0x288650c82f70811 0x129a511c4390bf1 0x21144194a258872) (w 0x289e446849e908b 0x129a514c1570e79 0x1772515c35506a2 0x13bc269484f909e)) (q (w 0x193e32782ba945b 0x1384271803305e9 0x28c628784e0945f 0x24d2519c5010b51) (w 0xc7c29447598eb2 0xdec2574935836a 0x194e32982ba895f 0x164a51ac1dd0a65)))))) (q (q (q (q (q (w 0x6ac27f46e38dc6 0x177251bc4d309b2 0x1a4434146ed8dda 0x283e50785dc8d07) (w 0x1e4a51cc8450f2d 0x28e43c946a18d42 0x28ee15087849473 0x149429180670669)) (q (w 0x283e5078272947b 0x118251fc4670b99 0x27a42304a41825e 0xf8425649e98bba) (w 0x284c3c14a438956 0x291616983649427 0x1022523c2d31039 0x1740b44a4985da))) (q (q (w 0x5fc0d04a4b82ca 0x160626585808343 0x8a225cc1850971 0x6040e742298306) (w 0x74e0c081d2839f 0x6920e8c18103a1 0x60c11541a582fe 0x89e0c182268457)) (q (w 0x142229fc4c90a7d 0x131c2854509898e 0x143e263850e8a17 0x22b2286c4c70a19) (w 0x132c4c048ad8122 0x25f60c2897c9303 0x28ca25bc185096d 0x161c4fe4a338b06)))) (q (q (q (w 0x20ce2f1883293fb 0xb7a27dc4bf09f5 0x12fc27e42df8566 0x13fe25f84fe89fb) (w 0x14d22bbc4c30aed 0x5e40e245358982 0x6760bb819c838b 0xb6a16ec2b305b9)) (q (w 0x5f425a42db8566 0x25062f28940896b 0x17fa4c3c4c9130d 0x179c42d45ff811e) (w 0x21ae14a886a90b7 0x278a4aac9551305 0xad419749838bce 0x23c615088f0865f))) (q (q (w 0x27b20dcc1790371 0xadc1e049e3856a 0x27b62418a008783 0x22fa418c5e51061) (w 0x17bc00148bf9172 0x17c62f880028bdf 0x14a001c5ed0005 0x184c0c340538c02)) (q (w 0x180630a81868bdb 0xaea0c3c617030d 0x194415d46138c9a 0xc2632e83088577) (w 0x177230ac6f90bb9 0x1a4402945dd8dea 0x1826324860880a7 0x1a52308c6490c21))))) (q (q (q (q (w 0x1b9c32b46178dce 0x182e373860a8c93 0x187230dc6e70c35 0x1ba4309461d8dce) (w 0x193636f86a68c27 0xa327c6df0c9d 0x1b0430040038d82 0xaee36082ba8c03)) (q (w 0x17ba307c6870c1d 0x1a1c32945ef8d0e 0x180e32386028ca3 0x17c2302c6470c09) (w 0x5fc00845f18c8e 0x6260c4801082ff 0x420c2c1850021 0x604008417582ea))) (q (q (w 0x60e0c180108303 0x42323c7630021 0x1ddc00846538ee2 0x19763be80108caf) (w 0x42343c73b0021 0x1de400846918f02 0x4637f80108d2b 0x632004c0090319)) (q (w 0x3c0c6400d801a 0x12f415c84b4801f 0x12d626284b8831b 0x19f225cc351130d) (w 0xb2c1b9467d8912 0x1b061938a448d4f 0x1e0a36fc8fb0cc5 0x240c146e78542)))) (q (q (q (w 0x122c3c446e9801a 0x1be603181d08deb 0xfda37fc84f0a9d 0x94239dc595117a) (w 0x14f44d247638c6a 0x1dde09781668ee3 0x1a0c1b3846300ee 0xc9c2ee88570cce)) (q (w 0x1df603083368ef3 0x17723c0c37706e6 0xb34325484f8d66 0x1540aa48bd85aa) (w 0x3a24c3c13f02ce 0x5540ac80c7048a 0x17c434c4a0182ca 0x293623c89e4948b))) (q (q (w 0x340078009121d 0x1e441568263149f 0x294e097846494a3 0x12aa52ac2950ba5) (w 0xa241574a57873e 0xb5c1b44a59840e 0x29761e289e294b7 0x297e245846108c6)) (q (w 0xd92530c6df08bd 0x23f41fb4a638596 0xfea533c46114cb 0x29a60b282cb01da) (w 0xab239dc0f70e75 0x1e444534a6b84ae 0x29b610882ae914f 0xa1414081470451)))))))) (q (q (q (q (q (q (q (w 0x29c62c185e094df 0x293a511c5851445 0x16c4539c79104ca 0x29de2c285e094eb) (w 0x1e1250ec2071439 0x199c1b546e78dce 0x262e296898a94f3 0x102253dc2990ba1)) (q (w 0x298e1da845914c6 0x119253ec8a70951 0x3dc1fb4a7f91f6 0x2a0e296854a9503) (w 0x1192542c02b02fd 0x1cea543c367008e 0x3b40b4473b84ba 0x2a2e39d87829513))) (q (q (w 0x24f2509ca130ba1 0x1440ea80bf01ea 0x9cc23283f709f2 0x19d42a7854b04ea) (w 0x215c361889111f6 0x1e1409b88350de2 0x1e3c14f82950e7a 0x15d43cb87570f0e)) (q (w 0x14b414483bf1516 0xdec50985d10b9a 0x104c3cc88a71486 0x1e2c222871f07c6) (w 0x1e441648a7d0862 0x2a3616689e29517 0x15c42b44a8f85aa 0x2a4e32886a89523)))) (q (q (q (w 0xb241f188a71425 0x29fc3784a138f22 0x1cf43c28327026e 0x14dc14f82950f2a) (w 0xe7c3c485cd0ba2 0xefc1f188a71486 0x1e4416484310f16 0x284e5458a7d1426)) (q (w 0x1e4a53fc5371479 0x29140c64a8b8b0e 0x145c3598672948b 0xc9c16984b307ea) (w 0x1844874a95877e 0x2a660418168952f 0x45c15882070145 0x10c44ef411784ae))) (q (q (w 0xb2450989df8952 0x278a509c8a70f22 0x2a2254dc2cd01e2 0x22ec1b383f700ee) (w 0x2a76340867f0cce 0x4dc39e829f02ad 0xc9c54e8465025e 0x16cc2da87950f0a)) (q (w 0x12ac1bd83e50826 0x1e2c1df88a71426 0x1e441648a7d0862 0x2a742324a9f8f12) (w 0xac41038550953b 0xac22c7c2570b1e 0x163c2cb4aa18422 0x1b842c986c30dc2))))) (q (q (q (q (w 0x4bc07681648b1f 0x1b9a552c3f71547 0x2aa65098aa78b6a 0x1e4c16584b51461) (w 0x22ec27783f50b66 0x1e4441a86f30b1e 0x2aa43cb85df0f32 0x104c1df8a9f073e)) (q (w 0xb2453e84310f16 0x284c255837b0f22 0x277c1644a13914e 0x229e50988a70f22) (w 0x29f24efc12f02ad 0x1e4416488a70886 0x284e1df878a914f 0x16b42e8823f149d))) (q (q (w 0x173253ec7910af2 0x2aa62bc8a9f8a7e 0x229a555c3b50819 0x91c2e94aad9396) (w 0x22fe36488be955f 0x3a2558c2470b01 0x3260ae81590192 0x104206cc61101b1)) (q (w 0x2a9c2f04ab3805a 0x12ac1a888be954f 0xb0c55385df08ee 0xc9c4f548bf914e) (w 0x173455885d2954f 0x11dc1a884aa9563 0x13bc2c74ab5914e 0xd941658a310f26)))) (q (q (q (w 0x1e5c42b88350cd2 0x12d41bd83a5064e 0x2ac42d984ab0f2a 0x1e641618791156a) (w 0x2ac255ac8a708ee 0x2ad42ef84ab06a2 0x229c16188bf08ee 0x22fe55684130f12)) (q (w 0x14d255ac3490a45 0x2ade28e851703b2 0x174a527c791149d 0x174a505c4671416) (w 0x2f42f84ab9853e 0x146c232804d1577 0x2a1c2f84abd864e 0x15bc05f8a8793c6))) (q (q (w 0x2ae42968abd031a 0x194432a873d0d2e 0x119c235846908da 0x126416982cd05aa) (w 0x19a444183f507ee 0x22ec49088fb0dd6 0xe0c37986f110ae 0x1d5c3c3878f0f2e)) (q (w 0x195255fc3bf0f12 0xb3416a846b157a 0x1bac1fa83f708be 0x1bcc37888bb11f6) (w 0xb243ca83cf064e 0x1e44296853d0a6e 0x2b063ab87870f1e 0x174c561c29f0e79)))))) (q (q (q (q (q (w 0x2b04562c46708da 0x2b1e3c68789077e 0xfd422f835f0931 0x215c45d88fb1106) (w 0xb7a1afc6f30de2 0xd9c40e82df8032 0x75413a4ac98706 0x17440c387850512)) (q (w 0x1e3c2b88575141a 0x15a2565c4670eae 0x116c0c68acb08b2 0x196434b8ac9064e) (w 0x13e427b86130ca2 0x1e3c2a5854f09de 0xe0c234846b0f0e 0x1bcc49086150bfa))) (q (q (w 0x20d436188570cd2 0x116c2968ab888b7 0x1cf423383ef0f32 0x119c55c4acb88da) (w 0xe0c3764acd8e7a 0x2b460d884fa959f 0x12cc2b288390b26 0x1aec55b86f31056)) (q (w 0xeec309864f0d4a 0x1bc43758327154e 0x157c107870095a7 0x126456ac37b070a) (w 0x1e0c07c8a8695af 0xfdc16682d50caa 0x2b2c3c583bf07ea 0x1d5c3c3878f0706)))) (q (q (q (w 0x1bcc45d846908d6 0x215c33486f111f6 0xc9c2598516950f 0x2b2e29685370f2a) (w 0x1e2c2c38ac50f26 0x1bac5438797158e 0x2a1e3c4878d0de2 0x14dc563c20f0abd)) (q (w 0x2b4c380879515b3 0xdec1bf837d070a 0x215c4418adb8932 0x2b3c3cb87870f1e) (w 0xefc1af4add8f32 0x17845438adc86bf 0xb7a543c7890f1a 0x145c1b383650966))) (q (q (w 0x1e5c29b8795064e 0x19a4562852d08b6 0x1e6437888570dd6 0x11ac24886130cb2) (w 0x107421487870f1e 0x196a56fc799084a 0x13432dc0190be2 0x20741b38ac9078a)) (q (w 0xc9c553851b08c6 0x19a437886eb11f6 0x196a570c38310ae 0xd9c56483c5008e) (w 0xe0c22f8463103a 0x2b8e083840c8cb7 0x6342b48ae5876a 0x196c19086510d2e))))) (q (q (q (q (w 0x152c2c684ef15c2 0x10a43ab87870f1e 0x10b438f8425083a 0x1bc447d86f31242) (w 0x20d436188570cd2 0x11fc1644ae18706 0x1dc0b14ae788fa 0xb2c2308369025e)) (q (w 0x41c571840f076a 0x10b438f838315d3 0x215c33486f111f6 0x1e545728aa695d7) (w 0x2b5424f4ae58a6e 0x2bb424b8ae895db 0x1e24575879715ca 0x1bc447d842d0e3e))) (q (q (w 0x2b9642b88830cd2 0xabc574c29d149d 0x13bc2a8820715d7 0x296c52f4aef8706) (w 0x21dc43a812f00ee 0x1e5c5658aed092e 0x2b942c3879315de 0x1bac33488830d86)) (q (w 0x1bc442b883511f6 0x10a43c487570f1e 0x10b438f8425083a 0x296e258856e892f) (w 0x24643c48adf092d 0x133c2a544978f32 0x1b0c28b8ac9103a 0x215c41a86eb0cd2)))) (q (q (q (w 0x125c54344cf8de2 0x17cc35f44978f1a 0xe0c20986ec94bf 0x1e12376c78d0f2e) (w 0x2afc22d4a8792f2 0x1e5c3cc878d0826 0xf8c558445b8f12 0x119c22d852d147e)) (q (w 0x2b7222dc7890dda 0xf844eb46ed8826 0x1e24376878c93af 0x21c43c946ed892e) (w 0xefc5604abf9596 0x1bc43758abf0f16 0x2b064eb8ab0957f 0x1bb42338413157e))) (q (q (w 0x1e243c6849708b6 0x125e4f8846488b7 0x125c1dd83c50c95 0x152c28e852f0386) (w 0x1e4c27784b3059e 0xd9c16580191462 0x1e443cb8383103a 0x1e643ab87870f1e)) (q (w 0x15448746ed864e 0x38450c816702b2 0x4dc1f6878b0e7a 0x118c1da83bf025e) (w 0x1bc447d8327154e 0xd9432c82de93e3 0x10a4248861306ce 0xfb40728a4e85bf))))))) (q (q (q (q (q (q (w 0xf7c4ef8464957f 0x1cf455f89df876a 0x14f416489f108da 0x1e442dc85c10b7e) (w 0x177436386ed064e 0x23ec37588570cd2 0x1e1437989210de2 0x16cc3ca84b50b6a)) (q (w 0x10b438f45b98bbe 0xefc097887715ae 0x23ec1938aa708c6 0x27c642b88830de2) (w 0xb7c53184b3092d 0x11a423583270922 0x2b541b24a6387de 0x277a55fc4090596))) (q (q (w 0x25fc1e549df853e 0xed4232812f13be 0x1bc447d8327157e 0x1cf423388570cd2) (w 0x11924bfc9f108da 0x1e2c48c83bf154a 0x1bb42dc897e93bf 0x215c33485dd0d8e)) (q (w 0x177c25a89210dd6 0x22ec37888fb13be 0x1e5419387990de6 0x16e62da87850b66) (w 0x25fe09781371451 0x11942b28a6b1071 0x145c16483e512fe 0x14b42e085bf0a7a)))) (q (q (q (w 0x1e142d987950f22 0x1bc437588fb0b6a 0xdf4569497f8826 0x17524efc49906fe) (w 0x28a61f189f1853e 0x57427683530ab5 0x15c44c082490b26 0xb2414f84130baa)) (q (w 0x119c236873d1452 0x16e4209897f13be 0x220c36386ed0a82 0x20ac47d86eb0cd2) (w 0x1bc442b85dd1242 0x12d43c283270de6 0x177c2d985b50f2a 0x1e1c3c7879108b6))) (q (q (w 0x116e3c487990f1a 0x2a2a2dcc48f06ba 0xe0c2a58ae109de 0xed420446ed8826) (w 0x634173856912ff 0x1544277858d0f26 0x1aec34b881b03ba 0x1e1c3c7864f0ca2)) (q (w 0x25fa4efc41305f6 0x207422f8a298596 0x104c1c189df0642 0x12dc51e49df884a) (w 0x1e443ca85b313be 0x1e6448c82bd06ba 0x2bbc32d49df8a5a 0x1a0c33489df064e))))) (q (q (q (q (w 0x1e1c3ab86f31242 0x107442b85b905f6 0x1b1c56789190dda 0x2b7a376c7990bba) (w 0x277e37687950b66 0x7142f883c5092d 0xb5c259851d0092 0x20741b382df0a62)) (q (w 0x10744ef8327099e 0x248434186690eae 0x195437886eb0de6 0x193c30f86130cb2) (w 0xbec3c3878f08d6 0x1e641c188570b72 0xaba30fc6ed08d2 0x153c10389df853e))) (q (q (w 0x17743638ab10a5a 0x119c1c185b9057e 0x16cc376846d0e7a 0x69c0c34a8b8f2a) (w 0x20cc26a85510aea 0x2b2429884ef0966 0x20ac34f8383099e 0x69e2ee86c70de6)) (q (w 0xfdc23280471575 0xd9c00c81a7077e 0x187c5458327103a 0x184c32886550cb2) (w 0xbec376846b08d2 0x19a433a86830b72 0x1e1c3c7838310ae 0xf2a0d3c7990eae)))) (q (q (q (w 0x103c20484cf819e 0x12dc30fc2e70b73 0xaf415f8a3d12be 0x1e4422d85b30a6e) (w 0xd7448c8413091e 0x21da376c7950f2e 0x140c2704a8b825e 0x118a552c2e70b0e)) (q (w 0x1c7c37683271516 0x1a0c0d3841d085a 0x220c56d879910ae 0x1e643c3878f10ae) (w 0x1182376c1a70f2e 0x21dc571812f076a 0x2aee2db85e09517 0xa7c55fc20f055d))) (q (q (w 0x5cc0b787010e7a 0x2b4e0c6856a9593 0x2b2c3ca832705bd 0x11ac3c3878f0a6e) (w 0x1e1216fc41d08d2 0x16cc2da879514c6 0x1bac16f8ac50bbe 0x1bc433486831242)) (q (w 0x1e1c3c788570de6 0x69c3cb86ed0f32 0x116a16fc9190826 0x2b2c25a8793154a) (w 0x298e247835d0a6e 0x1282562c29f14a1 0x2b1438f8ac915aa 0x298e42b888314c6)))))) (q (q (q (q (q (w 0x14b429b8abd0f29 0x138255ec7570f0e 0x2b2e2ef85b3096a 0x116c15f85031562) (w 0xb343c98655157a 0xfd416982d50596 0x298c3c583bf07ee 0x1bc433a86830dd6)) (q (w 0xd743c3878f10ae 0x11a42358467091e 0x1e5c376846d0e7a 0x13820d3c2df034e) (w 0xc2c2ad42df85ce 0xc542ae445b861e 0xcf41b246ed8abe 0x542f84a638682))) (q (q (w 0x2af61b483650096 0x2b462c98ad10b29 0x2b4256ac29b149d 0x32352c6130d4a) (w 0x83c1584ad18536 0x15441a28a3495af 0x145a51ac4ef0a96 0x1aea56dc345067a)) (q (w 0xc3c271464d8c9a 0xbcc2074add89d6 0x8e41144adf8b0e 0x2b8e1438ae1850a) (w 0x2b96189831910c5 0x2bb60848103121d 0xfd2577c93b0955 0x5440964af185a6)))) (q (q (q (w 0x12a20a8c2ad0256 0x16e2579caef0862 0x221a57ac2bf0616 0x187a57bc8bf086e) (w 0x12b230fc2bf0b0e 0x275445f4af995ea 0x2bee5728886917f 0xfec20b82d513c5)) (q (w 0x4cc0b280ed07ee 0x23ec230845f025e 0xefc37986f11176 0xbec3cc87570f1e) (w 0x1e545418a3c8267 0x17743bc85df0d8e 0x257c1bd8af509de 0x187c25687970f26))) (q (q (w 0x4cc3c5843715ee 0x22a423b847b0e7a 0xd743c888bf08ce 0x4ce3cc81a70f1a) (w 0x218c51e850312bd 0x1bba0d3c5b30a6e 0x99c56b46ef840e 0x5c40b787010e3e)) (q (w 0x22fe0868ade8ef3 0x127a541c10d081d 0x5cc380483b9076 0x59c3ac871f00fa) (w 0x21de3c5816510ee 0x59a56fca9309f9 0xcc0d04af780ee 0x16b257ec4e309c2))))) (q (q (q (q (w 0xb2257fc2570826 0xb7a580c43d0866 0x28ba16fc5830a0a 0xb22581c4e1061a) (w 0xac2223c44f088e 0xd3c40f444f84ce 0x14e42ad481f87c2 0x2c1613382ac8a73)) (q (w 0x2b7a583c2670b5d 0x152c2a78307035e 0x2c2601781a095bf 0x712273c40f09ce) (w 0x15a20e2c5ed0c3a 0x293a30ec6f31242 0x2b542e84b0b8af6 0x2c3e2d98a70961b))) (q (q (w 0x2c2c5864b118266 0x2c36233846d0e7a 0x2c4e2d981330f1a 0x135c3cb84ed10c5) (w 0x2af400d837b0706 0x2f4190865513c6 0x117c1fd841b082a 0xefc169835f08c2)) (q (w 0x19a43ab87870f1e 0x1a7c42b86830cea 0x2c2c4b8401b8de6 0x14dc2918a3d0692) (w 0x29cc2d7435f8b66 0x152c58bc4ed162b 0x2c2c0994b198a5a 0x142c15e8a3c9637)))) (q (q (q (w 0x2c6458d85a912be 0x16141af87970706 0x1b0c589801b0f16 0x2c443c9895f106a) (w 0x4cc1ae878d0b66 0xafc16188a68037 0x5942338a4086bf 0x1a0c1fd80ed0952)) (q (w 0x1e4c16988570cea 0x14ec58585cc9483 0x16cc3c888a71152 0x2c4c2828b149627) (w 0x2904099801b0b06 0x2ab2520c01b077e 0x29043c5858515f2 0x282a00dc01b0266))) (q (q (w 0x4e42f84a0b8b6a 0xb342328655008e 0x16e2520c019077e 0x1e2c56a85d50af2) (w 0x1cf450587851482 0x1e3c233846908da 0x290616587570f0e 0x2b3c1df82ff0cb5)) (q (w 0x14b42978a41154e 0xe0c40e854b06ce 0x13342c185010f2e 0xc9c09987570f0e) (w 0x20d436184ed0f1a 0x1e5442b86830cd2 0xf142f8465b8036 0x19543c284970386))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c23584691416 0x14b428e87570f0e 0x25fc553481d8a2e 0xb3c3c58585103a) (w 0x134c16582d305ae 0x1bac32d87930966 0x1bc4341869f1242 0x1e5419388570de6)) (q (w 0x13b4099878d0036 0x29062c18b148cb7 0x15c42b5821f0f05 0xefc3c585850b52) (w 0x14b45058785092e 0x29043c984b30a2e 0x1bc434189210dd6 0x1e5419388570de6))) (q (q (w 0x196c099878d0036 0x4cc32d8a40955b 0x1e142da82869483 0x15c42b5821304de) (w 0x4bc0da85850b52 0xefc231851d0f16 0x2a9c34189210dd6 0x12cc42b86f30de2)) (q (w 0x196c5568a410f26 0x6c3ca83270266 0x29062c285b88cb7 0x2ab616582d30f16) (w 0x1e4457cc8a90951 0x4cc282865b1627 0xd9416584e09633 0xefc5538467095e)))) (q (q (q (w 0x2c6442b86690b06 0x12d43ca83270cb6 0x2892257c1330036 0x139c45482cb106e) (w 0x19a4257878b05be 0xc9c25a879110ae 0x196c58c801b0f2a 0x14d216fc1330b06)) (q (w 0x15140ec8a370c9a 0x145c28e83050686 0x1a7c375836509a6 0x215c37986f10cd2) (w 0xb7c3c984b3155a 0x1e54193865b06be 0x4cc2c5878f0036 0xb7e1dd8a5c8037))) (q (q (w 0x1752257c5b30bc1 0x14b439e84e795aa 0x2b3c2a5846708da 0x20d43cb86c30706) (w 0x104c27685a10a02 0x1e5a326c1330036 0x196e1bd838310c6 0x2c4441bc4b515f9)) (q (w 0x193632681330b06 0x1dc076812f02c1 0x297629b8ab8944b 0x1e5a326c64d0f19) (w 0x2ab624e8acf1592 0x110429d871f147e 0x1e3420987911602 0x16cc2d088350d12))))) (q (q (q (q (w 0x2bc251fc1330036 0x20745564af1877e 0x12cc26982d7059e 0x13b451f8795064e) (w 0x1a0c41a86890f1a 0x1bac37989210d3e 0x1e2c220871f0de2 0x1e4c42b867515e2)) (q (w 0x6c09984130c9a 0x12640b78acc947f 0x16cc29d865b0942 0x2c0441a86890f1a) (w 0x1e2c220871f0f22 0x1e4c42b867515e2 0x6c09984130c9a 0x2ab43c6465b947e))) (q (q (w 0x110438f88350d12 0x215c33a8af10f16 0x6c209864d0f26 0xb3c40e4a3f8266) (w 0x2ab6259832705ae 0x13641bf80171039 0x28fc556836506d6 0x196c3ca83270966)) (q (w 0x1a0c34f89210dd6 0x215c37986f10cd2 0x19363c6864d0f26 0x19d41fb80f70f05) (w 0x113438f841310ae 0x196e21c878b077e 0x6e00d81330c9a 0x2bc2099c93b0a71)))) (q (q (q (w 0x2b0c2e845398dee 0x173a326c46708da 0x22c0b34a3f8a5a 0x1182566c12f155b) (w 0x19d434183f71546 0x2c662b885aa9623 0x5a258dc2ed09c1 0x1c04417808b0eb2)) (q (w 0x1d661f7817310ee 0x1e24220871f13ce 0x20be209878d0036 0x21de1df8b1110ad) (w 0x20be209882f0f16 0xb2c3c984b309a5 0x2c761b9889f1623 0xed45248b110811))) (q (q (w 0x2c7e08589309623 0x103a2bec57d0b59 0x17e2423c2ef108e 0x14dc1648b218af2) (w 0xb844af85230a76 0x2c8e2d98373113e 0x117a53ec47d14f9 0x2c5c58e831f1622)) (q (w 0x6c3c484af0f2a 0x1bcc34f88570d06 0x2c5e15f8b209623 0x2a2a58ec19b0f05) (w 0x1c7c42b868307de 0x20d4344849f0eb2 0x1e344178b1106f6 0x197a545c01b0f12)))))) (q (q (q (q (q (w 0x2bd42dc82c906da 0x204487436d8b66 0x29a41b94081810e 0x6c3c4865f825e) (w 0x13b416c84d294d3 0x15c406185a90bd2 0x30e25985690ade 0x15a42b7822f0aed)) (q (w 0x2c462bc82c8845f 0x1e5c1cb8a33073a 0x1e4c117851315be 0x1b64534837b0186) (w 0x1e5419288d10576 0x1e1c3c78791095e 0x162c00d87890eae 0x20d436184150836))) (q (q (w 0x1bcc490869f0cea 0x1184027831f10ee 0xefc42b868308be 0x144e2d98a7c8187) (w 0x1e3454580c30f15 0x107c54040c3905e 0x29a655482c89467 0x227c4238a9706ed)) (q (w 0x197c230484785da 0x22ec47d845f063e 0x6c3c486f30de2 0x197e2c2878b077e) (w 0x99c291898b0561 0x107c22f871f063e 0x177443b88fb0d8e 0x29f61df87970de2)))) (q (q (q (w 0x19ec22f831f10d1 0x4b2540c49f0d12 0x38c45a8267007a 0x1de40b9873d0e3e) (w 0x1e444be85df1502 0xe5c1ce82c90e02 0x197c1bd8a7d0746 0x25f42ef801b0f12)) (q (w 0x16143c583bf0f22 0xb6407d83fa8cbf 0xc9419688d10bd2 0x10542b7845f0442) (w 0x22ec49088fb0836 0x12cc37986f110ee 0x1e3c1df865f0f2a 0x160c3c987570f0e))) (q (q (w 0xc962c2878b0f06 0x30a32fc68f0a9d 0x30e3c6882f064a 0xfdc1fa801d05b9) (w 0x211c067840e85bb 0x21da192ca4905da 0x2ac2347c78b1232 0x1de62d982c90a76)) (q (w 0x20be15f82e10b71 0x16e41e380811235 0x1c7a423c2ed1492 0x104c216840f15da) (w 0x29f601581a090ef 0x1042540c4eb06ee 0x2b0c5284a8b876a 0x75428c4a9782e2))))) (q (q (q (q (w 0x6a40c385310a9a 0x15d42cb84d50ca2 0x13bc1c683890ae6 0x1e1c3c787971472) (w 0x1b8436184b30eae 0x1bac379869f106a 0x19620eac7930de2 0x2ba415646138c26)) (q (w 0x1c7c5748a508cb3 0x279c3acc75914a3 0x1202554c01b0f12 0x2aa43c64ac3857e) (w 0x2aa42168a509553 0x1a3c3c680c30f32 0x1602061c78d0186 0xd244cf468f8486))) (q (q (w 0x2aa627684e894a3 0xa5456fc86b0559 0x2c86199837495db 0xdca592c081121e) (w 0xe5c4ab4b278662 0x2b944eb82c892af 0x1df41bb49d78a6e 0x11423bec2ed113e)) (q (w 0x59a228c2bd0586 0x2cae1bc8b2980ca 0x2a5e5648a970e3d 0x1b6a197c33b065d) (w 0xbc41bc4b2d8ca2 0x164c18286a4965f 0x1a9634486e10942 0xdda598c50115f9)))) (q (q (q (w 0xdec3808b338116 0x20d434484a11306 0x2cd63cb801b0f12 0xa459bc9c313f9) (w 0xc941bb8061121e 0x2ce61768587113e 0x1e243c682ed1669 0x33c5244b358036)) (q (w 0x2cee1768587081e 0x174a59acb350f15 0x2cf629b85b315aa 0xbb42c384b51501) (w 0xf741f18a489503 0xe5c2a982c90baa 0x13845528ad51502 0x1e4459a8b3d096a))) (q (q (w 0x30c236873d08ce 0x1e2417685870f1a 0x27f2540c78b0036 0x24a2552c0d30196) (w 0x144a040cb250102 0x1e0a289c5850866 0xfb421a871f04ba 0x28e427785710b2e)) (q (w 0xf1c07085130f32 0xddc19882e10592 0x1e44040808b06ea 0x30c236873d08ce) (w 0x1b843c9801b0f12 0x260c38084a106f6 0x1e343cb88350d12 0x135400f84d28103))))))) (q (q (q (q (q (q (w 0x116428b881d0a8a 0x1e4c25981d5045e 0x250c37588570d06 0x1b6c379869f0de2) (w 0x1e3c3cb838d0ca2 0x1e3423584690f0e 0x2043ca41d58186 0x20d434484a103aa)) (q (w 0x73a040c78b0f1a 0x282c29185250666 0x17c20eac5b30a6e 0x134c35f83c5003e) (w 0x14d424b81c309aa 0x156c0ec878509da 0x14f428b851d1416 0x1e1c1b98781063e))) (q (q (w 0x12cc2a0846b0eae 0x4f406a41c38f2a 0x3842b8821313e6 0x22b42b4856f078e) (w 0xb2418f845906ea 0x156c296853d0a2e 0xb2c17084d309da 0x1a7c250837b0386)) (q (w 0x1a2434186eb1286 0x20d442b86f10de6 0x2040ea87950966 0x1e44540879312be) (w 0x1e34236873d0f16 0x6c3c480c308ce 0x1e6419988768103 0x2cf4423851306f2)))) (q (q (q (w 0x161c17683250b72 0x28d206ac4130f1a 0x2c8a192c4910852 0x20bc164836d0662) (w 0xc943cc85850a26 0x7543cb88350d86 0x144406a879312be 0x11a43c3878f0f22)) (q (w 0x119c3c6846d0e7a 0x104c00d87890186 0x13ac584840e81ab 0xc96209858705da) (w 0x15a422c8b1d1039 0xc1c2c285a90ae2 0x134c26c879909da 0x104c061878d0d42))) (q (q (w 0x1bac42b86830966 0x1bcc34f86f11286 0x16144bf436d8f26 0x13542778799045e) (w 0x192436d82db003e 0xb2c17f88d10ca2 0x1e1c3c7879706da 0x1e34061846908d6)) (q (w 0x12cc209801b0f16 0x1bcc34f86f11286 0x230c27342ff8f26 0x1e0a1b6c5850af2) (w 0xed41ee8a0d150e 0x41c207840b0bbe 0xdb43cc842d0e3e 0x70c1cb839d0592))))) (q (q (q (q (w 0x11b439e84670f22 0x70e3ca84b30826 0x16342b48459156d 0x194435486bd146e) (w 0x70c16584d3060e 0x250c34f82ff0a82 0x1bc437986830dd6 0xc943c984b310ae)) (q (w 0x20406a8795096a 0x1e243c3878f0f16 0x30c234846b0036 0x16cc58640818f1a) (w 0x138418c8a3081ab 0x192437b82dc8387 0x6c3c3878f11a2 0xa7c2e842ff877e))) (q (q (w 0x1e3432680c2860f 0x1b8c25043258b66 0x15c417f838d09ee 0x11ac06a8799064a) (w 0x2043c680c308d2 0xb7217fc797099a 0xbfa192c8d10c92 0x11b439e846714ba)) (q (w 0xbfe2d9878d0186 0x1c041b6c2cb1665 0x12844c183f506f6 0x20d442b86890cea) (w 0xbfc4af81d50f2e 0x1e34061801b0f12 0xc920eac081077e 0x1a2433a84a1071a)))) (q (q (q (w 0x1e3c3cb883510ae 0x68217fc01b0f0e 0x140427084e305e2 0x15c427343c78b06) (w 0xc043c085930a7a 0x20ac1fa83250596 0x1e3c344868b0cda 0xf763c484cd0f0e)) (q (w 0x92433d8a5302b5 0x17542b885810d4a 0x14f418f834d15aa 0x1e3c3c083730586) (w 0x1e642a084cd0f0e 0xc7c04583748493 0x56a1a6cacd08ca 0x24409e807301c2))) (q (q (w 0xdc08e40e1915a 0x35c071871f01ea 0x10c0ad81390be2 0xcdc032805b08ca) (w 0xb240708375063e 0x1954273853d0b82 0x15c41a68701071e 0x19b430888fb0d4a)) (q (w 0xb8c1fa86770cde 0xf7425082490596 0x1e3c3c885b50f0a 0x1cf423387570f0e) (w 0xf1c3cc854108da 0x11ac23484cd05fe 0xefc0ea84b50186 0x6c3c4878d0102)))))) (q (q (q (q (q (w 0xb0c29e8ab080b7 0x1a942b8830681af 0x1e0416583f50cda 0x1e1c3c7805b01ae) (w 0x1504236873d08ce 0x133417f83c70f32 0x12d4061846b08d2 0x1e3404083bf03aa)) (q (w 0x282202dc01b0f12 0xc042cb80e184ae 0x19b441583f5064a 0xdec25086890d16) (w 0x1e6426687870f1e 0xbfc02d8789078e 0x11a4235801b099a 0x1e34061846d0e7a))) (q (q (w 0x75425a8081077e 0x207419685f080b7 0x7416880bf0caa 0x250c1fb83f50ade) (w 0x1bc433a86830dd6 0x16c3c984b310ae 0x1e1c3c781d50f2a 0x30c234846b0eae)) (q (w 0x16e04083bf0f1a 0x14b42ea85a30559 0x1e5c41a86c30a96 0x140427680c308ce) (w 0x2b5406a84b515fa 0x30c236873d0b06 0x3543c640bf8f1a 0x250c11740d58186)))) (q (q (q (w 0x3543ca84b30de2 0x194436d80bf0f26 0x124420e89190836 0x2041f783bf00b6) (w 0x1e1c3c7846b08d2 0x8ba02dc0c30f1a 0xb941bb4081965a 0x3561df83f6817f)) (q (w 0x22b4071c78b1512 0x284c23240f59672 0xdd41bb831f05da 0x55a08ecacd0116) (w 0x1c7c06e829f027a 0x3d408e870102e6 0x119c42b86750d06 0x30c236873d0926))) (q (q (w 0x6c3c4878d00b6 0x243c19b8b2e81bb 0x16cc4568aad027e 0x1e2c54483f881eb) (w 0x4761bc82cb05da 0x474056c0ad13bd 0xe6407a800b066e 0x2b1438f40f58b66)) (q (w 0x3d43808173023b 0x37424988570cea 0x16c061846d0e7a 0x3d600d87890f1a) (w 0x1bdc2f0858701c5 0x1e3402d80c30926 0x30c236873d015a 0x2b606e80f50f1a))))) (q (q (q (q (w 0x174415685830d1d 0x2b448d829f0bc2 0x1cf423380dd01ea 0x2b63c680c308da) (w 0xefc1fb808b1511 0xfd206ec7590f16 0x124c06e40e3877e 0x1e243c6805b0186)) (q (w 0x37642b86750036 0x81c3cc84ef0aa1 0xa7c15682af04ce 0x37438081730e3e) (w 0x2b43c988350d86 0x11b439e805b092a 0x2b63cb878d0186 0x1cf40568ac90239))) (q (q (w 0x1e3402d80c308da 0xd7c31584aa80b7 0x1e4400d878900b6 0x30e4478274815b) (w 0x112406ec8a90955 0x47632d805a81eb 0x27aa0adc8a90ef1 0xefc18f80ad08ce)) (q (w 0x10dc186878b06e6 0x1e241af862b02b6 0x47402d87910036 0x1e441af88a2815b) (w 0x47602d801b0f12 0xaf40eac30d0f01 0xd7c31580ad023a 0x1e4400d878900b6)))) (q (q (q (w 0xc345728780815b 0x1614417411d857a 0x18ac05684ac8493 0x1e4400d878906be) (w 0x275c0ea401b80b6 0x169c32c405b857a 0x29cc15640ad8ab6 0x2b605682d18b82)) (q (w 0x179c3cb85e50f32 0xbfe2bd85ac85cb 0x177c52782e514e6 0x173a172c5e50f32) (w 0x218c29b85a115d2 0x2ba42bd85d0860f 0xd542e74325949e 0xc642d082c915d2))) (q (q (w 0x1e4a1a6c3e10f22 0x1e2c1afc9f5152a 0x171429e8b0114e6 0xc941a6855b0a5a) (w 0x1e4420983070f2a 0x179c3cb85e50f32 0x14f4588430785ca 0x141c57485d30ba2)) (q (w 0x15ec2d843c78f22 0x173a1eeca73149e 0xaaa1f6cae91616 0x2ba41f6855514e6) (w 0xb9418383dd87ba 0x179c3cb85e50f32 0x293c2bd85d485cb 0xb443c8881f15d2)))))))) (q (q (q (q (q (q (q (w 0x2c542ac8aea85a3 0x174a183c5df05a2 0xf8c1af443595d2 0xb2453987950f16) (w 0x14b429e85371602 0xc4c40f83c7086a 0x17943cc87910826 0xd7e17285e70f2e)) (q (w 0xd3c2e783e70591 0xc542a983c715d2 0x15ec2e743c78f22 0x16c42e382aa886b) (w 0xf1c1f6855714e6 0x1e24172830706be 0x179c3cb85e50f32 0x15ec2d542e58f1a))) (q (q (w 0xd7e5398a4f060f 0x1e4407ac0f50959 0x6c2f1879905ca 0xfb657485d4878f) (w 0x231c36044958b42 0x12d4517879315e2 0x1e242ef85b30f2a 0x16642f044978f16)) (q (w 0xd4424a84970b9a 0xc4c4d78439103e 0x12561bd87910826 0x1e5c2f187991626) (w 0x16ec25444e78036 0x178c3cc85df0b52 0x298436045078036 0x171453a4513864e)))) (q (q (q (w 0xefc2898795147a 0x16144be87930f16 0x12a423385e10b06 0x139c15e83150a0e) (w 0x1e641e3837b092a 0x1e243c887970bc6 0x3721e3c01b05ca 0x117a24ac7910632)) (q (w 0x1e0c07b83bf14ca 0x1e2c38f84ab08ce 0x14f419389ab13ee 0x1254431855b0f2a) (w 0x1e2425687910826 0x12561e3801b05ca 0x2a721f6c55307d9 0x1cf43c28327026e))) (q (q (w 0x275c14f82950f2a 0xefc1f684970ba2 0x104c1f184310f16 0x11cc1d2837b0f12) (w 0xfb61d487911276 0x12a224bc6690d69 0x125449d847307da 0x6c1728791078e)) (q (w 0xf1e2fe827485cb 0x156a192c0ad0649 0xd341f6c2c906aa 0xc941f0879100b6) (w 0x1e5c2f28799015a 0x19b4519405b8bce 0x126c3c18689077e 0x174414f873d08da))))) (q (q (q (q (w 0x2a5c3c5871f0af2 0x1c0458084470592 0xe5c1ce881f05a2 0x104c02d837b0746) (w 0x1e5c2f287990f22 0xbfc527405b8bce 0x2b61ee85df14e6 0x2b2168c0f70cf9)) (q (w 0x179c3cc879700b6 0x16e172801b0bca 0x11244d788a91141 0x1e341728791015b) (w 0x295c3cb432580b6 0xc943cc82e50bc6 0x22a402d878d0036 0x178c3cb839f023a))) (q (q (w 0x6c3c883250f32 0x6e02d878d05ca 0x2272192c21f11e1 0x1e3417287910036) (w 0xe544d7401b80b6 0xb9610f876280b7 0xab21a6c5a10ab5 0x90c2e743a38486)) (q (w 0x111e10382aa87bb 0x260a24ac3190a1d 0x165a24dc3930cbe 0x97e2ec84f904be) (w 0x17641c684f70aa1 0x13de09b846089cf 0x141e01780cf02fd 0x174289c13d1181)))) (q (q (q (w 0x164e21d840e8b1b 0xa1a2ccc1070e41 0xbc0c045a18392 0x10b42cc45a780c6) (w 0x166624787af1196 0xcda2ddc20b0405 0x212a1ccc3790732 0x26b4177840f07b2)) (q (w 0x144e09f85128b8b 0x279a143c1cd050d 0x11d416445c7885a 0x3446045cd88f2) (w 0x174a308c7a7001e 0x2b2c2e8464d88e6 0x197e1c287028cb7 0x19be01581fb0341))) (q (q (w 0x27b233ec20d03fd 0x24308468f88da 0x21604282028d43 0x1044086810b1181) (w 0x24c1bc46a58b0e 0x1b8e0d282048d7f 0x1bde07183bf11fd 0x4ce2218133135d)) (q (w 0xdda380c14102cd 0x19b449947578136 0x1d8e23385d08eb3 0x1de60a481471181) (w 0x14ac292834b0669 0x1a823c7c5df0f13 0xe8425546a18f4e 0x184614d86108f27)))))) (q (q (q (q (q (w 0xa6c3cac2630559 0xddc1a489b08f2f 0x161c465481d86ea 0xa6c156482f8b06) (w 0xc4618880b4908f 0x10b420f89770f5d 0x228614d86a090ef 0x43a451c4df0349)) (q (w 0x1a82203c031080e 0x34414048c38522 0x22432f48f1850a 0x1e7a32fc78310fe) (w 0xe4c1c187030116 0x246e03981549233 0x24a6344866d01a9 0x25fe3d683870e05))) (q (q (w 0x1662480c2cb1201 0x13b4209882f160e 0x179c24785510932 0x1b1c34483831307) (w 0xc9c23186810cf6 0x81c48083790f3e 0x11b424180ed0402 0x32c4ff88c09203)) (q (w 0x1b0c10389829363 0xa8c41a8689089e 0x1e6c39f89010f06 0x1de4289806500c6) (w 0x107c39081051182 0x59c065812f0b32 0x24a424c49018bce 0x24062f380ed1202)))) (q (q (q (w 0x22ec06a882f095d 0x1eac1df84610cfe 0x4bc076848f1202 0xa2413a482f82ce) (w 0x24a64c682529203 0x141e2048507081d 0x260e06680290305 0x68a4f5c62903e5)) (q (w 0x43444949f38136 0x26640a4885d1417 0x28363db816902ce 0x2172509c0cd0305) (w 0x6944a84a33821a 0xdda51ac6e300c6 0xdda492c62f124a 0x27cc0b4486790ce))) (q (q (w 0x18bc17686e2946f 0x59c51cc06500c6 0x28dc519810b1126 0x27ce4f981a310ba) (w 0x2b8a519c1d71279 0x5fc1024a37838e 0x19c3714a538302 0x295e1bb837505da)) (q (w 0x2caa4f9c48313e5 0x6842754a5d8122 0x299610f824e94c3 0x81c0f48901055d) (w 0x253c13a41e98bb6 0xab414483249203 0x59c0978483141a 0x7bc0f4895a864b))))) (q (q (q (q (w 0x224425787fb037e 0x94c318862d105a 0x2834097832504ae 0x43408588ab02ce) (w 0xd7442e863b0bb6 0x120c3c681970346 0x15843fe41e993e6 0x135c103881909da)) (q (w 0x176c416884103ea 0x1fea192c9f30f1a 0x18c4464495b837e 0x10441658371064a) (w 0x265c045899901a6 0x7a40b4816500ee 0x21740d1863b0bb6 0x27cc241878d032e))) (q (q (w 0x28362ed88f283d3 0xa24156825714c9 0xc94318863f141a 0x34c20882cb06e2) (w 0x265c045812f1332 0x3b40b4816500ee 0x18ec2ed819703d2 0x120c3c6885d0346)) (q (w 0x2a940b241e993e6 0x190c44943258216 0xbb452e8325132e 0x68e241885d0346) (w 0x68c4a681e90f45 0xf6420741a38906 0x1eda0f4c2ef135a 0x6f42f7432592b6)))) (q (q (q (w 0x217647782728c77 0x23be0f9894f04e1 0x17d62ed85f503e5 0x146a4a6c1cf0a55) (w 0x42c38e494f8d5e 0xbb4275495b8e52 0xb9e17382c8932f 0x24f24ccc2ed14c1)) (q (w 0x1c124f9c1990326 0x87c2b64a0d8412 0xc7c296852894eb 0x2a1e48b880a9503) (w 0x184e159861305b5 0x7ba08fc209023d 0x2c6c4004a958c52 0x27f254bc4c5098e))) (q (q (w 0x219e17686e510ce 0x2a7615c84bd1279 0x1044206802d1329 0xac01684ea932b) (w 0x2ac6276854c954b 0x2ade1c983871155 0x43a477c5db11dd 0x1fe2562c0050016)) (q (w 0x14042714ac9832e 0x27e61bd89f89597 0x5a256ac097123d 0x2b9604b8ae3805e) (w 0x2ba62568a431039 0x68c04583a10f26 0x2b6056889c95d7 0xb8c4544b098346))))))) (q (q (q (q (q (w 0x2c360488b289617 0x5a2588c13f02cd 0x1ac49e4b13958a 0x11dc29f406980d2) (w 0x1ae2da85cf0ba2 0x2c56292834b0a55 0x154258ec2d306d1 0x2b243d14b23870e)) (q (w 0x266e4cd801a9593 0xd9a592c14102c9 0x179c3654b298706 0x1b4e36986148d97) (w 0x17642368a2708c5 0x16d452a4a278bb6 0x240c081fe94ab 0x34004817f001a))) (q (q (w 0x3400488949657 0xa8444a4b2d8f76 0x41404a8168965f 0x2cbe59788c0966b) (w 0xd9a51dc2a51475 0x176c23186df8dbe 0x27b620e89ec9673 0x8040ff805d1509)) (q (w 0x230c1528a4e950b 0x2cf615088d49187 0x235a59fc327144d 0x9fa435cb3d10d6) (w 0x23c454248d78452 0x2cae0078b2a91e3 0xd9a478c8f10509 0xe145134b3d8cc2)))) (q (q (q (w 0x2540c44b41864e 0x2540c04b43811e 0x2d1e56e82f4968b 0x27b25a4c23f0501) (w 0x16024f6c5d9077e 0xafc1e5476f8ede 0x2d225a5c40f05ee 0xe4c3f14b49846e)) (q (w 0x51c4494b4d870a 0x1c7a5a7c7b70292 0x1a3a5a8c73d02de 0x270c5a5468f8bb2) (w 0x1d5421687189387 0x2d4e49d85609697 0x20c201cc03900d1 0x23c59748318726))) (q (q (w 0xa843504b55812a 0x2d5e1328b2d965a 0x2d663db846d0e81 0x3c35082a10f75) (w 0x2d5e1328b5716b7 0x125421b88a90cb5 0xec232dc7a70802 0x196c4e584ad0c3e)) (q (w 0xc8406c86928cb7 0x1e8c2168a2710b6 0x1b943cf83870cb6 0x1e943ce85db034a) (w 0x1eb407687af0eb6 0x81439f870302da 0xa9c106820b0486 0x18c032820104d2))))) (q (q (q (q (w 0x4bc2898b2f0086 0x5a40b3810b021a 0x2d5c435872104ae 0x10e15082a30f06) (w 0x1eac2a883271679 0x1ea425b878f09de 0x1e9c2ed85d9132a 0xdc03440d980ee)) (q (w 0x20ac05080a304be 0xda433586650c12 0x1a9420682cb0826 0x1eb41c380d90b0e) (w 0xabc103820d03f2 0x1e742ed822d047e 0x2d5c3d7875b0f4a 0x21fc047809b00ee))) (q (q (w 0x1cfc0b680d30176 0x220408581650b1a 0x1c0c4358721012a 0xa8c3c180430112) (w 0x14ec4d940438542 0xda418f82cb0a46 0x3662d985db06ce 0x9a22c6c5370ab9)) (q (w 0x10e5ab886b0086 0x8040ff80950349 0x21ac5ab89268cb7 0x14c40e088988cd7) (w 0x97c2d987bf0a5e 0x1b1c41585e109ce 0x1ef4346868b0b0e 0x8b4418885b0936)))) (q (q (q (w 0x81c10682690f82 0x95c2ed85d90cd6 0x28ec3af87b90f62 0x2d5c3e1842d0f36) (w 0x70643580430e46 0xea43de84ef0f81 0x12a425688a90c3e 0x8fc2ea425f8f76)) (q (w 0x22a4255826906a2 0x1eec12f84371356 0x11cc5a944e78f86 0x139a345c20d15e6) (w 0x17642cb85950ae2 0x2d5c3e1886b04ae 0x260412f46a58086 0x97e3e184e70486))) (q (q (w 0xe1c273c32706c9 0x138458d82cb0f66 0x17842d987bf096a 0x59a418c5db0b0e) (w 0xc9c1b34881930a 0x26c3d98387124f 0x13540c7888100ee 0x23d42ed87bf0966)) (w 0x34c06c49959042 0x1ecc085838702ca 0x1eec03b809b16aa 0x6cc79b1476))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302295687),(6,15302295691),(7,15302295699),(8,657604719695413264),(13,95663820357678),(18,109962371203209),(26,38219666114402621207731180877032571015),(28,136123913954110099019494177768791812939782),(32,9150422825756194070571),(33,968376186881695803),(41,129660024460957366941220875),(44,792727552393306248),(45,9187505493132019638479),(52,16616688715103144019930474951534026758),(53,9003092100538791592123),(64,7504788689187307978678088982134850),(66,792729752825897095),(86,136904500322511),(95,936862535436583047),(97,12802319643320634392602),(100,66498742345067553988214924),(106,1540282755513507862),(107,1126036262459506893),(108,454656292863131677520416598955632905109521),(109,16616688732438838669006218255830958086),(110,125359426765000),(112,1286201),(113,1540282755513507910),(117,121508719665298),(122,136904500322512),(139,673463561990712115465021431822),(142,1085486821168242889),(143,2454451367624186462040841685164049),(144,136353267253343),(153,75264524660127665212891353),(168,995414277253963912),(173,9150643531831796465864),(181,113811198787734),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,99515601338502),(198,194620672491619),(206,10847144912192706764806),(208,11678310534),(209,1835103),(210,15436406918),(211,8892389103803471331529),(220,2170465435547780508135207559380998),(224,64986625826300999699267601),(225,614092617278932528298211352774),(226,2028384577127457100133599765872650),(231,102266259726474),(232,128654538793098),(233,128655344099466),(234,8634053621978312048841),(244,9076766475296865173639),(266,927821796849270879),(275,12483723443),(276,12081062034),(277,12483715218),(279,13726043988679308509266),(292,1121515068901155017),(303,614086269495839662181867921466),(323,9224430485583491711115),(349,14794739153262386675778),(360,27808503850348464511860761),(365,12027664488512367419398),(366,6937391252185562137352696987500616),(367,30226208005707572233650182),(370,15975159623448720236566),(371,8523422700980582056135),(383,1121531561642492085),(387,1121531562716233909),(388,124523196739434889154707464),(392,7674741834561635860620),(398,9187577545777181294729),(402,8634085135073625366571),(407,262467771954377678683050688518),(422,9187582063123053093072),(431,1121531562716151854),(438,114363102011463),(460,70729872118832601561677962),(465,16443211957),(480,247614305056154502556540813318),(483,15975159623998677270554),(494,1126029661832683701),(502,72846340947973834312122568),(515,1112498519569260690),(538,1126036811879514293),(547,12617973809),(551,16711549081),(552,1117015867454570701),(557,132506990485703),(586,136355549880537),(587,2974031),(589,2596428236360868531539409442701329),(593,871548477747684347247044329497),(599,2015467),(602,1917155),(603,135804988711127),(604,130307833077937),(615,14228807831),(627,12322906978080524984390),(635,12765570287955020832797),(637,13282160193960348811304),(638,13282196222757367775272),(639,13282196226605859799080),(643,9076770979995400331402),(644,136355549880550),(645,131957033582792),(646,136355080093896),(647,136355549880520),(649,86322065752118),(650,20106865613482366968483541180318138385),(665,269902968788159846498022473772),(666,1639371844329504812),(668,38689426680334067081797694),(671,131957302051020),(699,1675405039931916340),(702,9187586552977241342133),(704,136355885252788),(710,132506923630768),(711,124524082331787358938792016),(713,9076811512392046551190),(716,1116975727226069046),(720,9224430485583491883162),(723,770207355904385170),(732,1108004270019084486),(733,96218408689806),(738,74357350589985035205591175),(739,316949223642192432153032392729),(742,1026944424931295389),(750,233105055793214),(756,14351864145614343323654),(757,8486466158039661658246),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,235226441149419614742667018254),(763,14832787602),(764,616568497505117774933978185928),(765,12654745688531666354198),(766,3547451),(767,129204361674891),(768,14794739135668052885538),(769,3350797),(770,3350799),(772,3547409),(773,3186967),(775,3318039),(776,103914386014262),(777,247614002861602096447494873094),(778,237503102304318),(779,3187043),(780,229255959691314),(781,3186983),(782,4722888954308798857278),(783,127008090284233),(786,166584602312766),(788,3547439),(789,1026944424327389391),(791,113813011087535),(794,3547447),(796,3383611),(797,1002751381274109157571668623366),(801,14429569159),(803,80273610948675),(804,3187015),(805,2028448957264014187361744988487686),(806,1126029664315941052),(807,14647165200672710262850),(808,14942313105852063088706),(809,80273610948709),(810,15052993570294320398402),(811,1035908187906162790),(812,12349456430),(813,126455649788074),(814,1080944184179867760),(815,644068078464188462),(816,3023183),(819,3481935),(820,3514703),(821,102266997964863),(822,3383639),(823,11879637135),(824,103670111835338168452448288),(826,3514711),(829,3383643),(830,132502896591014),(833,3514715),(835,702641815480746012),(837,8892375604000980656303),(839,29319698121941536576086042),(840,1116972981198831736),(842,1053922586415644778),(845,136352059785368),(846,2941243),(847,3449191),(848,1474614),(850,113647329046984498602508351),(851,114363102478407),(854,316946806196440112715184603178),(855,2973999),(856,3039595),(857,3481963),(863,932356186829086859),(864,100949254004975754436804687),(866,3088753),(867,3481969),(868,137454792966325),(869,13577312604388730871887),(871,3383667),(872,3039535),(873,38689094494810157191938090),(879,12802463769505168965646),(881,1035924132972314758),(882,1040449725315760270),(883,102266258841646),(884,125356406628498),(885,3416427),(886,132506990485680),(887,132506721296433),(888,228707009282110),(889,230906032537662),(890,113261375381550),(891,3468402265407464456218),(892,128654538793115),(895,38689795678269234120998960),(896,12550643854),(910,684627416971264024),(925,2596448045819238029366478682644505),(939,114363102445743),(940,12655042961844489355320),(942,842253403660337206),(944,12483723322),(945,137455329575005),(947,927821796849270862),(949,14362771542),(951,9224489064268377325748),(952,74962293182703809416765640),(953,125903880405126),(955,1163291),(956,102814740168758),(958,8634116676221453066444),(960,1053956675907190982),(964,9224430507025847632010),(967,9113750042583590322314),(969,123709823770769),(970,12617949337),(971,12147990681),(1036,8264925050529462878257),(1037,1639370194860736556),(1038,68916926156312123912347790),(1039,125359158403281),(1040,3383655),(1041,2548015),(1042,2941231),(1043,9150621011629736509529),(1044,9150666047626010296409),(1045,3449209),(1046,3481903),(1047,38384521373748724122875295494075711542),(1048,6774899281621285358474122395861009),(1049,13872496542763753201752),(1050,227057741840446),(1051,1108014166764740782),(1052,38690090862203211029659704),(1053,38689205319407381120532512),(1054,38689205319405182097276960),(1055,1697914241036337190),(1056,3481959),(1057,1914086473058533414),(1058,316949224343254281396377288766),(1059,12349513885),(1060,1026940026280878283),(1061,8412692695292820635790),(1062,137453718380605),(1063,199569951146046),(1064,1058448728514674830),(1065,91277699689437103546294314),(1066,1080949679992873053),(1067,235304079048766),(1068,10268819591),(1069,106389641527148872540037137),(1070,153522700935649406041897353242),(1071,91277847263391892245962766),(1072,1108003719860527254),(1073,132506923630800),(1074,1085497268139466959),(1075,74357461329000674490499214),(1076,1126032413766205642),(1077,12416393279),(1078,123709018415257),(1079,132506252411087),(1080,16779108567),(1081,14429667481),(1082,14429659278),(1083,1112442440247590937),(1084,84672663699510),(1085,13892968602),(1086,963850593868234838),(1087,78620316319790),(1088,1053944579131490446),(1089,3514721),(1090,125909182128248),(1091,132506252411081),(1092,2744623),(1093,3449143),(1094,2892123),(1095,2842939),(1096,3416379),(1097,1008886590141939808),(1098,837749804301860922),(1099,837755852756664378),(1100,2028448957264014187371642338213922),(1101,1026944424931369167),(1102,125359426830543),(1103,1040449725382910154),(1104,12684861494),(1105,135803042062470),(1106,125359426756761),(1107,8301953677456122576942),(1108,125359426871496),(1109,8264798949191549976654),(1110,113809252540462),(1111,1062978719843958971),(1112,15369683039),(1113,7822338331537795268742),(1114,13892788359),(1115,3383607),(1116,16779092188),(1117,3449175),(1118,16617114724944771795730637837180223498),(1119,127008090284167),(1120,80273610948662),(1121,851283145991241791),(1122,38689094494803559316766734),(1123,2810191),(1124,11437260581316103290902),(1125,1117015867252219958),(1126,117660429279318),(1127,13892796555),(1128,14315123807345938333762),(1129,123705326420022),(1130,12416393270),(1131,6936818043812565958802),(1132,2015419),(1133,16779092156),(1134,11745312907),(1135,10336018579),(1136,12550611091),(1137,137451504287898),(1138,1532088),(1139,12550750362),(1140,1058448728581857446),(1141,96217603424395),(1142,137455329837243),(1143,235226743528457478738983337998),(1144,9224218816400871252138),(1145,11584834534455804092442),(1146,3383631),(1147,2892111),(1148,1085492869623161041),(1149,3416411),(1150,2842967),(1151,1544786355409272858),(1152,11179006164834193850394),(1153,1085491220087185486),(1154,1013431426219900982),(1155,136355549806721),(1156,136354475286582),(1157,15033860192),(1158,13208413754460270542886),(1159,783706608773414958),(1160,1053965465020031072),(1161,1117019166458519654),(1162,9150670557827942875312),(1163,136905708314808),(1164,644076875631173686),(1165,66498447057536491931697290),(1166,135806129217688),(1167,1040445877024571527),(1168,3449203),(1169,3039547),(1170,8634008580482332213386),(1171,12322906978080524984334),(1172,13392615451480048320534),(1173,837755303000883335),(1174,1026944424528707788),(1175,35062464758535447755767830),(1176,10537320595),(1177,15200693644016407478328),(1178,1126029664985899051),(1179,1126002723596443802),(1180,1507389),(1181,1085492869623087313),(1182,2028404384168011861222355525255174),(1183,1507377),(1184,13872496542762679066649),(1185,3416435),(1186,91277847263391892178780174),(1187,10335936647),(1188,135797739929686),(1189,936862532081139847),(1190,75566534713553545852207242),(1191,1364650067902414890),(1192,8633913992245169733770),(1193,11437260581316170539030),(1194,1035924132972388494),(1195,1085492868750647503),(1196,1058448728581857422),(1197,5608490317826732245016),(1198,13208332681418425950255),(1199,1884387),(1200,13892763783),(1201,13892935830),(1202,1126029114626760843),(1203,1112518315744649355),(1204,1126029114626883693),(1205,1126029114626662539),(1206,111225898279992692725637137),(1207,1126032413766205610),(1208,1126034063436374236),(1209,203426093613106),(1210,96218408665131),(1211,136905774252086),(1212,1666385743700254775),(1213,1400971),(1214,136905775415523),(1215,1080943080842584118),(1216,136355885293748),(1217,98416425296010),(1218,8633913992245169840270),(1219,120956816359563),(1220,13355929156954310008879),(1221,13577871088677286715472),(1222,2974007),(1223,137453718962285),(1224,1085497268072218825),(1225,14429667475),(1226,68626141826810125717740437081323683857),(1227,9076838540038266020006),(1228,74357461319993475235954822),(1229,767575416430541658444316205106),(1230,74357424376962983069401222),(1231,1026942225639637192),(1232,114363102478511),(1233,123709555384531),(1234,74962293209726508034818248),(1235,1103507267595632840),(1236,128656552321179),(1237,1026944424662982860),(1238,9076766473647597731975),(1239,1121521666642092236),(1240,7674777865008324853814),(1242,1026942225236984008),(1243,963850593868234847),(1244,15369617503),(1245,1482928),(1246,10335953035),(1247,13825204278),(1248,113259898986520),(1249,609136020496085260904162279558),(1250,1108003719121911954),(1251,9076766440658155200647),(1252,16510541959),(1253,15101264077),(1254,1117016417008984216),(1255,14362984543),(1256,10403078286),(1257,1204366),(1258,15101296841),(1259,9224457533572890960076),(1260,119311374639250),(1261,128108205899977),(1262,963856087936098331),(1263,1441949),(1264,117657945497624),(1265,247613398214211335395356065798),(1266,123709823754385),(1267,38689205319407381657403424),(1268,4722789871817656352794),(1269,15975159617400802197518),(1270,36573585126071830889889818),(1271,1108012515953549478),(1272,134156258082973),(1273,17115838850114959986196219847254360074),(1274,1121530463204991160),(1275,1026944424662892697),(1276,132502963167313),(1277,1126034609567867050),(1278,1040449725517127830),(1279,114363102093451),(1280,8117522241875204046988),(1281,1126029114627186893),(1282,13892763793),(1283,871548476862227118711013711904),(1284,1507485),(1285,8265109701964690702432),(1286,6862837375892594237487),(1287,38689094494810157191938074),(1288,38689094494809606832078874),(1289,98416425255046),(1290,38689094494807957900247062),(1291,316949223531480426020239458329),(1292,1108004270019068039),(1293,114363102478471),(1294,466993),(1295,15975159621249294188566),(1296,74357424381469331744735432),(1297,616567892894588977933727752392),(1298,1812127759),(1300,1108004270018027591),(1301,130307229155533),(1302,13208413754460270772294),(1303,74357498236005668575887560),(1304,614092617278932528298211213510),(1305,16616688737389691836617105506075492358),(1306,70730646787495461475434630),(1307,9224214306202697482379),(1308,64987400544547990366412934),(1309,102266258841655),(1310,9224435015574619799756),(1311,137455329575021),(1312,1121515068901195974),(1313,15101239504),(1314,262474119589653374185372729350),(1315,100949475365906288218857546),(1316,9076838534540707905743),(1317,1228939),(1318,123708816728209),(1319,12081020974),(1320,1026942225639629000),(1321,788210208669253766),(1322,15839494331),(1323,64987437582162320977649798),(1324,499761),(1325,203424885522482),(1326,13893157003),(1327,13466573562360965169186),(1328,9076838540037124898950),(1329,12322848430735546228806),(1330,11437260581316170539046),(1331,28413151358217949630644246),(1332,619045284130452271168168231112),(1333,1540153),(1334,131954013225104),(1335,1126003273486467242),(1336,16779256039),(1337,136901614223406),(1338,1666395639304904759),(1339,16779256023),(1340,15680155844453767626766),(1341,1126034062026694813),(1342,11678310543),(1343,9224457533572756652236),(1344,1126029110868287563),(1345,1108004270018969735),(1346,792729753094414482),(1347,135255299653752),(1348,1163287),(1349,1108003719121911891),(1350,2028456387322359833842423351623686),(1351,247614305093061503154592694290),(1352,203426093613138),(1353,13318999627365622546498),(1354,15975159617400802197542),(1355,1108011416844623974),(1356,10067517575),(1357,16617114724944771758837132096971137030),(1358,245127845437653925773738852358),(1359,9224471047120954818764),(1360,131953744789648),(1361,221207),(1362,1108012517093924999),(1363,38689574254288855445921854),(1364,1108012515215065193),(1365,1108004270018576467),(1366,13892796561),(1367,1126034612856520885),(1368,13577853047339735679024),(1369,9076766473643772469383),(1370,9224435015574619922637),(1371,67705232991777178549624849),(1372,137454792966301),(1373,16510705851),(1374,67963555842068352477073370509482319890),(1375,16174776465),(1376,1126036262123962585),(1377,1008927826257715356),(1378,117657945956491),(1379,132506990542993),(1380,1035951066040360999),(1381,9187586566722344992934),(1382,13892722715),(1383,316946805790553202896428195902),(1384,125357010428043),(1385,13652184952591946137650),(1386,127007553347719),(1387,16174743697),(1388,132506923434129),(1389,1630361895557636173),(1390,1108012517094400166),(1391,12617998489),(1392,9224214308402794545298),(1393,11208343687),(1394,13892903047),(1395,125359158263965),(1396,8412728729037709107342),(1397,125358218289247),(1398,1532057),(1399,1085492869623152852),(1400,12618036868861905264719),(1401,1085492869623152855),(1402,1108004270019059913),(1403,1261583),(1404,125359426830536),(1405,132506923573449),(1406,1108013067185963182),(1407,1121531563520761913),(1408,1121521666105204940),(1409,74357498236005668777279694),(1410,16711647385),(1411,1121531562716496025),(1412,136904500174943),(1413,8523422706478744199367),(1414,13893197963),(1415,16712032487),(1416,10537255051),(1417,117657945882763),(1418,1126029114627170474),(1419,75264709150085300933558485),(1420,1121531562716233845),(1421,9076843046387410723023),(1422,100949106390486919353589774),(1423,14429692051),(1424,1058460275534053515),(1425,111225898279992691517685777),(1426,12550643862),(1427,1058460275534569670),(1428,100949475338883040650280974),(1429,125356406603951),(1430,102266662174783),(1431,837749804301860927),(1432,9187586566722344992942),(1433,114363102445713),(1434,11745304711),(1435,8523373161384344993938),(1436,27808245686013321267068942),(1437,1040450275608486035),(1439,264948487810031904386753732634),(1440,264948487773066341602665119761),(1441,99517547561103),(1442,788223952833077386),(1443,609136323133382044985236701318),(1444,1126002723596443818),(1445,9150287705671201398812),(1446,1080977166776803345),(1447,1008891537675518010),(1448,6420169582762187407393),(1449,8892375604000980631728),(1450,837765747757408319),(1451,136901681422399),(1452,1008908581582118970),(1453,102266662182975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514618,get4 s2514618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cbc4d9c06312a9 0x5a40b3810b021a 0x289c06c8994944f 0x1f0441887bd12be) (w 0x1eec3cd8a3b0d16 0x125430f40d991ea 0xabc10685090a1e 0x97c06c8269047e)) (q (w 0x1e6c51d8b5710d6 0x12544ed40d98086 0xabc10688318a1e 0x1b824cac269047e) (w 0x7043db86a501b2 0x28f40e946a58086 0x23c103852d0cb6 0x177c51385510a96))) (q (q (w 0x2bd436187c112be 0x1a2c44e88a90c3e 0x12b41bd825f01b2 0x1a9420984a91396) (w 0x17640e087b7132a 0x28ec3dd886b16ae 0x165a0e0c0430f36 0x11ec37084a90826)) (q (w 0x95c2ec825f01b2 0x5b43a08b570f86 0x1c8c0e081730f6e 0x57206cc04310d6) (w 0x70623c84ab06a6 0x43444a80630401 0x2240b481670216 0x28ec06c87050416)))) (q (q (q (w 0x264a021c0430f36 0xe0c59f40d9828e 0x1a2e53c868084bf 0x1a963a68b410fed) (w 0x2d124c9c2650011 0x6024edc1c701b2 0x3644ed8169021a 0x1e220e3c043038e)) (q (w 0x161413447898b6e 0x71c2da8b490bc2 0x29ca0e3c04310d6 0x276e13286a1054a) (w 0xa944604a79838e 0xa943d14b3d921e 0x2d0438b4b3f8f1a 0x2d163f28755102a))) (q (q (w 0x5240b3805f0509 0x173c121876e96af 0x1dbe0e882110a6e 0x20c3b78b4904d1) (w 0x2d5c59e810d02d2 0x21ac14a85b5055e 0x10c06c8a79038e 0x1dbe11b827e838f)) (q (w 0x24dc13f85b703a1 0x176c5334a79846e 0x1e84152878a94cf 0x299a5aec3bf167b) (w 0x1e642118b5d0ec6 0x299a5aecb3d0e3e 0x1ebc2118763077e 0x9f45ae82a50e42))))) (q (q (q (q (w 0x2d7609780ed167a 0x2d745afc5b50501 0x8dc121826514f2 0x29e60e3886b158a) (w 0x260e0b389830505 0x1a825aeca79149d 0x29e653c8b5d054a 0x2d7613f80cd11ad)) (q (w 0x1ea2338c67101a9 0x23d41844b618966 0xe0401d84f506d2 0x1a2c231403b8bb6) (w 0x23fc1fa43098bb6 0xc2419483210782 0x1ebc3b184230076 0xb4c00489930486))) (q (q (w 0x1e9c43587210bb6 0xee00987a50eb6 0x13ec0ce861b0d45 0x20ac0f885970356) (w 0xb34342867f0c52 0x6d437b854108c2 0x2d2421182110ec6 0x264c13487af0486)) (q (w 0x176c2ec803b077e 0x1c840e38b3d04ae 0x4bc3d3878310d6 0x1c0c10387790026) (w 0x1dc041879f0b6a 0x29e4157816912c2 0xd4c03a403b8ef2 0xea05cc0b30172)))) (q (q (q (w 0xa5453c403b852a 0xee01d819d82ca 0x1e620f8c3bf0d1d 0xefc53384231326) (w 0x21ac38f80f70f22 0x243c09781c7167a 0xec0a382a50292 0x29cc12189808613)) (q (w 0x16d414a85d10952 0xc24233846d167e 0xec15281410e7a 0x2d5c4c1403b833a) (w 0xc2614888c2833b 0xab2190c16d0e05 0x7f201dc03b0612 0xab2184c2af04f6))) (q (q (w 0x9ec15743818522 0x178413e820489eb 0x186e1aa853e89f7 0x2d242e885cf0392) (w 0x834004867f8486 0xbc14a8309055a 0x59c59a81690e5e 0xa02184c5b5012a)) (q (w 0xc2401d468b852e 0x1a3e0a481668613 0x9fa351c86b11c9 0x7e40078291044a) (w 0xabc11f800e844b 0x1cbc0a382250562 0x1a8c01d808f0e3a 0x51c0b342258612)))))) (q (q (q (q (q (w 0x1a8c347871c8def 0x89437b82250612 0x55c1ab8072844b 0x7e4142430982a6) (w 0x43c0b2468f855e 0x1a8e04a88e5038e 0x44401d814102ce 0x1a8c01d471f844a)) (q (w 0x1a8e0b382250222 0x2540b4802f10a1 0x1e244568a528e7b 0x7940e4873d030a) (w 0x1d8e04a82048e7b 0x1e2640a846d13d9 0x264c3c4806b0ff5 0x4442f082ad123a))) (q (q (w 0x8940b687ef1006 0x80c105820d0e26 0xbc3b1827d04f6 0x1a5404a8169021a) (w 0x1c7c01d873d0ea2 0x1cf63518149025e 0x1ab23c4c16f1681 0x1ab62ec8327070e)) (q (w 0x1f623ccc4b509c9 0x176424d86ad00d6 0x83410385110bb6 0x13942c448ad8076) (w 0x22b2461c995096a 0x10b45a248ad947e 0x89408888c291cb 0x1ff2461c2ad0076)))) (q (q (q (w 0x1e263a987e30f12 0x8940b988e51159 0x22b601d820b0a22 0x1f642e7852d0d59) (w 0x81c1128789115a 0x97a356c03b041a 0x1c34384871502de 0x9f446186ad0dfa)) (q (w 0x24943b184fb036a 0x8940b48031005e 0x1a8c0a4812f0e3e 0x82c04a873d0a22) (w 0x90c4c981c7041a 0xec0048291055a 0x1a944d087dc84bf 0x1c3c16282c10766))) (q (q (w 0x81413d806a84fb 0x5b413e8169005e 0xb143a6870f066e 0x82c106825f0996) (w 0x524097871f044a 0x25439e85110d46 0x13d4542406b8076 0x1ae01d86a300d6)) (q (w 0x17842e8891d0559 0x2ce423385b5052a 0x26c3b38327070e 0x4432e8a5300ee) (w 0x44401d820b041a 0x1ac39e812f044a 0x2caa112c6a30292 0x1dcc157825f8522))))) (q (q (q (q (w 0x1a8c03582250292 0x131c517406b8076 0x1aa112c4c50582 0x7e4157427d8dee) (w 0x13d614a868e8767 0xec035827d028e 0x1ae06681648077 0x174201dc5b50075)) (q (w 0x90c066c5cf0c36 0x16d433f82ac84fb 0x67c10144fb8522 0xe9c1d582c88c37) (w 0xa401782028cff 0xd3c45484808d1f 0x127a351c3e715ce 0x17c0e946a58706))) (q (q (w 0x13bc2a646ad8406 0x1c7e14a82aa8def 0x1cf629b8aaf12e1 0x1a8e2e786a30ba5) (w 0xc9c42b866906cd 0x14dc2e747638916 0x22b619384628f13 0x7d2461c1bf0a31)) (q (w 0x108c39d48e59112 0x12cc42185dc8e77 0x23fe43581289087 0x243e3e184230e45) (w 0x2d5448ec29d001d 0x161c0218a27055a 0x1c824b8c7a70f42 0x25c44c1c7af0846)))) (q (q (q (w 0xa8c150878304d6 0xab4450814a92e3 0x2b140658a531326 0x1e9c2c2816902ce) (w 0x3b41df83fa932b 0x1dc1b486651176 0xdec15082a310fe 0xefc27b49ed8bb6)) (q (w 0x27b40b2813d0e7e 0xb4c1b4866311f6 0x265403b8b5510fe 0x12b4254837b08ce) (w 0x1ea439088770f46 0x1e0c4b8858312ee 0xa8c2ed826b0826 0x99435046638542))) (q (q (w 0x12b418a85af10ef 0xf9c43b85ac92e3 0x272c25489710592 0x91c35048778f4e) (w 0x1e8402185ad055a 0x104c43b87a3083e 0x143a4b8c2a104d6 0xa743504995862a)) (q (w 0x10c517c2ad13db 0x1c844b889830f42 0x10e33182a104d6 0x198e20e84230e55) (w 0x198c39b841f0ffd 0x1f9c21687288cc7 0xafc16183b092e3 0x198c4b887f294cf))))))) (q (q (q (q (q (q (w 0x10241878a208cc7 0x1fec20f87328813 0x29e602f81fe92e3 0xb0c239853f0ba9) (w 0x166418e803c950b 0x91412388ff025a 0x21ac20987a30d42 0xab4158820b166a)) (q (w 0x21ac15082a30f06 0xc5c01e412d8086 0x12a415881510416 0x1e0c4358b35095a) (w 0xa841518413025a 0x24c52b40438086 0x4b653c82028127 0x91615e89f7110d))) (q (q (w 0x264c006800f0d29 0x153a18ec2651006 0x2b3c3618467131e 0x1e7a2ccc383106a) (w 0x1ea247fc7ad0706 0x19fc108498f89de 0xa6c0ae4a579276 0x29e63d3800900e6)) (q (w 0x12da4bec4c512f9 0x34c2fb44b7898a 0x2c6e2c38b1a955f 0x1ba2451c0331145) (w 0x122406a46e9801e 0x1cf62d9873c81ab 0x1b02596cb5b1659 0xc4c57a46c18916)))) (q (q (q (w 0x2bc62458af095eb 0x2a7208ec3130239 0x1794251431382fa 0x1a962f386a48947) (w 0x275a54ec2c7162d 0x122c29c49d78b66 0x24e00280928a73 0x211240ec3e11039)) (q (w 0x179c56748458bc6 0x2c5e2c18afc959f 0x27ca24dc5e70935 0x44c08b49f382ee) (w 0x163e2f1858e822f 0x29222ccc4870b31 0x161c4cb4a498b0e 0x38e24480e2932f))) (q (q (w 0x2ca2124c43d0491 0x121c352443d890e 0x207640f881c8d4b 0x266251bc00b146d) (w 0x121c56749998b0e 0x2a9e2458aa6959f 0xd7a0d3c2bd034d 0x26c492435f841a)) (q (w 0x289e2c38a269653 0x2aca2ccc5e70b31 0x22ec0714ab38052 0x2ce62ed83690cca) (w 0x2cfe157823f1655 0x1e0c1068b418562 0x2d1615087a70546 0x153a59fc7a7167d))))) (q (q (q (q (w 0x2cfc10382a7147e 0x176412b85950ae2 0x2d143d685df0d86 0xa8c02187830dc2) (w 0x247415645958542 0x2d543d38595123b 0x165615082a30f06 0x25dc3d482d31671)) (q (w 0x10c2ca87af0b06 0xa84151887f00ee 0x7ec55485508b2b 0x21da51fc5d9040e) (w 0x71c48e48778872 0x28fc5a0491d8f4e 0xb4c3d48b450f5a 0x24743d08b390596))) (q (q (w 0x1dc36187a70086 0x1e0c1358b5510fe 0xab248ec2a10546 0x1c8439f886b0c22) (w 0x1764250817302e2 0x1c0c04a80430bb6 0xa8415187830112 0x9ac2ca891c8c23)) (q (w 0xf761ee82ac8b2b 0x153c596852d053a 0x177c36185d9040e 0xbc087491d84d6) (w 0x28fe158820310d6 0x28fc106891d0f59 0xa841518783144e 0x9ac0b481670196)))) (q (q (q (w 0x71c51f491d8b2a 0x32c1068a278562 0x289a51fc16902ce 0x289e0b481670196) (w 0x13a2554c29d0559 0x71c087819f0062 0x9943d784ef0f52 0x2cb42768aa910d6)) (q (w 0x1eb451382070aa2 0x59c065891d147e 0xa8c3c185d902d2 0x165413586c30542) (w 0x24764358aa88b2b 0x2ce61358a3f965a 0x9ac59fc29d1659 0x119c4178168968b))) (q (q (w 0x1ebc27787a90baa 0x71c12182650f42 0x1b1c2a88b45055a 0x216c24d868d0a5a) (w 0x2cb459c872102e6 0x82c10687030f5a 0x10c2ed85d9040e 0xa8413582a30f06)) (q (w 0x19ae33582b08937 0x7c224dc26b0936 0x5cc450873f026e 0x21ac0e387210f42) (w 0x1c0c02182b1055e 0x126c15187830112 0x24f20f8c2a10f46 0xdc0d9804503c6)))))) (q (q (q (q (q (w 0x8b40b980a30142 0x2cb4390854f0aa2 0x81c1068b390f5a 0x1a3430486c703e2) (w 0xd9c05d87030d26 0x21fc5aa80890c22 0x17643d1849b00ee 0xa8c3c1826b0bb6)) (q (w 0xa843d2875b0f3a 0x14a2022c59511ea 0xa8c3c181f90b66 0x176c1b3831f0542) (w 0x6ce296859511ea 0xa6c06f813d0611 0xdc01c40df8016 0x1b3430480a30142))) (q (q (w 0xc9c3d581b30a9e 0x1e742ed85d906ce 0x165447a87a50eb6 0x8b410687ad040e) (w 0x1cfc0b689d30176 0x82c3818b2d01be 0xa84151878304d6 0x21da01bc9d300ee)) (q (w 0x1e8201cc7a112ee 0x10c289810d01aa 0x5a407681670542 0x6ce562814a8147) (w 0x5a40b382ad038e 0x1e0c1358b550146 0xdc14e82a10546 0x2cb42ca866d0e42)))) (q (q (q (w 0x6ca01bc2a104d6 0xe415683ef0536 0x5a41508b2d04ca 0xe613589d302ce) (w 0x52c072847514f1 0x273416583770c56 0xfbc1fc810f158a 0x82c3d380430bb6)) (q (w 0xa841518783165a 0x5a407689d302ce 0x2cba01cc03904d6 0xe43d0810d1472) (w 0x21fc0b4816713a6 0xa8c3c180370f3e 0x1142ca866d0542 0x9ac596891d04d6))) (q (q (w 0xe61db89e2806f 0x1d6c02180ed07ee 0xb54166866d0f4a 0xda41b38b550176) (w 0x165447a85db00ee 0x71c3d08a2710fe 0x1e0c13580370562 0x13da021c2a10546)) (q (w 0x1cfc4f1803908de 0x2ec0218165027a 0xda41b382cd05aa 0x1dc43f8b550f42) (w 0xdc1588a27038e 0x1d6c15187830bb6 0x23d4150826b0f4a 0x135201bc5950cf6))))) (q (q (q (q (w 0x1449540398966 0x11629788988087 0x1e8c256881d0955 0x83438187ad0726) (w 0xdec3d382030416 0x82c106897e8147 0x28c3cf820301cb 0xdc15082a30f06)) (q (w 0xdc0728a268147 0x78e15082a30f06 0xcc0b489b102cd 0x28c0f1879f06ee) (w 0x28e01b837b0542 0x28c43f80e51681 0xa8c3c187a7006e 0x2cac52740378542))) (q (q (w 0x135a051c561098e 0x132451e41e385a6 0x15720f8c4c5058a 0x2d04150c4c70992) (w 0x138c56e850e8547 0x13bc3ac83f88613 0xede2ed85d905a6 0x5a224dc08f1621)) (q (w 0xec425345298112 0x165615f82c307b6 0x14942918067039d 0x184612b89388c13) (w 0x16aa33dc2a70b9d 0xe1c3ec4247848e 0x2644a546cd8e1a 0x1a2433680d48eb3)))) (q (q (q (w 0x340078a52903b 0x3c32b482f8012 0x1a4242dc009001a 0x202c004800d001e) (w 0x21de5a384ea90d7 0x17ae00283330bd5 0x1d244cc3270a39 0xefc2b4491d86b2)) (q (w 0x24ae23c89aa8ad3 0x24006800f0309 0x3c0bf494b898a 0x396072879e92ef) (w 0x28b24bfc9830f41 0x11742b749838966 0x289e2da85ce9363 0x9f251cc5b70a49))) (q (q (w 0xc344cf427d8bbe 0x3524cfc40d0822 0x2d245374a798846 0x27d4132894a95bb) (w 0x16d414b828293eb 0x215c334836a965f 0xdc01d87229673 0x2d1e21c84ac968b)) (q (w 0x68a5aac9cb0591 0x10dc44e4b5b895a 0x68c39789e11152 0x59c4e985a693c3) (w 0x169e100820302d2 0x256a4f0c9e11381 0x1c724adc3ef021a 0x24397800d001e)))))))) (q (q (q (q (q (q (q (w 0x2434a4b638e5e 0x2d96401800f001a 0x2d9e00780090301 0x3c00680090ecd) (w 0x65c3cf4b698fba 0x1b9c00d4b6b8fbe 0x6fc4a7885e8dcf 0x1ac42b5494f806e)) (q (w 0x25ba358c4b31186 0x87c358496f8b66 0x15ac36881ee8d63 0x15ac2768b188da3) (w 0x65c420892109aa 0x195c31f863d0966 0x7940df8b3104e2 0x293a58cc21f006e))) (q (q (w 0x25bc5b28b190cfa 0x60414a87610512 0x34004817f1296 0xa742c58a87001e) (w 0xab414e86a1055a 0x9541f9856e9633 0x2104445892109b2 0x65c138863f0c7a)) (q (w 0x12cc33e8a4f037e 0x60432b896f16ca 0xdc4a5828902fe 0xa7414a8761043e) (w 0xebc45a845296db 0x16c42ad820f094a 0x131c26482a11172 0xb0426582c5058e)))) (q (q (q (w 0x2c642c285df0012 0xeba5b7c2ad053a 0x156c10784a514ba 0xa8445c82f90b62) (w 0x132c16284c70992 0x177c5b6800d0582 0x1a842c2876b0b06 0x2dbc156829d1632)) (q (w 0x156c252848085f3 0x131c26488b90b62 0x3c26582c5058e 0xa7c58c85df05f2) (w 0x1f6217cc2ad053a 0xa943cd43af864e 0x65c4944b19806e 0x29cc4ed87611186))) (q (q (w 0x3dc33e84b316be 0x5fc32b818116da 0x2d943508b630ed6 0x34374800f0012) (w 0x95c264852d0a6e 0x161417c826704ca 0x19ec2ae467d8b06 0x177c2cf859b0cfa)) (q (w 0x2634127459b85f2 0x87c2cfc1971186 0xa5459687610146 0x1554350852d04ae) (w 0x140432b84b30aa6 0x1324006800f0012 0xbe4132853716ca 0x19f62aa82ae8147))))) (q (q (q (q (w 0xd7c0ff40a38146 0x6040bf859b149e 0x1324007800d0012 0xd7e05182f904ca) (w 0x87c15284b30b3d 0x24a614a8b5e8b3f 0x2bf432b859f0ec2 0x604051835f03ca)) (q (w 0x1ba4007800916ca 0x14dc350894b001a 0x99412b84c90a5a 0x2a4a051c59b05f2) (w 0x6bc27f833f07a6 0x14742b7856b0602 0x167c0f784d509b2 0x210441684b3037e))) (q (q (w 0x18b44a186310d66 0xa940cb821f049e 0xd7c4b7831c86bf 0x195c494876109ff) (w 0x60c0c086530c8e 0x1a8412b858b0a82 0x263617c82651296 0x150413581cf09fd)) (q (w 0x252c35082570b16 0x13fe0f282f904ca 0x1eec4edc295144d 0x12ec3e6880109fe) (w 0x9944c680090996 0x163227fc0a305f2 0xd7c18e85b30cf6 0x1f3440089db0ec2)))) (q (q (q (w 0x3426584bb098e 0x95c2c5854109fe 0xbe413286a10146 0x19ee1af8b6489ff) (w 0x162c2a082a70b1a 0x1f3425d86a104ae 0x276c3b084c71002 0x28c27f800f0996)) (q (w 0x19ea4c6c2f904ca 0x1d844c685cf0b66 0x12ec3e6880113b6 0x150427f800f0996) (w 0x1a8405182570b16 0x79459882f904ca 0xbe4132894b0b36 0x12ee1508b2a8147))) (q (q (w 0x9940518a4f041a 0x26d450c40a385f2 0x1e6c0df87aa85f3 0x5c4236849e89ff) (w 0x179442b86871106 0x1cc008869102ba 0xfac0d180371126 0x3400780090586)) (q (w 0x26042c084a90ec2 0x83c1bd84cb0486 0x28c2ae855b0baa 0x179441d43eb8b6a) (w 0x1ebc1af88108b37 0x1f5440a880915fa 0x95c25a85410f86 0x230c484884e8cf7)))))) (q (q (q (q (q (w 0x1f3625981a30b3e 0x1c8c2e3c5e50b8d 0x279a4c6c1a30f6e 0x68c3fc88271226) (w 0x1fec2e38732904f 0x68c4c688270f9a 0x1f3432b45c79632 0x3c0048b650ec2)) (q (w 0x2c642e38263001a 0x19ec12b84b515fa 0x224a2e3c1a30dce 0x24413c68708da) (w 0x1d3a4c6c00d001e 0x2d6423687510f9a 0x167c3fc49b59632 0x2d644da87fb0f46))) (q (q (w 0x1b9c12b84b515fa 0x2444949b58346 0x1cac131800d001e 0x2866386874902da) (w 0x2434381710021 0x1bea539c00d001e 0x1d02549c17102de 0x2a4c3a8874f0f9a)) (q (w 0x29cc1318afd1632 0x12d44da85c71432 0x171e0d186e704ae 0x5740ab805700e5) (w 0x230c2f2884e82af 0x138c32b84b31126 0x2d943b0817f006e 0x904006800f0012)))) (q (q (q (w 0x1b9c33d85c702ae 0x83425c84ab0346 0x14b426484b5041e 0x1fec3e687f882ff) (w 0xdc53245c78f6e 0x213e0e982008f9b 0x249e3d589270f3d 0xfac29e817f055d)) (q (w 0x16d42d985df0146 0xfae2e0855c82ff 0x3400849b5854e 0x10b42f284989433) (w 0x93c445866494cb 0x87c03c819706ce 0x26e43878801064e 0xe7c1d489031152))) (q (q (w 0x200442d466586f6 0x20b40f7819710b7 0x68c48585e50bba 0x21ac59681bf0cca) (w 0x1a845b28761149e 0x1f32332c5b50b66 0x1c8c3908731032e 0x215c31a888314ca)) (q (w 0x2c6433d85e50c2a 0x95c24781a30dce 0x7bc41187cc8cf7 0x1fec3fc81bf032e) (w 0x208e58c87a30f6e 0x98c33d88f90f1a 0xdec57e86650316 0x156c103820f041a))))) (q (q (q (q (w 0x5fc23385bf0aba 0x177c0518257136a 0x5fe2d984b50b6a 0xdc2e386ef1045) (w 0xfac155455d8f6e 0x164426a43eb82fe 0x188c416869f0bba 0x12cc0cb855d03de)) (q (w 0x1ffc3d181a30ff2 0x1edc3fd81bf006e 0x1b9c25a81e515fa 0x21945b4455d8346) (w 0x122c156829d0b82 0x22241b3459182fe 0x340a545c783e6 0x1e44e981670e1e))) (q (q (w 0x2da419385c700ee 0x156c0df837b073e 0xa7c14e85c10ec2 0x83432c820f055a) (w 0x16d40bf83eb040e 0x19965548b648b83 0x196458c85910b82 0x16d42ef80a30aba)) (q (w 0x834103817f0b66 0x2aa4485455d87d6 0x170649c82748b23 0x65c32cca950c29) (w 0x1d5439f874f0bca 0x242233dc48f0346 0x22442ee8277043e 0x123c0d18621105a)))) (q (q (q (w 0x65c4084865806e 0x22442e048898f5e 0x7bc44485e50de2 0x2bf433d813710ca) (w 0xdc24781a3037e 0x12d42ef80a30cca 0x68c37382070b66 0x8342da855d091e)) (q (w 0xfae0bf8a0907d6 0xfac2aecaa90ec1 0x28ca0bfc17f0b6a 0x1260fa81ef0092) (w 0x9521f5c037141d 0x170601b80bd043a 0x130c0d48233030d 0x219644588c88cf7))) (q (q (w 0x218a444c3bf14e9 0x2ac01e48c992ae 0x131c2d440ab862e 0x24e62ef88f98996) (w 0xd9c16983271019 0x65c40649b586d2 0x7d442f87ab141f 0x293e10582ae9467)) (q (w 0x299601b803b0f65 0x12b253ac3e308a9 0x2aa63ab8a95861a 0x2fe3158097017d) (w 0x1e82061c0c308c5 0x6740b24b31843e 0x281a5afc141033b 0x63c3e64a078852))))))) (q (q (q (q (q (q (w 0xe240ec881a96db 0x21f240dc5510a9a 0x4f446f41438286 0x21e043891e96df) (w 0x14ca5b8c08902cd 0x72c1004533868a 0x2dd6236859a96e7 0x26f25bbc6b30a31)) (q (w 0xa4c5af4b79827e 0xf1e1e3861496bf 0x2dee25484750cfd 0x2df652689f7095a) (w 0x582034c0690141 0x952050c101027a 0x1daa0b0c0ed031e 0x9040ab4b7f8f2e))) (q (q (w 0x2e0e4dd876a9703 0x59c4e98b130295 0x2e1613288469627 0x27da5c3c67f0959) (w 0xac0d24b89872a 0x2e3601b88349717 0x9b601b826d1429 0x15da5c7c46d09ed)) (q (w 0x87c3da43d387a6 0x110c2544b918f42 0x4ec5084b9395de 0x23ce01b88f2972b) (w 0x12a425584450cfd 0x2e6610f83ea972f 0x59c06589ff0295 0xd640ae4b9b82d2)))) (q (q (q (w 0x90c12085d502ae 0x2dd20abc29d1412 0x1fcc0ab874702e2 0x1c2c3f383930346) (w 0x1a4c07682e482af 0x2d0c0b984a302d2 0x2dfc06f82570e52 0x1c2c1c980371412)) (q (w 0xdc2cd42e588ce 0x68c233874702e2 0x1f9c3f8870b0726 0xdc3f3815705ca) (w 0x8343f8820b0ed6 0x16cc25c41578fe6 0xb9625585d10baa 0xdec1c38aa90fad))) (q (q (w 0x1fc42e7852d0dfe 0x26c19387d68947 0x3b4341816908c6 0x1fbc10f8a1510ae) (w 0x128e01b84a30b66 0x273c04d839b1735 0x11ec45489dd0946 0xab412182e508ce)) (q (w 0x178c14e815714d6 0x82c3f8876b0e16 0x1ed43f58207041a 0x55e5c187f30f42) (w 0xab2251c29d0ed5 0x1a4e14e859b84ca 0x11b441d46ff8ed6 0x1bfc0ab4aa9806e))))) (q (q (q (q (w 0x1bfe2cd876a82af 0x18d410e85c107d5 0x93a10ec0370c2a 0x2b4a12dc25b0322) (w 0x64406d45c18cf6 0x36e0db81bd032a 0x1b4a33dc4290931 0x1daa369c037037e)) (q (w 0xa2437f4ad384ca 0x2d0e12b82508dff 0x26ba42ec03710b9 0x11e625584ad08f2) (w 0x222c4798aa304a9 0x2dd631086231122 0x81c4458b430561 0xdc13888ef0c7a))) (q (q (w 0x9640c6892e91df 0x17a42f785ed0d2e 0x23bc0de81b70272 0x59c0b2807701da) (w 0x1da43f487c7025e 0xdc5ba48ef843e 0x81c5c1492f843e 0x6dc2e08a149687)) (q (w 0x17bc13880ed0d2e 0x4ec2fe892102ca 0x1854379812f0272 0xdc3b487c707d6) (w 0x52a2e0c195043e 0x1fc25bac16713a6 0xf4c2b7458d8b1a 0x1b740c683d38ad6)))) (q (q (q (w 0x17b42f9861716ff 0x17bc0de8b949737 0x1bc44a1856f0182 0x4e42f74b95806e) (w 0x2e7e25182aa973b 0x16325d0c25304ae 0x135c10384ed09de 0x163600a801d03ea)) (q (w 0x7dc1038a251741 0xdc0df827503de 0x9642c6893c9743 0x93c12a81bd036e) (w 0x1fa43e3827104b6 0x87c0cb80370ed2 0x18d434f8ba10fde 0x1bcc10e88910c52))) (q (q (w 0xdc0cb86f10c2a 0x7d41038b9e843b 0x1f3412a8257144a 0x163601b821f04b3) (w 0x61c0c685750ad5 0x38450a493d8d2e 0x17bc09880bd0e8e 0x6dc2c68195127a)) (q (w 0x1b4c138825b037a 0x18a431a821f11e6 0x1bc430a88911286 0x1da43f487c7043a) (w 0x1e2c3d087b5006e 0x1fcc2f281a302ae 0x277c4ee421d8fce 0x23ca12dc1f5040e)))))) (q (q (q (q (q (w 0x18a431a821f04b2 0x65c37886151122 0x1fc42f387a1006e 0x9641f5458d8146) (w 0x179c30a86350c52 0x27d212cc21f006e 0x17bc35e881b09da 0x15ac2b78571018a)) (q (w 0x179c3b487c70962 0x2ac235ec0a30fe2 0x1af429284e30a5a 0x9640c7819503ce) (w 0x9c42d981b5037a 0x22444a186c30fde 0x1bc441a86d307d6 0x16343f68949043e))) (q (q (w 0x68c3d087b5006e 0x179c0ab878b0b16 0x1f9c10e80a30fe2 0x76c0db81ee843b) (w 0x28940fb41ef806e 0xdc30a86291422 0x163653587cc84b3 0x1fcc2f286150c6a)) (q (w 0xb6a35ec289006e 0xe0c1c686b90c92 0x179c26b85511036 0x18dc077826085b7) (w 0xb6c27986010092 0x8c40cb81f5002a 0x95c12c81bf088e 0x1b0c0f787cd04aa)))) (q (q (q (w 0x20d431486350d3e 0x1fc42f386150de6 0x87c35e858b0146 0x1da43f487c7032e) (w 0x1e2c3d087b5006e 0xa243f381a302ae 0x1af410e4049843a 0x1ed43d081a30fce)) (q (w 0x1914098828e84c3 0x17cc11a89408263 0x2e540c6869901fe 0x7cc0ed893d0c1e) (w 0x1fa43e38a25017a 0x18a437889430ed2 0x2844379882b0c2a 0xa3e2f28037043e))) (q (q (w 0x1444147861104d9 0x179401b821f1422 0x8d44a080fe851f 0x17a40ed860d0bda) (w 0x289405e885f0006 0x1da43f487c712a6 0x20ac30a86350c52 0x184401b85e50de6)) (q (w 0x284414787ef0276 0xe10f80370bca 0x15b434c85750be5 0x24f45ca80c1031a) (w 0x2f601b86f11286 0x17bc05e8a6b1429 0x6fc0de81b7127a 0x6540c8821f0006))))) (q (q (q (q (w 0x1794378894304c2 0x1da43f487c70fe6 0x1e2c3d087b5006e 0xa243f381a302ae) (w 0x2dfa001c049043a 0x5403d40ff8d32 0x7d42a883830726 0x18142f981ad0362)) (q (w 0x9640df81bd01fe 0x7bc12782550462 0x1bc44a187690fd2 0x1b0c30a86350c52) (w 0x562f38037106a 0x7cc03dc207055d 0x1d1a07fc037144a 0x1fa42f9828d1412))) (q (q (w 0xc1427e41ad8ed2 0x76c0f0854f0a9a 0x1804098831283b7 0x1b741e9813b03b6) (w 0x95c11881ad0d56 0x1fa450880ff04da 0x162c14487a10ed2 0x18a44a180a30fe2)) (q (w 0x2cc441a86c30c2a 0x254a07fc0370de2 0x1a642f882310182 0x8d42b5856d031a) (w 0x6fc0de81b71736 0x540ca819101fe 0x18544a186351662 0x1da43f487c70de2)))) (q (q (q (w 0x68c3d087b5006e 0x1e2c024858b043a 0x28c3f885e702ae 0x157a001c7e70006) (w 0xeb425540158a6e 0x3062f7893c8093 0x25bc2e784b112e5 0x6fc3f785b30a6e)) (q (w 0x22444a18277036a 0x1dc12d40ff806e 0x4c601b812f02ce 0xabc1088aeb139d) (w 0x4c442e828901fe 0x18b431a882d0c2a 0xdc3f5824f0c62 0x17020d6c78b0f42))) (q (q (w 0x3020edc1970da6 0x217c0de81b7017a 0x1dc09782071422 0xa240b48165055e) (w 0x76c4a1862901da 0x122c3788615142a 0x1fa43e388a50fae 0x1fcc01b87690fd6)) (q (w 0x2f60c88195032e 0xdc50a8aa307d5 0x4bc5a185f48183 0x3b40b4816500ee) (w 0x9c431e888b04a2 0x17ba0edc7a1006e 0x2484128893d01de 0x15d40c341ef9116))))))))) (q (q (q (q (q (q (q (q (w 0x23cc09c88ef0bde 0x6f40db81ef0c7a 0x1f1c06081db037e 0x1e8401b87690fd2) (w 0x18ea060c7290fe6 0xdc50a8a1101de 0x2bac08e821083b7 0x12b40c381db139e)) (q (w 0x1d1c4ee8a57051a 0xb9423d88a908e6 0xabc3b5822d0486 0x1ca40608289055a) (w 0x65c0ca8191017a 0x1fac3f487c7035a 0x2f63c587a10ed2 0x1e8442e892f0261))) (q (q (w 0x6dc5ce893c8183 0x250c13881bf037a 0x3b4128862d1122 0x1fa43e3812f02ca) (w 0x1daa098c0370ed2 0x7ba0d6c4a30f2a 0x7cc42f81bd036e 0x6b43948b83040e)) (q (w 0x944076816900ee 0x18fc31e882d1116 0x6540c8813104e6 0x1fa43e380c1032e) (w 0x1e2c3d080370ed2 0x1e43eb41318fe6 0x1fbc08e862110be 0x277457d888701fe)))) (q (q (q (w 0x90c172847b1152 0x81c107876b0e16 0x4c414482ad055e 0x1fac05e85e30fe2) (w 0x2f63f9878b006e 0x2f407fc4a314d5 0xc0ab87b51722 0xb942d284a8817b)) (q (w 0x4c44f788a88263 0x252425182af055a 0x3040c781970fda 0x1fac07a821f0b16) (w 0x2f407f86ff0f42 0xc0ab878b0f6a 0x2f60df82708007 0x306121823f0b9d))) (q (q (w 0x14d207fc4b30add 0xc9c4c4413194be 0x11e44d78b7a82af 0x26bc25441b7949a) (w 0x22a20edc4ab074e 0x240442f41ef8756 0xeac436421d837e 0xacc15b83fa845b)) (q (w 0x7ac101801a849f 0x7ae1038077031e 0x81212cc0990c35 0xe0c38a425b8132) (w 0x205a130cb4d0e12 0x127c24e8393083a 0xa3e0068b6684db 0xb6e26584c9144d))))) (q (q (q (q (w 0x2b9c164853d0ba5 0xe9e0cb88c4860b 0xf4e38183930f59 0x111e0cb82d31085) (w 0x2c72251c3831079 0x1c4a26bc19711ca 0x14042d7454d864e 0x50e0a281428b5f)) (q (w 0x516004800f1431 0x16b22e0c23d0dd1 0x10440a45798af2 0x17d631281f68083) (w 0xb7e23182df08c1 0x78a300c37f0cf5 0xb4c26c41e3832e 0x2400786868c0b))) (q (q (w 0x3c32e460d801a 0x15ba307c00d0012 0x1ea230dc21f077e 0x4ec2f746258d82) (w 0x248c13b45ef8272 0xe2316c5d90ade 0x26c428e4631832e 0x204c05188148c6f)) (q (w 0x191614e894a8c77 0x33233dc29d10d5 0x6fc4094699853a 0xa743ca46ab8f82) (w 0x1b4e50687c08d7b 0x1b7601d8b190dcd 0x18b237fc4c9051d 0x201c30747a18966)))) (q (q (q (w 0x1c9c21687e48c1f 0x206e21687c28fdb 0x512415c28f1251 0x5cc37e41458e1e) (w 0x183242eca930e32 0x1c8a462cb6302de 0x83c307481b9036 0x1fb41c1882891cb)) (q (w 0x1fb6247849d093e 0x23be393816f0e89 0x240639a816f0ea5 0x1d32491c8ef159e) (w 0x23164628b6302de 0x54c0ac83e901d1 0x56629b860881d3 0x115a1f4c96b0bd5))) (q (q (w 0x187c51844578586 0x13341768a970386 0x3b41658a8a925f 0x250626384e0927b) (w 0x25da207c2ed081d 0x24ca4a4c00d0012 0x25ce2778933906a 0x25b2425c2ed1095)) (q (w 0x1d34306496d89de 0x1cd420f87f08c1b 0x25c64b887ee92ef 0x1ed2467c13f119d) (w 0x73a4c4c723083e 0x79455041cf92f6 0x248e49189e692f7 0xfa4d8c05d0295)))))) (q (q (q (q (q (w 0xfe05980b7062e 0x2aa059c3491351 0x41c4ad40218042 0x2de01b82728157) (w 0x9da139c03704e9 0xdc1384275806e 0x9de2c3886684e3 0x2c7242fc03710bd)) (q (w 0x8fc13e4867891a 0x139e24584e684fb 0x281a4adc483171d 0x178c37b49a9890e) (w 0x87601b821c8def 0x562300c5e50c01 0x178c4b641598b66 0x2456150891492db))) (q (q (w 0x165227ac5b509e9 0x5e40e2459587b2 0x30e01b80c2838b 0x36a299c4c10a65) (w 0xa941d340db82f6 0x4c6260813082f7 0x23221d3c0371421 0xdc51948c98996)) (q (w 0x26d624489b493bb 0x9b21e3c037078d 0x120c338426d890a 0x111e24684468907) (w 0x2ce205fc2bf017d 0x176c36e44858916 0x9161608244891b 0x26a22edc03712a5)))) (q (q (q (w 0x121c30046718bca 0x180624588ac890f 0x111a05ec0370179 0xa9426b4447854a) (w 0xb7e24582de89af 0xd9a36ec587125d 0x29415748ad870a 0x1ba4415492f81d2)) (q (w 0x1c140b987228dd3 0x4bc57b885e9057 0x26a6557899e92a7 0x6fc35582090e25) (w 0x27be5bc889293bf 0x27d62568a4308a9 0x1ed2503c9cd0762 0x17404e4a0d921e))) (q (q (w 0x28664fb84ac9423 0x12a4512c44515dd 0x5a450881649467 0x12a44c082e49423) (w 0x12b40ea89f49487 0x29361c3886683ab 0x1f1a0eac9cd03a9 0x4dc3a7424f849e)) (q (w 0x1bdc36288328f8f 0x1ed420e87b68d8b 0xa8e10682a28def 0x1ff21c8c3910ca1) (w 0x7c30947b59032 0x16541e5401f89aa 0x203c10487108b2b 0xe2e1c583909033))))) (q (q (q (q (w 0x7fa1c8c4131555 0x10743fe46ad8d5a 0x1f0a419c8170fe2 0x223430046f78dee) (w 0x223609b846d0d4a 0xaba52fc1370c01 0x290e23d829f1486 0x12ac15784b90ba5)) (q (w 0x2dca545c47b053e 0xe0c4334a9380fe 0x2ac61c184e69557 0x5240a381410d0d) (w 0x5240a3865c95d7 0x2cc62d9852a963b 0x267207fc3bf01fd 0x1dc416449c39386))) (q (q (w 0xb141a589a48ee3 0x2ce63c08373057a 0xe5e16183970ee1 0xcd25a1c3850e09) (w 0x12cc44c4b4d86de 0x1c1e589ac96cf 0x122c3ef41e983d2 0x271e00389c6935b)) (q (w 0x294a5b9c48b0fc5 0x1841bb4b7b8136 0x68c45484a696ff 0x2e4621c88f8971f) (w 0x1dc621884370ee1 0x68a5cac39f0872 0x13242ad4b9b8956 0x2e545c74b9d898e)))) (q (q (q (w 0x2e3e0d1839f173a 0x70a5cac48b0f65 0x24459041c39282 0x141c0c289969283) (w 0x1c22590c2ed1676 0x73c29347098916 0x26ac1a88ac08a4f 0x2e7e2548b3b8872)) (q (w 0x2e8607682570bb5 0x12ba5d1c3311355 0x202c1644ba58b0e 0x2a625d3c439086e) (w 0x4340b24a99821a 0x122e24587e09753 0x68c5cd89b91151 0x2eae08385289737))) (q (q (w 0x1c9a5d6caaf02c9 0x51c51a4baf8846 0xbbc2008a5302d6 0x24e04d87570126) (w 0x165a06ec0dd0345 0x1e4412e8197107e 0x104c21d809313c2 0x12cc27784ad0956)) (q (w 0x1df45c78801100e 0xb1440587a71006 0x2e6c0d185d701ba 0x376086840a8127) (w 0x2aec25583550a4d 0x26841b9895f07fe 0x2e6c5d189ab113e 0x100450243558346))))))) (q (q (q (q (q (q (w 0x5a21ffc08b06ee 0x2a8404d87570802 0x62c5ce826907fe 0x68c5ad843b06aa) (w 0x21f2049cb9b0126 0x29441ba8a1b0122 0x68c4fa84ab11c2 0xc4588b5b1736)) (q (w 0x372049c0930912 0xafc1e5821505d2 0x3760d189cf086e 0x273c174c4370959) (w 0x68a1aac1a30126 0x672174c09305d2 0x16dc4db8147052a 0xc05f81d51282))) (q (q (w 0xb040d1886d05d2 0x24e1aa84890126 0x2a0a05fc0750169 0x228c4a842e985de) (w 0x22c458489ce86ab 0x24c0d184ad0872 0x26e445481a28127 0x26ec13482b087ff)) (q (w 0x2bd41ff4527840e 0x1df604989cf0eaf 0x68c2528bad0815 0x26cc46e483f8126) (w 0x14544e048a3811e 0x37445181070dea 0x1c2441f80ed0216 0xea41d5830b16e6)))) (q (q (q (w 0x1df42c389ad07fe 0x26fc24589cf0242 0x1d5a06ec0930346 0x273c04980dd0b0a) (w 0x273c57981a281bb 0x12a40d143a99372 0x138c3378b4087ff 0xbcc0b48a11132a)) (q (w 0x70e04981c30802 0x176c516893d0add 0x163c45b88210d9e 0x70c4d684ef0966) (w 0x19fc2da8b95043e 0x12a420984311676 0x24c1bd825d096a 0x4844df89b9139e))) (q (q (w 0x122c06e83a916e6 0x10ec25441218346 0x273c0d181211382 0x43410a412181ba) (w 0x2e7a0e1c9cf0216 0x24c0d181210bbe 0x48606e89b9139e 0x68c09084390951)) (q (w 0x1e4206ec0dd139e 0x154410382090406 0xdc451688210d86 0x6942dc84b30596) (w 0x201c3878b1b09de 0x131c4058a971006 0xba444e8473098a 0xe7c1bd85d7094a))))) (q (q (q (q (w 0x37404981a30742 0x18e409b80b68243 0x163c10f874d0512 0x1eec52185d509de) (w 0x13243d38a97100e 0x26ac5d3818b0996 0x23641ff84130862 0xe7c1ca837b0242)) (q (w 0x48604981a301ba 0x85654f83e31139 0x122409088d90005 0xba64d5889c8243) (w 0x24c1cf8395100e 0x28d40b343718346 0xdec08f43a98136 0x190c1d4411f8126))) (q (q (w 0x47c45343a98136 0x276c25983a91016 0x1e9c40188010e1e 0xdc417484cb0992) (w 0xe841ca85d70b0e 0x24c0d180dd0736 0x22a410a411f8242 0x177c08f88b10c56)) (q (w 0xe6c1cf83950242 0x47e04981a301ba 0xf6c1f38a491445 0x4862c2843911f2) (w 0x161447c862b0952 0x374049839f0736 0x8560d1811f0872 0xdc64e9810f02d1)))) (q (q (q (w 0xc45485b514d1 0xe6c08f82151162 0x122406e8395073e 0x139206ec0930346) (w 0x25ac0b3411f805e 0x25821d4c967042b 0x264c15643ff821a 0x122e15c8a448803)) (q (w 0x16cc0d18b9f0125 0xea40e1451581ba 0x22a425b830b107e 0x24c0d185150bc2) (w 0x26e44e780dd0b66 0x42c13d814a8387 0xdbc199896302ce 0x13242e785230a4a))) (q (q (w 0x11ec44e84c50996 0x16cc0d18093094a 0xba21b7c0dd0386 0xdbc45c8093072a) (w 0x68c0e180dd0b66 0xe6c3f58af886df 0xdbc0d181c30126 0xf8c47643a98912)) (q (w 0xc31588a90752 0x16cc244836f0fd6 0x68c0e1839b01ba 0x37641a80938126) (w 0x68e04981970be9 0x17e20e1cb851215 0x2e1442d436f91f2 0x122611b82ac8753)))))) (q (q (q (q (q (w 0x2bf21d5c3ab0959 0x1bb228ac4c5098e 0xaf456145d78a6e 0x1f942f187e28beb) (w 0x20542f188128bf3 0x1f642f287e48c73 0x242c2f2886a8d9f 0x1042f287fa8ddb)) (q (w 0x24c13586e7037e 0x20442f1880e8deb 0x1d5e21b88a88e13 0x1df638881970e05) (w 0x742042c19f0109 0x504439406f80de 0x203c0cb87ac8f23 0x20d604989e89043))) (q (q (w 0x24c19386df08bd 0x1734495861e8dbf 0xfd604983f4907f 0x1272250c0930941) (w 0x24c231449d8126 0x1186049846088c7 0x127a22fc09308bd 0x24c24c449f8126)) (q (w 0xfe604983f88933 0xfda1fdc09307f5 0x24c23243f78126 0xd9e049836688cb) (w 0xd921b4c09306d1 0x24c1b543658126 0x228e04989e686d7 0x285a453c0931429)))) (q (q (q (w 0x24c41c48b18126 0x185604986149073 0x1bc2379c0930de5 0x24c42b46f18126) (w 0x177604985dc90af 0x2af239dc0930e75 0x24c1d348b78126 0x24f60498a62874f)) (q (w 0x6a4a0c0931719 0x24c16e401b8126 0x20f6049883c85bb 0x13da4b1c0931335) (w 0x24c42144f78126 0x1876049861c9087 0x211241dc0931075 0x24c49348458126))) (q (q (w 0x171e04985c6924f 0xfaa373c0930dcd 0x24c06143eb8126 0x25ae0498aa88187) (w 0x5ea32cc0930cb1 0x24c26b417b8126 0x7ae04981ea89af 0x1fb21e3c093078d)) (q (w 0x24c5cc47ed8126 0x25ce04989729337 0x24ca456c0931159 0x24c49149338126) (w 0x93e049824e9247 0x215a049c0930945 0x9942be44a38d06 0x26b633a83f88afb))))) (q (q (q (q (w 0x17ee2ec85fb07ed 0x17ea4d9c1370185 0x26d43f749b781ee 0xa44e349b5864e) (w 0x2a84054844e9373 0x110408388750256 0x16d443840a984ce 0x109c21586548257)) (q (w 0x10ae1658368884f 0x26fe19381bf0b8d 0x4861cd81210c55 0x1b0c24f83450a9d) (w 0x127a1a2c3890d12 0x192a1c4c37d08d6 0x1262062c3d1018a 0x179420e88571106))) (q (q (w 0x294153815287a3 0x27062e58562814b 0xa1e0a485b7050d 0x102a4e3c1bf074d) (w 0xd1c5a6442b8856 0x16862db85a0939f 0x117a4edc3bf1069 0xefc23249e1877e)) (q (w 0x27a611f85d093cf 0x27d628085831605 0x1e0250ac4670951 0x7fc00d4a179616) (w 0x288e10f87c09437 0x26da522c2050035 0x87c36849b7877e 0x29e2368c5d9032e)))) (q (q (q (w 0x7641394a63918e 0x11dc25541e183c2 0x2a0e233845e94d3 0x17ea06bc47701ad) (w 0xefc36f45fb843e 0x2aa633f84aa8dbf 0xfea55ec47b0951 0xeac57c4ac3877e)) (q (w 0x102620485a89607 0x17a22d4c88715f1 0x5ec3cd4887808e 0x1a8a4eec9dd0f7a) (w 0x1449246a38a6e 0x148c1a38a3c924b 0x15ec5a485ac9613 0x154406e86c28b5b))) (q (q (w 0xb761df82dc9617 0xd9a58dc67507f5 0x186437849b5936a 0x2d3633385dc8c33) (w 0x724106825f11e1 0x5b43ca872884bf 0x21f404180b491e3 0x22a40a3891d0636)) (q (w 0x17445978b57103e 0x1fac2da85cf1606 0xa441568243046e 0x50405240b58006) (w 0x9044dd80b50e02 0x2960018291055a 0x54c13f85b700dd 0x5041208237126e)))))))) (q (q (q (q (q (q (q (w 0x2943f3816f0e8e 0x82c15682630e52 0x1dac00189bb0522 0x29614988d680df) (w 0xc0a089470e01 0x6b4394816d0e8e 0x59205ac06f0e16 0x5b43a3814116ba)) (q (w 0x99c1328729051e 0xc037870b0fd6 0x52446b41ad855a 0xc05a88e110fa) (w 0x6b43f5869b051e 0x59406f810e835b 0x98c47887470286 0x1bc38582ad035a))) (q (q (w 0xc4668003016a 0x9142e68a3280df 0x50e11f8246816b 0xab20d6c6b30bb9) (w 0x3743444247919a 0x91e12380028523 0x22a224fc393093d 0xcba116cb97045a)) (q (w 0x7cc2a7804b06c2 0x118c31486c7078a 0x185434185dd106a 0x144443e801310ae) (w 0x4bc0a4814708ce 0x24dc29688ed0d32 0x6d414780c10486 0x1da43f985e315ba)))) (q (q (q (w 0x91c59e85410fd6 0xc14a807b0b6a 0x91e1238ad30f16 0x1282197c28f15b9) (w 0x11b423143618706 0x1c060cf825a8d33 0xc2a084fb0ed5 0x15ec0664247848e)) (q (w 0xa5c4fd8a268e17 0x140c5a942978b6a 0x2e0a394c8a908e6 0x1d1e12387f1041a) (w 0x20e23b4c20d0cb5 0x2b74156478b84ba 0x139433783768fcf 0x24dc29b86f88fe7))) (q (q (w 0x21f62da80c11692 0xa543a388cd855a 0x1dac12387f10006 0xa0c37c82808007) (w 0xefc1938464848f 0x69a141c79f0f56 0x14dc2e988a9120a 0x69e3d685df0f4e)) (q (w 0x177c37cc3dd0d41 0x253c466879a8e8f 0x83c3c1870300f2 0x14b410386a1041a) (w 0x22a2466c2af064e 0x23343cf8781152a 0x1eac48487a7120a 0x1ebc2f187ad0a7a))))) (q (q (q (q (w 0xabc2ab84aa919b 0x1ebc2f187ad119a 0x12b23a3c7471212 0x174c1cf88a9023a) (w 0x1e9c3a38537034e 0x1ebc2f187ad0bbe 0x1e6a0d3c9ed1212 0x1b4a3a3c0370076)) (q (w 0x23360fa81f713be 0x105620a841b0ca9 0x1eba360cb4d0d81 0x28da470c7a90b06) (w 0x1de40b348f18bbe 0x207425049058136 0x15644ca481d883e 0x24762ef8a7109ca))) (q (q (w 0x1ebc0d3897f12e5 0x211c5c287a904ae 0x240a5891d0f5a 0x2ca40e48521041a) (w 0x1d643a3825b06f2 0x41401780310d1e 0x1404d87a7021a 0x26c0b4887b000e)) (q (w 0x1b8c26f8204820b 0x19c1aa425b8136 0x26c1bb837504b6 0xd5403188dc86eb) (w 0x414482809b04b6 0xd1c52e833686ab 0x26c1ba835506f2 0x21ea1aac105120a)))) (q (q (q (w 0xccc460837593a2 0x41404d825b06f2 0x26c4e844df86aa 0xd5426f81cb1182) (w 0x41604d8167020a 0xa0a1aac1370d31 0x259c0d380030946 0x255426e85830b0e)) (q (w 0x5a40978063040a 0x4143cd803702ce 0x23c226fc9d31182 0x274c46084df0ef2) (w 0x83427d814a89bf 0x143d3868f0012 0x5a40b384df000e 0x1a6634981a689bf))) (q (q (w 0x249c1b38a810a9d 0x215c06e86690d86 0x39435087ad0d32 0x177c10381f9041a) (w 0x1d1c03b81050f3e 0x1e9c5a040e589be 0x26b442b40e581ca 0x37c35044df85a6)) (q (w 0x25446e88c116e2 0x238206fc0e502ce 0xefc1fd8a7905a6 0x1bcc20081a687f7) (w 0x22ec2fe82730512 0x8140da83fb0cee 0x3b4086802f0006 0x25459a81690e42)))))) (q (q (q (q (q (w 0x1e6c06f812f0a26 0x1d1c082879f0f4e 0x177c0728b5f01ca 0x39604a864281bf) (w 0x16ba082c1ad0a39 0x73457041a78b06 0x287c30a41ad850e 0xa1e10f83a6839b)) (q (w 0xe9e37d825d0e2d 0xcbc4dd84fb0421 0xcbe14a85df055a 0x1edc39180f71039) (w 0xae428b87d087f7 0x161c2074401856a 0x282449b828e881f 0xa160a08299050a))) (q (q (w 0x29b22d7c1b50b8d 0x273a2e3c4730cfe 0x112c0ad467780c2 0x3fc3eb4699888a) (w 0x1fe23ebc7e10fbe 0xb4c561481d9222 0x18ac02d8a9c91c3 0x23c64bb87fc80b7)) (q (w 0x3520e2c5310389 0x110c2bc490591e2 0x98436687fc8887 0x1e365a8878c8af3) (w 0xa82488c1c91471 0x82c1584947841a 0x1bd42f287b692ef 0x28c36746f58082)))) (q (q (q (w 0x25fe47c8b868d9f 0x43a4cac38706d1 0x20bc37186e50d7a 0x32c0188a5300c6) (w 0x18bc04d887b02d2 0xfe2317c0370f76 0x26b620f86e581ee 0x2252317c03b0c5d)) (q (w 0x273e01b833315ca 0x5a4032802f1129 0x274604d803710f6 0x52c423829b1701) (w 0x19c0e9833110f6 0x1eec41789d1040a 0x274601b820b0136 0x27441bac09b06e9))) (q (q (w 0x13bc5c287c293a3 0x154427684e50f7a 0x1b1c018875906f6 0x81434081690a42) (w 0x52c44a89cf08c6 0x21ec09780650166 0x1f044e8846706ea 0x1764103820d105e)) (q (w 0xdc3dd831f0136 0x22540198b288063 0x19c1018037139e 0xdd404d80310402) (w 0xc6532862f0076 0xa94018803b0f09 0xdda018c747006e 0x39a033c379068e))))) (q (q (q (q (w 0xbfc12583e5018e 0x21aa059c57b053a 0x1c5a063c60f0bc6 0x22a2073c70d0bca) (w 0x2e7444e84ab023a 0xe7c5ce411d873e 0x204c07f880e8497 0x18be20e849c868f)) (q (w 0x1e223acc5b511d9 0x11ec25547858b66 0xa162da82848f13 0x127a429c2a510a5) (w 0x179c1b0449f8bce 0xd162f3834486c3 0xc2476cb9d1349 0x16cc53f43b7876e))) (q (q (w 0x26fe01b89be934b 0x1a622d6c5b50b59 0xadc0624699889a 0x97e2db825e818b) (w 0x2ca0d6c00b0359 0x79424640b384ca 0x25ce2f18972939f 0x68a4e8c5871641)) (q (w 0x179c04941a3854a 0x1a8e2d986a28127 0x2cea0d6c5b70359 0x212c28349d3894a) (w 0x265c55282ed000a 0x1abc0fb45079332 0x4dc3a4484b8a36 0xa5416d86e893bf)))) (q (q (q (w 0x3a602a80e88dd3 0x27b63aa85e30ea5 0x27ee3e085e30f85 0x2c5250fcb4d1499) (w 0x262c1554a27851e 0x289c4d242ab8ba6 0xa4614887ec9317 0x10f61b3843d0d99)) (q (w 0x174224bc49706cd 0xb4c1fa46cd8cf6 0x148c37f852a8fdb 0x63c0cb8a44944f) (w 0xf8440f83ec9467 0x1ea407b873087db 0x1f0251bc7ed07ee 0x8ec0a94a398706))) (q (q (w 0x2dfc44f423b84fe 0xbb452483db0c56 0x1cee1df873a84ff 0x135e03c820909ad) (w 0x291618a85590a15 0x28ae2d98a2b0a7d 0x168e2d182a70ba9 0x22a42d1844316a9)) (q (w 0x110e2828583098e 0x1dfc3ea80451029 0x12fc27784f309e2 0x12b2022c5510a9e) (w 0x128c30045a3948a 0x1dfe19383668947 0x22a24c1c2d31305 0x22a2529c47b0e9a))))))) (q (q (q (q (q (w 0x6fc1e34a658f76 0x23cc426888894ff 0x1a6a426c9431122 0x33c1e64a81853e) (w 0xd1e1a387f0952b 0x134a552c9ab0c3d 0x90c4f4401f803e 0x35447e84f693d3)) (q (w 0x9941c044f7877e 0xcec1a185168703 0x6c40d484d48677 0x1efc25987bc8353) (w 0x2b0e5b087aa8687 0x2492569c41d1079 0x26c10286e30066 0x177c25b852a924b))) (q (q (w 0x2b862e684aa95bb 0x16cc29b8ab51349 0x13416b864a934b 0xbf41e283bb1132) (w 0x12cc300836b0676 0x199c193877f154e 0x215c34185dd0d66 0xcee03b887485af)) (q (w 0xeee1f580db078d 0x218a1e2c3330d7d 0x5cc41e48638d46 0xc644374ab5870a) (w 0x1fa2284c5090a1a 0x12f626184bd0ad2 0xfda057c0af02a5 0x255c59c44c38cea)))) (q (q (q (w 0x1fa62f2863a8ad3 0x11824abc19f0611 0x2e2425448fd91fa 0xefc2fd4ae58956) (w 0x2c5603c877e8bf7 0x43405581730021 0x252c5654b218216 0xbc2e24acb9292)) (q (w 0xbe4cb899914fa 0x141a033c0670591 0x2a5c03345c5952e 0x25444a406785da) (w 0x1d1a594c16711ba 0x6941014a3b9476 0x696003820b0112 0x1f62597c5830cb5))) (q (q (w 0x1d52251c7fb0946 0x16d44714b3b826e 0x166e2cd828e91c7 0x229a59ec24102a5) (w 0x36c1dd8b418c22 0x185431481f303ea 0x95c1dd825281b7 0x81c15782b10512)) (q (w 0x36e30a863501b6 0x20f4234837f0ca9 0x220c1c484271146 0x2594475437f90ae) (w 0x1b8c43884dd158a 0x72c2ff8005095e 0x148448e4389811e 0x1c0448f85e106f2))))) (q (q (q (q (w 0x26412c82f1033e 0x96612e82528133 0x1a8a213c4230dc9 0x256200ac0150bae) (w 0x2c9a26ec8e91716 0xbe44e84521872a 0x24b425483b104fe 0x110c287427f9356)) (q (w 0x125217cc61f1456 0x16a217cc2f90872 0x16cc58780d713ae 0x110e2c485e081af) (w 0x59a24ac5550cb5 0xef42b740e981d2 0x1aec2f4864f0436 0x151c29a81310d72))) (q (q (w 0x12c00c81dd035e 0xe40fb86590602 0x177442086150c52 0x41419f86f11286) (w 0x1cbc0ad404b8966 0x4c621c8431086e 0x177442086a71459 0x1c9c31580310bc6)) (q (w 0x10e439b84310e5e 0x86e3978396835f 0x11410381e71435 0x6d40ec818f05fa) (w 0x41426a8a2d0a2e 0x1b0c42086b3003e 0x17742ba8573063e 0x13bc42281af01ba)))) (q (w 0x12cc10d87350bc6 0x104c1f7872d0e62 0xce421c8737086e 0x1cbc39380311356) (w 0x458e66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(4,15302295687),(6,15302295691),(7,15302295699),(8,657604719695413264),(10,1085496718114914480),(13,11677450286),(15,59485062437019639940397353020015870024),(16,14026924169),(18,109962371203209),(23,74357461329006722341789870),(24,639039),(26,38219666114402621207731180877032571015),(27,516155),(28,1612347497450889254),(29,1531967),(31,6493938540813246103686),(32,9150639005139001606187),(33,102265051635847),(34,579425459922198042326474539032),(36,132506252443793),(37,1427396073598451189650250648544102781030809634),(41,129660024460957366941220875),(44,792727552393306248),(45,616568497357498785248315056335),(51,609136322727544668714194550886),(52,203543699298603833271004418297796624095009789440016390),(53,12013748371),(55,14362001441),(61,1540145),(64,7504788689187307978678088982134850),(66,1040428282691068039),(67,1040445877024596103),(73,4169401058206027333664),(76,9224430509774693851271),(80,86321931640974),(81,2040049),(82,6899893024969324707986),(84,1121528263040417945),(85,118207634554904),(86,136904500322511),(87,63173310847859545213141137),(89,75264708884344330784014487),(90,1085492869622636697),(91,1414163272303001626),(92,6493956555211755569288),(94,11585037196439035723823),(95,62871669594184056575180936),(96,137454792679605),(97,3394534208924291514394),(98,2028471242300489109506482273075206),(99,136355549446273),(100,66498742345067553988214924),(102,1126034063369257148),(106,188022394642454),(107,1085496718316568801),(108,14429937811),(109,21269676336945844846341055246007189518),(110,27717009470),(111,16577323062),(112,1286201),(113,188022394642502),(114,14429839495),(115,1117015862554927120),(116,56826155056903920744022155),(117,121508719665298),(122,136904500322512),(127,1666390692912095282),(130,4722848421910810181674),(139,82209907469565501607387150),(142,16175079631),(143,8560329705973257265287),(144,616566683526024983688425119951),(149,15503909051),(150,96768768655499),(152,8670983143871088885784),(153,75264524660127665212891353),(161,1121531562716274869),(162,12080775184),(168,995414277253963912),(171,13355929156954645553199),(172,1085496717980680366),(173,9150643531831796465864),(176,11437733509854981972018),(181,113811198787734),(186,80273610948643),(189,4722830383871055749134),(191,16846299368),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,99515601338502),(198,194620672491619),(206,137451571470490),(208,11678310534),(209,4722830383870988599310),(210,126455582449809),(211,1121528813870317752),(212,1612345298024603689),(214,129205166882955),(217,64684394240824845022716050),(219,1121521666641600657),(220,2170465435547780508135207559380998),(224,1013422628717961364),(225,136904231329888),(226,18777556488058128429460754557214982154),(227,14429921343),(230,4722645736286467702806),(231,12483674283),(232,128654538793098),(233,128655344099466),(234,74962034905761082764812440),(237,1121521666642116753),(240,1414190210337841178),(241,108202698242195238399959087),(244,1108003719725891719),(245,34088149114895),(247,1026944424931369105),(248,137454725931214),(266,1126029114626752651),(270,32340979549718945017839630),(274,1108012517295833294),(275,12483723443),(276,12081062034),(277,12483715218),(278,125359426314385),(279,13726043988679308509266),(285,56826413419416140163268748),(290,132506252288153),(291,9224425982534224330926),(292,136903627759817),(293,132506520920271),(295,188030850195478),(300,93696215411453014768295958),(301,9113623926948536598662),(303,1085496718114906287),(304,1080977169931051089),(310,7140022271285145518106149774426129),(312,1414163272303001642),(313,1414163272302936090),(314,1414162721943142426),(315,8523422700980246069390),(318,1112521065060835509),(319,4990067043541046718293549141000336),(321,12766200854575350988826),(322,15302353053),(323,576493191587774490),(327,15302295723),(328,5030631855189759344536764891512864),(331,129754922918058),(336,16175112368),(337,1974447),(341,911199434895179966974983544912),(349,14794739153262386675778),(360,27808503850348464511860761),(363,21269818405432119328031707900124872718),(365,15369470139),(366,103375185313602399407554632),(367,856684733725530249477381898246),(370,1099002018902016177),(371,8523422700980582056135),(372,1026944424528699596),(380,75868950667439083169177777),(383,1121531561642492085),(386,75566756083495128119345309),(387,1121531562716233909),(388,9150693078025170075814),(392,7674741834561635860620),(393,29922832695026112912244742),(398,136904902647914),(400,648548035370131481),(402,8634085135073625366571),(407,1112521064658198672),(413,14429659151),(417,1053968769124950074),(418,15200626076826045120544),(419,111834493805477350249201714),(422,9187582063123053093072),(426,1558298802350678045),(431,19940691831599649017217128282678812719),(432,12987016787981637378080),(434,1504246261309063238),(435,1504246261309063182),(436,1504246261309030414),(437,1504245711217672206),(438,114363102011463),(439,75264709168105197135397064),(440,117657945882758),(442,13892968595),(447,8275540061166663104857540328161305),(448,16711639221),(452,1126029111204184203),(453,122407908650548009959440401),(456,1108003715900186707),(459,74962293182703809349656776),(460,70729872118832601561677962),(465,16443211957),(467,9150269686871960772624),(468,136904633983078),(469,123709555286161),(471,1008919573410086987),(473,103365838463119),(475,299615645461891783584133873686),(477,2596396037224760788993072257359898),(480,247614305056154502556540813318),(482,1058459725174530187),(483,576493741612023834),(488,4464548965584940433470),(489,1080943081916342326),(494,137454792704181),(500,75566534731581140380541067),(501,576493741612089370),(502,8892375604000712237256),(506,1540279456911474758),(507,1540279456911474710),(508,1540279456911376406),(509,4543720310856492240122376985436192),(511,14430101639),(512,199027308986435),(515,1112498519569260690),(516,616568497505072731240250622158),(519,1040450275608486038),(522,123314123386405015691821122),(531,12618117929805699014681),(533,827009236169939003693645553678),(538,1126036811879514293),(542,827011653689239581708784320526),(545,137455598354646),(547,38689574294818503111663663),(551,16711549081),(552,1117015867454570701),(555,9150593986187239162008),(557,132506990485703),(559,190221686292554),(560,190221686292506),(561,190221686226970),(562,190221015138330),(572,1121521666642018461),(577,38689205310397983312052246),(578,4722722307926835838990),(579,12987052816778924777545),(580,12617949363),(581,32040297801453765893636102),(582,1425471),(586,8892398124748231794858),(587,1634850650502807566),(588,12987084341976316444752),(589,11745337483),(590,12987084341976316444704),(591,12987016787981905428497),(592,12987084341976047943712),(593,579423645832091459789945028634),(599,2015467),(602,1917155),(603,16577749207),(604,130307833077937),(605,132503232184495),(606,24832032869),(609,1932092624492707862),(615,14228807831),(619,279805581928444819058503049233),(622,1058472368820060335),(623,38689426653311919024750614),(627,1504261104783188038),(634,102816082509967),(635,3394597274162481569814),(637,131953946173615),(638,13282196222757367775272),(639,1053944571010342955),(643,609136323207223069424278429870),(644,1117020816129401039),(645,131957033582792),(646,136355080093896),(647,136355549880520),(649,86322065752118),(650,135255434240174),(656,1058469621383405766),(659,16644243505),(660,11745280145),(665,32947139713123221101887532),(668,4722830402015615115326),(671,131957302051020),(678,1053921482944110608),(686,12483756090),(692,614091105900292577526661374150),(699,1675405039931916340),(700,1080987069696835665),(702,1121531561642729653),(704,136355885252788),(710,1396219242537738278),(711,15200662114420969373776),(712,15033892960),(713,9076811512392046551190),(714,8855450581309045489808),(716,619026843325613083226800635952),(717,136904500019371),(719,32644945196729962531840047),(720,1058448728716075162),(721,1049465172115783857),(723,11812593806),(724,132506453811416),(726,9187586552975496487082),(727,423399674866911210705611251726),(732,1108004270019084486),(733,96218408689806),(736,16443539635),(738,609136323133386551883935891558),(739,72543961905606788258431150),(742,1026944424931295389),(749,1396148323836420118),(750,28455206974),(756,14351864145614343323654),(757,8671005660219421343883),(758,14315123789751604543522),(759,14942159969718018203654),(760,15089733908562725388294),(761,15089887040847405711394),(762,123160135016604),(763,14832787602),(764,1117024662808698958),(765,38991104701374370698158102),(766,3547451),(767,129204361674891),(768,1558304301116940314),(769,3350797),(770,13208332681419566997542),(772,9224435015574619635886),(773,3186967),(774,12080873500),(775,16107602032),(776,499769),(777,247614002861602096447494873094),(778,28992077886),(779,3187043),(780,576524529481269298),(781,1666385744035799095),(782,576524530555174974),(786,100953791922028436735516726),(788,3547439),(789,1026944424327389391),(790,38991473613737846349578266),(791,106390195037559124419862560),(792,13208350699117684908079),(794,3547447),(795,111838994239001603929882651),(796,1117024664687747178),(797,128650914431082),(801,14429569159),(802,1859773),(803,80273610948675),(804,3187015),(805,2028448957264014187361744988487686),(806,1126029664315941052),(808,14942313105852063088706),(809,80273610948709),(810,15052993570294320398402),(811,1035908187906162790),(812,4722645732437975711782),(813,126455649788074),(814,1080944184179867760),(815,644068078464188462),(816,3023183),(817,1117015867252736089),(818,15704981610),(819,3481935),(820,3514703),(821,12483690559),(822,3383639),(823,11879637135),(824,12987052816778052313120),(826,3514711),(827,14027415695),(829,16644546680),(830,132507057856700),(831,1026944424327389329),(833,3514715),(835,702641815480746012),(837,1126002723327983786),(839,96768768532615),(840,1116972981198831736),(841,2039989),(842,1053922586415644778),(844,1058471271858905241),(845,136352059785368),(846,2941243),(847,3449191),(848,1474614),(850,12987016787981905813536),(853,8855491099955487432747),(854,1053944579198673062),(855,2973999),(856,35062833747485956266975279),(857,3481963),(862,1482905),(863,932356186829086859),(864,38689574294818503178969150),(866,36574286196933771584536624),(867,3481969),(868,137454792966325),(869,13577312604388730871887),(870,1126036262660833400),(871,1085490669324083278),(872,2616718072093635375570738139750442),(873,8855274904080005603375),(878,9150666051479267893455),(879,3948017610773687296014),(881,1035924132972314758),(883,12483674158),(884,1532084),(885,3416427),(886,136354475704449),(887,132506721296433),(888,27918336062),(889,28186771518),(890,74962034901242087692312619),(891,9150593984536695742522),(892,137454792704054),(895,15906275499),(896,1040445325121503367),(900,1117024664419311718),(901,9224493565119091409077),(910,684627416971264024),(911,12550865072),(916,8892371100401353334960),(925,4722911482202070376473),(926,132506923532469),(931,516150),(939,1026944424931434711),(940,16376365243),(942,842253403660337206),(944,12483723322),(945,4722848412015541075982),(947,927821796849270862),(948,132506587619498),(949,14362771542),(951,6936818046562083356826),(952,614091105752709616088798388432),(953,125903880405126),(955,1163291),(956,102814740168758),(958,1035907082286850064),(959,1504261104783187982),(960,1053956675907190982),(962,134156593750204),(964,15101198493),(965,38690090862199910749888537),(966,8264925057129149480993),(967,9113750042583590322314),(968,118210050629785),(969,123709823770769),(970,12617949337),(971,12147990681),(972,1053969871657287846),(976,319420872701701409046958260250),(986,8855446057364291846193),(995,1035913683047768091),(998,1396148323836420134),(1003,111834272426525270594928690),(1011,137451571470506),(1012,1053913238821748833),(1014,12618036865563303231567),(1017,70126220951338424833982641),(1036,8855473062466562695215),(1037,9150422813660022513722),(1038,1053968771675086944),(1039,125359158403281),(1040,1080990361922691111),(1041,579425459885164877163222401071),(1042,2941231),(1043,8264843986837359870045),(1044,9150666047626010296409),(1045,6862873421734660751393),(1046,3481903),(1047,125356406595726),(1048,136355549880545),(1049,9150666047630171045977),(1050,576511335341735962),(1051,1108014166764740782),(1052,4722911482202137542712),(1053,4722803382616404246560),(1054,4722803380417380991008),(1055,8523422706478744264861),(1056,3481959),(1057,4722848424659320815654),(1058,4464634545523806371902),(1059,12349513885),(1060,1026940026280878283),(1061,267427389981714202635886968846),(1062,126039741057701696976117786),(1063,8633913992795529527434),(1064,1058448728514674830),(1065,11142297321521979711530),(1066,1080949679992873053),(1067,28723642430),(1068,10268819591),(1069,15436513382),(1070,702645114417979425),(1071,11142315338119512449038),(1072,1108003719860527254),(1073,8892389116999087227068),(1074,15532437765679623749654),(1075,12322888959833724805134),(1076,1126032413766205642),(1077,16644472952),(1078,123709018415257),(1079,132506252411087),(1080,16779108567),(1081,14429667481),(1082,14429659278),(1083,74357461319992925412966534),(1084,84672663699510),(1085,13892968602),(1086,1085470326950109358),(1087,78620316319790),(1088,1053944579131490446),(1089,3514721),(1090,125909182128248),(1091,117570471080877648846643206),(1092,1666395639640449079),(1093,3449143),(1094,34156102444237646553415709),(1095,2842939),(1096,3416379),(1097,1008886590141939808),(1098,837749804301860922),(1099,837755852756664378),(1100,1630361895557521450),(1101,1026944424931369167),(1102,125359426830543),(1103,1040449725382910154),(1104,12684861494),(1105,4722803382616941117472),(1106,125359426756761),(1107,4722645736836559159318),(1108,125359426871496),(1109,8264798949191549976654),(1110,12322861933837510909966),(1111,1062978719843958971),(1112,38690090731581227435180057),(1113,7822338331537795268742),(1114,13892788359),(1115,8296332496021207130562548075782162),(1116,16779092188),(1117,3449175),(1118,16617114724944771795730637837180223498),(1119,127008090284167),(1120,80273610948662),(1121,13355929156955920621615),(1122,810733705034997793),(1123,2810191),(1124,9039990092836063838415),(1125,1117015867252219958),(1126,6125881982250684735367682497757198),(1127,13892821131),(1128,14315123807345938333762),(1129,123705326420022),(1130,12416393270),(1131,6936818043812565958802),(1132,2015419),(1133,16779092156),(1134,11745312907),(1135,10336018579),(1136,1540287703248658454),(1137,12550815898),(1138,98967925956720),(1139,12550750362),(1142,9150670557827942711496),(1143,7600761203479598972961),(1144,8855446079355061403737),(1145,1414163272303042586),(1146,3383631),(1147,2892111),(1148,136905708314840),(1149,3416411),(1150,188572418850842),(1151,1080977166776803382),(1152,8855139800492855271457),(1153,1085491220087185486),(1154,846823530685482184694020366358),(1155,136355549806721),(1156,136354475286582),(1157,15033860192),(1158,13208413754460270542886),(1159,9150422813659485626426),(1160,1062978719843836079),(1161,1117019166458519654),(1162,1117025214578606256),(1163,136905708314808),(1164,644076875631173686),(1165,66498447057536491931697290),(1168,3449203),(1169,4868288383326301830103629057163326),(1170,1053968770534858922),(1171,12323478996805851987982),(1172,12550815914),(1173,8412728729038313152669),(1174,1026944424528707788),(1175,465519862226156918735029543055),(1176,10537320595),(1177,4722911475605067776056),(1178,1126029664985899051),(1179,1126002723596443802),(1180,138005421269208),(1181,1085492869623087313),(1182,1504253408134668358),(1183,1507377),(1184,27717009467),(1185,3416435),(1186,91277847263391892178780174),(1187,16175112367),(1188,15302295719),(1189,1859764),(1190,75566534713553545852207242),(1191,32644945066125572801159182),(1192,8633913992245169733770),(1193,11142315338119512449051),(1194,1035924132972388494),(1195,74962477695182193261142151),(1197,1558298802887548957),(1198,13208332681418425950255),(1199,1884387),(1200,13892763783),(1201,93698170950976262201860146),(1202,1126029114626760843),(1203,1112518315744649355),(1204,1126029114626883693),(1205,4722803376017924947997),(1206,111225640025575111036100625),(1207,132506923581610),(1208,8634085150470546735193),(1209,4464621029226359275576),(1210,96218408665131),(1211,12349464721),(1212,1666385743700254775),(1213,131953744543791),(1214,16712130787),(1215,9187586557925245223057),(1216,136355885293748),(1217,108203325476540737525571663),(1218,8633913992245169840270),(1219,120956816359563),(1220,7896044216647773003834),(1221,75566756115029123348938932),(1222,1026943872423657565),(1223,1035894442332856374),(1224,1085497268072218825),(1225,136904499994759),(1226,12322933991431280402446),(1227,1040455773166624934),(1228,8523413693780991524998),(1229,576493741612130330),(1230,74357424376962983069401222),(1231,74357350617011035043365014),(1232,114363102478511),(1233,123709555384531),(1234,1085496717980967118),(1235,1103507267595632840),(1236,74357350617011034640310422),(1237,1026944424662982860),(1238,12618009843414642122777),(1239,1121521666642092236),(1240,837755303000948879),(1241,3394534208924291514397),(1242,100953940049993599566864398),(1243,38991104701372721363566617),(1244,135254359793799),(1245,1482928),(1246,10335953035),(1247,32341717509559933328547854),(1248,8892375600151548895408),(1249,74357424376960780288016518),(1250,1108003719121911954),(1251,4722848400468722704410),(1252,16510541959),(1253,15101264077),(1254,1117016417008984216),(1255,516143),(1257,9224398981279438790865),(1258,15101296841),(1259,1085496718115152076),(1260,119311374639250),(1261,576511335677280282),(1262,747786514375157155654841786382),(1263,1008892084880891931),(1264,190221686333514),(1265,247613398214211335395356065798),(1266,123709823754385),(1267,190221350682650),(1268,137453718937781),(1269,15975159617400802197518),(1270,1117024659453255708),(1271,8264848490437457002592),(1272,134156258082973),(1273,2089335797133173826439968242941962),(1274,75264524642109967430238414),(1275,1026944424662892697),(1276,132502963167313),(1277,1117024661466521658),(1278,1040449725517127830),(1279,114363102093451),(1280,8117522241875204046988),(1281,1126029114627186893),(1282,13892763793),(1283,614090803336724210853124178064),(1284,1507485),(1285,8265109701964690702432),(1286,9150548933144977547322),(1287,8634112112688173015079),(1288,927837190817448070),(1289,98416425255046),(1290,15101263965),(1291,579425762264369442525338525900),(1292,1026944424058912921),(1294,466993),(1295,316946806011882599434980302862),(1296,74357424381469331744735432),(1297,1080966172666945587),(1298,8892357587952868204697),(1299,1126029114627145908),(1300,1108004270018027591),(1302,13208413754460270772294),(1303,1507382),(1304,614092617278932528298211213510),(1305,6272532552837344190503),(1306,70730646787495461475434630),(1307,103371643763920228542201935),(1308,8855274878243026100282),(1309,12483674175),(1310,9224435015574619799756),(1311,12483502143),(1312,1121515068901195974),(1313,136354542813341),(1314,128108541386929),(1315,100949475365906288218857546),(1316,1040450275608510671),(1317,1228939),(1318,100949475365900790123339790),(1319,12617900177),(1320,1026942225639629000),(1321,123709890822172),(1322,15839494331),(1323,8412728724089973645486),(1324,499761),(1325,203424885522482),(1326,13893157003),(1327,12765628834749975322653),(1328,9076838540037124898950),(1329,1508772401461272598),(1330,1013431425616527418),(1331,1080981022584717456),(1332,15101198541),(1333,1540153),(1334,131954013225104),(1335,1126003273486467242),(1336,16779256039),(1337,8412526031316053663777),(1338,9150688561780017922200),(1339,16779256023),(1340,1540297598852866070),(1341,1126034062026694813),(1342,11678310543),(1343,4722848401019082498074),(1344,136351522726040),(1345,190230343336010),(1346,9003092100538791796924),(1347,135255299653752),(1348,1163287),(1349,137454658789533),(1350,2028456387322359833842423351623686),(1351,247614305093061503154592694290),(1352,203426093613138),(1353,1058442681200550027),(1354,14363025559),(1355,1108011416844623974),(1356,14429593735),(1357,16617114724944771758837132096971137030),(1358,9187586566172521988309),(1359,9224471047120954818764),(1360,131953744789648),(1361,221207),(1362,8523422706478341521609),(1363,4722848418612812308542),(1364,1026944424864284817),(1365,100949475365906288218857486),(1366,13892796561),(1367,14832787611),(1368,12322934006826255638598),(1369,1108003719927160967),(1370,38689205292378635322466321),(1371,67705232991777178549624849),(1372,137454792966301),(1373,16510705851),(1374,15101264029),(1375,16174776465),(1376,1126036262123962585),(1377,128658296299574),(1378,117657945956491),(1379,132506990542993),(1380,1035951066040360999),(1381,9187586566722345009332),(1382,13892722715),(1383,4169401060405654708286),(1384,125357010428043),(1385,38690090776630969282052128),(1386,127007553347719),(1387,16174743697),(1388,132506923434129),(1389,1630361895557636173),(1390,1112518315006836906),(1391,12617998489),(1392,1026944424058880157),(1393,11208343687),(1394,1026944424864243865),(1395,125359158263965),(1396,8412728729037709107342),(1397,102814740168732),(1398,1532057),(1399,1085492869623152852),(1400,1540287703315832911),(1401,1085492869623152855),(1402,135254360334537),(1403,1261583),(1404,125359426830536),(1405,132506923573449),(1406,1108013067185963182),(1407,1121531563520761913),(1408,1121521666105204940),(1409,125359426830481),(1410,16711647385),(1411,1121531562716496025),(1412,9224435015574619824334),(1413,4722875446807511941168),(1414,13893197963),(1415,16712032487),(1416,10537255051),(1417,963872585308897422),(1418,12322906970383876218897),(1419,1121523866068074670),(1420,12482764847),(1421,1932092074401251350),(1422,1080966725309087856),(1423,14429692051),(1424,7932780074412939157537),(1425,111225898279992691517685777),(1426,12550643862),(1428,837765748294303802),(1429,125356406603951),(1430,12483723327),(1431,1121532108713877674),(1432,129207784521898),(1433,114363102445713),(1434,11745304711),(1435,8523373161384344993938),(1436,74962293200719307437891782),(1437,1116978477548396571),(1438,6936809037162194616460),(1439,12685099071),(1440,4722645739585338228758),(1441,6862837367098044964922),(1442,10201063448),(1443,136904298914000),(1444,1126002723596443818),(1445,9150287705671201398812),(1446,22482518078),(1447,1008891537675518010),(1452,1008908581582118970),(1457,12080840728),(1458,15704948842),(1459,1630361895893065770),(1460,13825900622),(1461,1035941169227751463),(1462,1396207697665654839),(1463,10537345171),(1464,11745312913),(1466,102265051529354),(1467,1914089222441812010),(1468,10537279627),(1469,932341339932147846),(1470,1026944420635943057),(1474,16711590045),(1480,1121531562515243223),(1481,1121528813669064924),(1483,1026944424863801489),(1486,16175112400),(1488,1396217599444344887),(1490,15772475607),(1492,14429667463),(1493,118209245290641),(1494,14832787606),(1495,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e425a8af30db9 0x18ac022889f0692 0x1cbc4d587270862 0x16dc43840458262) (w 0xdc2da8722835f 0x199c27341d990e2 0xe1c51885dd0596 0x1cd20f3c5410bc6)) (q (w 0x1bec25a81e715e6 0x10e439b89ab13ca 0x7642c380450e66 0x10dc39788a90262) (w 0x79e25a81e683b3 0x22a42da89d30955 0x146210dc72f086e 0x19542f985310376))) (q (q (w 0x15cc3598a2d059e 0x177434f82330352 0xdc3798933108a 0x13bc259821b0e46) (w 0x1c9438d87350bc6 0x26ac19c84130e5a 0x11409887330e5e 0x10e439b81d90e62)) (q (w 0x10e40ec8770808b 0x1cbc21880451276 0x4c618f8adc808b 0x12b20d4c0450951) (w 0x2d3427341d9808a 0x11439785a88437 0x1a6c27d85c68467 0x1cbc25484ad052a)))) (q (q (q (w 0x1ba2167c233008a 0x1cbc14a859b0b5a 0xb3e1678585008a 0xd3c2c28af50761) (w 0xcfc1d588a8867f 0x8cc022872f0352 0x12a20d4c045095a 0x1cbc0d481d90242)) (q (w 0x9fa090c233008a 0x1cbc1cd83950742 0x2be20d4c5870466 0x766022872f057e) (w 0xc54430816109d1 0xec20b0c5870616 0x76433f81611396 0x1cbc10f86150c6a))) (q (q (w 0xb3c3918b45008a 0x1c8409087370bc6 0x58611987350352 0x250436185270aa1) (w 0xdec27782cf0e46 0x1cdc2f181610e62 0x12b411987350242 0x14b40ab4045808a)) (q (w 0x4fc09e81808243 0x1acc09085ce82af 0x180406186810512 0x2342061c1bf064e) (w 0x1c72090c46908d6 0x58654c8b79163e 0x50414c85b50339 0x1cdc05187348353))))) (q (q (q (q (w 0x266a0ecc5e50bce 0x2d14390821f1682 0x4bc0a480ed0e46 0x1c7403e816702d2) (w 0x8ce54c872b03b2 0x1c8455f82891335 0x104c215427f826e 0xe0c42b89230cd2)) (q (w 0x34c393827f0e6a 0x5a40b280770116 0x8cc06c810b0e46 0x7645a2871908da) (w 0x13ec37442338e56 0x9fe14a82af041a 0xb3e3d685e70f45 0x6020ecc1d90e55))) (q (q (w 0x9b43ff42eb85d6 0xa02136c9070e2e 0xa5416d85b50b36 0xa0424486e88503) (w 0x160c2714281852a 0xa042c488d8869f 0x1cd407b87ac8737 0xef442a8482877b)) (q (w 0x101c08f442b8ffa 0x2bf40c0808302d2 0xa140a385f50a1e 0x1d6443e8a6d05b6) (w 0x24dc03181d10a3e 0x1a6c0608b490486 0xe6c2da8295055a 0x22a208fc28104fe)))) (q (q (q (w 0x2b8c0d042eb85d6 0x51c17584e514fa 0x1d6428f811f1062 0x24dc060806303a2) (w 0x1a6c5a4887d0486 0x16d4140839b055a 0x2b7c13f829505b6 0x179c19240c1852a)) (q (w 0x1b9c37a80a30d56 0x6862f387e8823f 0x2bca0e8c0a31025 0x17ea140c5a90eae) (w 0x104c140800301ee 0x6843fd88030b52 0x289216dc7ab04ba 0x1ccc12285a91152))) (q (q (w 0x1efc0e8804105b6 0x6843fd880303ca 0xa0406042459026 0x204c0d087fb1006) (w 0xc743324245848a 0x91612285410c72 0x1dfa08fc1e5023d 0x1c8c03c80f714c6)) (q (w 0xdec1d684450e0a 0x1ecc2d484ab15de 0x1eec1408003023a 0x2b14014809c85b7) (w 0x43a014c16502ce 0x10c508810f8196 0x83c4e042eb8052 0x27dc18c82eb157e)))))) (q (q (q (q (q (w 0x11dc23d88a9094a 0x47414085a905b6 0x13fc0f2804113f6 0x10612281bf0f76) (w 0x290403c86df0005 0x129433f830b0e0a 0x1eec23384731152 0x231c06a42db86f6)) (q (w 0xc39180f70efe 0x104c21c844d00f2 0xb6c0ed84a90e0a 0x2b407a87b306f6) (w 0x6fc27f87bb0082 0xa543f34041848a 0x6d402082458b6a 0x17242d185b08083))) (q (q (w 0x47a16dc2ad0562 0x1060da8041048a 0x47e3d685e30f5d 0x18c20d0c1a10ff5) (w 0xa122c853104a 0x15bc26c858507e6 0x12cc12284ed0b56 0x95434f86211286)) (q (w 0x176442986231116 0x132c2e0431d832e 0x8dc3748226864b 0x9e40354237855a) (w 0x8dc11c82270452 0x1edc2f287c280d7 0x214c50e87cc844f 0x18fc31e882d1116)))) (q (q (q (w 0x8de0cb821f04e2 0xb8422d85bf0885 0x22a40518781142e 0x13dc3d9423988ee) (w 0x1d5c00180c101ee 0x1d1439385a90826 0x119c50c82390f3e 0x2e74481847b08ee)) (q (w 0x5fc45c42399206 0x27dc1754279898e 0x2a2c14085a90182 0x47425583a5075a) (w 0x8e413c81e502fe 0x154c4f882ea85c3 0x2bbc060844507c6 0x12414085a90956))) (q (q (w 0xb8411c81e504f2 0x15fc2e84239823a 0x14f437682c9053a 0x1bb2170c2790146) (w 0x1fca1cdc0a30d92 0x140c1718561096a 0x9c21cdc39b05c2 0xfce10f80390d3a)) (q (w 0x101e2da8295048d 0x1ac2221c5b5048d 0x1b342e985710a5a 0x116e051867b1212) (w 0x1434187839d1671 0x684489845b02fe 0x19ec22182270d9e 0x28c11c81e500d6))))) (q (q (q (q (w 0xe8c33e85d488b7 0x5fc051867b0dda 0x13562ac82ae8907 0xe6c2e9839d05c1) (w 0x28c33d845b0906 0x244a22dc2390d9e 0x15c41ce86b10736 0x1b242e8852d05c2)) (q (w 0x24240d086ed053a 0xe6e11c86cf0146 0x143415f830f0ad1 0xab413186ec857f) (w 0x9742fd430f8146 0x24240ec866301ee 0xa74376439d8006 0xc3e051830f0907))) (q (q (w 0x12d415f802f0739 0x89c1cd85df02fe 0x116c18784830886 0x1b3c03581e504f2) (w 0x1bba1cdc0a30472 0x1fdc411859f057e 0x24240d085e504ba 0x9ac18781d90d9e)) (q (w 0xafe05182391226 0x1f544048a6b06bd 0xffc4cc8913057e 0x1b3c0d0854103ca) (w 0x28c11c89090906 0x3843aa42bf896a 0x198c1ce84f70bf6 0x24240ec800301ee)))) (q (q (q (w 0x28c1cd8467057e 0x89a0ecc239061e 0x1ac0f281d90886 0x76605182390906) (w 0x146211cc4970a35 0x65c25981f70d5e 0xc9c11c42bf8bb2 0x6840ec804106f6)) (q (w 0x10415f89128473 0xafe05189090342 0x188437583270a35 0x140c2b0820703e6) (w 0x6840ec80410bb2 0x27821cdc2bf0472 0x161c170800308ce 0xb2c2af84eb0bbe))) (q (q (w 0x1a0c0f9836b040e 0x1ad40c786290cd2 0xc9c28d884b0d6e 0x76402084b50bb2) (w 0x8e415f839b0342 0xabc10780e68473 0x190c1ce42bf80f2 0x2984113830f0cde)) (q (w 0xf742ef85b509d6 0xdac45682cb0ffe 0x83c07381a1064e 0x28c24186ed096a) (w 0x91c368822681cf 0x13b40bf85cf0ae2 0x39c48982450966 0x24240d0806b03ca))))))) (q (q (q (q (q (q (w 0x81c0f986270cd2 0x8e429680410bb2 0x28c24181d9057e 0x28c24182ae81cf) (w 0xc9c4a740e781ce 0x2d940a2876100f2 0x30e09b80c28473 0x1e243ca828105d5)) (q (w 0x91c11c84b906ba 0x15540bf81e500d6 0x83c264852d040e 0x8e60ec80e7055e) (w 0x19342e783dd0b01 0xb8426a817e85c3 0xc3e07382390146 0xc6625683191151))) (q (q (w 0xb8607380a305c1 0xb845ce831902fd 0x12ac11c830f01ce 0xbaa11cc0e7061e) (w 0x12a45778af3088a 0xd740f282790092 0x17242e180c28093 0x1d84306804908ce)) (q (w 0xa5414f829d16ca 0x12607381d90472 0x30e3e085e70f6d 0x39e3a985e70e91) (w 0x39c09a828d0625 0x65412b82311412 0x222c12a82510322 0x9d402482cf0c46)))) (q (q (q (w 0x7cc310889104e2 0x242a09ac0410bb2 0x31a0c8c60f0bce 0x15c418e41958746) (w 0x150c1af86d104ae 0x1bac28e8519056a 0x12cc1228621097e 0x76610f858b10a6)) (q (w 0x8c63fc85e7101d 0x1bac4a1863704e9 0x179c3f142399122 0xefc001802f0fb2) (w 0x2b9c07381370c5a 0x146444c852d0baa 0x1ddc13a402f8a2a 0x1dc01786b70bfa))) (q (q (w 0x176411c862103e6 0x2c5c28282070082 0x1ac22180c3096a 0xbe2c1804903ca) (w 0x87c017857b0321 0x110c06181d90462 0x10410381e500d6 0x3b409a402f8092)) (q (w 0x4e40b3816500ee 0x30c10f8207025e 0x1240f2806b0886 0x95c544825081cf) (w 0x87c15680770bb2 0x79403584430186 0x20b444581f30092 0x39c13a863f0c7a))))) (q (q (q (q (w 0x1764061821f005e 0x110c02482070082 0x21da017c1e500d6 0x264c4a480ad05f2) (w 0x160c28a8b170bc2 0x9943b081d910b6 0x12d4221802f055a 0x1ac02081e5040e)) (q (w 0x29b2017c2af0092 0x11dc45489af0756 0x684024880303ca 0x76c108406b805e) (w 0x200c0d0806b055e 0xbe02481e5005e 0x1ae07a81ef03b5 0xbc3d382cf14da))) (q (q (w 0x26fa017c04903ca 0x3d43cf837b00f2 0x1ac3818209015a 0xb3c3d587ad0f36) (w 0xbc14a80490f4e 0x113421c82ea8187 0x99c2d840e78952 0xcfc252831505d6)) (q (w 0xa5407385c91152 0x79405680f5053e 0x16aa073c02f0092 0x160c28a41358b7a) (w 0x1c3c10481d91002 0x79440188070f76 0xbc14a80490082 0x1240c880e70186)))) (q (q (q (w 0x642073c02f053a 0x686017829d0092 0x65c0ec854907e5 0x200c40387bb1002) (w 0xa24024804100d6 0x39c061802f052a 0x1454035402f8342 0x39c0f2802f0b06)) (q (w 0x62c063402f8342 0xabc10388528187 0x8dc11c82890c42 0x27ec384821f0966) (w 0x7942ef85b515fa 0x12d431c811f0082 0x12401789071062 0x3360ca80cc8083))) (q (q (w 0x332073c29d018d 0x12401780e70082 0x171a020c5b3005f 0x14ec4d784a90b96) (w 0x79407a80ad1612 0xbc587804112be 0x132437486088093 0x2c3c4af80490316)) (q (w 0x126020802f03ca 0x99437f800d0f1d 0x21bc4e582db147a 0x336538895f0bc2) (w 0x1784066859d0265 0xe7c0f840cd9726 0x10402480cd173a 0x86405b4041805e)))))) (q (q (q (q (q (w 0x178c39a40498516 0x257c49d8990819b 0x14dc39e864d1152 0x178c060873502b2) (w 0x1040f28737008a 0xa7401785b30316 0x1cf457d88a88267 0x27ea0d0c02f0316)) (q (w 0xc06080f709ee 0x27b41d5892d0826 0x11cc23d88a914ae 0x4cc0c5846708ee) (w 0x6841088041023e 0x29d2099c9bb03ca 0x27944ea82e51356 0x62c02081330952))) (q (q (w 0x7940d08211053a 0xc7c2d741339376 0x6862db88af0a4a 0x7662d988710181) (w 0x1060208133018d 0x7944a586e902b1 0x4cc02081db805e 0x4ce233884c8083)) (q (w 0x31a066c0cd0e6d 0x84407382a904c6 0x104061822d03ca 0x7bc35e81da83df) (w 0x3ac09441db8082 0xc5c01e80070046 0x12a425681510162 0x99c2268b05089e)))) (q (q (q (w 0x642011c04103b6 0xa740c8404184ca 0x8c0518041055a 0x21a426d84ae8163) (w 0xf9c43182c90692 0x16cc46d85d30f0a 0xbc48384830a6e 0xd9a075c0230162)) (q (w 0x18a433381f3126a 0x81c2ec86d70daa 0x1b3c15f899106f6 0xf9c07585031192) (w 0x16cc46d80150ba6 0xbc24187850a6e 0x4a601180b1120e 0x15ac10f81d9044d))) (q (q (w 0x120c3c285711212 0x8c0588907005e 0x6840ac41298252 0x1b3c15f81290962) (w 0x140c4c888c906f6 0x1e1410383e701d6 0x120c46d85d3002a 0x14dc2d981e50bb2)) (q (w 0x8c0588907005e 0x23ec097846281d7 0xc94304862111c6 0x1e14233820710a6) (w 0x79446d85d3002a 0x3ac48985371212 0x21a418f896f036a 0x8c05885b3120e))))) (q (q (q (q (w 0xa540ac4015805e 0x241c01781e5002a 0x3ac4af80230162 0x241c10682ae802b) (w 0x8e2ec80150036 0xabc10684fb018d 0xbe2ec80150036 0x834063827d0559)) (q (w 0x5400d85e1055e 0x8340ca40b18bb2 0x176400a801b055e 0x4a6168800281d7) (w 0x7e404d833515ba 0xab412b838916ea 0x11dc23d89ed026e 0x2c407585d108ce))) (q (q (w 0x1af4066811f0bc2 0xbc4fd8023018e 0x5400d82af041a 0x18ac4d040b18bb2) (w 0x6c18f83270bf2 0x3ae06185d9002a 0x3dc0b289a90005 0x1a1431a85db01da)) (q (w 0x27b409b80eb08c6 0xb94233847708f6 0xab412b8243150a 0x1af406680c3023e) (w 0xbc4fd8023018e 0x2c42d986390bbe 0x5400d82af041a 0x35400140238bb2)))) (q (q (q (w 0xbfa017c4130872 0x28c132870b0bbe 0x2c455e860c8163 0x10415640c38046) (w 0x294a063c0230146 0xb9407b846709ee 0x10e422485a50006 0x22a2066c6a10826)) (q (w 0xc2c28af511f2 0x12b4233813705a2 0x1d8406680c30952 0x9945b186e90d42) (w 0x2c1415782ad04ae 0x3d2061c023018e 0x20bc147852b0cee 0x28c13280411296))) (q (q (w 0x176400a801b0046 0xab406185b311b6 0x29dc09b81288047 0x1834350876116c6) (w 0xa5414e829f089e 0x95c2d9802308ce 0x39c01140418562 0x1ca448a40c38082)) (q (w 0x30c01185cb0542 0xa7402086ed0082 0x22e459540418046 0x5400d85b30082) (w 0x106011829d0bb2 0x4dc479888f13cd 0x289c53b831f0006 0x191430686a10ec2)))))))) (q (q (q (q (q (q (q (w 0x16cc020820d01ce 0xa242ec80150036 0x8c14a829d053e 0xc07f885a8083) (w 0x2d942f08a770b06 0x6c10680e70082 0x8c14e85d9002a 0x10e443b8a448187)) (q (w 0x16ac4a48009015a 0x16f448b84a90956 0x39c15385df0b86 0x6c10681910c8a) (w 0x8c14e85d9002a 0x17f409b88f2818f 0x87c06380c30dae 0xa7414f860d0512))) (q (q (w 0x4dc3d040c38046 0xc42d81b5077e 0x178453b8583165e 0x1045b2829f0c1a) (w 0x5400d8023053a 0x26dc00140418bb2 0x245c209843904ae 0x87c02085df1272)) (q (w 0x6c59588850e5e 0x8c14e85d9002a 0x4d2020c58b0186 0x12ec07340c78bbe) (w 0xa742ec80150036 0x5606180410046 0x10600a84830045 0x10400a80a30321)))) (q (q (q (w 0xa743508023053a 0xa7414a87610046 0xe1c26b40158046 0x543b188148047) (w 0x30e0b9871c8083 0x215a073c41307ed 0x5458540eb802a 0x4a65478366823f)) (q (w 0xa1c10f81ed0399 0x2daa09ac015054a 0x4d20c8c77d00f2 0x59c0b4812f01da) (w 0x2e14477419580ee 0x177c2d988368343 0x76e00a84a0839b 0x165a0f6c0150939))) (q (q (w 0x542a741ef802a 0x89e00a854a83e3 0x1542118c0150931 0x544514237802a) (w 0x91600a88a68473 0x372128c0151161 0x5441c40dd802a 0xa2e00a861484f3)) (q (w 0x1bc2146c0150de5 0x542ee42a7802a 0xafe00a8aa68553 0x2502167c0150a71) (w 0x5441e42db802a 0xbae00a876285c3 0x187217cc0151085 0x5459142ff802a))))) (q (q (q (q (w 0xc4e00a883a861f 0x121218ac01507d5 0x544b54319802a 0xc9600a8658863b) (w 0xf1a0bdc01502f5 0x542234335802a 0xe2600a899a86bf 0x248a1cdc0151265)) (q (w 0x540d1439d802a 0xf1e00a88348347 0x27721eec01513b5 0x5414343e7802a) (w 0xfae00a83fa850f 0x4121f9c01509bd 0x543604105802a 0x110e00a862e87f7))) (q (q (w 0x287a222c0150c31 0x541484447802a 0x112600a89c68523 0x1cea22dc0150f15) (w 0x541554483802a 0x121600a8a7e8557 0x128a1ddc0150775 0x5416b4497802a)) (q (w 0xdfe00a837e85af 0x2ad206dc01501b5 0x545694499802a 0x12e00a804a893b) (w 0x10aa10dc0150435 0x26c13b4015802a 0x1286445828c8857 0x1eb2251c1b5050d)))) (q (q (q (w 0x11b43ff44a58d8a 0x5240c189288973 0x72447381c9028e 0x19a43bf44bb81ca) (w 0x1d9c32e80eb070e 0xec06c80110d2a 0x2dc403b808f0136 0xa8c25d80e502ce)) (q (w 0x16d40c08a6e8977 0x3940a48189052a 0x95225dc4bb028e 0x219414644a18942) (w 0x23c0e586e289ab 0x4bc143408f800a 0x4bc25141cb82ca 0x136e097838889af))) (q (q (w 0x91226fc383023d 0x12cc5bb44e5843e 0x18a414544fb8552 0x1efc17c87bc8a07) (w 0x2f411a84448a0b 0x143614585fd0432 0x143e2d985b50d59 0x143a28dc4ef0071)) (q (w 0x18c43cd450f840e 0x270a28fc7bf0f7a 0x3942ef8a05034a 0x9144b180ed028a) (w 0xa344458257043e 0x119c11c41a5838e 0xab428580c68a4f 0x142e54c89ee818f)))))) (q (q (q (q (q (w 0x14ae3db8b590471 0x1f043db80930f65 0x14e610f84488a6b 0xbdc04e83ab0be9) (w 0x5a4016805d0a26 0x102c20680df0b0e 0x144c54c87028a87 0x1e8c3a385f50932)) (q (w 0x15260b782388a8f 0x10dc21f85470e41 0x2b643d5443f8826 0x5c43d686010e06) (w 0x3ac11c8acf0d06 0x119c3cf812f0f46 0x1cfc3d3881f0826 0x220c24382de8a8f))) (q (q (w 0x1c0a16fc0eb0d06 0x10444dc83110932 0x1ebc22085850e42 0x151c289801305be) (w 0xb241ab84770f46 0x4bc3a3875b0f4a 0x207c20984670f3e 0x2abc2a183e10f4e)) (q (w 0x2abc3cf8543087e 0x4c1ee80028027 0x4e233812f0e8e 0x1c0c10781250561) (w 0x5bc0b887ad0e42 0x104c3a38239159e 0x1d5c4fb81b2824b 0x32c09287a308ee)))) (q (q (q (w 0x1e9c39f879f0026 0x1594422401388ce 0xe5c3d683c7145a 0x1e9c165830d0592) (w 0x1ebc1f0841308ce 0x4963d4828d0d3e 0x119c231831f06e5 0x6ce3d3881f025e)) (q (w 0xb2445482ed08a1 0x4c0d9830d024a 0x1a0c1f087a7025e 0xf72009c74701d6) (w 0x21e43904125826e 0x1d5c3d1823902de 0x104c23387a70026 0x4e39f874707de))) (q (q (w 0x10e439085490f45 0x104c23380130882 0x149a009c73f0e8e 0x1e9c3ab87a30826) (w 0x5bc57687208367 0x1e9c3ab87a30366 0x11b411c41b38e7e 0x1cfc186c41305bf)) (q (w 0x1d1c18643118e8e 0x10e4186c7a302de 0xd5e39f84410e42 0x1c0c54c877910e5) (w 0xc440b781710e42 0xbac3d543118e7e 0xdec460875d035a 0x59c25580d900ee))))) (q (q (q (q (w 0x1e8c2c389c90ef2 0x6b63a381b30622 0x1292188c53b080d 0x1c7c123820713ae) (w 0x8f429682430622 0x1d6452a85711302 0x104c3d385b5052a 0xd5c0d687a90f5e)) (q (w 0x6b63a381b30976 0xb0c15e843902b5 0x8f6236873e8367 0x263a009c1ad0025) (w 0x1eac2ef858f03ce 0x18ac3cf81b313a6 0x2bbc25587ad06f6 0x10c421b87470826))) (q (q (w 0x1e6c21c82db0f5e 0x4c4f28703035a 0x115a009c7a71356 0x4c18641b3857a) (w 0x2b5c3d642478e7e 0x1c0c43a88d51232 0x11b40f6823102e2 0x91c39082db0d12)) (q (w 0x6b43cd80130f46 0x1e6a009c73f0826 0x1cfc11e81250182 0x6b600980030e8e) (w 0x234c3c983210e41 0x17c432a82cd0f3e 0x9cc4f3822300a2 0x11c4237814f062a)))) (q (q (q (w 0x1e6c092813708ce 0x1e743ad87a50182 0xa2c2fe80eb0d06 0x2a6c3cf40518006) (w 0x1e945cb87930e42 0x8f600e87a70eb6 0xe6c10484f900d1 0x2b408e87af0f5a)) (q (w 0x45c546879f10fe 0x5a4255807706f6 0x1d6c3d2872101e2 0x181c20987a70f3a) (w 0x1c0c00e80ed01ba 0xa0a034c003047a 0x279c03488a50d32 0x4dc233846f0092))) (q (q (w 0x144060879b024a 0x17f406a80e3003a 0x3ac14586750d06 0x1d1c39f84130f4e) (w 0x6b43d180130006 0x177c0f386248027 0xc34c8ac10f56 0x1eb422687af0876)) (q (w 0xdec5be8703016a 0x19a44fb8ae106a2 0x2b943cf874701d6 0x4c3d3844b0b9a) (w 0xb241a98a008093 0x154053807280a3 0x1e7a034c15502c6 0x144c4f38a8d12c2))))))) (q (q (q (q (q (q (w 0x3b40788069025e 0x1a0c1fa83f7003a 0xc07583bf0cea 0xb0c1e7843107ca) (w 0x1d1c209875b0f4a 0x4c25580490e42 0x35445d828c80d3 0x3b40868003014f)) (q (w 0x177c25b8522816b 0x160c27440f19372 0xb3c08f87a909da 0x1eac078800308aa) (w 0xb400d8209043a 0x5a403b80950056 0xb241a8884906f6 0x1eb4554870313aa))) (q (q (w 0x1a4315879f15de 0x5043cd812f0956 0x1e9c0248513016a 0xae20980130e8e) (w 0x7040648241108d 0xd4c024802b0512 0x27543d380690592 0x1a402880130956)) (q (w 0x4c3d389d50956 0xae009847b0092 0x5fc46a81b30a7d 0x13b42ea85d10b66) (w 0x95c13c839b0ae2 0x126209829f055a 0x1e8a028c34d0ba9 0x2b9c454873f02de)))) (q (q (q (w 0x22fc00140698f4e 0x207c05783d10a26 0x2be23387a706f6 0x2b3c3cf82e31665) (w 0x10b44b987a9015e 0x1eb45c282410f5e 0xabc55f82570d42 0x1c0c39f8a09053e)) (q (w 0x119c3a3817302de 0x4c1d540af80d2 0x11ec39f816d0e06 0x1c8403480af0f46) (w 0x2be46a8a2e80d3 0x4c581406980d2 0x1e9c39f816f0f46 0x14fa05ac0af0e42))) (q (q (w 0x17540ae85b306b2 0x1a8412182410ba2 0x1a414f8a09157e 0x49c54040b5816a) (w 0xb940e085a50486 0x1a82064c29f0952 0x1e8a078c7210f2e 0x1a407881730192)) (q (w 0xabc50480b50e06 0x269c17240c9853e 0x3c614f89d50952 0x1e8c0b988d50e41) (w 0x282415780c901e2 0x1c0c03487a7053e 0x4c25440c9816a 0x32439f81710f46))))) (q (q (q (q (w 0x1a603480b50e06 0xc5c01e802110b1 0x113413384ad02a2 0xf645082ac8043) (w 0x2af2050c0a11181 0x2d6418940b58056 0x1e40bd40c98f6e 0x45e03b817a81e3)) (q (w 0xc4c24e84b90ea9 0xdc13f87bc824f 0x141738a6082a3 0x2a8c12241558b0e) (w 0x1c8c10f8b4507ba 0x6b604c8b7a82c7 0x2824034825702c5 0x1eda0b1c72f050a))) (q (q (w 0x123452781c19056 0x107c3db41e7806e 0x18d407080a70bb6 0x1a407b81e70516) (w 0x1bc0b1829f0182 0x29a0b1c46708f6 0x161c32b41e78236 0x1f340768197133e)) (q (w 0xa2c10f8635048a 0x6c3b98285112a 0x11fc5278b791532 0x11f458f83cb053e) (w 0x87650481c704ae 0x14e40bd81591019 0x9f211ec01b14da 0x26c0fc82478f1e)))) (q (q (q (w 0x81c03b823d041a 0x2c8444941f98d36 0x9ce3218169047b 0x904039812f02a5) (w 0x16142c3869b03f2 0x8f20a9c29f096e 0x9cc0a9899f1566 0x11fc23d82850382)) (q (w 0x2c7c1e5829f055e 0x87450481c708fa 0x1c3a0a9c16300d2 0x7e63fb872f02e6) (w 0x2c4402a8b3d01d1 0x8740fc8153027e 0x58c23d8b1f1412 0x282a0a9c069053e))) (q (q (w 0x2b1405f41638216 0x29a05fc5290112 0x1bc24683dd1546 0xc6c20989ab017e) (w 0x119c4548b030cfe 0x2fe23b847302a6 0x3dc168811b09ed 0x3341b7411b826e)) (q (w 0x2afc34d85df039a 0xabc52785cf055a 0x4dc10f83150512 0x1cbc3a686e90ec2) (w 0xb0426584c70992 0x2fc03481530316 0x30408d8704817f 0x3360b6806900de)))))) (q (q (q (q (q (w 0x87c4b981150489 0xcbc382811b806e 0x2bd438883a70e2e 0x24b4552833f0e2a) (w 0x22a406682e90502 0x1a4233816d0e1e 0x46c3a040cd88ee 0x1d3c3aa832f04ba)) (q (w 0x2a9419f875315ea 0x1a41748281125a 0x294c0a9874d08ee 0x79c122411b819a) (w 0x1d0401b821f01ee 0x33408d806f0182 0x2fe0a980bf00d2 0x1bc06081250e45))) (q (q (w 0x2fc5a280450e32 0x91205fc15308ce 0x33614e82ad04ae 0x2afc1ce411b80d2) (w 0xc5406d8289022a 0x4bc03b80890f1a 0x5940b48037043e 0x3640858741140a)) (q (w 0x7360b787430e96 0xdc10f811b1189 0x524076811b8e82 0x1a1c03e816702d2) (w 0x5bc0348a99039a 0x30407b811a839b 0x119c0b781cd00de 0x46e0a980bf00d2)))) (q (q (q (w 0xdc10f80cd1215 0x1bc06080f70f6e 0x33605f811b00d2 0x2e944af878f1339) (w 0x22401b81cf092e 0x36409780d3169e 0x224c502816502d2 0x36a0e6ca9902c6)) (q (w 0x1fd4034878d026a 0x80209ac0370f92 0x2d3c07681350416 0x59c0b4812f00c6) (w 0x33454c81cd00fa 0x54c05f84670236 0x1c8c5a28124819b 0x1c64119806f0182))) (q (q (w 0x54c05f8467019a 0x1cac0b68748819b 0x2fc066885d0e1a 0x5c438240bf82a6) (w 0x23f406a40cd8e82 0xdec170411b877e 0xac3d1841300d2 0x27d457887a882a7)) (q (w 0xe0c3d689d7096a 0xac3d1841306ba 0x5c63d38b010006 0xe4c381836d01c5) (w 0xc0a980a30f5a 0x5c43cf87a71602 0x1e8c170828d1176 0x54e03484130056))))) (q (q (q (q (w 0x7ec046855f07a5 0x161c033834b0a0e 0xb74001889f132e 0xdec26687a70f3e) (w 0x2b1a033c2c3057a 0xe143d687030a7a 0x48432480670706 0x22ec25a879d0f4a)) (q (w 0x8e4170837b051a 0x1a4209802b0f46 0x119c024801280cf 0x1d1c0a987af0472) (w 0x1a4209802b0f46 0x54e0d480128093 0x15b418a82350aed 0x182c07e82230272))) (q (q (w 0xbf432888d10db6 0xefc0718469003a 0x22ec1708239014e 0x54c3cd828d1242) (w 0x114c2c58111139e 0x1e94209800308a2 0xac3d180690f3a 0x1e0c19c82c3057a)) (q (w 0x2bc0d9401d8092 0x202057c0490056 0xe3c234892108b2 0xb8411c828d020a) (w 0x1a43ce87a51586 0x23dc49340818f56 0x1e7c1c2807903b6 0x13fc04084cd0b8a)))) (q (q (q (w 0x28ec3c18069096a 0x16cc29d8ab88103 0xce4161808108fe 0x142040c5850b16) (w 0x1eb4028c53d1142 0x11fc01587a30706 0x3f61bd80490026 0x412028c47f00a1)) (q (w 0x1eac27f80671586 0x1e0c024831f0662 0x13fc27d40679476 0x1ea4296853b0f56) (w 0xe34033889f06b6 0x3f43cf80510f5a 0x204381807106f6 0x7451d80af0826))) (q (q (w 0x1243c1801308fe 0x28ec170802b0f46 0xac3d180690826 0x1a3436382aa80a3) (w 0x16d4034838306c2 0xbfc22c851680cf 0x1a411c82a70dd6 0x2b0c3d5852d0ae2)) (q (w 0x1694033879f113e 0xb0c18287ad14f6 0xac3d187a7057a 0xd441a5801d0826) (w 0xa642da85d30a76 0x124009847f00a2 0x29ec2d280670062 0x11fc01587a30826))))))))) (q (q (q (q (q (q (q (q (w 0xb0c14c83050f5a 0xaf400980510b6a 0x7605787a70092 0x2c7c460405181ca) (w 0x7400980510936 0x2cd432f80a080a3 0x14422982e10936 0x1e8c00980690826)) (q (w 0x12416182bd0056 0x7600e874703ca 0x50c48084ed09bd 0x26ec1568207041e) (w 0x3dc053402b84ca 0x1d844c681248093 0x248414640518c1a 0x2540cf820480cf))) (q (q (w 0x11b4426873e80e3 0xa9c1ee846716b2 0x1edc4c485348103 0x2be1c283ea8143) (w 0x2e403a82bd0049 0x960428203007e 0x3aa03aca1302c9 0xe140ed40fd9636)) (q (w 0x1c1401887b70382 0xe1c0944111806e 0x44406b87c1132a 0x19b42b986670d12) (w 0x243c53c84830ce6 0x3b405d81010e46 0x59459480770e0a 0x1eec018816716e2)))) (q (q (q (w 0xdc3e1875f0f72 0x29c401b879b0006 0x2ba080c0c10dce 0x1e6c01887050382) (w 0x92057c0370f6e 0x214549820102ae 0x46a012c20b0112 0xd7450389d508ce)) (q (w 0x3dc487812f0062 0xdc3cd87230006 0xc01280af01ae 0xab2012c0370f76) (w 0x28fc0124085967e 0x3043738a710202 0x2cb409240258b66 0x11ec3a680c114ca))) (q (q (w 0xfbc23382c10316 0x2be2c280030952 0x62c06bc03b1659 0x49406087ba8203) (w 0x1134024872e8223 0x1e9c08080af0826 0x1eea057c5850006 0x180409b811b8dd2)) (q (w 0x294c0c582a711f6 0x40445c84670582 0x13d20a1c8030bbe 0x80c09681d304f6) (w 0xdec11b82070cb6 0x63c165801b0f02 0x13bc28d8a2d0c62 0x161c3d3885b0966))))) (q (q (q (q (w 0x2bc40582c50316 0x1a7c26484cb0b9e 0x201c15486c7051a 0x200c0a187dd0496) (w 0x1daa057c5df0202 0x294c0c580af0222 0x40445c84670582 0x26cc08d40af8bbe)) (q (w 0x289c292831f036a 0x294c262818b015e 0x132c2e782890582 0x177c45c84670992) (w 0x44614f8480815f 0x46e26484cb0b9e 0xb1c2ef88b9015e 0x4b65c880af858a))) (q (q (w 0x22e20a1c0af150d 0xb1c16288db0222 0x63c2c64111891e 0x20043a684e3053e) (w 0x248447d80ff12b6 0x200c1df821f0c6a 0x16cc145828d054e 0x131c262876b0222)) (q (w 0x2cb43dd87a7015e 0x2ac207fc18b0dd2 0x2a5c27087dd0596 0x2bc26384c51002) (w 0xb2c516880a8223 0x2bc16385b911f2 0xe4c0d282ac82a7 0x132c2ea84670462)))) (q (q (q (w 0x1a243dd87a70992 0x54c20984cd01ba 0xaa433381110966 0xa3434f85b31006) (w 0x201c0c586e9165a 0x3fe07f84c702fe 0xa7c1c481370e99 0x1eec3d380ff0512)) (q (w 0x46a07fc18b0dd2 0xb1c07f88b9091e 0x2bc28a40ff858a 0x46e05784ae8223) (w 0x3b41c486110bb5 0x26c43d8169025e 0x62c37487bb0f4e 0x54e080828b0c6a))) (q (q (w 0x6fc0ca81a310b5 0x200c0a9801b0222 0x62c374811b0f76 0x1daa088c1010f4e) (w 0x9a4129812d01ee 0x4043d3818b04ae 0x46e39780ff0fee 0x243408f836302f5)) (q (w 0x65c0a1893f09de 0x6c3d3828d0d3e 0x50e08081110fba 0x78c16585930fd5) (w 0x221407684ef121a 0x50c12b811b04a6 0xa2c14686350d3e 0x65c08887dd015e)))))) (q (q (q (q (q (w 0x1fdc080801b0f4e 0x3c4387411b81fe 0x156c15083ad040e 0x1fdc3d384c9098e) (w 0x201c08887dd01fe 0x3c6080801b0236 0x131c0788afd1001 0x9a2078c0af098a)) (q (w 0x51425689770876 0x199c1b4899506f6 0x138415488070596 0x131c262818b128e) (w 0x4443ee8101015e 0x3fc3fb812d01e2 0x2e414981d28237 0x3c41058a4f03fa))) (q (q (w 0x23d4209858e8173 0xec41c38995095a 0xb401380b90e1e 0xb2c17b80050066) (w 0x150428882c50582 0x1fdc096880b09de 0x1f7408d885b01fe 0x163a013c18b0222)) (q (w 0xe1c256841301ba 0xb14160870f0762 0x1fdc096880b0202 0x150408887dd01fe) (w 0x1fc02c8200805b 0x40c08481231166 0x25dc10582690b26 0xb042778027005a)))) (q (q (q (w 0x3c405782c7058a 0x3fc3fb812d1016 0x9e0c5811b10b6 0x201a016c94701e1) (w 0x200a013c02d004e 0x9e0578027095e 0x136c3dd40338676 0x1a6c14484bb02ce)) (q (w 0x3c43d3818b0066 0x1dc07f87f7025a 0x2bc1124027804e 0x14a2019c0270222) (w 0x104c1fc805981da 0x201c5268145095a 0xa3445d80f1005a 0x216c433837b05a6))) (q (q (w 0x1f740c5876b0066 0x1fdc08082a90cce 0x1fe088802701fe 0x12b4076841307e5) (w 0xb1416083b102d2 0x1f7407f87f70202 0x216c013876b0222 0x1dc016818b0066)) (q (w 0x3b4470402d80fe 0x22ec3b587dd0a52 0x4040888027051a 0xb40c5803310b6) (w 0xb6116802781e2 0x2a52019c4ed046d 0xf6c48d407f8806 0x25d428e40af8586))))) (q (q (q (q (w 0x3c62fb84a68173 0x297207fc10d1529 0xf644d141018806 0x12b2081c0270c56) (w 0x3c2084c0cf13b2 0x42408180cf07fa 0x2c3419b40f18206 0x101425784cf0586)) (q (w 0x41c54a4103952a 0x246c41383128213 0x57c04888ab06f6 0xf6c1bc83730116) (w 0xf2c08682c307be 0xc4081807f079a 0x1fe07880cf06ba 0x29cc1e483df015d))) (q (q (w 0x1fc045815f1642 0x33c0c480f11126 0x135444a40af804e 0x2312081c35d0062) (w 0x59c1e68141020e 0x224c07680af0206 0x1a40cb818901e2 0x33c5bd801b00fe)) (q (w 0xf3203fc35d0062 0x2dec03f86571332 0x1fe07f80cf030a 0x42403f81011589) (w 0x2be0cb82f880ff 0xf9a067c02715a1 0x6c25a81550a06 0x9c59540f1804e)))) (q (q (q (w 0xa2c0c889ea81ff 0x9c4524101864a 0x426013889c8207 0x26aa088c0270c55) (w 0x9c49d411b804e 0x3e013800e8247 0x22006c0270019 0x9c5804009804e)) (q (w 0x50e01389d6825b 0x2bba0a9c02715e5 0x9c40f4155804e 0x56e013815a82af) (w 0x9da07ac02701e9 0x9c528415f804e 0x62e013899282e3 0x11e20c8c027105d))) (q (q (w 0x9c14741a5804e 0x73601389d28367 0x24aa0e9c0270ead 0x9c17441db804e) (w 0x79e01385cc83c7 0x16a20fcc0271605 0x9c49641fd804e 0x876013825e8407)) (q (w 0x16a112c0271291 0x9c283405b804e 0x2b601380ac845b 0x6da11ac02707d9) (w 0x9c4c541b7804e 0x92e0138ae8847b 0x166a12fc0271595 0x9c1404277804e))))))) (q (q (q (q (q (q (w 0x1ae013806a8503 0x10aa141c027107d 0x9c44d4285804e 0x9e0138050851f) (w 0xb0c15e81e702a9 0x1dc3bb853880a3 0x6fc145862903e6 0x1fec103820d0036)) (q (w 0x5563db87a3006e 0x121212cc0f704b1 0x242a14cc289025e 0x10f20aac1551376) (w 0x1dc04482a1875e 0xdc3fd80eb0cd2 0x176a155c7d90f6e 0x2db44c242bd81da))) (q (q (w 0x1edc01b828d1116 0x26c15542c18f46 0x9fc0aa82c10ffa 0x55415587fc8583) (w 0xa82155c2c110f6 0xa8c07587fd0cd2 0x1dc04482ab0076 0xb0443d87d90ff6)) (q (w 0xaae01b84e48543 0xa8616082a102cd 0xa8615082570b21 0x302094c12906d1) (w 0x6fc082412b8256 0xdc15c82b50dce 0x1fc20742c18f62 0xa8c160407f9492)))) (q (q (q (w 0x1e5c07f42c18256 0xae44bc40ff841a 0xdc161c067056e 0xb140ec87b0858b) (w 0x15820ecc2c10fa2 0x7244888495041a 0x7644af82c30f62 0xb0616187b08393)) (q (w 0x257c488855709b9 0x7260ec81c90582 0x1364163c8410551 0xacc0e48787032e) (w 0x7260ec87cf0572 0xa943d8821d0f0d 0x2ba0e4c1c9006e 0x1f441518787054a))) (q (q (w 0xacc0ec87cf0392 0x1f3c1638a2c815f 0x30453b812b0faa 0xa9415c82b30b6a) (w 0x4ae3c380af0fa6 0x1ec43c382a50585 0x714082412b8256 0x161455d87d10802)) (q (w 0x13cc10b824d049e 0x134c26c856f0faa 0x1a7c49086b3145a 0x9ac14682a91176) (w 0x1f2c15c82b50566 0x4ac0f282b70002 0xd7401880af0fa6 0x1f3c1ae80310582))))) (q (q (q (q (w 0x4ac02c824e8003 0x71616287b080b3 0x1dc2a288510801 0x13641b58365031e) (w 0x1a7c33386b309a6 0xad4159828d0552 0x1f4c3e7812b0572 0x71400087c5015e)) (q (w 0x1ec2000c1c50076 0x3ac0e4c0370076 0x876097846483b3 0x93615b82b50b42) (w 0x191c2da868b0019 0x1f4408281b50e02 0x72415c82b5049a 0x4ac0ec86830002))) (q (q (w 0x84c033856e849b 0x72415b82b9049a 0x8740b54067838a 0xadc15a824f01da) (w 0x76434186750256 0x714085815e838b 0x148408d415f8002 0x4ac04d815e838b)) (q (w 0xa5c112406780ce 0x41405c852d036a 0x1acc15c87d10802 0xb143d881c90552) (w 0x19a41b580770256 0xacc03387c503b2 0x1c1c02c81af056a 0xd9416283870f62)))) (q (q (q (w 0xad415980670f8a 0x19a400080af0fa6 0x63ce81d90cea 0x2bfa02cc1111611) (w 0x111412280a70ae2 0x6d4098846280cf 0x3ac24b82870d06 0x46a057c9df0f46)) (q (w 0x83433540b993ca 0x1c12095c48d0076 0xc4103820b061e 0x4c609580370f82) (w 0xee01d81c70109 0x14b41b2866103e1 0xc45988525063e 0xa7413b415f8b66))) (q (q (w 0x109c35e8722835f 0x1b0c33681af0f86 0x1c141c3815f0f36 0x54416982070416) (w 0x944af80310006 0x4ac01b87c11632 0x57e01d80c11476 0x13bc29684350f85)) (q (w 0xe1c0af813103e2 0xc4103820b0e0a 0x16cc09580370f82 0x2c640128151053a) (w 0xabc01d80c11476 0x35a012c0d7053a 0x7ec1b840319376 0x12d413e830912ae)))))) (q (q (q (q (q (w 0x54401880d7004a 0x1c8c12e80f7076e 0x283400187c30f36 0xec06087c11476) (w 0x304042812b006e 0x99404240258076 0x30406b8a3f004a 0x26243db40258076)) (q (w 0xde4d2873c8063 0x192a01dc4ef03dd 0x117c2328047127a 0x108420b89e30632) (w 0x11e0128001077e 0xdac23288870cf1 0x21600089e3085e 0x5dc0be86050ee9))) (q (q (w 0x9424e87e481af 0x4c601280ea8257 0x3720a8c0250515 0x94170415f804a) (w 0xde01b823c82fb 0x9120d7c0011179 0x9415341c7804a 0x1ff447884988393)) (q (w 0x98c30741d98e6a 0x3ac334812883df 0x9411c4129804a 0x84e01283dc83f7) (w 0xe2414481ef0559 0x1c58e87c1025e 0x7b210ec7ad11be 0x520f6c8551202)))) (q (q (q (w 0x1c540b687f111e2 0x563a9821d0e6a 0x119c33a80e70951 0xefc2ed82d10c66) (w 0xbc50a846081cf 0x23cc32086750d06 0x97415688170512 0x1eb409b80e704ae)) (q (w 0xed452d40e7877e 0x8e64fe82259332 0x7b43fe805b01e9 0x97440b8b1f0b0a) (w 0x20843e682550232 0x1cd4003801b0472 0x374344821f043a 0xa9c4a1828b0c6a))) (q (q (w 0x1b8a02dc0250f5a 0x26c142812f0946 0x1c3d6805b02d6 0x2814073801480b7) (w 0x16c3f88753077a 0x56498821d0e6a 0xa2c31a85db0f59 0x5407680e1004a)) (q (w 0x1ff447881ec80b7 0x1dc06d801a81c3 0x1d4c09b8b7506ea 0x9ac402800b00b6) (w 0x400a87ad01da 0x19d44824015804a 0x943f883bd01d6 0x6dc53c881680b7))))) (q (q (q (q (w 0x3ac33a873500b6 0x87458f87f1077a 0x940ec405b804a 0x29e01280a681cf) (w 0x205c094837b0349 0x1dc05384230832 0x16c38a80e702ce 0x2ec58f87f1077a)) (q (w 0x87439a88050ef6 0x16e09e80150fc6 0x3840f6839112b5 0x29a2070c7530ffa) (w 0x46c165836906f6 0x39e3f1840d0822 0x6d415682470d35 0x12dc1c482870512))) (q (q (w 0x34c03b80e70b0a 0x3ac334816516ea 0x9ac10e800b0216 0x16c3a98137002a) (w 0x4a2073c0250f5a 0x104c20c84ad06f6 0xef45ba8077014e 0x2ec00580e70fe2)) (q (w 0x87439a88050ef6 0x16c00a87e304d6 0x1ff447882de81cf 0x16140704119804a) (w 0xe7434486831052 0x1ff442a80dd01d6 0x240408c810b004a 0x16c3a980e70ffa)))) (q (q (q (w 0x96200ac21d002a 0x238a02dc025032e 0x1d400a87c1028e 0x1f040a3800b000e) (w 0x29a41014007802a 0x1d601281f4802b 0x7da06ec02503e5 0x9412940e1804a)) (q (w 0x3ae012825481cf 0x94208cc0010371 0x9413c4129804a 0x6960128ace82d7) (w 0xaa20dbc0250519 0x9415f41b9804a 0x7b600085f083b3 0x19420f9c0010575))) (q (q (w 0x432a41f58002 0x87600085e883ef 0xb3a11cc001116d 0x9400d423d804a) (w 0x91600089f28037 0xbe2123c02505d5 0x9417f424d804a 0x9460128598849f)) (q (w 0x14ca129c0250625 0x9419242558002 0x7ae01281ea84c7 0x25ca13cc0010bdd) (w 0x941cd427d804a 0xa2e000838a850b 0x2332049c0250125 0x941f9428d804a)))))))) (q (q (q (q (q (q (w 0xa960008414852f 0xfea082c0250209 0x9422342a7804a 0xa4601282908553) (w 0x28ca159c02508b5 0x41dd42b5804a 0x9400082d6856f 0x4012837e8573)) (q (w 0x47e012811e8577 0x36e000802501b5 0x12a15fc0250931 0x482025c001004a) (w 0x9402040018002 0x486012821a8083 0x49a10dc0250939 0x940134127804a))) (q (q (w 0x4060128100804f 0x282015c0250055 0x9407840a1804a 0x206012808081e3) (w 0x14aa07ec02501f9 0x9429a42c1804a 0x49601281248587 0x2512162c02509f5)) (q (w 0x9428242c7804a 0xb3601284a08593 0x122167c0250a19 0x940644049804a) (w 0x96601282588193 0x2ba033c02500cd 0x160c12f4025804a 0x2c614e80b0815f)))) (q (q (q (w 0xda12fc35d0879 0x2c07440378b66 0x3a659b807e8017 0x94a111c2230891) (w 0x21040dc42d186f6 0x24f415240398072 0x6e607c83f10472 0x14bc27e81f50d51)) (q (w 0x6c611b81f10362 0x71c09885670985 0x7d612e80f70566 0xe22152c6750261) (w 0x13405b42d78512 0x5cc39840b784e2 0x30c00842df8e22 0x1f9412e87268187))) (q (q (w 0x87610e85ec85c3 0x512171cae316f5 0xdd40d642e58536 0x12c16241ad8b66) (w 0x59c14483b285cf 0xa1c10f812f04e2 0x288c3d64271836a 0xe40f582b885d3)) (q (w 0xd9c19e82528073 0x7ae098866906fa 0x197212ac25503e1 0x2de454c8767034a) (w 0x8c658f823104c2 0xd640398abf0a7d 0x261c0ae85d50b66 0x2a04120824313d2))))) (q (q (q (q (w 0x1ce05f8a09053e 0xa1c0eb81bd0439 0x224097801b0712 0x3bc0d5816902ca) (w 0x176c3e680ed01e6 0x15d405f87590e82 0x5ac14286350ae2 0x1d2c3aa825d02a2)) (q (w 0x1cc42e8b4b0e72 0xaaa0aec06902de 0x2c844b0416b84ba 0x44c07540118022) (w 0x6a089c21f0f9a 0x18d408941ab92ee 0x18440e3421d82a2 0x4bc120c21f0712))) (q (q (w 0x59c15cc0ed0487 0x42175c08b140a 0x4642e8b1f119e 0x59c57588970e81) (w 0x440458a9905d6 0x460b7817300d2 0xbde3a083811189 0x6cc3b081410149)) (q (w 0x5bc17b8b85163e 0x13b408f40a582ba 0x5ec1c183a915fa 0x2e144a5820711ca) (w 0x95c15542f78036 0x3b403b82f70562 0x16140b2816716e2 0x45455f823085ef)))) (q (q (q (w 0x1a41c482410512 0x1a5208ac15f0d12 0x6c22482510b66 0xabc527821f040e) (w 0x124c051829f0c1e 0x2da417b812f022a 0x1a45c28b1f16f2 0x5740528a990022)) (q (w 0x1614015860c814b 0x5bc00888ef02ba 0x2c445904011814a 0xb94005402b82d2) (w 0x16144dc80c300ba 0x21740158b1f170a 0x460b9815d0022 0x296247823310b9))) (q (q (w 0x30c02e80cf0015 0x1cc2c28b851372 0x2940b0802b163e 0x27a4540400b8022) (w 0xae022872a8023 0x26e2022cb1f0a15 0x2b2410e40738b0e 0x9cc04a801b00e6)) (q (w 0x50409f87b71126 0x11458f802b00d2 0x70c3ff40738016 0x1a43db82ab04ba) (w 0x1cc0b280ed0056 0x8ec46b40958016 0x17c02a80950526 0x1cc0b2816702c6)))))) (q (q (q (w 0x224a039c00b163e 0x9ac06c8b4f137a 0x277c09a40959532 0xfc105800b0f6e) (w 0xac3a4816d0e1a 0x15c04a8a990016 0x1f40b480ed02ce 0x1cc3a4816d0e1a)) (q (w 0x12ba01fc00b0056 0xe243fd814f004a 0x2814044801b0a72 0x277c01f816302d2) (w 0x5b438680950f6e 0xac03480730e92 0x74c05c40258016 0x15e012803f83f2))) (q (q (w 0x1ce382816d0e81 0x1740b480ed0482 0xac034812f027e 0x90203ec0570016) (w 0x1a40a68073026e 0x3b402b800b0056 0x2a8204ac07d02ca 0x65c21c874f034e)) (w 0x95c12e81130eaa 0x87c0a881c70c6a 0x29603481e500e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1747451637511462984),(1,1753174),(3,16107331696),(4,1474695),(5,118207701327905),(6,1474699),(7,1474707),(8,9224489050521059172504),(9,14563901494),(10,15101255888),(13,1425454),(14,1777718),(15,59485062437019639940397353020015870024),(16,1121520017105690768),(17,34155954825249060334985233),(18,123159731961889),(19,1008908583193247831),(20,7896134300738774040720),(21,118207701319704),(22,15100747921),(23,1540367976859639830),(24,8265105217606919069754),(25,1657452763560935472),(26,38219666114402621207731180877032571015),(27,132506923581646),(28,264950604278861048916696506402),(29,13872496541113814548536),(30,12349317174),(31,15101255825),(32,9150638968848809320462),(33,102265051635847),(34,1008924524568256608),(35,471006293541822030622522963700111489777670),(36,48384350543897),(37,2211047597099968671261936847208482),(40,132506252320925),(41,129660024460957366941220875),(43,118207701721121),(44,75566571647587286674735313),(45,93696215596118192817561625),(51,75264708460953182474223638),(52,442401),(53,16711950481),(55,14362001441),(56,127005338452103),(57,6862891436130552782873),(58,1360113478899384334),(61,1540145),(62,7932937706448150945825),(63,127008090284239),(64,75566128705014644406411290),(66,2121223767992764310939105142015543998687321222513984421894),(67,1040445877024596103),(71,129208052736139),(73,508960090113040416),(74,7932937704798010220573),(76,9224430509774693851271),(80,594278926599015258521071992864),(81,2040049),(82,37388898560076392068561135584357326870),(83,5906292758),(84,1121528263040417945),(85,118207634554904),(86,16711950543),(87,136905372786868),(88,136904902901941),(89,75264708884344330784014487),(90,15100780598),(91,1414163272303001611),(94,11585037196439035723823),(95,14832304161),(96,1753275),(98,2028471242300489109506482273075206),(99,9261387053266242175160),(100,8264979100319846187040),(102,6862891436133170233377),(106,188022394642454),(107,1612415116274950179),(108,14429937811),(109,30225322453890246868385806),(110,1360113478899417102),(111,16577323062),(112,1360112928808026126),(113,188022394642502),(114,14429839495),(115,1396146674501730326),(116,1040449725315334290),(117,1396146124410372118),(120,4746616225551979141644480711884814),(122,16711950544),(126,47834259308566),(127,132502896484505),(128,8486430094597690875946),(129,15101190297),(130,58830449360938),(132,15101264079),(135,963855542610223238),(136,123709286916303),(139,644071375254192175),(140,264949393471234821048244518918),(141,123709622509772),(142,16175079631),(143,62129386946608),(144,58829241442374),(145,132506252378321),(146,50583373832221),(147,74961665660066904733777952),(148,544983387359035417),(149,74961001311562375147143200),(150,136903762043084),(152,428),(153,126039740485744544300064794),(161,132506923507916),(162,12080775184),(168,432),(169,132506252443863),(170,1085496168090648672),(171,14832836817),(172,1085496717980680366),(173,1117021915305377992),(175,413),(176,968360241749172248),(177,1008924524165546080),(181,544967994196041750),(184,121510599155912),(186,80273610948643),(189,463901001410535438),(190,53332220182560),(191,16846299368),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,99515601338502),(197,16711622791),(198,194620672491619),(200,12081029262),(202,32439284391951),(206,137451571470490),(208,75263233144804136408694817),(209,463901001343385614),(210,508960090381549647),(212,1532061),(213,12349218862),(214,1058472919918043274),(215,2028456387322359838346022978994186),(216,500915584819735427168524935864474682204208),(217,1474731),(219,420),(220,454633859523945113938808465196839636058135),(224,8264979098125117898785),(226,8670983143871089336518),(227,30790016974870),(228,416),(229,82467331956778),(230,1126023616465133777),(231,12483674283),(232,136904902049898),(234,74962034905761082764812440),(236,58830046773327),(237,1013431426757615773),(240,1414190210337841178),(241,123709488226508),(243,123709890822301),(244,1108003719725891719),(245,436892599731879950),(246,1841990940500246534),(247,131953811726448),(248,1657386792527724592),(249,1805998431794724936),(250,544983939262373913),(251,1837523629186318408),(252,15101264017),(253,53332488683552),(254,16175079640),(257,123709488234700),(265,6174728218),(266,1126029114626752651),(269,544988887064903712),(273,481917598875992083),(274,916145452470314473287805091890),(275,1657386792527921232),(276,12081062034),(277,12483715218),(278,74357461319993475571769518),(279,13726043988679308509266),(282,1085495068377948360),(283,1657386792259289136),(284,1012735900393213761052850970642),(286,56630755123279),(288,32439284219926),(289,85216111026198),(290,255045873156951779398740230154),(291,58829241442318),(292,136903627759817),(293,1013431426153570446),(294,58830784872486),(295,7785431122),(297,53332488618016),(298,7464206540632658904486452778106924),(300,11437526309087280939033),(301,9113623926948536598662),(303,100953570727747032017616910),(304,1080977169931051089),(305,26391433527334),(310,7140022271288687504652877993533472),(312,1414226501737865271),(314,1414162721943142426),(315,16711647403),(316,1823990286959992838),(318,544997684231733304),(319,1532079),(320,16175079639),(321,1040455223813529757),(322,66527433523256),(323,32439284351002),(325,14942371661443848871953),(326,747788327911460538984306098190),(327,123709890896079),(328,74962256181087482048905248),(331,463919145969901590),(332,851265548905308207),(336,128657894269024),(337,1974447),(338,343),(339,481941790816600143),(340,4169428079254035374094),(345,544999332492271641),(346,765690008891220007),(347,30225359365397192252907546),(348,85222285074487),(349,15052993577441346977817),(350,1396198901572632631),(351,436897547668365329),(352,8264979100320383057952),(353,72543814246066556087255072),(354,59380809392170),(355,11142315338119445266446),(356,8634112156669644849190),(358,30239925518358),(359,481930244065239087),(360,114905475416096),(363,103907808698394),(365,3383355),(366,103375185313602399407554632),(367,8486186900221437157409),(368,9150512885651294593079),(369,7637740268269564182666),(371,264950301936595051686457032738),(372,131953878499379),(373,113809184743479),(379,5050852352982179319205247427502135),(387,1121531562716233909),(388,9150693078025170075814),(391,13577312602188029493265),(398,436893148279734301),(410,32989308600346),(413,14429659151),(415,75264487703579775886540944),(417,1053968769124950074),(418,15200626076826045120544),(419,111834493805477350249201714),(423,1121523866068074662),(426,1558298802350678045),(431,3948067150369521066031),(436,1504246261309030414),(437,1504245711217672206),(439,75264709168105197135397064),(442,13892968595),(452,32989308706842),(460,70729872118832601561677962),(465,16443211957),(467,9150269686871960772624),(468,136904633983078),(480,247614305056154502556540813318),(482,1058459725174530187),(499,91282533493061170858680334),(500,75566534731581140380541067),(507,1540279456911474710),(511,14430101639),(515,128655411265710),(516,616568497505072731240250622158),(545,12987052816778924843040),(548,481917599077490714),(551,16711549081),(559,190221686292554),(580,12617949363),(581,32040297801453765893636102),(589,11745337483),(591,12987016787981905428497),(599,2015467),(602,1917155),(605,14429937839),(606,24832032869),(619,94018646532151),(627,1504261104783188038),(639,1053944571010342955),(644,1117020816129401039),(647,138000454697009),(649,86322065752118),(653,13208413754460539248678),(655,108207494967665983062753327),(660,11745280145),(668,481917599413035034),(678,1053921482944110608),(686,12483756090),(700,1080987069696835665),(702,1121531561642729653),(714,8855450581309045489808),(723,11812593806),(732,1108004270019084486),(733,96218408689806),(749,1396148323836420118),(757,8671005660219421343883),(766,3547451),(767,129204361674891),(768,1558304301116940314),(769,3350797),(777,247614002861602096447494873094),(779,3187043),(781,1666385744035799095),(788,3547439),(794,3547447),(797,128650914431082),(801,14429569159),(802,1859773),(804,3187015),(809,80273610948709),(811,1035908187906162790),(814,1080944184179867760),(820,3514703),(824,12987052816778052313120),(826,3514711),(833,3514715),(839,96768768532615),(840,1116972981198831736),(841,2039989),(842,1053922586415644778),(847,3449191),(848,1474614),(850,12987016787981905813536),(854,1053944579198673062),(862,1482905),(863,932356186829086859),(869,13577312604388730871887),(873,8855274904080005603375),(878,9150666051479267893455),(885,3416427),(891,9150593984536695742522),(892,137454792704054),(944,12483723322),(947,927821796849270862),(948,132506587619498),(951,6936818046562083356826),(959,1504261104783187982),(962,134156593750204),(967,9113750042583590322314),(968,118210050629785),(969,123709823770769),(971,12147990681),(972,1053969871657287846),(986,8855446057364291846193),(995,1035913683047768091),(998,1396148323836420134),(1003,111834272426525270594928690),(1014,12618036865563303231567),(1036,8855473062466562695215),(1037,9150422813660022513722),(1038,1053968771675086944),(1048,136355549880545),(1049,9150666047630171045977),(1062,126039741057701696976117786),(1063,8633913992795529527434),(1065,11142297321521979711530),(1069,15436513382),(1070,702645114417979425),(1071,11142315338119512449038),(1072,1108003719860527254),(1075,12322888959833724805134),(1077,16644472952),(1078,123709018415257),(1079,132506252411087),(1080,16779108567),(1081,14429667481),(1082,14429659278),(1083,74357461319992925412966534),(1085,13892968602),(1088,1053944579131490446),(1089,3514721),(1092,1666395639640449079),(1093,3449143),(1094,34156102444237646553415709),(1098,837749804301860922),(1099,837755852756664378),(1103,1040449725382910154),(1114,13892788359),(1119,127008090284167),(1120,80273610948662),(1121,13355929156955920621615),(1125,1117015867252219958),(1127,13892821131),(1130,12416393270),(1132,2015419),(1134,11745312907),(1136,1540287703248658454),(1138,98967925956720),(1142,9150670557827942711496),(1149,3416411),(1151,1080977166776803382),(1157,15033860192),(1168,3449203),(1170,1053968770534858922),(1171,12323478996805851987982),(1172,12550815914),(1175,465519862226156918735029543055),(1182,1504253408134668358),(1185,3416435),(1189,1859764),(1190,75566534713553545852207242),(1192,8633913992245169733770),(1193,11142315338119512449051),(1194,1035924132972388494),(1197,1558298802887548957),(1198,13208332681418425950255),(1199,1884387),(1200,13892763783),(1202,1126029114626760843),(1203,1112518315744649355),(1204,1126029114626883693),(1206,111225640025575111036100625),(1208,8634085150470546735193),(1213,131953744543791),(1214,16712130787),(1215,9187586557925245223057),(1217,108203325476540737525571663),(1218,8633913992245169840270),(1220,7896044216647773003834),(1226,12322933991431280402446),(1228,8523413693780991524998),(1230,74357424376962983069401222),(1238,12618009843414642122777),(1240,837755303000948879),(1242,100953940049993599566864398),(1244,135254359793799),(1245,1482928),(1250,1108003719121911954),(1252,16510541959),(1253,15101264077),(1254,1117016417008984216),(1258,15101296841),(1267,190221350682650),(1268,137453718937781),(1276,132502963167313),(1278,1040449725517127830),(1279,114363102093451),(1280,8117522241875204046988),(1281,1126029114627186893),(1282,13892763793),(1284,1507485),(1286,9150548933144977547322),(1287,8634112112688173015079),(1296,74357424381469331744735432),(1300,1108004270018027591),(1306,70730646787495461475434630),(1307,103371643763920228542201935),(1308,8855274878243026100282),(1310,9224435015574619799756),(1313,136354542813341),(1315,100949475365906288218857546),(1317,1228939),(1319,12617900177),(1324,499761),(1327,12765628834749975322653),(1328,9076838540037124898950),(1331,1080981022584717456),(1334,131954013225104),(1336,16779256039),(1339,16779256023),(1344,136351522726040),(1345,190230343336010),(1349,137454658789533),(1350,2028456387322359833842423351623686),(1352,203426093613138),(1356,14429593735),(1358,9187586566172521988309),(1359,9224471047120954818764),(1360,131953744789648),(1365,100949475365906288218857486),(1366,13892796561),(1371,67705232991777178549624849),(1374,15101264029),(1375,16174776465),(1377,128658296299574),(1378,117657945956491),(1380,1035951066040360999),(1382,13892722715),(1386,127007553347719),(1389,1630361895557636173),(1390,1112518315006836906),(1398,1532057),(1402,135254360334537),(1403,1261583),(1405,132506923573449),(1411,1121531562716496025),(1412,9224435015574619824334),(1415,16712032487),(1416,10537255051),(1417,963872585308897422),(1418,12322906970383876218897),(1423,14429692051),(1426,12550643862),(1432,129207784521898),(1433,114363102445713),(1434,11745304711),(1436,74962293200719307437891782),(1437,1116978477548396571),(1441,6862837367098044964922),(1443,136904298914000),(1452,1008908581582118970),(1458,15704948842),(1459,1630361895893065770),(1460,13825900622),(1463,10537345171),(1466,102265051529354),(1468,10537279627),(1469,932341339932147846),(1474,16711590045),(1488,1396217599444344887),(1490,15772475607),(1492,14429667463),(1493,118209245290641),(1494,14832787606),(1495,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e621881db1401 0x3c414681971031 0x79c0918af515ba 0x272c256828308ea) (w 0x54431480b90952 0xac0348095014a 0x3b402b81e50016 0x17c03b802502ca)) (q (w 0x1f40b3806100aa 0x5c444f850880ab 0x54c21b8439046a 0x1d4a02fc39f10de) (w 0x1c42030c71502da 0x227c38b83a704fa 0x12b41a484130872 0x78a03ec2030956))) (q (q (w 0x1d3a03ec07d072a 0x10c403f8b75022e 0x97413e40958222 0x227c3aa874f014b) (w 0x12b41a484130872 0x82404a82030956 0x17c030807d02da 0x94005802b00d2)) (q (w 0x2ea202fc05500ae 0x17c5ba809d0086 0x15602a805703ca 0x29b414d826912f5) (w 0x79421c811b00a2 0x15c0128055157a 0x79414a8a6c80a3 0x94140805700a2)))) (q (q (q (w 0x1d540b6871680a3 0x3940c48a8080ab 0x2af424d8b1f0872 0x9405f84a880af) (w 0x18600a802480bf 0xacc2b882d70ba9 0x18d415e816480fb 0x104c03e8151025e)) (q (w 0x55c1a8807d84ba 0x10e408d805500c2 0x1a402b807300be 0x12ec012800b0056) (w 0x9401f80510036 0x9656482cc8017 0x22540bd8a590711 0x8a44cc89290cae))) (q (q (w 0x22d400d81850302 0x4bc43a805d00ee 0x2404e405190e6 0x21d402e800f00a2) (w 0x1af4034805190e6 0xc7c59840558016 0x19a4123825f0d2a 0x7bc0988a43156e)) (q (w 0x1dc50480ff04ce 0x1af40a281b31296 0x3c0a5809b0ece 0x17402a84bb166a) (w 0x2c35e887310ea 0x81c0bd865680ab 0xa2434a82af174a 0x225410f83890892))))) (q (q (q (q (w 0x2a64576801b001e 0x1a435e80550a52 0x21d402e8077020e 0x2e0058873025e) (w 0x26e202ac20707cd 0x6a02ec0050f1e 0x4bc16b405f92a2 0x1ce5d6840c80c3)) (q (w 0xdaa04ac0070cb9 0xab204ec9950a9a 0x604149892f0ede 0x5040868b7902ce) (w 0x2e659280d90f22 0x1a42061c2eb1181 0x33e44a88c102d6 0x3b4067824305ed))) (q (q (w 0x30c3b388c10156 0x2de454c8b1f112a 0xcd40ef806c8157 0x7b40de832900a6) (w 0xaec07980ef0c06 0x2a2029c13103d6 0x952036c44f041e 0x1a9415b81d7084a)) (q (w 0x217c06e80930706 0x1b0c10388e500ea 0x19c40a8862902be 0xaba03ac1311106) (w 0x1e5c348807505ae 0x36c029816100da 0x230404f814d0016 0x2c7c5bc81750ca6)))) (q (q (q (w 0x2243b3801b1532 0x5a4502812f00ee 0x2de444a80ab02ca 0x2e40228a99163e) (w 0x14e17989c4808b 0x1404382f10731 0x1d63cb8b6480db 0x25c403780490f55)) (q (w 0x1d4399848f0016 0x1d635e8b648093 0x1243a8816f0e66 0x5f44fc82848093) (w 0x1eac024863b04ba 0x83440980750e66 0x293c38983931026 0x5f42368751053e))) (q (q (w 0x2d92043c04903f6 0x1ccc21688150162 0x21e043841300ea 0x1fc21984b50459) (w 0x31a04fc585010e 0x29dc12487cd04ae 0x161405188d90f7e 0x18d43d5880d032e)) (q (w 0x27c043801b02a2 0x1c4c1c981d0810f 0xdec4d682cb1666 0x124098817d0cea) (w 0x25c43f787330f56 0x21e2478075010e 0x1d4423686a50c75 0x57c344858b170a)))))) (q (q (q (q (q (w 0x2d9402480870fc2 0x20540b587aa810f 0x27e03a8733010e 0x27c3df81a90ea1) (w 0xffc15f87e0813f 0x594389813f0d2a 0x3dc3f78b1f008a 0x123c3a8809f01da)) (q (w 0x21c40a842d0f56 0x7ea022c0750e66 0x2054216804908da 0x1d43998045010e) (w 0x5c00c824c808b 0x1340278104802f 0xb7432480008033 0x5f433a80e305fa))) (q (q (w 0x203a024c13103f6 0x1f5a026c7df0126 0xba41a3404f843e 0x5f2043c1c91286) (w 0x13c40fb409f871a 0xf0c1dc83230472 0x354523838309a6 0x19a406b82d30fda)) (q (w 0x6dc34f81310cea 0x5dc07040a98966 0x1bdc16140ab82f2 0x30e1e080fc8173) (w 0x204440a8383054d 0x1f92063c7e5102e 0x6a067c6a50886 0x1fc37b40d98402)))) (q (q (q (w 0xbb40e240db8826 0x28a427340dd80fe 0x110c067881681c3 0x12fc26086ca819f) (w 0x3c613780ea81df 0x1462079c5b31405 0x2da207fc1bb03ba 0x1eca083cb650242)) (q (w 0xed454841139472 0x4562c28a2106de 0xf208dc2a10035 0x2ebc3f2403d84ce) (w 0x4d606d80a68247 0xec209fc1f50e45 0x71a0a0c4ab13aa 0x1143fd414584ae))) (q (q (w 0x27e214809e808b 0x3c60cb80f10345 0x85c17382d90231 0x3ac16484f30442) (w 0x1d7c3dc81970a3e 0x222c3df879b0f7a 0xea08cc1b70d3e 0x1f7c3f282e10246)) (q (w 0x23843d9403b8fc6 0x53615281238f7a 0x65c39182590f85 0x1ecc0118704829f) (w 0x2943e140238f7a 0x2963de87c10e46 0x54e07d848b0c35 0x161c4fe81e90449))))) (q (q (q (q (w 0x133407681530006 0x82c4274153843e 0x82c2d34157811a 0x3a4001408d811a) (w 0x3b40a980bb01f2 0x39c12b855c8177 0x281407687bd032e 0xa046c08d0036)) (q (w 0x3a65d28b0f026a 0x3b40a88635011a 0x3b45668241140a 0x8fc0064135940a) (w 0x6c0d58157149e 0x27fc5ac82d082a7 0x1ef40368895112e 0x157412b80e7032e))) (q (q (w 0x54c0a886350f6e 0x2ab406580ed0116 0x2b340a98539140a 0x2612065c135008a) (w 0x21ec04d837505c6 0x5945d082ac826b 0x14e405e812f0512 0x12c4ae40bd843e)) (q (w 0x282413285888097 0x6040a583ff0012 0x12bc0748955011e 0x36a004c0ed0136) (w 0xb0412d86bd0166 0x19400686bf146a 0x4d400288cf00c6 0x8ac07682410012)))) (q (q (q (w 0x26c1ba812f02d2 0x25a40f8400590f6 0x1f044298393036a 0x257c3de81590da6) (w 0x2638285b30036 0x2c3c00186f70091 0x1ee400484cd10e2 0x57c36181510c52)) (q (w 0x25b43aa40098b66 0x95c50487530dfa 0x1d3a032c1970f9a 0xd540328657163e) (w 0xffc56e831f0666 0x56400d8589039e 0x3c43e3406592be 0x59c14f80ed00ee))) (q (q (w 0x4bc23385d102ca 0x22244f3845f0ae2 0xfa44a6831f077e 0x257c0328a770006) (w 0x54431a81310d06 0x6dc490815f0d86 0x19625785b30036 0x56430b800104d9)) (q (w 0x12c40c6841b083a 0xc25e861b0092 0x1942668871161e 0x4c4441835d0012) (w 0x144400281b71242 0x45c0b440018b66 0x940ac80ed0f6a 0x87c00d895f0ff2))))))) (q (q (q (q (q (q (w 0xa2c0f840098f6e 0x1a5c29687fd0f6a 0x12c40c6852502b2 0x186c44481cf0ae6) (w 0x21c458780030ffe 0x1edc3868009099a 0x1b0c2d980010fea 0x140db892102be)) (q (w 0x1840b240018a22 0x3ac12b80ed055a 0x2012c21f0f9a 0x1af402840018196) (w 0x17840be85891036 0x1f0459c817f06f6 0x13b43de87c30a36 0x462030c01b0a3e))) (q (q (w 0x11a40b4861301da 0x127c1a28077002e 0x28c36987c1051a 0x1344165830100c2) (w 0xd0c28f87bd12ba 0x4c4441815f06ba 0x1ee40db869f0c52 0x17f400d80bd0e0a)) (q (w 0x2662030c1510c6a 0x1241bd800315aa 0x1edc3dc835d02fa 0x99c5504065899a) (w 0x36c03f80a31312 0x12d403080650826 0x6c02280bd0f6e 0x54431a85fd000a)))) (q (q (q (w 0x4d2000c0cb0002 0x1643d892500c6 0x81c0b38299055d 0x18a4163826300ee) (w 0x2dea030c1bf02a2 0x562032c375011e 0x96c1e240b38546 0x21ec0d6809900c6)) (q (w 0x1a3c0b440638b66 0x26604d8065041a 0x144c1578aad0421 0xc7c1aa873f053e) (w 0x37c2d9879b129a 0x259c0b340cb895e 0x107c06a40db8122 0x2584001872101da))) (q (q (w 0x36c06583ff116a 0x19d43d184af12be 0x9d2065c1310d06 0x17f410c82cf08ba) (w 0x9e411140db82a2 0x36c074c187048a 0xb1428e8531065a 0x1bac3ad87a51586)) (q (w 0x1ea40cc81930392 0x1400d84ff00c2 0x1eb43cd80cb008a 0x1c8401e873e8197) (w 0x1a0c465841f12b6 0x1e8c3d281310092 0x1fc00183bf099a 0x763cd835d003a))))) (q (q (q (q (w 0x257c0ac403d8196 0x78201ec03d0132 0x36c07480ff12a6 0x18a42fe86eb065a) (w 0x72408281930332 0x2b0c162806102a2 0x13fc3d4875b0f4a 0xf402280050036)) (q (w 0x7201ec0010f36 0x15e2000c03d0002 0x7614882531756 0x195c44a81970049) (w 0x42c0e58b58807b 0x6d40c0801d163e 0x12bc072878f0b0a 0x190a03fc95f011e))) (q (q (w 0x34c4ce405d80ba 0x17401e810b02ca 0x54431a895f0f1e 0x2664b2821480bb) (w 0x172065c81b0585 0x1fc00d81cf0132 0x16ea02ec95f0b66 0x402e407f8112)) (q (w 0xa7414f802680bb 0x12bc3c7858904ee 0xf2069c00312be 0x204504813d0316) (w 0xf60a88635025e 0x257c2d9809901a5 0x59202ec00100ba 0x12bc0b1878f09ae)))) (q (q (q (w 0x94564801b011e 0x2060a8863512be 0x1dc042830310cd 0x3dc07c8169008e) (w 0x8f41eb80ed01f6 0xefc44488e105a6 0x1fe43ec80810006 0x1743fa87b70eda)) (q (w 0x19a433a86831242 0xdc0008131036e 0x1e1201bc95f0002 0x2cc322894b0746) (w 0x4ec09c81ae808f 0x11a4024884d01c6 0x19d40e483410922 0x2822024c4670262))) (q (q (w 0x5f409381b9028a 0x12f40bb80490256 0x18d449080cf004a 0x5440db86691106) (w 0xc05c821f0262 0x2e9458785b3099a 0x1cac35e890a8093 0x87c02487ff0252)) (q (w 0x2e9458780030172 0xc1a01bc0370002 0x160c28080af04ca 0xde02380368093) (w 0x44c065833b0efd 0x27c00f405d8f66 0x12cc277846b08d2 0x1f7c3ed87e30fca)))))) (q (q (q (q (q (w 0x1dfa00fc1b70d3e 0x63c4a8808180ee 0x25409886690706 0xae446e408581ca) (w 0x7c04280959496 0x2f4012801b003a 0x4c433483ef00ba 0x1140a885fd0c6a)) (q (w 0x1f5c054804c803b 0x12f4063821f083a 0x7400180870172 0x40db8921008a) (w 0x2f400d401d806e 0x1362c28408803f 0x9041c680190189 0x3b40be81fb0672))) (q (q (w 0x1344ce8413025a 0x15bc0728571076a 0x12cc00d819b0ad6 0x1f8c10f80bd004a) (w 0x1ecc3ef87db0eca 0x24840a885fd0c6a 0x8ba00cc585036e 0x1362c5804d076a)) (q (w 0x1342b880e1049d 0x45417d81f30db2 0x1a9420983d515b6 0x1f041a182c30226) (w 0x4c444186690f72 0x72437581b71242 0xb2c083404d8b0a 0x161454e80b10b72)))) (q (q (q (w 0x21604983830826 0x21400380950cb9 0x13405e801b01ca 0x5442fe86350032) (w 0x401b8045003a 0x248402787b28033 0x5c061404d836e 0x106c0dc893d0656)) (q (w 0xb4c5238aab0d4a 0x1ef43e082c30226 0x4c444186690f72 0x5e0db869f01ae) (w 0x81c03b88670361 0x95c09782b102ce 0x106c0dc85db0482 0xe0c07786a507aa))) (q (q (w 0x4c444186690126 0x57c36181510c6a 0x35c00b8087009f 0x162c00c8003009a) (w 0x6dc34f8045003a 0x230a00bc0370002 0x6c56481bf0096 0x1db415087f9103a)) (q (w 0x1a7c02287f50f6e 0x5c0e486eb036e 0x17405c4017806e 0x940c783088033) (w 0x760a88635096a 0x19a400b80190b0e 0x401b80450262 0x86c02788328097))))) (q (q (q (q (w 0x1fc2bc812b02fa 0x9400d818f02ee 0x5442fe8635017a 0x11409886690032) (w 0xdc000804b0006 0x1dfc44b8af68033 0x4c433488bf0192 0x81c019404b8f66)) (q (w 0x12c050844f160e 0x1f0416181130826 0x160c0af86c3008a 0x1f8c28782368067) (w 0xda403b88808097 0x13b416585790096 0x29c41a784eb00fe 0x2f4012801b031e))) (q (q (w 0x4c433484b5008a 0x1b0c0a885fd0c6a 0xcc025c58302be 0x5c01b80010032) (w 0x1edc150801e802f 0x54431a85fd002e 0x6a00bc037008a 0x1e5c02840198546)) (q (w 0x32440d829f157e 0x158a00fc15502fa 0x7c1bd836300aa 0x6c28f895d09da) (w 0x145c0da852d0ed2 0x18a4022832716ce 0x1bac0db869f02a2 0xd0c3de87b30392)))) (q (q (q (w 0xc37b823c803f 0x7e3d987bd003e 0x6c0c7820d0d59 0x11400f80bd004a) (w 0x7e0a885fd0c6a 0x8343b489bb0365 0x7e051801e8067 0x1c8c027c6bd0ec1)) (q (w 0x1f0c00186f703ea 0x83c5a140518092 0x1d8416589bb0242 0x1442c389c914c2) (w 0x12d402287b30546 0x6200fc01f02aa 0x18d42fe801f017a 0xdc000804502a2))) (q (q (w 0x1af45b44017802e 0xde35e885a803f 0x6c028c19700c1 0x1af4019876110b6) (w 0x21cc4d888748067 0x17606f84ae80ab 0x1cfc50489e90d41 0x16cc1298467063a)) (q (w 0x43d188ff0f36 0x191437c407f802e 0x14dc2d9805d02b2 0xa03fc01700fe) (w 0x4bc28989e7021a 0x1cfc03b816702d2 0x1a0c4468327124e 0x1e7c3cd81310cd2)))))))) (q (q (q (q (q (q (q (w 0x1e8c47f87ad008a 0x1c0c21682be810b 0xa7c46a8abf0e42 0xc9c1aa873f1412) (w 0x28c3d781310d06 0x1e7c3d1879b010a 0x400b807f008a 0x5e00780548003)) (q (w 0x5c02ac589095d 0x78a03fc6bd1486 0x11ec008408581e6 0x14b451e40119412) (w 0x12b44e5837b044e 0x257c277827d0826 0x56c185840a8127 0x176c53381cd01da))) (q (q (w 0x1f0401f80150b2a 0x16cc12e8093000e 0x214247807f0056 0x1b0c0a8863512be) (w 0x1e3c039400782be 0x3b40da84a91496 0x541208287039a 0x1ce2d987c31676)) (q (w 0x292c0ad878f10c1 0xa1c0768a67036a 0x1f1c2ed803f002a 0x1cc12e80070f7a) (w 0xac04281510c6a 0x1fc008895f091e 0x21ea003c0550b66 0x2021c0650086)))) (q (q (q (w 0x283c0124065800e 0x5442fe8635017a 0x294209810880e7 0x1400d810300e6) (w 0x5e35e801680ff 0x7c5b2898310d5 0x8e0398022810b 0xc0438085006d)) (q (w 0x1a7c35e8a43002e 0x47a042c07f036e 0x1ecc3df84ef0072 0xe63dc875f0f86) (w 0x8dc27780410fc9 0xad40ff8077040e 0xe40128271031e 0x1b0c0a885fd0c6a))) (q (q (w 0x297c409403982be 0xe43e087530fc6 0xdec098868308ce 0x20440a4039802a) (w 0x1f40c782050fca 0xd44052802504e2 0x19a425481410826 0x5442fe86350262)) (q (w 0x123c042802b00fe 0x5600a837b007e 0x1f1c3ef86011019 0x5423380390f7a) (w 0x1fc098868300ae 0x13bc28f4015810a 0x1cc3e087bd0f86 0x1d42015c1b70d3e))))) (q (q (q (q (w 0x2af4233812503b2 0x28dc2098a0d0952 0x54001803b077e 0x19d4042802b0036) (w 0x1fc0af86e10262 0xe60008065002b 0x12a201dc1330425 0x10e401f8041867e)) (q (w 0x842544057968e 0x14ec02c4021889a 0x16653385b30282 0x2c243c785cb04ed) (w 0x1962d984af011e 0x194014812f0425 0xc4af805908ce 0x8407a80ad00ae))) (q (q (w 0x3dc091402980d6 0x1dc10240598e46 0x9c43eb818f136a 0x6c02c821f004a) (w 0xdec00180870046 0x2b407a802100ae 0x4c433a866900d6 0x24840a885fd0c6a)) (q (w 0xe4011c029036e 0x22c12540298002 0x1f0a01cc3a10f26 0x16601280e704ba) (w 0x2d1a032c20b0035 0x23b2020c4390082 0x7f457d8143074a 0x3dc391407d8a6e)))) (q (q (q (w 0x1ecc3df82970066 0x205402d873280ff 0x1fc028807500b7 0xa8c00d81510c6a) (w 0x14403987bc80a3 0x104c00182a30036 0x1f40fe8281023a 0x16a039c0290002)) (q (w 0x18d40cb814f00c2 0x28c039405b82a2 0x4fc3e140298052 0x2dc05d80d480c3) (w 0x24840558061043e 0x6dc33a86290bfa 0x29b4144813102a2 0x104c03180770036))) (q (q (w 0x42425780111626 0xe428885b30206 0x18201cc0dd0006 0x343c74063941a) (w 0x1ce35e894b0366 0x1c62031c0630005 0xec59d81370252 0xc0e48063043e)) (q (w 0x2e94039801100ff 0x4601c85b3095e 0x6a039c271039d 0x22400d4081833e) (w 0x22604d801a810b 0x6a049c1e50421 0x79401a4095930a 0x2662ff801a806b)))))) (q (q (q (q (q (w 0x6a04dc1e51299 0x293c00d409f966a 0x2960c8801a8143 0x101a054c49b0035) (w 0x23c00d40ab83ca 0x1c6038801a811f 0x6a057c27f0035 0x17400d40b1835a)) (q (w 0x260f2800880bb 0x6a059c1e5039d 0x1400d40b7826a 0x6e021801a800b) (w 0x2252021c00b00dd 0x17aa037cb6f119e 0x2c02a40918122 0xdc16f40558002))) (q (q (w 0x1cc407b816a806f 0x2e640887bd0086 0x2ab4046812f0075 0x54431a81c90b66) (w 0x292046c0010086 0x6e044801b170a 0x59424980ed014d 0xefc18f803d08be)) (q (w 0x23400d809b0012 0x12bc4be81c911f6 0x4021800b0122 0x1d82004c5b300aa) (w 0x54431a80250d26 0x68200dc055032e 0x34a01ecb69003e 0x32046c00b011e)))) (q (q (q (w 0x2c5258ac50d7a 0xea43e3803a801b 0x7242d9801b0f7a 0x154004808d0086) (w 0xefc03340098002 0x19404280d88037 0xee050829d0366 0x1a7c04389830099)) (q (w 0x31c01d8037036e 0x46c02280430016 0x240008019000a 0x3b4120814c806f) (w 0x1dc0b38169025e 0xf40438383136a 0x46c0058019006e 0x1402181310cd2))) (q (q (w 0x1ef2002c0090002 0x17f431a835f017a 0x24015403782a2 0x16c05c403d800a) (w 0x4021803d0066 0xf60048045000a 0x2f4015803300c5 0xae0a885fd0c6a)) (q (w 0x5a450280770519 0x1ecc0cb811901da 0x2f401b87bd0f82 0x17f431a86290146) (w 0x114002803d02a2 0x1600080430012 0x70406688b500dd 0x2dbc05488948013))))) (q (q (q (q (w 0x1edc0e080cd013e 0xde0c2878e8067 0x27c35e800f0302 0x2822007c4af0162) (w 0x217405f8a8113d2 0xec2d9800f007b 0x18d4012818f0132 0x1401d803302a2)) (q (w 0x3c395404d8002 0x26402687ff0252 0x54431a8025031e 0xec019821f0086) (w 0x1458780050002 0xf43bf801e801f 0x2dc02f826100ee 0x63c00e85df001a))) (q (q (w 0x54431a80250032 0xcc01d81310cd2 0x3c022811b0076 0x12a00ec001000a) (w 0xcc007800d016e 0x1400e80490076 0x13c031400f8002 0x7e000800b003b)) (q (w 0x2814041813d006d 0x34049816902ca 0x95c15785db01da 0x9a006ca09053e) (w 0x7c006807f0d7a 0x2cc2d984af008e 0x2c0a88635001e 0x1458780010086)))) (q (q (q (w 0x225c4b087b2801b 0x84c4f38b59064e 0x29c0768165025e 0x2f437b801f8086) (w 0x72431a85fd11f6 0x34022800b02a2 0xc2013c001001e 0x282405e801f04ce)) (q (w 0x17f431a80450016 0x9c0e488fb02a2 0x7e000800f001a 0x2814133806d021d) (w 0x242ae808b155a 0x34013800b0f6e 0x11405e80050002 0x340a885fd0c6a))) (q (q (w 0x99c4c44009801e 0x1ecc5ac855d034a 0x12400587b70f82 0x7c0008027000a) (w 0x18d42fe80bd0012 0x3c006804502a2 0x140348000800b 0x160fa80028003)) (q (w 0x405680470071 0x177c27540098052 0xf8c0c782cb153e 0x444147802501c6) (w 0xc0ea89cd00c6 0x47408486dd0826 0x19d425a8103015a 0x240a886350262))))))) (q (q (q (q (q (w 0x2c4a004c0010052 0x3604480b71622 0x2b408e8011000d 0x7d4399400f8002) (w 0x18405e8815003f 0x40c084800d0826 0x17f431a800b015a 0x10c000800f02a2)) (q (w 0x1c00040098012 0x42003c00100fa 0x1e0038001008e 0x3600080a30045) (w 0x1044bf857d0ec1 0x2a0a007c0010872 0x106411084a9151a 0xfdc00d802f05aa))) (q (q (w 0xc1df80f701fa 0x1ee43d98723001e 0x19d400080090ebe 0x32007c1310d06) (w 0x54003c007161e 0xac406400d8002 0x7f420980510032 0x40038009001a)) (q (w 0x2e01480430016 0x225c00180170e45 0x63c04089e700b2 0x5a404a812f01da) (w 0xe1c3bf807702ce 0x1a0c334803b0e0a 0x2c0a886350262 0x1ecc00387bf064e)))) (q (q (q (w 0xe1c58a400d8012 0xb401f80628023 0x19a400680110e0a 0x1c3df80010262) (w 0x363e080090f66 0xbd4185886d00fd 0x177c2c387991516 0x2403883091062)) (q (w 0x1c25a80010016 0xb2c27687988023 0x1c4c04e8209061e 0x104c0028732802b) (w 0x540fc802d007e 0x2f43f088151026 0x1cc0c78011032a 0x57c3618009004a))) (q (q (w 0x17f431a81310cd2 0x4003800b02a2 0xa0400e4005801a 0x7a005c0050002) (w 0x2c05e881500ea 0xa040fe80030826 0x17f431a80050032 0x16000800702a2)) (q (w 0x8c0108583001d 0x2e000800500d6 0x3639980f70035 0x3405e807110ed) (w 0x87c0128073031e 0xc31a85fd0016 0x8425a804102a2 0x2403580230b06))))) (q (q (q (q (w 0x28c0028001000e 0x8243814005800a 0xdec11b805d03f2 0x4c16d84ad0d86) (w 0x1e6c3d684ef016a 0x143d787a90002 0x2d400981fc800f 0x1e00380050002)) (q (w 0x119c0848a5f0f3d 0x2d439f80130952 0x2609886830f56 0x14000879b000e) (w 0xc03c82a8800f 0x1743cf80570e06 0x1ea400080ad00d6 0x28c00287ad000e))) (q (q (w 0xa9c001400b800e 0x3d43cf805706f6 0x1c3d48001015a 0x28c002800b0f56) (w 0x4940014007800e 0x12a4233873f174a 0x1c3cd80b50026 0x1e6a001c001000a)) (q (w 0x1400180010012 0x2001c1490003 0x16d40004005828e 0x2614a8000800f) (w 0x2005c27b0001 0x24a4000400d833a 0x460608000801f 0x2009c0ab0001)))) (q (q (q (w 0x12241144001815e 0x4e004801301a2 0x434002858700a5 0x1c004800c802b) (w 0x60c0c0800e800f 0x1c002c0050006 0x2c03d81008013 0xc257878f036a)) (q (w 0x1c00a800112be 0x400980091532 0xdda001c011000e 0xbbc54c8875006a) (w 0x1404b8015021a 0x4400380030002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h91 h95 h96 h97 h109 h111 h119 h126 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514618 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4142,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3368⟩,⟨Z330,(R Z1495 u95 95),(R Z2377 u109 109),Z3738⟩,⟨(R u79 Z539 79),(R u34 Z1802 34),Z2678,Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),Z2018,(R Z3015 u121 121),Z4014⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),Z2231,Z3538⟩,⟨Z377,(R u63 Z1566 63),Z2460,Z3789⟩,⟨Z590,(R u45 Z1854 45),Z2745,(R Z3923 u91 91)⟩,⟨(R (R Z964 u84 84) u91 91),Z2046,Z3111,(R Z4039 u91 91)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u82 Z1328 82),Z2259,Z3595⟩,⟨(R u1 Z421 1),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u79 Z647 79),(R u34 Z1916 34),Z2859,Z3945⟩,⟨Z1039,(R u45 Z2077 45),(R u126 Z3212 126),Z4061⟩⟩,⟨⟨(R u65 Z233 65),(R Z1420 u32 32),(R (R u45 Z2299 45) u61 61),Z3680⟩,⟨Z492,Z1777,(R Z2641 u119 119),Z3858⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1962,(R (R Z2910 u119 119) u128 128),Z3986⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1192,(R Z2217 u111 111),Z3399⟩,⟨(R u79 Z334 79),Z1500,(R u63 (R u45 Z2394 45) 63),Z3758⟩,⟨Z547,Z1824,(R Z2695 u84 84),Z3906⟩,⟨(R u82 Z903 82),Z2025,(R (R Z3068 u91 91) u121 121),Z4022⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1285 u91 91) u121 121),Z2240,Z3543⟩,⟨Z385,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799⟩,⟨(R Z614 u80 80),(R u45 Z1867 45),(R Z2750 u119 119),Z3929⟩,⟨(R u18 Z972 18),Z2054,(R Z3118 u128 128),(R Z4044 u91 91)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1334 82),Z2266,Z3620⟩,⟨(R u65 Z437 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u79 Z658 79),(R u98 Z1936 98),Z2877,Z3952⟩,⟨Z1064,(R (R Z2114 u97 97) u121 121),(R u126 Z3222 126),Z4085⟩⟩,⟨⟨Z249,(R (R Z1444 u84 84) u91 91),(R u45 Z2330 45),Z3686⟩,⟨(R Z509 u66 66),Z1781,(R Z2645 u119 119),Z3868⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1983 u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3995⟩,⟨Z1132,(R u98 Z2161 98),Z3317,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4156,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1231 u84 84) u86 86),(R Z2222 u111 111),Z3439⟩,⟨(R u79 Z341 79),(R u96 Z1527 96),Z2446,Z3763⟩,⟨Z565,(R u98 Z1829 98),Z2700,Z3912⟩,⟨Z922,Z2030,Z3089,Z4027⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2250,Z3577⟩,⟨Z398,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2488,Z3805⟩,⟨Z624,Z1881,Z2757,Z3934⟩,⟨(R u18 Z985 18),Z2060,(R Z3123 u128 128),Z4051⟩⟩,⟨⟨(R u1 Z213 1),(R Z1364 u59 59),Z2270,Z3637⟩,⟨(R u65 Z449 65),Z1754,Z2604,Z3835⟩,⟨Z716,(R u98 Z1943 98),(R Z2884 u55 55),Z3956⟩,⟨(R Z1072 u86 86),(R u34 Z2122 34),(R (R u126 Z3226 126) u128 128),Z4093⟩⟩,⟨⟨Z288,(R Z1469 u61 61),(R u45 Z2338 45),Z3719⟩,⟨Z516,Z1791,Z2653,Z3882⟩,⟨Z792,Z1991,Z2965,Z4003⟩,⟨(R Z1152 u55 55),Z2179,Z3327,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1242 57),Z2227,Z3496⟩,⟨Z345,(R u126 Z1536 126),Z2456,Z3774⟩,⟨Z575,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z936,Z2041,Z3100,Z4032⟩⟩,⟨⟨Z158,(R u82 Z1319 82),Z2255,Z3589⟩,⟨(R Z404 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u97 97) u121 121),Z3810⟩,⟨(R u45 Z637 45),Z1905,Z2782,Z3941⟩,⟨Z1027,(R u57 Z2067 57),(R u126 Z3208 126),Z4057⟩⟩,⟨⟨(R u65 Z226 65),Z1398,(R u45 Z2281 45),Z3644⟩,⟨Z460,Z1766,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R Z721 u80 80),(R u98 Z1950 98),Z2904,Z3982⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),(R u63 Z3236 63),Z4105⟩⟩,⟨⟨Z310,Z1479,Z2370,Z3725⟩,⟨Z528,(R Z1796 u97 97),Z2665,Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),(R u126 Z3003 126),Z4008⟩,⟨Z1158,(R Z2195 u59 59),Z3335,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3380⟩,⟨(R u79 Z331 79),(R Z1496 u95 95),(R u63 (R u45 Z2385 45) 63),Z3739⟩,⟨Z542,(R u34 Z1810 34),Z2679,(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,(R u127 Z3049 127),(R Z4017 u91 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1254 57),Z2233,Z3539⟩,⟨Z378,(R u63 Z1568 63),Z2461,Z3793⟩,⟨Z599,Z1855,(R Z2747 u119 119),Z3924⟩,⟨(R (R Z965 u84 84) u91 91),Z2047,Z3112,(R Z4041 u91 91)⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2261,Z3596⟩,⟨(R u1 Z423 1),(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z650,(R u34 Z1917 34),Z2870,Z3947⟩,⟨Z1043,(R u57 Z2080 57),(R u126 Z3213 126),Z4063⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1432 96),(R (R u45 Z2300 45) u61 61),Z3682⟩,⟨Z498,Z1778,(R Z2642 u119 119),Z3860⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1965,(R Z2911 u128 128),Z3991⟩,⟨(R u18 Z1095 18),(R u98 Z2157 98),(R u63 Z3269 63),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1216 96),(R Z2218 u111 111),Z3422⟩,⟨(R u79 Z335 79),Z1506,(R u63 (R u45 Z2396 45) 63),Z3760⟩,⟨(R u79 Z551 79),(R u98 Z1826 98),(R Z2696 u84 84),Z3907⟩,⟨(R u82 Z914 82),Z2027,Z3071,Z4023⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1287 u91 91) u121 121),Z2241,Z3572⟩,⟨Z386,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3800⟩,⟨(R Z616 u80 80),Z1868,(R Z2752 u119 119),Z3931⟩,⟨(R u18 Z974 18),Z2055,(R Z3119 u128 128),(R Z4045 u91 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1337,Z2267,Z3632⟩,⟨(R u65 Z443 65),Z1746,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R Z669 u109 109),(R u98 Z1937 98),(R Z2880 u55 55),Z3953⟩,⟨Z1065,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u126 Z3223 126),Z4087⟩⟩,⟨⟨Z261,Z1447,(R u45 Z2331 45),Z3688⟩,⟨(R Z510 u66 66),Z1782,(R Z2646 u119 119),Z3875⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1984 u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3996⟩,⟨Z1135,(R u98 Z2163 98),Z3318,Z4117⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1235,Z2223,Z3488⟩,⟨Z342,(R u96 Z1529 96),Z2448,Z3764⟩,⟨Z571,(R u98 Z1836 98),Z2706,Z3913⟩,⟨Z924,Z2031,(R Z3092 u59 59),Z4028⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),Z2252,Z3578⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1663 1) 34),(R u57 Z2499 57),Z3806⟩,⟨(R u45 Z625 45),Z1894,(R Z2778 u62 62),Z3935⟩,⟨(R u18 Z986 18),Z2063,(R u127 (R u126 Z3152 126) 127),Z4053⟩⟩,⟨⟨Z218,(R Z1366 u59 59),Z2271,Z3639⟩,⟨(R u65 Z450 65),Z1763,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R Z718 u80 80),(R u98 Z1944 98),Z2897,Z3957⟩,⟨(R Z1074 u86 86),(R u34 Z2125 34),(R (R u126 Z3227 126) u128 128),Z4095⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1470 u61 61),(R u126 Z2367 126),Z3721⟩,⟨Z520,Z1792,Z2654,Z3883⟩,⟨Z795,(R (R Z2005 u111 111) u119 119),(R u57 Z2968 57),Z4004⟩,⟨(R Z1153 u55 55),Z2185,Z3328,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u57 Z1245 57),Z2228,Z3498⟩,⟨(R u79 Z346 79),(R u96 Z1538 96),Z2457,Z3784⟩,⟨Z584,(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨Z937,Z2042,Z3101,(R Z4034 u91 91)⟩⟩,⟨⟨Z159,(R u82 Z1322 82),Z2256,Z3591⟩,⟨Z406,(R u34 (R Z1729 u2 2) 34),Z2541,Z3813⟩,⟨(R u45 Z638 45),(R u34 Z1906 34),(R u126 Z2787 126),Z3942⟩,⟨Z1032,(R u57 (R u45 Z2070 45) 57),(R u126 Z3209 126),Z4058⟩⟩,⟨⟨(R u65 Z227 65),Z1403,(R u45 Z2285 45),Z3651⟩,⟨Z472,Z1768,Z2622,Z3848⟩,⟨Z722,Z1955,(R (R Z2906 u119 119) u128 128),(R Z3983 u91 91)⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),(R u63 Z3246 63),Z4106⟩⟩,⟨⟨(R Z322 u15 15),Z1481,(R u126 Z2371 126),Z3733⟩,⟨Z532,Z1799,Z2670,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R u126 Z3004 126),Z4009⟩,⟨Z1161,(R Z2196 u59 59),Z3337,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1181 u95 95) u119 119),Z2212,Z3390⟩,⟨Z332,(R Z1497 u95 95),(R u63 Z2388 63),Z3741⟩,⟨(R u79 Z543 79),(R u34 Z1811 34),Z2681,Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,(R u127 Z3050 127),Z4018⟩⟩,⟨⟨(R u65 Z117 65),Z1267,Z2235,Z3540⟩,⟨Z382,(R u63 Z1571 63),Z2472,Z3794⟩,⟨Z601,(R u45 Z1860 45),(R Z2748 u119 119),Z3926⟩,⟨(R (R Z967 u84 84) u91 91),Z2051,Z3113,(R Z4042 u91 91)⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1331 82),Z2262,Z3602⟩,⟨(R u1 Z424 1),(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨Z652,(R u34 Z1922 34),Z2871,Z3949⟩,⟨Z1044,(R u57 (R u45 Z2083 45) 57),(R u126 Z3220 126),Z4079⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1433 96),(R (R u45 Z2302 45) u61 61),Z3683⟩,⟨Z504,Z1779,(R Z2643 u119 119),Z3861⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1979 u55 55),(R u57 Z2920 57),Z3993⟩,⟨Z1129,(R u98 Z2158 98),(R u63 Z3270 63),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4153,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1217 96),(R Z2219 u111 111),Z3427⟩,⟨Z336,Z1508,(R u63 Z2399 63),Z3761⟩,⟨(R u79 Z556 79),(R u98 Z1827 98),(R Z2697 u84 84),Z3909⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2028,Z3085,Z4025⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2242,Z3574⟩,⟨Z389,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3801⟩,⟨(R Z617 u80 80),(R u45 Z1872 45),Z2753,Z3932⟩,⟨(R u18 Z981 18),Z2057,(R Z3120 u128 128),(R Z4046 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1355,Z2268,Z3633⟩,⟨(R u65 Z446 65),Z1751,Z2594,Z3832⟩,⟨Z671,(R u98 Z1938 98),(R Z2881 u55 55),Z3954⟩,⟨Z1069,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R u126 Z3224 126) u128 128),Z4088⟩⟩,⟨⟨(R Z273 u2 2),Z1453,(R u45 Z2333 45),Z3716⟩,⟨Z512,Z1789,Z2647,Z3880⟩,⟨Z788,Z1985,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3999⟩,⟨Z1141,Z2166,Z3323,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,Z2224,Z3493⟩,⟨(R u79 Z343 79),(R u126 (R u96 Z1530 96) 126),Z2450,Z3765⟩,⟨Z572,(R u98 Z1837 98),Z2707,Z3914⟩,⟨Z934,Z2039,(R Z3094 u59 59),Z4029⟩⟩,⟨⟨Z139,(R u18 Z1306 18),Z2253,Z3579⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1666 1) 34),Z2511,Z3808⟩,⟨Z626,(R (R Z1900 u97 97) u109 109),(R Z2779 u62 62),Z3936⟩,⟨Z1023,Z2064,(R u127 (R u126 Z3154 126) 127),Z4054⟩⟩,⟨⟨(R u65 Z221 65),(R Z1367 u59 59),Z2273,Z3641⟩,⟨Z455,Z1764,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R Z719 u80 80),(R u98 Z1948 98),Z2898,Z3959⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),(R (R u126 Z3229 126) u128 128),Z4099⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1471 u61 61),Z2368,Z3722⟩,⟨Z521,(R Z1794 u97 97),Z2655,Z3884⟩,⟨Z830,(R (R Z2008 u111 111) u119 119),(R u57 Z2969 57),Z4005⟩,⟨(R Z1154 u55 55),(R Z2191 u59 59),Z3331,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,Z2229,Z3517⟩,⟨Z349,(R u126 (R u96 Z1539 96) 126),Z2458,Z3786⟩,⟨Z587,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3921⟩,⟨Z941,Z2043,Z3105,(R Z4036 u91 91)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u82 Z1323 82),Z2257,Z3593⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u79 Z645 79),(R u34 Z1910 34),(R u126 Z2793 126),Z3943⟩,⟨Z1037,(R u57 Z2074 57),(R u126 Z3210 126),Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1404,(R u45 Z2294 45),Z3652⟩,⟨Z486,Z1769,Z2635,Z3849⟩,⟨(R Z723 u80 80),Z1958,(R (R Z2907 u119 119) u128 128),(R Z3984 u91 91)⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4107⟩⟩,⟨⟨(R u79 Z328 79),Z1493,(R u126 Z2374 126),Z3735⟩,⟨(R Z533 u15 15),(R u34 Z1800 34),Z2671,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z3007,Z4010⟩,⟨(R Z1176 u95 95),Z2200,Z3339,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2216,Z3392⟩,⟨Z333,(R Z1499 u95 95),(R u63 Z2390 63),Z3756⟩,⟨(R u79 Z545 79),(R u34 Z1813 34),Z2690,Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,(R u127 Z3061 127),Z4020⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1283 u91 91) u121 121),Z2236,Z3542⟩,⟨Z383,(R u96 Z1643 96),(R (R Z2482 u111 111) u128 128),Z3795⟩,⟨Z607,(R u45 Z1866 45),(R Z2749 u119 119),Z3928⟩,⟨(R u18 Z971 18),Z2052,Z3117,(R Z4043 u91 91)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),Z2265,Z3613⟩,⟨(R u65 Z434 65),(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u79 Z656 79),(R u98 Z1932 98),Z2872,Z3950⟩,⟨Z1063,Z2094,(R u126 Z3221 126),Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1439 96),Z2329,Z3684⟩,⟨(R Z507 u66 66),Z1780,Z2644,Z3866⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1982 u55 55),(R u57 Z2922 57),Z3994⟩,⟨Z1130,(R u98 Z2160 98),(R u63 Z3272 63),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1228 96),(R Z2221 u111 111),Z3428⟩,⟨(R u79 Z340 79),(R (R Z1526 u32 32) u62 62),Z2435,Z3762⟩,⟨(R Z562 u91 91),(R u98 Z1828 98),(R Z2699 u84 84),Z3911⟩,⟨Z917,Z2029,Z3086,Z4026⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2249,Z3575⟩,⟨Z395,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2487 u80 80) u128 128),Z3803⟩,⟨Z618,Z1875,Z2756,Z3933⟩,⟨(R u18 Z983 18),Z2059,(R Z3122 u128 128),(R Z4048 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1363 u59 59),Z2269,Z3635⟩,⟨(R u65 Z447 65),Z1752,Z2597,Z3833⟩,⟨Z687,(R u98 Z1942 98),(R Z2883 u55 55),Z3955⟩,⟨(R Z1070 u86 86),Z2117,(R (R u126 Z3225 126) u128 128),Z4091⟩⟩,⟨⟨Z275,Z1464,(R u45 Z2336 45),Z3718⟩,⟨Z515,Z1790,Z2652,Z3881⟩,⟨Z790,Z1988,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4000⟩,⟨(R Z1151 u55 55),Z2170,Z3325,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4163,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1239 57),Z2226,Z3495⟩,⟨(R u79 Z344 79),(R u126 Z1533 126),Z2453,Z3773⟩,⟨Z573,(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z935,Z2040,(R Z3096 u59 59),Z4030⟩⟩,⟨⟨Z146,(R u82 Z1316 82),Z2254,Z3585⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u97 97) u121 121),Z3809⟩,⟨(R u45 Z628 45),(R (R Z1903 u97 97) u109 109),(R u126 Z2781 126),Z3938⟩,⟨Z1025,(R u45 Z2065 45),(R u127 Z3165 127),Z4056⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2275,Z3642⟩,⟨Z459,Z1765,(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R Z720 u80 80),(R u98 Z1949 98),Z2901,Z3981⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),(R u63 Z3235 63),Z4103⟩⟩,⟨⟨Z300,(R Z1473 u61 61),(R u126 Z2369 126),Z3724⟩,⟨Z522,(R Z1795 u97 97),Z2664,Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),(R Z2991 u62 62),Z4006⟩,⟨(R Z1155 u55 55),(R Z2193 u59 59),Z3333,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1248 57),Z2230,Z3521⟩,⟨Z353,(R u126 (R u96 Z1542 96) 126),Z2459,Z3787⟩,⟨Z588,Z1852,Z2733,Z3922⟩,⟨Z962,Z2045,Z3106,(R Z4038 u91 91)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u82 Z1325 82),Z2258,Z3594⟩,⟨(R u1 Z420 1),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨(R u79 Z646 79),(R u34 Z1911 34),(R Z2802 u86 86),(R Z3944 u91 91)⟩,⟨Z1038,(R u57 (R u45 Z2076 45) 57),(R u126 Z3211 126),Z4060⟩⟩,⟨⟨(R u65 Z232 65),Z1414,(R (R u45 Z2297 45) u61 61),Z3670⟩,⟨Z491,Z1770,Z2640,Z3854⟩,⟨(R u79 Z761 79),Z1959,(R (R Z2909 u119 119) u128 128),Z3985⟩,⟨(R u18 Z1093 18),(R u98 Z2152 98),(R u127 Z3253 127),Z4108⟩⟩,⟨⟨Z329,(R Z1494 u95 95),(R u126 Z2375 126),Z3737⟩,⟨(R Z534 u15 15),(R u34 Z1801 34),Z2673,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,(R u126 Z3010 126),Z4013⟩,⟨(R (R Z1177 u95 95) u119 119),Z2204,Z3341,Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
