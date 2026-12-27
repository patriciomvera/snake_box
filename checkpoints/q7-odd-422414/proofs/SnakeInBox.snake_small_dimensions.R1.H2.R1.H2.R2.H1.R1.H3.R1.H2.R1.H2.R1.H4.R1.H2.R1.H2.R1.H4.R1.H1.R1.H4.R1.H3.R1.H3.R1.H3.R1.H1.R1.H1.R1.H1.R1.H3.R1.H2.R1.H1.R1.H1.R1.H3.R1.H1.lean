import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2513404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369764960) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 1108004270019068102) (lf 3440927)) (node (lf 96217938911371) (lf 11363716797751741530132) (lf 6510338127) (lf 3440993)) (node (lf 100615582834823) (lf 1876173) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 17044242358287) (lf 100948774286038799349235726) (lf 958517) (lf 1876131))) (node (node (node (lf 13355786375) (lf 131957099724906) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 6510288969) (lf 3522863)) (node (lf 936845489248239752) (lf 828762948696850582) (lf 123709823844560) (lf 3244397)) (node (lf 48929945346057) (lf 117661167575174) (lf 68726792478797) (lf 128653061865496)) (node (lf 18144022437905) (lf 132506252353741) (lf 1693423836420833336) (lf 15369355310))) (node (node (lf 5033385995) (lf 1450033) (lf 14832787611) (lf 3506491)) (node (lf 14161436819) (lf 12416622745) (lf 1876195) (lf 3424633)) (node (lf 32437673615379) (lf 15638012041) (lf 16040943847) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 14430134419) (lf 8658067553) (lf 12482797626))) (node (node (lf 1171471) (lf 3959857203) (lf 12839366271999003951132) (lf 3359055)) (node (lf 47830433718279) (lf 1482909) (lf 9076870068535266164902) (lf 3506559)) (node (lf 12550627467) (lf 7315529805) (lf 132507057660081) (lf 131951999451166)) (node (lf 127005875298439) (lf 1761367) (lf 3482023) (lf 14362001486)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 1108003719927611542) (lf 3178789)) (node (lf 783705509597364358) (lf 1515701) (lf 6375989279) (lf 3162467)) (node (lf 118208171532435) (lf 47834058006599) (lf 130307900334283) (lf 10200834072)) (node (lf 10551960966121102983182) (lf 1712209) (lf 8389566517) (lf 15704809578))) (node (node (lf 11208417415) (lf 97318524510375) (lf 123709622509781) (lf 3391797)) (node (lf 5570224147) (lf 1107986125593821334) (lf 123709823844560) (lf 3408241)) (node (lf 119309428007063) (lf 7047028807) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 53328528777241) (lf 123709085524113) (lf 14020102025498824900700) (lf 138550143057966))) (node (node (lf 13624254603) (lf 62125695688721) (lf 120960373571738) (lf 3178821)) (node (lf 86321931657363) (lf 172627285393450) (lf 1892455) (lf 3187075)) (node (lf 87421711769739) (lf 58829174300683) (lf 1974385) (lf 10940039198)) (node (lf 1368103) (lf 6241820755) (lf 3162371) (lf 12483076154))) (node (node (lf 43433863553039) (lf 3691405331) (lf 16980386013) (lf 3277139)) (node (lf 30238650327047) (lf 1515697) (lf 62129454243913) (lf 86871082516496)) (node (lf 51129237069845) (lf 15906480331) (lf 1085498367919390896) (lf 12214255651)) (node (lf 3288670247) (lf 52232775720983) (lf 3244303) (lf 15435874382)))) (node (node (node (node (lf 1105927) (lf 15705350250) (lf 1105927) (lf 1105927)) (lf 1053937981793255562) (lf 53332287348809) (lf 3211559)) (node (lf 114908697059469) (lf 1499191) (lf 53332287299617) (lf 3424615)) (node (lf 118209782210711) (lf 47834057990151) (lf 1071986469458690218) (lf 102264782405656)) (node (lf 87421510402190) (lf 62127843434569) (lf 16577781943) (lf 16912769148))) (node (node (lf 110511187370119) (lf 131403519221903) (lf 119311441666201) (lf 3473719)) (node (lf 10134659219) (lf 31339772715033) (lf 1053968771944571042) (lf 3506545)) (node (lf 972878684850667656) (lf 14564270279) (lf 139104127639757) (lf 102265050841116)) (node (lf 319523) (lf 1080978823225868432) (lf 16980484317) (lf 117659958689846))) (node (node (lf 11476885643) (lf 11879702673) (lf 1810525) (lf 3293509)) (node (lf 1237015) (lf 12550824107) (lf 1612345848116297766) (lf 3416479)) (node (lf 10537361547) (lf 13758980235) (lf 62129454063665) (lf 10603749406)) (node (lf 56628540203047) (lf 14564368595) (lf 3227907) (lf 131953878499386))) (node (node (lf 25840603750407) (lf 102816485367955) (lf 16980353229) (lf 3424599)) (node (lf 84023517438318590189256710) (lf 680003) (lf 7584161865) (lf 100065222246416)) (node (lf 10537361557) (lf 14027432077) (lf 6644457523) (lf 1335363)) (node (lf 7046897705) (lf 12617996333166656897046) (lf 3211543) (lf 123159664394326)))) (node (node (node (node (lf 4764917767) (lf 16913309820) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5973401625) (lf 3408175)) (node (lf 114908697043081) (lf 1396146674501828630) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 1941613) (lf 123155503644696)) (node (lf 87421510402190) (lf 62128917192781) (lf 7852597305) (lf 11677581358))) (node (node (lf 1812062219) (lf 1071953480082866342) (lf 977398781112287384) (lf 3359035)) (node (lf 12013723795) (lf 3825541145) (lf 827491) (lf 3424627)) (node (lf 17044376608779) (lf 15638077641) (lf 1135039063399366860) (lf 123155772080156)) (node (lf 1368227) (lf 5839151123) (lf 2023663) (lf 126456051843126))) (node (node (lf 24740957921293) (lf 131953275027600) (lf 53332555702301) (lf 3260743)) (node (lf 17044108140551) (lf 1532085) (lf 9076870068535266394310) (lf 3383707)) (node (lf 102815008776331) (lf 5436448843) (lf 13577380161131920359472) (lf 10604027934)) (node (lf 88859811120682653817520134) (lf 14832836821) (lf 3326211) (lf 1876035))) (node (node (lf 87420906365067) (lf 837768498751226002) (lf 123709890928797) (lf 3342685)) (node (lf 118207768879251) (lf 1679561) (lf 128108541542600) (lf 123154966773776)) (node (lf 990878240020267148) (lf 44535523106831) (lf 203416228479026) (lf 14362632278)) (node (lf 58827831877675) (lf 135804250415315) (lf 3375389) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 126458870415456) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 972895731106496662) (lf 3473695)) (node (lf 96217938911367) (lf 12416622771) (lf 6510338079) (lf 3490145)) (node (lf 118207768879239) (lf 1876181) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 10551681742394114621454) (lf 12322848423588720623630) (lf 8389566549) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 138554169589866) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 53332287234073) (lf 3178801)) (node (lf 1204243) (lf 1107986675685277862) (lf 15101296856) (lf 3342701)) (node (lf 48932092846089) (lf 126457260597382) (lf 68726792478765) (lf 131951596797976)) (node (lf 53328528793625) (lf 123709085556881) (lf 1693423835615526968) (lf 126455514972206))) (node (node (lf 5033517067) (lf 26941189365777) (lf 14832722075) (lf 3522875)) (node (lf 7748434236364146507923) (lf 101717040857240) (lf 1908965) (lf 3449251)) (node (lf 32437673615371) (lf 1663051) (lf 16040943791) (lf 131951865233436)) (node (lf 1482915) (lf 117661972979858) (lf 1056881) (lf 12482887738))) (node (node (lf 17043571204103) (lf 3557187603) (lf 12839492372788570325020) (lf 3457359)) (node (lf 47832447000599) (lf 2072757) (lf 9076870067985174806694) (lf 3539327)) (node (lf 6862900449933387776138) (lf 7315628109) (lf 132506789224625) (lf 138549069316126)) (node (lf 819750800901554310) (lf 52232775721043) (lf 3514795) (lf 15033172046)))) (node (node (node (node (lf 1335435) (lf 15435874405) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 1777753) (lf 3195173)) (node (lf 82208726765350394861289480) (lf 12416622741) (lf 1843297) (lf 3309923)) (node (lf 118209782145171) (lf 56630151028807) (lf 131407411765419) (lf 10939990040)) (node (lf 10551960966121102950414) (lf 53331750412365) (lf 138554908639444) (lf 16107044899))) (node (node (lf 13355901063) (lf 97318524510351) (lf 119311441764505) (lf 3359031)) (node (lf 3422773267) (lf 1515577) (lf 1859683) (lf 3441009)) (node (lf 828746454143238280) (lf 7047094345) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 53328528777233) (lf 132505178546321) (lf 1711438235534524524) (lf 102266795671606))) (node (node (lf 10403045515) (lf 62125695672337) (lf 14765670554) (lf 3195205)) (node (lf 117108525703317) (lf 172627285393434) (lf 57731273482311) (lf 3219847)) (node (lf 102815008792731) (lf 12175202411205714526218) (lf 62129722695761) (lf 95668115193886)) (node (lf 30239724216359) (lf 7852433491) (lf 3187075) (lf 15369453626))) (node (node (lf 25840603750411) (lf 3959840787) (lf 15101304989) (lf 3293523)) (node (lf 47830836371463) (lf 1507504) (lf 62129454243881) (lf 9663963152)) (node (lf 10477894764999764770828) (lf 13758980237) (lf 1085498367650955440) (lf 12215148598)) (node (lf 3825541159) (lf 48934106488855) (lf 3375377) (lf 15704342606)))) (node (node (node (node (lf 1543626759) (lf 16107044965) (lf 1543626759) (lf 1543626759)) (lf 1053944578863022218) (lf 6510288983) (lf 3309863)) (node (lf 97316511015049) (lf 31339772698647) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 118209782145159) (lf 56630151012359) (lf 1071986469458493610) (lf 10201096216)) (node (lf 10671571094) (lf 62128917192783) (lf 16577650871) (lf 100067235512366))) (node (node (lf 110511187435657) (lf 96218744414351) (lf 123709622493337) (lf 3506487)) (node (lf 10403094675) (lf 3825655849) (lf 126459139874978) (lf 3539313)) (node (lf 972878684850651272) (lf 15638012103) (lf 139104396091597) (lf 10469531676)) (node (lf 352291) (lf 1728595) (lf 139104597410012) (lf 123157516910646))) (node (node (lf 13624369291) (lf 16174686383) (lf 68725987057749) (lf 3342661)) (node (lf 17044108140563) (lf 12550824091) (lf 1612345848116068390) (lf 3441021)) (node (lf 12550643867) (lf 15772246155) (lf 13577380161132188991568) (lf 10603839518)) (node (lf 56628003266567) (lf 14832804051) (lf 3260675) (lf 138550948364346))) (node (node (lf 43432789794823) (lf 102816619585683) (lf 14832738461) (lf 3490135)) (node (lf 84023517546404981246148614) (lf 811075) (lf 7584161833) (lf 102264245534736)) (node (lf 121506572230805) (lf 15906611405) (lf 203417436569682) (lf 639011)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3277079) (lf 14362124374)))) (node (node (node (node (lf 4765048839) (lf 128658296356966) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 6510288981) (lf 3440943)) (node (lf 792713258540826760) (lf 1396146674501730326) (lf 106390194929469984315408416) (lf 3391851)) (node (lf 31337759301653) (lf 127008023060679) (lf 68727060930667) (lf 10201374744)) (node (lf 18144022470681) (lf 62127843418129) (lf 7047159865) (lf 117659421818926))) (node (node (lf 2885804043) (lf 1071953480082866318) (lf 1008925627905540248) (lf 3391803)) (node (lf 14161207443) (lf 11511025036863824265240) (lf 860261) (lf 3252619)) (node (lf 32437673631771) (lf 14027399305) (lf 16175194347) (lf 10469810204)) (node (lf 1400995) (lf 12470386349580669698066) (lf 2015470) (lf 128655075131446))) (node (node (lf 112710479126669) (lf 1466419) (lf 68725987057693) (lf 3342663)) (node (lf 30238650343447) (lf 1532061) (lf 9076870068535266394278) (lf 3408255)) (node (lf 10671579275) (lf 6241755211) (lf 132507191877809) (lf 15369224222)) (node (lf 100617059360903) (lf 16443449557) (lf 3350935) (lf 15435874371))) (node (node (lf 96216999387275) (lf 1482805) (lf 139103322218701) (lf 3318163)) (node (lf 87421443301511) (lf 1745097) (lf 131957033566408) (lf 15369109520)) (node (lf 1302559) (lf 52232104534087) (lf 2007157) (lf 15033172003)) (node (lf 32438747488267) (lf 119311441748119) (lf 3490077) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 128657893703776) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 1108004270019068054) (lf 3490079)) (node (lf 6420178585566483398790) (lf 1482931) (lf 6376054863) (lf 3514795)) (node (lf 118209782161559) (lf 125358554317000) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 86441664234464075638292494) (lf 12322848423588720590862) (lf 8389566517) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 6510288921) (lf 3277107)) (node (lf 1812127763) (lf 1107986675685277846) (lf 15101296848) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 68727060930637) (lf 138548666662936)) (node (lf 53328528793617) (lf 132505178579089) (lf 2072701) (lf 128654538260526))) (node (node (lf 9597722763) (lf 62125695688749) (lf 14161633435) (lf 3350935)) (node (lf 15944596496403) (lf 1531963) (lf 1941733) (lf 3473785)) (node (lf 10404224881745549475850) (lf 58829174317131) (lf 16040911023) (lf 138548935098396)) (node (lf 1876149) (lf 1744981) (lf 1056865) (lf 117660227125306))) (node (node (lf 25840603766799) (lf 32439284424723) (lf 15101305045) (lf 3490127)) (node (lf 30238650327059) (lf 2072733) (lf 1908841) (lf 83572547584016)) (node (lf 1286173) (lf 14027432139) (lf 1085498367919587536) (lf 11677319203)) (node (lf 1035923583015338118) (lf 48934106587207) (lf 3547567) (lf 827470)))) (node (node (node (node (lf 1335443) (lf 15436914790) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 53332287348821) (lf 3309861)) (node (lf 82209907356971112272592904) (lf 1482901) (lf 53332555800609) (lf 3342691)) (node (lf 100615985488007) (lf 43435608825863) (lf 129207851638955) (lf 95667712540696)) (node (lf 10551960965571011592206) (lf 62127843434573) (lf 134705476960436) (lf 16107462768))) (node (node (lf 13356032135) (lf 131403519221931) (lf 123709622509769) (lf 3408183)) (node (lf 5570256915) (lf 31339772813337) (lf 7181492323) (lf 3457393)) (node (lf 972861642219094152) (lf 7047159881) (lf 139104396091627) (lf 95667980976156)) (node (lf 53328528744465) (lf 132506252353681) (lf 1711438235534524508) (lf 12214362166))) (node (node (lf 11476787339) (lf 62125695639569) (lf 14765605018) (lf 3227973)) (node (lf 954862087250813074) (lf 172627285327898) (lf 57731273482279) (lf 3375485)) (node (lf 10671595675) (lf 12175328511995280900106) (lf 62129722695729) (lf 100066161770526)) (node (lf 56628540153895) (lf 6241853525) (lf 3195139) (lf 126456320278586))) (node (node (lf 43432789794827) (lf 92484965266054652776169490) (lf 16980353237) (lf 3342675)) (node (lf 47832447049751) (lf 581699) (lf 7047274569) (lf 10939924496)) (node (lf 10478164982626875818004) (lf 14832771277) (lf 1085497268139327664) (lf 12482723875)) (node (lf 3825606697) (lf 52232641470487) (lf 3490065) (lf 16107044942)))) (node (node (node (node (lf 2617368583) (lf 16108003440) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 53332287348761) (lf 3309867)) (node (lf 114908697059465) (lf 30239992635415) (lf 106390194929471084095537184) (lf 3178857)) (node (lf 7896026202252887867526) (lf 56630687883271) (lf 1062978719843958954) (lf 10201186328)) (node (lf 10671571086) (lf 53331750412305) (lf 135805122822326) (lf 102266258800686))) (node (node (lf 109960827576454) (lf 131403384971407) (lf 123709622395033) (lf 3522871)) (node (lf 12013707411) (lf 3825655833) (lf 128658163130530) (lf 3359091)) (node (lf 1269787) (lf 13490512009) (lf 1080994218402152652) (lf 10469621788)) (node (lf 417827) (lf 5839167571) (lf 1056863) (lf 12214640694))) (node (node (lf 13624500363) (lf 132503030849681) (lf 53332555767837) (lf 3162439)) (node (lf 30238247673875) (lf 12550758555) (lf 1612345298024710182) (lf 3539325)) (node (lf 102815008776339) (lf 128656552321162) (lf 13577380161132188991536) (lf 117658348077086)) (node (lf 56628540137479) (lf 16443416787) (lf 3285391) (lf 14362001475))) (node (node (lf 43433863667727) (lf 837769598330101922) (lf 16980353181) (lf 3539287)) (node (lf 87421443301523) (lf 630857) (lf 108807456308923179341512744) (lf 9664315408)) (node (lf 121506572181645) (lf 44535523139655) (lf 203417436569650) (lf 1335374)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3490073) (lf 15369683030)))) (node (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 53332287332377) (lf 3457327)) (node (lf 936845489248256140) (lf 1396146124410372118) (lf 123709890961617) (lf 3457387)) (node (lf 31338296188951) (lf 118210990497927) (lf 62129722712141) (lf 15369175064)) (node (lf 18144022470673) (lf 62128917192777) (lf 1693423836420964440) (lf 123156980039726))) (node (node (lf 5033287691) (lf 1071953480082833550) (lf 1008925627771322520) (lf 3440955)) (node (lf 12013756563) (lf 12416639157) (lf 893029) (lf 3375481)) (node (lf 32437539397651) (lf 15638143177) (lf 16175194343) (lf 15369207836)) (node (lf 1466531) (lf 14430150867) (lf 1056893) (lf 131953610063926))) (node (node (lf 112159850864778) (lf 32439284441139) (lf 68725718556701) (lf 3162443)) (node (lf 47830836387863) (lf 2072763) (lf 8781695141208057757862) (lf 3441023)) (node (lf 12550660251) (lf 7315497035) (lf 132507057856721) (lf 126454441230366)) (node (lf 127005875364007) (lf 14564368533) (lf 3416479) (lf 16107044931))) (node (node (lf 87420906365063) (lf 3825639475) (lf 123709890863261) (lf 3375457)) (node (lf 100615985504407) (lf 1876169) (lf 1925227) (lf 126453501706256)) (node (lf 18144022454295) (lf 43435743043599) (lf 1024117) (lf 15033720928)) (node (lf 58827831894059) (lf 135804250415255) (lf 3359007) (lf 138552827412566))))) (node (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 1108004270018969750) (lf 3522847)) (node (lf 711647915559436422) (lf 12148170901) (lf 6376054815) (lf 3539297)) (node (lf 100615985488019) (lf 1630279) (lf 131407546245323) (lf 86871619387416)) (node (lf 10551960966121102983190) (lf 12322848423038629232654) (lf 8389566549) (lf 15704342563))) (node (node (lf 13355835527) (lf 1360112928808026126) (lf 5973286937) (lf 3309875)) (node (lf 3422740499) (lf 1107986675685179542) (lf 15101264080) (lf 3375473)) (node (lf 101715094462601) (lf 5973286983) (lf 68727060930605) (lf 86871887822876)) (node (lf 18143888220177) (lf 132506252353737) (lf 68727329366109) (lf 131953073193006))) (node (node (lf 11476770955) (lf 62125695688745) (lf 14765670602) (lf 3547567)) (node (lf 29139004497941) (lf 32439015923739) (lf 2007269) (lf 3539321)) (node (lf 87421711769747) (lf 58829040082955) (lf 1080995317913796782) (lf 10603487262)) (node (lf 15302295714) (lf 5973385299) (lf 8657969249) (lf 123157785346106))) (node (node (lf 43432789811215) (lf 3959873587) (lf 15101305037) (lf 3162451)) (node (lf 47830836371475) (lf 138550948823196) (lf 7584161895) (lf 85771570872336)) (node (lf 51129505521691) (lf 14832738507) (lf 1085498367919587504) (lf 11678277678)) (node (lf 1035927981061849222) (lf 48934106587159) (lf 3383707) (lf 1876046)))) (node (node (node (node (lf 89070240874630) (lf 15704342629) (lf 89070240874630) (lf 89070240874630)) (lf 837765199679471754) (lf 5973401685) (lf 3326245)) (node (lf 82209907429036952849072136) (lf 2007221) (lf 53332555735073) (lf 3359079)) (node (lf 118208171532423) (lf 56630687948871) (lf 1071986469458690250) (lf 100065759117336)) (node (lf 87421577519247) (lf 53331750412361) (lf 16577781975) (lf 16912449571))) (node (node (lf 84122371432583) (lf 97318524477583) (lf 123709622509721) (lf 3424567)) (node (lf 5570453523) (lf 3825655861) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 972878684850667668) (lf 14027399367) (lf 132507057873101) (lf 100066027552796)) (node (lf 1335331) (lf 1008921229187940496) (lf 1711438235534458972) (lf 12214452278))) (node (node (lf 13624270987) (lf 11216124826914660876304) (lf 14094516378) (lf 3260741)) (node (lf 954862087519248530) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3391869)) (node (lf 10537361555) (lf 15772262603) (lf 62129722499121) (lf 102265185058846)) (node (lf 30239724199943) (lf 7852466261) (lf 3219847) (lf 128655343566906))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 14832803997) (lf 3359063)) (node (lf 47832446984199) (lf 614467) (lf 7047274537) (lf 95667175669776)) (node (lf 10478164982626875817996) (lf 15906513101) (lf 7852417075) (lf 12483584058)) (node (lf 7046832169) (lf 12617996333166656897094) (lf 3522833) (lf 16912449614)))) (node (node (node (node (lf 4764852231) (lf 16912449637) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 5973401673) (lf 3359023)) (node (lf 114910844559503) (lf 1396146674501828646) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 7896026205551422750854) (lf 98530627489893313900199942) (lf 1071985919098699946) (lf 117657945423896)) (node (lf 10671538318) (lf 62127843434513) (lf 7852597337) (lf 11677491246))) (node (node (lf 109961364447366) (lf 792729753094504590) (lf 1008925627905638552) (lf 3211577)) (node (lf 10403111059) (lf 3825639449) (lf 1876069) (lf 3391859)) (node (lf 17044376608787) (lf 14564335817) (lf 1135037413930598604) (lf 117658213859356)) (node (lf 811043) (lf 5704933395) (lf 25636634718) (lf 15369420854))) (node (node (lf 15944059559947) (lf 16174686353) (lf 68725987057741) (lf 3211591)) (node (lf 47830433718291) (lf 102816283967642) (lf 131407143297191) (lf 3359103)) (node (lf 10671579283) (lf 1679437) (lf 13577380161132188794928) (lf 123155906297886)) (node (lf 88859811084653856798556166) (lf 14295916693) (lf 3293443) (lf 15033172035))) (node (node (lf 81605370723237347941498886) (lf 819754100241744018) (lf 139103322218709) (lf 3244381)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 132506789404873) (lf 117657408552976)) (node (lf 14832345237) (lf 44535523139599) (lf 203417436438578) (lf 14362001443)) (node (lf 58827026571307) (lf 119311441748167) (lf 3244315) (lf 126458199326806)))) (node (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 25841409253391) (lf 5973385241) (lf 3506479)) (node (lf 936845489248256136) (lf 100617327796375) (lf 123709823844560) (lf 3178861)) (node (lf 31337759301641) (lf 127008023044231) (lf 62129722712109) (lf 126454038577176)) (node (lf 53328528793629) (lf 62128917192721) (lf 1693423836420964408) (lf 11677769774))) (node (node (lf 2885902347) (lf 1071952929991475342) (lf 14832787659) (lf 3473723)) (node (lf 14161240211) (lf 12416639129) (lf 958565) (lf 3408249)) (node (lf 32437539397643) (lf 14564270217) (lf 16175194287) (lf 126454307012636)) (node (lf 1859747) (lf 14295916691) (lf 8658067569) (lf 138550679928886))) (node (node (lf 112160656171146) (lf 3691421747) (lf 68725718491165) (lf 3342667)) (node (lf 30238247673863) (lf 16980074677) (lf 9076843046387410583718) (lf 3473791)) (node (lf 12550627475) (lf 6241787981) (lf 132507057856689) (lf 128653464518686)) (node (lf 127005338427527) (lf 14832803989) (lf 3449251) (lf 16912449603))) (node (node (lf 96217938927759) (lf 7852204085) (lf 6510338135) (lf 3408225)) (node (lf 118208171548823) (lf 1745101) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 18144022454287) (lf 12322848423588720623686) (lf 958549) (lf 1876003)) (node (lf 58827026554891) (lf 135804116164759) (lf 3408159) (lf 15033213024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e37c82490f39 0x20a61c9848106fd 0x20ae17682f3099d 0x20b60d881b709a1) (w 0x1a3a417c3370609 0x1b642fe48318db2 0x20d6361861a9067 0x1c7a41bc4e71005)) (q (w 0x10943914839884a 0x20e4401483b900e 0x20f636186c09073 0x20fe36086c30d55) (w 0x185a420c4310609 0x1b0c34048438db2 0x211624c86818d82 0x19f2423c4e70b39))) (q (q (w 0x16da419c18b1066 0x1af2424c5e70dae 0x1b042d0484b8db2 0x1b6433e46c18bbe) (w 0x213e36c86d6909b 0x1264428c5b70cfa 0x215636c863890a7 0x215e40e839f0df9)) (q (w 0x135442cc5e10d25 0x213e42786bc90b7 0x212c315485d8b6e 0x8c027800e9097) (w 0x21861b2882e90bf 0x1b5c431c6d90d4d 0x219e2db855910cb 0x1a82434c5e50c0d)))) (q (q (q (w 0xbdc294864d0d76 0x17b634285ec8a53 0x1a9a435c1d10441 0x1b842db486d9086) (w 0x16dc2f286e290df 0x1abc30146078c0e 0x7f411148718c3a 0x21d6088819890e7)) (q (w 0x21de2de85890b55 0x21e61978337080d 0x21ee016831b03c9 0x101a347c8630d1d) (w 0x159243ec5bb09ae 0xf44430487f8a5a 0x113422584a3094a 0x19dc35d864c9103))) (q (q (w 0x16ea230c46105ee 0xb040e346778b26 0x1b3c368867e9107 0x221e2c785ba910b) (w 0x65a444c0ff0325 0x3fc3d8488b81fe 0x3a446c19301fa 0x3fc096488f8ef2)) (q (w 0x2040074891885e 0x22563c9876b1127 0x224e3c888930f51 0x1d8a44bc5e70d99) (w 0x1a14341489985ca 0x198e35786629137 0x199244ec3a7094d 0x177c31746658d0a))))) (q (q (q (q (w 0x2286368863a913f 0x1e4400745ff8bfe 0x22963be800e9147 0x194a453c76f001d) (w 0x22a630782f70bb6 0xc1236ec6dd0b6d 0x210223bc47b08ee 0x178430e447b8856)) (q (w 0x1f82455c2251083 0x1fc2456c7e308fe 0x22b4457c481090a 0x22ce0c980ff1163) (w 0x1f8245ac2ab0535 0x1d5245bc753090e 0x22de45b8489090a 0xc1445cc781001d))) (q (q (w 0x22f60ad800e9177 0x12143bc88bf82ae 0x230e36c862a9183 0x18ca462c5930549) (w 0x181414d88c78bc6 0x131426385b29193 0x19c636186709197 0x19ba466c3f30c02)) (q (w 0x233e35e866f8db2 0x17f62ac88630bf9 0x16ca431c89f0c01 0x2346182858d06de) (w 0x1b7a3b5c76b001d 0x18762db861d0d5e 0x3f409548d3844a 0x179431048d5857e)))) (q (q (q (w 0xc1246bc2250c43 0x99c14e48d988e2 0x1ecc20987b091b7 0x237e36886ce91bb) (w 0x71a2f1c5e30c09 0x119418248e185b2 0x1fd43bc88e091c7 0x71a473c7c511cb)) (q (w 0x22023c8c8190f22 0x23340c248e99196 0x1fd43bc81c6830b 0x23b632482f691d7) (w 0x176e0e085db0c1d 0x183e2ee86b70aed 0x64a477c0810329 0x23ce0aa88f181ea))) (q (q (w 0x23d6243847f0ead 0x23de3e3847f0f89 0x1e6247cc3c10809 0x6f415448fb8102) (w 0x228431648fd8372 0x240614e82cb11ff 0x99c165490384ce 0x241e0ab8192920b)) (q (w 0x1b643304909820e 0x1d8a485c67d0cc3 0x198c301490d8b7a 0x1df440081c68c07) (w 0x20d641a862e921f 0x6f41514911844a 0x5dc06749138372 0xa8a0bbc28d07be)))))) (q (q (q (q (q (w 0x23340c54915850a 0x5de0588176922f 0x246609981310946 0x244c0ee8915038d) (w 0x2cc0b880ce9227 0x24640c983dd051a 0x245615f80fd11aa 0x24663cc84890e95)) (q (w 0x246e0ee854509c1 0x156248ec4e709a5 0x1d9c007468f8d1e 0x164c47e800e8ecf) (w 0xf7c0b980ce91fb 0x1dd400741738166 0x1fc42418754923f 0x12b43af48f591ea))) (q (q (w 0x248e25688049243 0x1d22143c287019d 0x62a492c77d0906 0x792438c22510e2) (w 0xce427c41e58372 0x1cfa493c5690ace 0x24a63e6875d0276 0x1814370c6850dc1)) (q (w 0x24ae303818a8c0b 0x3de07b82730549 0x9ce19b833d0ad5 0x14e2356c5e10d59) (w 0x1a62496c4c506de 0x24be35e86998db2 0x65407d80f51179 0x7f41664931832e)))) (q (q (q (w 0x4d40ae87c71267 0x24de23f87e2926b 0xecc2014939890a 0x1b0c35c493b860e) (w 0x159c1b78536927b 0x139441b88070ad6 0x1ad42f386bd0b3e 0x20042da85b90aea)) (q (w 0x15f44028803095a 0x13404d493f9012 0x94c3ce4047808e 0xa5c41b81d1100e) (w 0x177435e862d0b3e 0x24fc35a86b70bce 0x200c25685b50aea 0x2506404857d100a))) (q (q (w 0x164c4a1c2890585 0x1df444189390fe2 0x1b6435a49459002 0x251e28c85668db3) (w 0x113c4a4c36706a9 0x15f42d6494b8896 0x253e1de8304929b 0x254635b86d10c59)) (q (w 0x225e2d688970d69 0x254e2da82670aea 0x255624184810ea5 0x116c4a94957928a) (w 0x256e14482e692b3 0x1af24aec6bd0b45 0x1344a4495f90aa 0x57416b844f0896))))) (q (q (q (q (w 0x96c13383b30f86 0x1c524a4c5750ae6 0x1af42d084251106 0x12b44a486b50bce) (w 0x163c3d787e90afa 0x1f843f387eb0b26 0x24e415585b50eea 0x220e4ab89450902)) (q (w 0x1f0c4a4c15d0329 0x179c35a857504ce 0x1c5421285a10d7a 0x1fa42be84ad1262) (w 0x1fac2c9858f0f5e 0xaac2da87750fc2 0x42400749618902 0x131429b4963821e))) (q (q (w 0x24e4441896092cb 0x22f2441c94512ae 0x65c0ca80b7021e 0x24e646f86be917b) (w 0x1fba483c109120d 0x220e4a284811106 0x25161138835052d 0x25124abc835044d)) (q (w 0xb5a4a2c26703fa 0x13410849618422 0x17224b3c2d70423 0x430489698d92) (w 0x7dc0ff896b8382 0x251447087c692db 0x2386030877d1002 0xbdc20e857f0b41)))) (q (q (q (w 0x3c40ff8505068e 0x19242e685f30002 0x19642e585cf0baa 0x6418b86550cae) (w 0x135425d82ed0652 0x18bc348829b09a2 0x17742ef86bd0d36 0x185c30c861b0bce)) (q (w 0x120c23f84810b6a 0x5743a940f1895a 0x120c24087c305ae 0xd1e24087c283ff) (w 0x3c411381f303fd 0x6d4030894504d2 0x1faa078c8e104b6 0x173e40281ff8902))) (q (q (w 0x10942d040f181e2 0x904264893e8bab 0x18bc2ef861b044a 0x17ce03080f1052e) (w 0x172c30485810381 0xf2c0f783bb0cce 0x15d426882f1097e 0x9dc05184ad0af2)) (q (w 0x57416b81bd050a 0x18b42ee86b70522 0x6cc31885e10d26 0x11fc112821503e6) (w 0x177c30d82270be6 0x18407882970c5e 0x89c0ff81fd068e 0xa5c31785df0c36))))))) (q (q (q (q (q (q (w 0x28e2f9806101e2 0x1d8c490857d0ae9 0x17cc24180a303ff 0xa5c31685dd0d6e) (w 0x1b4435b40a381e2 0x1d5c24487e281e3 0x252a32ac9550be7 0x1a4e0ab86598782)) (q (w 0x22bc0408083114a 0x247a470c7e30f3a 0x23ec3cc80830d26 0x23ee08481928d27) (w 0x238424086931159 0x28e051893f8caa 0xa624b7c6d90d79 0x24fa4b8c57512a2))) (q (q (w 0xa62051c0a303a2 0x1af431685a107d2 0x1ad435b85e70bba 0x212c2d043e98b6a) (w 0x15dc1f683e30532 0x1f8a1f1c5b507d2 0x200c2c783e9915e 0x12043f043ed8146)) (q (w 0x163c3f446b588fe 0x24fe24086b50d6f 0xfb24b9c0d10325 0x1ff2051c0a3127e) (w 0x164c3d743ed8afa 0x25d624080a3127f 0x1f824bbc1fd044d 0x25d6240847f12ea)))) (q (q (q (w 0x1ecc4bcc59307d1 0x64a051c0a312ea 0xad438c4975820e 0x15d44a8829c92f7) (w 0x177431d893492fb 0x64c12082250c32 0x238407f81d105d6 0x200c2c987b300c2)) (q (w 0x1c642f988050b1e 0xfa42c987b3056a 0x1d4a49ac0a31106 0x120410d86938d26) (w 0x24c095497f8906 0x3c07c80b305d6 0x12c4928707010a 0x3c0e182e6810b))) (q (q (w 0x2140ae8157029a 0x256439a40858096 0x12040ae814d068e 0xd1e0b8812a8167) (w 0x4c416c83dd019d 0x1c1c1a381630256 0x1400e80230166 0x25fc2418883010a)) (q (w 0xad414884c90b2a 0x21602589350146 0x1c52059c33f0069 0x220e3a983479166) (w 0x220a492c47b0261 0x24d42418481010a 0x1fbc25680a3056a 0x1f82042c9350902))))) (q (q (q (q (w 0x11fc24080850d6e 0x15f43f74085926a 0x1ade2be87628147 0x12043f580a30109) (w 0x24fc3f04085926a 0x120423f80851107 0x17240004085926a 0x1b0436945c98b96)) (q (w 0xfb42d682b5084a 0x6522e5c7fd0b6a 0x84c11f46c1829a 0x2140ca88f4926b) (w 0x240e0e88902927f 0x172a4acc8df0d51 0x1de4498871708b6 0x172e36087370ffa))) (q (q (w 0x1e6c4bfc2530ad5 0x7f41c487fb09ca 0xb3424d88470b3a 0x177431c867f0d7e) (w 0x16b436686cf0bce 0x16443fb857d084a 0x57447b85cb0f62 0x116c0d4893f026a)) (q (w 0x1ff449887170e6e 0x16e43f887f90ef2 0x21447a86c10b6a 0x15f415a83e28937) (w 0x15f42bb45cb84ce 0x23d60ab88a48cff 0x23de14d884b0b45 0x126e45789370935)))) (q (q (q (w 0x24c631d86d10c31 0x8fa49bc2670531 0x24fe2dc81b90376 0x24d649f85b91269) (w 0x1eba4c0c0071179 0x20224c1c7b30902 0x112a4c2c7ef0902 0x8fc3cc498782ba)) (q (w 0x113c0e481d100aa 0x4241ff829b123e 0x66431580d1021e 0x1f0c35e815d0bce) (w 0xad421289530b42 0x1cd438a84ad08b6 0x16e424087eb0fd2 0x26262be858f0b6a))) (q (q (w 0x22944c5c055089d 0x664087810907fe 0x99c3e3815d05ae 0x1c6415a894104b6) (w 0x2614360888b1312 0x163c2c980851306 0x25ec2d040858936 0xa6a24dc40b08f6)) (q (w 0x2142f9494183a2 0xb3a042c08512aa 0x744113497b84ce 0x17962f286429313) (w 0x190e2da845b0b59 0x1b0439a87ef0afa 0x179c36689550902 0xad41a3498d8c72)))))) (q (q (q (q (q (w 0xd1a4c7c9550902 0x17521a3c9550902 0x263c4c283470afa 0x18e42f386bd0b6a) (w 0x3c0418798868f 0x1340dd834702ae 0xd1e4aa8481131a 0xd1c11381d10fd1)) (q (w 0x18640f984810b1e 0x2634030863b0bba 0x22b624088ac868f 0x22b22eac2b50ba9) (w 0x42448f4347868e 0x120402681930046 0x262c00748ad92aa 0x664087810907fe))) (q (q (w 0x6ec4aa88ad915a 0x263605d83c29317 0x25ec09a898b0fc1 0x7cc23f8481068e) (w 0x255447d86b4868f 0x6ec45686b49317 0x5743e148ad92aa 0xd1c4aa8481115a)) (q (w 0xd1e23f84811106 0x12ca441c1d109a9 0x64a456c1bf0982 0x12043ba898b10be) (w 0x1ad42c788ad0a2e 0x2142dc834712aa 0x12043ba89630332 0x163c456851706a6)))) (q (q (q (w 0x1ad404285b9068e 0x2154366434792aa 0x190c4c5c2cb10bf 0x5343e1873504ce) (w 0x15f41a3813502ba 0x1ad42c98983130a 0x16a21a3c9550902 0xb5c3e3464388b6)) (q (w 0x22f235ac25b04ce 0x22bc24d8403004e 0xecc223834f0fc6 0x1ae42d6857708a2) (w 0x179c2ef86bd0d9a 0x99c16586390c7a 0x20043be80850b6a 0x16aa24dc3471012))) (q (q (w 0xd1c4bc46b98a32 0x229408783e8915f 0x25561a3815702b6 0x1ecc4aa857d0935) (w 0x56c3e388a5115e 0xd1c404815d02ae 0x126e1a385f3026a 0x1df4457c9630325)) (q (w 0x1f8c244875712ab 0x145a4bcc3470936 0x25e44c2c04d009e 0x2142dc858f115a) (w 0x99c2be83e292f3 0xd1c4bc83e887c7 0x26361ff898c92f3 0x26322f9c3470be5))))) (q (q (q (q (w 0x664227844d07a6 0x263624d89790be6 0x26341a9896307d1 0x126c4bc85f30332) (w 0x21604283470efa 0x22ba1a3c4e70b45 0x22c41a984810eea 0x201c296851087d3)) (q (w 0x894113882703e6 0xa5c31785df0c36 0x2142dc879d03a2 0xd4c1f489548937) (w 0x11ec38c43e99162 0x9c24d8403056a 0x22b4030807d0106 0x258c2c788031002))) (q (q (w 0x2294222834f0efa 0x1f1c133805302ae 0x1ecc32a83e902ba 0x16ca24dc8b10b26) (w 0x126c45e45f38af6 0x126e32a88b10efa 0x2492317c63b12f5 0xad40078715003a)) (q (w 0x260c3f3834f02ae 0x22c42c98963032e 0x120432a83e900a6 0x1fb2457c2ab0936) (w 0x14442d1852d09ce 0x18ac2f3820f0d7a 0x100c0e8840b052e 0x99c04180270f32)))) (q (q (q (w 0x5740ab87c3001e 0x65c4c187e9088a 0x2142da85b9115e 0x258c2c788ad0b26) (w 0x14c24d84810eea 0xfa632a88b107d2 0x16ca24dc8ff052d 0xad438b462b8a5a)) (q (w 0x83c041800e915f 0x258c0c9815d02ae 0x145c0dd88bd009a 0x24962c785b9115a) (w 0x6524aac2670af1 0x12ca4bcc051009a 0x11b446c498d8b22 0x195449288b091b3))) (q (q (w 0x7444a243e987d2 0x15cc28c85f2924b 0x259c16f82768be7 0x25160af844a85bf) (w 0x18fc357c6af0d39 0x263e14785b292cf 0x16e411f802903cd 0x24d4028823e9323)) (q (w 0xa3c2c649358b72 0x110c17f83690b66 0xfa404283550fce 0x22f24c9c48100a6) (w 0xb323bec6550efa 0x1df2281c50312ce 0x14642d9477d9326 0x19543be8194917b)))))))) (q (q (q (q (q (q (q (w 0x264e368869a8efb 0x26560cc83ff089d 0x265e4528481123d 0x26540ad81571302) (w 0x14023bec6550efa 0x22c24b3c2cd12ce 0x3d4007477d8efa 0x1794164499581f6)) (q (w 0x266e27b85649333 0x212436c86d0445 0x267624087c305ba 0x2144ce82dd0f8d) (w 0xb7e2c982de933b 0x267e3e184810f8d 0x1dbc4d0c15d05ad 0xb7a4d1c655037a))) (q (q (w 0xfa4042899f02ba 0x2164d1877d0caa 0xfa42e781fd1339 0x22c447d865485bf) (w 0x18642ee862e933b 0x19540ab899c8c5f 0x8460dd8210933b 0x267e40184810fd1)) (q (w 0x177430c89a39312 0x267a4d2c97b0c76 0x4d40c949a7924a 0x184007810f134a) (w 0x2142c989830b1e 0xfa432a877d0422 0xffc0c949a58436 0x1954025804f089e)))) (q (q (q (w 0x4d44bd49a98efa 0x1774385863b1166 0x26244928619056a 0x26a44d287890f0a) (w 0x26744c18211010a 0x19541f4821b05be 0x163c2c9877d00c2 0x1b2433340859162)) (q (w 0x2384240869285bf 0x5ec1f488b1010a 0x1972042c77d0caa 0x20c48f43e98d92) (w 0x64c02581570f32 0x13942d1465d832e 0xb5c0dd89608ccf 0x1df62da83468d27))) (q (q (w 0xc8a459c51b0b5d 0x238620484050662 0x1a44282837b09a9 0x186c2ee85df0d36) (w 0x12b40fe82270c32 0x177e28d855686f7 0xc12348c6c30d21 0x119c223469b88ce)) (q (w 0x25860ab81988d87 0x15924cec3670895 0x10b418249a589f2 0x25bc2d049a98852) (w 0x26b64d484029357 0x15f42d0896f0aed 0x14542a088ac935f 0x26ce23389a89363))))) (q (q (q (q (w 0x155411084cd0a01 0x178435386190d3a 0x18ec31f85e70bba 0x16d428d82cd0c72) (w 0x119434d45e183fa 0x235e46b86c68d3b 0x16d413388970aed 0x26de47f8298936b)) (q (w 0x8fa2f9c5f309fd 0xd4c22749b98416 0x26f643685569377 0x235e0e888d70ef9) (w 0x3a4dfc1e50551 0x904175470b8e16 0x25ec13389b69383 0x270e14482ea936f))) (q (q (w 0x7f44db49c584b2 0x44b48648936f 0xad44db464985ee 0x1c543f587990f86) (w 0x150c25849698f5e 0x9944b544b18a8a 0x1a3c268426584ba 0x1a3e2da84e703a2)) (q (w 0xcdc468c8d105cd 0x70c3c084a50946 0x5740a688bf0882 0x26d43b749b7877a) (w 0x6ec0de857d05ae 0x1dbe007876b1146 0x27144dac3a70609 0xb5c17349c7838a)))) (q (q (q (w 0x1e402689c704ee 0x6543b7800b0102 0x1144235846908ce 0x4441fd84a70946) (w 0xef41e089b70326 0x1e40ca476f8766 0x14f40ad83b1136f 0x42419783231176)) (q (w 0x16e420284a70802 0x258a4e4c46708ca 0x113c0c98195009e 0x27244d48781117e) (w 0x22ea3c0c76f08ce 0x14c0ab83370852 0x112c25284a306ca 0x1dbe3b78781088e))) (q (q (w 0x26a44e388cb05cd 0xe844e288d08f03 0x110425287810602 0xf440c9815d029a) (w 0x9c2048407085a 0x43c0cb808300fa 0x128a3b7c5b90ede 0x10e43c0c4a706da)) (q (w 0x16ca45fc2f905fe 0x234618283db0a6a 0x258e0ca80b7032d 0x25c4e3c95b05d5) (w 0x1fd424287e6812f 0x235e15a88d69393 0x1fb43cc87af0fd2 0x235c38b49cb8e2a)))))) (q (q (q (q (q (w 0x1e6c3fb87fb0f62 0x28412089cb090a 0x2724182833f00be 0xb5c04b84a70816) (w 0x150c29d850b0112 0x11ac23483550a82 0x113c225836708ca 0x41c07a80b900c2)) (q (w 0x55c0c981950176 0x25e3b780050012 0xbec25288610945 0x247c242888e867f) (w 0x110c0c9802306cf 0x272404b804f067e 0x22a40e0433f8ede 0x25c1e1844e8a17))) (q (q (w 0xcfe19f82fb0ede 0x7f412483971379 0x14f43fc87fb0a36 0x1ec2454c5b50a82) (w 0xb2c0e8825b0552 0x179c30b8639044a 0xe5c27385590d4e 0x185e2dc85b50492)) (q (w 0x88c28c82410ad9 0x177436686190b5e 0xb3431c863b0bce 0x129c0fe8451067a) (w 0xe9c3fc85e7894a 0x1fea31cc5b50a76 0x22a43fb86390c2e 0x9403e879b0dee)))) (q (q (q (w 0x223c3fe87c50106 0x18404b876f0fc2 0x5740c7815b026a 0x99c3d74617867e) (w 0x18ec165825b0552 0x17762dc86190bba 0xb2c20c895f0ef9 0x2454155825b0e2a)) (q (w 0x7443d782a70552 0x7f43f585410fd2 0x9242ee8223044a 0x63c09a80610b72) (w 0x74012815d0f86 0x1f437a80830f32 0x12140ad8097123e 0xe9c2f387ea8bbb))) (q (q (w 0x1e642ee87ed0a76 0x247c3f787c30106 0x25c2da8617090a 0x5740ad813500c2) (w 0xcdc251433f867e 0x185e23485e7894a 0x17743f6433f867e 0xf6c2d945dd890a)) (q (w 0xd941e184468c73 0x12941d8863b85fe 0x235e1e884469153 0xe8429d830506aa) (w 0x223c03e88a892bf 0x22040ad895f012e 0x272419f84a50946 0x56c4af85dd0ede))))) (q (q (q (q (w 0x272425284a31102 0xcfc34e833f0ede 0x1fe219fc76f1392 0x1bd22eec7eb090a) (w 0x1e6a454c6f7090a 0x1fb24afc799090a 0x1dd24dec7fb090a 0x1dd64ca80fb1182)) (q (w 0x1dbc25280970c75 0x43448187b08c77 0x121446087c50fee 0x1eba481c0d1026a) (w 0x1fbc38a810d0b96 0x240c48f87e10f86 0x150c283895f0b66 0xf6c22383550a82))) (q (q (w 0x1dd431d830507a2 0x25c25284a3066e 0x6540ae815b032e 0x172e3b789c9067e) (w 0x7443f4854112d1 0x3ec3d782671202 0x25c48f87c3021a 0x6540ae815b026a)) (q (w 0x86c19f819701a2 0xcf419c84a68c77 0x150418284b509be 0x240c3bc80290056) (w 0x16e431d84851182 0xcfc0ca815d032e 0x119c232876f1392 0x99c4c5463b8b96)))) (q (q (q (w 0x146c3d887758b5e 0x23043fe87c5021a 0x1de609a85b5090a 0x43428d87750f5d) (w 0x1de448f87c30fde 0x14fc2a189bd0bba 0x1144234863b12be 0x4d40ad815d0b96)) (q (w 0x25c19f8195032e 0xc8204bc5b50ede 0xe7c24c433f8662 0x18ee34286b08b97) (w 0x1ac620483310809 0x61a3b7c99d089d 0x12923bac48701ba 0x213c2d047798746))) (q (q (w 0x240e2be884f8b6e 0x12ca4b4c8510929 0x14c1aa44b38b1e 0x14da029c44b088e) (w 0x146c27f453786e6 0x8419a80369317 0x10d42198304806f 0x2656272856a866b)) (q (w 0x61a4cec3a11369 0x21142d149b58276 0x1c12422c4e7084a 0x6224e5c6e5033a) (w 0x1d4302c5b70c0a 0x273e298850e939b 0x19ca31dc63b0d05 0x231e14c8683918e))))))) (q (q (q (q (q (q (w 0x61a4e8c3930aa5 0x1262466c0ed119a 0x1b8433949d3871e 0x16da370c3f30b6e) (w 0x116c4b449d58db6 0x1b3c36886da93af 0x16a436dc5b70d9f 0x194e32982f693b3)) (q (w 0x124a4edc6cd0b55 0x19ca36bc6d7109a 0x3b437046738d0a 0x21362f286e28dc3) (w 0x18d24eec5b7059e 0xa6437186358c8e 0x13c0ca49df8b6e 0x38c15a89de93c3))) (q (q (w 0x1004015840493c7 0x16dc36785aa8057 0x27602f809c8d9f 0xa724f2c2ab05d5) (w 0xc8c20049e78c6a 0x102c20049e98056 0x27b642e884693d7 0xa8c152802903c9)) (q (w 0x27c6076818693df 0x27ce1b9836f093d 0x133a432c8650b6d 0x193417b49f589ce) (w 0x154c4ac85a88c9b 0x136c01683208b53 0x13ec26c49f789b2 0x1b0e1a786c293f3)))) (q (q (q (w 0x111a328c65105ed 0x86429449fb869e 0x1b5e36b85b68a53 0x16da4fec161089d) (w 0x3b414c484d909a 0x1e8c4f687a693ff 0x280e29d89a49403 0x1282426c84d0595)) (q (w 0xf6425344a18712 0xc3c4144a05894a 0x64c0258196940f 0x282e03381889413) (w 0xa1a377c0670ddd 0x6f413c40b5816a 0x78e0dc81e284f3 0x1632143c4c70b15))) (q (q (w 0x6fc25a44c7898e 0x9de0de8276896b 0x84a107c1bb041d 0x6e40f342138376) (w 0x9d60de827483cf 0x13ea29ac4c50a69 0x131429c44fb8986 0x13e626184f88a73)) (q (w 0x26322c5c5911235 0x6fc258458d837e 0x12ce0df84b28963 0x211a43dc1b910f5) (w 0x12ec27a48478b86 0xc66176831889eb 0xd2a1a6c2ef0699 0x6cc102434b85de))))) (q (q (q (q (w 0x9b60da826c840b 0xeea295c4bd0a55 0x6cc10143bb85e2 0x7660d881d88407) (w 0xc5a0ebc1b103ad 0x6dc257431785da 0x17562e285d4895f 0x264248dc0811371)) (q (w 0x171c2e5493f927e 0x244e17489128b97 0x71a4c6c4790945 0x163c43e49918376) (w 0x25b60d9896c90fb 0x2422c5c51089 0x176400045d78bae 0x17362e680008bb3))) (q (q (w 0x22e8c5d10001 0x18240e040018ba6 0x182630581c08ba7 0xa020e0c60d0381) (w 0x192c17b42818c52 0xbde32782f68c17 0x16da306c6e30b6d 0x1b4414045b78dbe)) (q (w 0x17d634285f48503 0x17ba2fdc6850bf5 0x1b2434445ef8c8e 0x173636585cc8c53) (w 0x182a304c6cb0c11 0x1aec2e8460b8d96 0x191e35d864c8ba3 0xbda000c6a50001)))) (q (q (q (w 0x19ec33542f78d4a 0x175e33d85d68c97 0x1762326c67b0ca1 0x6e400745d98c8a) (w 0x70e0e1800e8373 0x3a0dfc1bf001d 0x6ec00741af835e 0x6f60de800e8377)) (q (w 0x3a322c771001d 0x1e14007464f8e92 0x19ae3c6800e8ca3 0x3a33dc72b001d) (w 0x1bb400746858f12 0x1e00381c6801f 0x71a005c00b038d 0xbcc257400d801a))) (q (q (w 0x130425a41c78972 0x12c626084b0895f 0x27c225ac5431235 0x16444894689890e) (w 0x1aee24386e08d4b 0x1b2620b840f0c99 0x2692365c4f90ad5 0x1c0de46d192ca)) (q (w 0x114425246df8016 0x13b4277850a8dc3 0x1405d89be89db 0x2405f86928dc7) (w 0x1cae43285568ddb 0x1d262d088cf07e1 0x16ea3b8c1350329 0x25942b247858a7a)))))) (q (q (q (q (q (w 0x3ac07385d88f13 0x1140bc478d8316 0xe0a467c149032a 0x1bbe1c483ad0dde) (w 0x5e4058828d0199 0x11f43bc40b18326 0x244e4ac85aa819b 0x2c00680070ecd)) (q (w 0x246e15a884e8ecf 0x112a395c51b0e55 0xfc44acc1350766 0x27c61b284469373) (w 0x61a506c6070ee9 0x16ea507c86f0bc6 0x1b6c2d64a118a82 0x1d2607187489427))) (q (q (w 0x238a50ac24113c9 0x34420348e38f42 0x286607183f0942f 0x1d2250dc0250371) (w 0x16442dd4749856a 0x221a50fc53d143b 0x238c2514a218a7a 0x28962a08a1c9447)) (q (w 0x262a513c07d032d 0x15f42568847125e 0xc3c0338184925f 0x1b3e28d86ce830b) (w 0x1bba303c6071415 0x1e4a377c86f0cca 0x280448d8541143a 0x5c4b5491b8afa)))) (q (q (q (w 0x9ac13082150076 0xb341c1837f09e6 0x19942a985570596 0x183443786a70bca) (w 0xb7428c87951092 0x1e7c48d87a90b66 0x1d963d387650f2e 0x1d94500c3890949)) (q (w 0x111c1a1879900a6 0x278a3b2c44b026a 0x1d923c9c79304ce 0x16443c94a298816) (w 0xdfc3ca830f0f46 0x1d2c2dd866502ba 0x12941c486ef10de 0x112c3cc80530a76))) (q (q (w 0x28a4377c4470686 0x10cc1ed879b0e1a 0xc14511842907a2 0x257a3a5c8e30f42) (w 0xc143a584a30852 0x142a3a5c8e30f42 0x15623c9c5270a4a 0xaac2cc82eb0482)) (q (w 0x238e12c82ea8f47 0x1a9c35e87a30b45 0x25ca3d1c6bd0b3a 0x21942a94973826a) (w 0x28a628d85529447 0x16ca515c0dd1255 0xd0c2234a2d8a6a 0x1b8e06086e2945f))))) (q (q (q (q (w 0x238a518c28f098d 0x28c42d94a33857e 0x28d632b83189463 0x136a3b3c7a10ecd) (w 0x1b5a51bc4e50392 0x7c427a46d78726 0x28ee07f84049473 0x1a8a51ec2e30ecd)) (q (w 0xf6431c46a38bb6 0x167a51fca310c73 0x2906279855903da 0x284a521c8df0b59) (w 0x13dc26c4a458afa 0x291e18d853d0b1e 0x159a524c1c70ae9 0x15aa525c5690672))) (q (q (w 0x95c2b44a4d84ae 0x29462be85aa949f 0x294e1af835b06fd 0x168252ac14d0895) (w 0x1d9a51cc59d1472 0x146c5284a5785c2 0x28f651e87a894a3 0x15d42b980af0775)) (q (w 0x14bc1a7850e815f 0x296e170800a94b3 0x1cb622d8a570e59 0xd3252bc25705d5) (w 0x29761c2837f007a 0x21fa396c72d1479 0xd8c294487f8a76 0x14a627385530ab2)))) (q (q (q (w 0x297e1b1835b09fd 0x275446f894d1479 0x14b4527472d8e5a 0xc6c2004a3d8a76) (w 0x29860ae8192949f 0x584531c3530899 0x299e1a1838294cb 0xcce271833309b5)) (q (w 0x101a534c58f1421 0x9da535c58f063e 0x29be16b8a6d850a 0x21fa538c31d0609) (w 0xf0a43fc337067a 0x1b0c539c44d017e 0x29d617f8467069e 0x127c21a86ef0e19))) (q (q (w 0x1bbe17d87a1133a 0x1c3453bc3350945 0x1d2c37787a10eca 0x1d96396879d0f36) (w 0x16aa53cc0bd0549 0x71c34586c90a4a 0xdfc18783e50ae6 0x1e5c3cf840b0942)) (q (w 0x237c33287650afa 0x1b744ea886f127a 0x111c1a186ef0f4e 0x1e743a584fd0f36) (w 0x114450944a18e5a 0x1e8444046c98afa 0xf0c05f872d0f3a 0xa1c36484a10ddf))))))))) (q (q (q (q (q (q (q (q (w 0x1e7453a874b05f6 0x1292143c7a90e5a 0x1e8417f84a1933a 0x1bba364c72d0f3a) (w 0x1b243a5805305f6 0x16aa364c72d0f3a 0x1b243d386ef8a36 0x1e944ea88df0afa)) (q (w 0x1d9622885ac8d93 0x275446f857d0d92 0x1e22143c7a9050e 0x14642b646c9867a) (w 0x1e7e48d87a48f2f 0x4ca376c0c10dd9 0x128a0bbc13102ee 0x1e223d2c4a10852))) (q (q (w 0x246e17c853d09ee 0x284e22583b30aed 0x1e743d087a5050d 0x1e743a584670e5a) (w 0x10b444e4a7b8e5a 0x1cb43ce828714f6 0x16ac28d879e94f7 0x128c205842f0e1a)) (q (w 0x275446f87a70afa 0x29f61a1844c8f3f 0x1cb43ce879f050d 0x237c3b28a7b0f52) (w 0xa1e3d4857d13aa 0x1d2c1b782ff1461 0x22723cfc5e7094a 0x11a43cf4a7b90fe)))) (q (q (q (w 0xa1e396879d050e 0x2fc396c3550899 0x1e7e02983c30012 0xc1253fc3b314a9) (w 0x14e2237c47308de 0x16ea239c50f06e6 0x43c5354a818a76 0x214642884969507)) (q (w 0xfa652e83e911d9 0x16ba52ec14d0325 0x221622d8497110a 0x78a542c0610329) (w 0xd0c2f94a87805a 0x17ce225844d0766 0x2a1e26d8a8709b1 0xaa4153828304f1))) (q (q (w 0x2a2608681e10507 0x29aa545c3b3088d 0xdb44174a8d8226 0x14bc2b2482f87b2) (w 0x29ce5398446951f 0x48604781210315 0x128a4e7c34f139d 0x24f42b94a9188d2)) (q (w 0x21842524a938dba 0xe242b54a9594e6 0x2a3e4ce8a8e952f 0x111a54cc0db030d) (w 0x28a254dc37306d2 0xf445394a298726 0x286620a8a18953b 0x2a7e0c481390f19))))) (q (q (q (q (w 0x2a862c2825f0ae9 0x2a8e18285311461 0x195a340c6810929 0x734268460b8c16) (w 0x15bc14c41cd89de 0x2a9e076818a954b 0x112a554c02503c5 0xda42b24aab817a)) (q (w 0x21fc31c8304955b 0xda44b2487f8a5a 0x2ab6556878892cb 0x12624b2c9651349) (w 0x24c01a4aaf8826 0x2ace10085049563 0x27e626c833d13f1 0x2ad617f85331461))) (q (q (w 0x2ade2d9836f0a69 0xe7c2e5863b0ab1 0x6460a381908b97 0xa8a31dc4771545) (w 0x11a42524aa384b6 0xa1e14387989573 0x14a55dc5e50599 0x14b41828abd87a2)) (q (w 0x17141434abf8a66 0x2b0e23384a09583 0x11a43d08abf147d 0x16f455c87a8957f) (w 0x2b161438ac10f3a 0xcdc55f85c30f4d 0x1e742de87a9158a 0x1ea23d3c2871582)))) (q (q (q (w 0x1e743d385bd1522 0x652143c2870b8a 0x2afe03c87a782b6 0x1e4a560c343140d) (w 0x1722c3c5890b0e 0xa34097436b86d6 0x65c04988e28b13 0x2ec0dc4ac58262)) (q (w 0x10bc2034ac78052 0x109407f870e9593 0x8f2565c48b11ba 0x13cc3c94acd84a2) (w 0x83416b44f389e2 0x1c3c20a87b0959f 0x1762568c0f50212 0xc12569c1410286))) (q (q (w 0xb5a23ec47d08f2 0x2c3b54ad5850a 0x15ca56bc7b7001a 0x94c11c4ad98afa) (w 0x2b5e0038ad695b7 0x8ea56ec1350599 0xf6434d4adf84aa 0x2b86109823e8d37)) (q (w 0x8f248bc0dd122d 0x242c1c14ae384aa 0x10dc17d843a9217 0x10ee3db8ad6886f) (w 0x10ea56bc58f11b9 0x20f44234ae585c2 0x2ba616c843a95cf 0x5e2575c3930f5d)))))) (q (q (q (q (q (w 0x924111405d80ba 0x2bbe160843a95db 0x16ea578c1c9047d 0x6ac3934af3810a) (w 0x24cc42f88b295eb 0x2bde46c844a90bf 0x15d257cc1c90449 0x188457c4afb84ce)) (q (w 0x2bf628c855695f3 0x25462b989510535 0x2b1e2008ac7080d 0x138c27281c911ed) (w 0xf6422548f789b2 0x15f415a897095ff 0x211c4b785729603 0x2c0e310822292df))) (q (q (w 0x21b62ef81fd10d9 0x258257fcaff0609 0x2e40de49618212 0x2c1e29185aa960b) (w 0x654087815b132d 0x22c432a8961032e 0x20c483899692c3 0x22c432a89610102)) (q (w 0x2c2e1e088e09613 0x265a586c20714dd 0x2c3e32a815b02ae 0x16ea57fc76f15fd) (w 0x6e411f4b118a7e 0x99c14b4b138376 0x2c5e49882cc962b 0x255247ac15b11e9)))) (q (q (q (w 0x113c28b83b30956 0x126e24d82ca9633 0x200a58dc2a91305 0x89458c81d10a82) (w 0x2c243ce88430db2 0x14541cb8afc9087 0x150429d88ad100e 0x210c35385bb0b6a)) (q (w 0xb22421c7e3010a 0x7f4498c2231262 0x2c243ce88430b9e 0x269c2e746b58d6a) (w 0xbac29d853d0556 0x90441388070b76 0x184584879d010a 0x29bc3e380791306))) (q (q (w 0x25840878997009a 0x22c40c981110212 0x29bc3e386b50caa 0x13c02680790df2) (w 0x260c0878109132e 0x18445881930222 0x2c6a35ac65512c2 0xa244cf8279124a)) (q (w 0x16ec175853d0556 0x1e741208827100e 0x1f1c0ab80611612 0x2c3c012807d02ba) (w 0x258435a818f010a 0x96c58d48438caa 0x186445082cf12f6 0x1e740fe88430446))))) (q (q (q (q (w 0x1f1c09a80611612 0x214587802502ba 0x19544b086b5031e 0x18be3178222859f) (w 0x267c41381d10449 0x1e7429d8541100e 0x83c28b479d9612 0x15e4255879d1087)) (q (w 0x18fc31e8841127a 0xa0c4c182670596 0xecc22282cf100a 0x1f401280270812) (w 0x55c587818f0f8e 0x1ad409a815d02b6 0x214458896100c2 0xa72167c6551612))) (q (q (w 0x1ad60e88989106a 0x14f43f682491261 0x1e640fe86b5133e 0x1ad616784811612) (w 0x9240e889110539 0x14ec2a087ed133e 0x1f0c13386b50b9e 0x1e402686f514de)) (q (w 0x4444c18799123e 0x2c2422780bb1162 0x34403082cf0902 0x1ad632a81930046) (w 0x13c3f08109132d 0x19540c980230d6a 0x1ad6167848108fe 0x9240e888ab0c7d)))) (q (q (q (w 0x15043f6899f0596 0x1bd458487990a76 0x268a3cec2cf0902 0x18fc3f688410a7a) (w 0x7f4317897b0492 0x260c133879d0b9e 0x1f401286f50506 0x2143cc8b0f0f86)) (q (w 0x18416784811612 0x63c0ab815d026a 0x21657986550d6a 0x63e38b81090e15) (w 0xa0a042c08512c1 0x12b42b942cf83ca 0x173e12486f28ae7 0xc5a317c5190a25))) (q (q (w 0x1a3a305c2ed0c16 0x188411046558492 0xbcc25c896a8d1f 0x1e662a385ba8d6b) (w 0x14523cec53b1085 0x20d61a7844d06e6 0x22ae16780250505 0x1024202831b15fd)) (q (w 0x55c05d81989163 0x53423a844c9223 0x11341e983c2924b 0x4524bdc9fd12c3) (w 0x113a08ac0030012 0x724551496192c2 0x18842f282210592 0xa8c0868b049307))))))) (q (q (q (q (q (q (w 0x24e42d54989854e 0x267e0e88802932f 0x14024cac3891329 0x9e24d1c1fd095a) (w 0x5240ca49a7850a 0x15c02c896a93fb 0x166256857480af 0x2a8e28883690a2d)) (q (w 0x2bce03480750dd1 0x2bcc3a980650de9 0x2bfe187838495fb 0x24aa584c3970ab1) (w 0x267c3d94b0f80ea 0xe4c4858498933f 0x3b41f8490b8b8e 0xd3c233844c9633))) (q (q (w 0x1d4c09d87349637 0x4ec3a14b1d8f86 0x125258fc7d10ec2 0xe4c1c14b2188b6) (w 0x27462e389d09647 0x2c9655185390a21 0x18524ccc9990c19 0x229a101c2030bae)) (q (w 0x2c9e3e5800b000e 0x3ec594c083032d 0x2cb60ab88f09657 0x8ec11b854503cd) (w 0x6ec0dc8238965f 0x286a598c00b000e 0x286e11d82390096 0x6ea593c00d164d)))) (q (q (q (w 0x345984b33840e 0x1c005864e9663 0x2cd63ad800d0eb6 0x100a59bc53f0471) (w 0x20c0e14b398782 0xe5424b4b3b8102 0x1a042d04b3d88b6 0xaa405e89748d03)) (q (w 0x2d060418198967f 0x138426f8541095d 0xe541cf87ec9687 0x2d1e0ad88a6968b) (w 0x2d260aa87cb0019 0x2d2e088815711f9 0x2d2a5a6c4250e09 0x15142dd4b4b82b6))) (q (q (w 0x2d465a58192969f 0x76c1414b538222 0x8e404181e696ab 0x14449f4b578476) (w 0x2d660a388fa927f 0x2d0247dc15511f5 0x19640dd4b41821e 0x824103815d1682)) (q (w 0x164c0ed82a8840f 0x2d060ae8b4096b7 0x23f25aec3691351 0x2d7e088807900fa) (w 0x138243ac15d10e9 0x1540dd44e18a82 0x2d8e2be870296c3 0x1ee25b2c30f0f5d))))) (q (q (q (q (w 0xdc402f4b67895a 0xb5a04dc09b013e 0x2ec4a54b69837a 0x12bc26e4b6b8326) (w 0x2dbe16c8b3096db 0x27de17e84c313ed 0x2daa5b8c3710949 0x102c2514b6b8012)) (q (w 0xc125bac45116e7 0x8f21d1c3a30752 0x16aa5bbc0230052 0x5442264b798b7e) (w 0xe4c24b4b7b86a6 0x8f4026821296fb 0x2e06273855496ff 0x246e17d899d1235))) (q (q (w 0x266a147c28f0c55 0x14f427c499b8a7a 0x15e227cc5690ada 0xeac1824b83927a) (w 0x16fc28d8a22970b 0x2e1e19e84fa9447 0x1d225c4c1fd0a01 0x171440447498832)) (q (w 0x216c2db4b8b8b7a 0x1064388485b895a 0x2e3e19c84fa971b 0x1c625c8c4190e15) (w 0x1c5a5c9c4130832 0x1c1a5cac7f1084a 0x41c59f4b97884a 0x2e662a185ba967f)))) (q (q (q (w 0x2e6e17d82ff0761 0x223a5c9cb931729 0x2c0dc4b9591fa 0x2e7e0268238973b) (w 0xa9c15180b904f1 0x2e8e19d80349743 0x8f25d2c2e11669 0xcd444e4b9f973e)) (q (w 0xeb457e4ba785f2 0x2a660cd8a989753 0x1ef25d5c4510895 0x4ec3974bad95d6) (w 0x2ec62358880975f 0x1eba5d9c9a9094d 0x26cc3d84bb580ea 0x2ede04287b7090a))) (q (q (w 0x2ee607a80fb0ed5 0x12ca2c6c4c10b19 0x25c04244b38982 0x126024836a812f) (w 0x29621b5c4c50a6d 0xafc57745378a76 0x2b5e2c88ad694b3 0x177a577c0fd1771)) (q (w 0x41c56845df8b7e 0x1b7e00686de95a3 0x22ca4a6c5bd1299 0x121c58c48b38b7e) (w 0x2ee607d8a269633 0x282a5adc11316b5 0x2141434a0b8912 0x2a9e2438aa69777)))))) (q (q (q (q (q (w 0x2df235ac1b70d69 0x145444b7d8b8e 0x28a62e38a289513 0x217a4dfc593137d) (w 0x6cc101485f8b7e 0x2dae0ab8b6a8407 0x240a4f6c5c313d9 0x16fc2d449038b7a)) (q (w 0x1b5e2e386d68b53 0x2a3a520c5c31481 0x12f43c94a8f8a76 0x13ce25d84f28f27) (w 0x13b22c3c4bd0b0d 0x121c48b44ed8976 0x1e36243878c922f 0x1e8a0c2c4850309))) (q (q (w 0x11fc50c47a38b86 0x2c8e2408b229433 0x2a225bec48116f9 0x12044854a898b22) (w 0x2c360048b0c9217 0x221236bc4810dad 0x16fc43648858b82 0x14a62e1852890db)) (q (w 0x2ef62e885e900ed 0x2efe404819f0e89 0x1e52593c7cb164d 0x58a3cac74f139a) (w 0x221a0b1c003000a 0x12b426849cd8a8a 0x116c44d84949783 0x1fbc1ca87029787)))) (q (q (q (w 0x1b9c1ca8734978b 0x2dfe5bf8238978f 0x134a5e4c2bd1661 0x72411e4bcb861e) (w 0x22143fe4bcd80c2 0x1d9a5e7c7370fe2 0x140f24bd1857a 0x13142b34bd384f2)) (q (w 0xc3c40f4bd58986 0x269c1504bd78fde 0x25d25ecc0050046 0x2e44d34bdb828e) (w 0x286a4d3c2a70546 0x16445a74bdd80a2 0x136c19984fa97bf 0x2f861a1844e8667))) (q (q (w 0x207a5f1c4ad1045 0x29e44ba4be589ce 0x2044fe4a79820e 0x2f9e1718b3493fb) (w 0x2532585c10b1615 0x3f40c94be988a2 0x2fb60e48bc097d7 0x14442878055041d)) (q (w 0x174c3148a4897df 0x1aa446f88b28c53 0x43458946a98bbe 0x1f8a524c197020e) (w 0x65a5f8c6f9072e 0x82c5244bf380fe 0x139c40d4a498456 0x2c0068b1297eb))))) (q (q (q (q (w 0x2f41504bf7800e 0x2c006865097f3 0x2043d34bfb800e 0x231608288c497fb) (w 0x12c626084b11791 0x228a5e4c57d1031 0x1c005800d0afa 0x340df4bff9792)) (q (w 0x300626080070016 0x6e2601c26f0dbd 0x15f44124c05801a 0x302625689f4980f) (w 0x15a605c4e70b3d 0x5bc0b680c5018e 0x4e409b85d8818b 0x303616c8b3482df))) (q (q (w 0x144a56fc53f15bd 0x300c15249b19362 0x8c1534c0f8052 0x150c28b4c11804a) (w 0x305612486e89827 0x27b260bc3b31755 0x16f45224c198832 0x134260dc45b148b)) (q (w 0x1ae260ec92109ce 0x57c50d4c1f8d9a 0x308e18787529843 0x1d5c22d80851489) (w 0x1c9c16e8763184b 0x105c2ce4c2785b6 0x30a62de879309e6 0x16b42d785850f25)))) (q (q (q (w 0x129c04245858b7e 0x30b62338bb29857 0x27842274c2f810a 0x43c0c789e182b6) (w 0x26b638b871d135a 0xffc618c0970b75 0x1c1c4d684410326 0x1194182832f0912)) (q (w 0x1c5c042871d08ce 0x26a46158715090a 0x1c5c042871d08ce 0x63a4d6c715090a) (w 0x1c2a0c7c3e1021e 0x1c2a619c107021a 0x1c38e800b001a 0x1c3424c358e3a))) (q (q (w 0x30de408800d0016 0x340058007123d 0x7443d74c398fce 0x16e456d4c3b8fd2) (w 0x140e0fe850295b7 0x2a1a61ec4770945 0x2f545984c3f8a7a 0x8e2621c53f1883)) (q (w 0x1c5a622c1c903e6 0x1eea623c0ed01b6 0x1012624c7ab03fa 0x17144284c4b81a2) (w 0x19ec0d5800e989b 0x6ac0d486e4989f 0x314e2e2885298a3 0xc01282130475)))))))) (q (q (q (q (q (q (q (w 0x1d3c06e87c498ab 0x3743d84c578e22 0x1be262ccc470e1e 0x3a62dc1a10346) (w 0x20345fd4c5d8016 0x1a3e347860c97f7 0x317e5be80751065 0x1e563a784890f29)) (q (w 0x2a62630c5bf0b6d 0x8c0c94a998276 0x7ac13f81c098c7 0x40c0dd4c65897e) (w 0x1d43f14c6781f2 0x31ae03a887098d3 0x25619d80950069 0x1eec636c1d11035))) (q (q (w 0x2e22637c22510e6 0xe5c3954c718a36 0x1940c44c738b7e 0x217642e859e98eb) (w 0x27b263bc4530c99 0x5244474c798afa 0x114c3294c7b832a 0xd4c28b4c7d88ae)) (q (w 0x274e21089d298ff 0x176a63bc45718ed 0x16aa640c2b3055e 0x23c22ccc5550b32) (w 0x1fc0ca4147828e 0x321635785009907 0x622643c3ed13d9 0x5244db4c8980ea)))) (q (q (q (w 0x322e16f80ae8293 0x3182646c13b0e6d 0x15a2647c51b190a 0x2aec3064c91875a) (w 0x251e27289469577 0x144e297834f0a25 0x11e625184790745 0x324e0668335094e)) (q (w 0x214207ac0f50321 0x64639b845b072a 0x20c0408b2d111d 0x3440e4829c992b) (w 0x32665d88736992f 0x326e3fa81350276 0x70264ec2e111d5 0x32744e34c9f98ee))) (q (q (w 0x328e15a89369943 0x4ec652cc9d0e6d 0x2143f885c1109a 0x2132653c7b104ce) (w 0x329c64d88b70b7a 0x1f143d8875504ce 0x325664a81949937 0x2e4c6294ca7826a)) (q (w 0x3182654c7f1010a 0x116c4284cab8d5a 0x2143f8839f195b 0x230464a4caf8b7e) (w 0x329c42687e11656 0x32a2460c5bf0f8a 0x161264ac7f1073e 0xc141588583064a))))) (q (q (q (q (w 0x119c23289df0b5a 0x64c44080d108a2 0x213442481350d9a 0x16fc3bb87f50faa) (w 0x34458042b184ce 0x55c59281930956 0x16941158b3b16d6 0x160e04b88eb04a6)) (q (w 0xb2c31e889f1945 0x65c0ca80d1026a 0x1c5c64a82b10b06 0x94437b8c9b1182) (w 0x1ec413382530ff6 0x169465042b18f8a 0x2cea158c2b10b07 0x1445784585965a))) (q (q (w 0x4d4068888f1202 0x16140ca819712c6 0x69c65245859656 0x2132460c6f70e2e) (w 0x161404b82310ee2 0x23ac2df82671182 0x1ec412982510ff6 0x160c1588c9b0f8a)) (q (w 0xac607485c88463 0x4bc095801f0165 0x2362059c289051a 0x940f345839496) (w 0x7cc0e48b368b0b 0x2bc61b783349183 0x213407881351425 0xe8c2544a1393aa)))) (q (q (q (w 0x129421983a28953 0x99c4264b018946 0x325617188ea9677 0x302a118c2310ffa) (w 0x270c4754c9b8b86 0x328e03086c09943 0x15a413983730609 0x15a6232899c84e7)) (q (w 0x329615981cb052d 0x329e11381810539 0x99c52284511425 0xac607282b09427) (w 0x7ec0e781cb04c9 0x16f4509426583ea 0x1f1445b83ed0ffa 0x2eac5224a138f62))) (q (q (w 0x24141d98085026a 0x275445080f10aee 0x1f143d883ed04ce 0x1ff43f885c1010a) (w 0x32a60fe89989757 0x3441128a150535 0x28560ca819300c2 0x892658c2ab0531)) (q (w 0x91c2c34cb380c2 0xbac06888b4996b 0x8840308241032e 0x228456e4221844e) (w 0x884030862d032a 0x177a110c1fd044e 0x4d450a48b58492 0x744306884d0c6a)))))) (q (q (q (q (q (w 0x25cc14e4add9862 0x186c450889f120a 0x165456e86198c32 0x1ec413384c903a2) (w 0xf2432583ba92e7 0x15dc4a6868b015a 0x25f407888df038e 0x64c50a80d10c5a)) (q (w 0x904659464b826a 0xaac06882eb032e 0x884325849b1202 0x8861f682670ffa) (w 0x90444f8cb105d5 0x126e16489310c7a 0x4d43fa813d1931 0xabc0e389708c97))) (q (q (w 0x17242eb85d30d16 0x126c0fd81f50c96 0x6540c9806101a2 0x1ddc3f987d5026a) (w 0x22bc2d0449b84ce 0x128c53a840b066a 0x20f4366894d08a2 0x126c482863d10aa)) (q (w 0x126e2de87f50ff2 0x26742d08433115d 0x128c25287fb0816 0x25342d584510a36) (w 0x18f442a883d0d9a 0x99c3fa81fd0592 0x1864110463d8b7a 0x72c24d422184ce)))) (q (q (q (w 0x25cc31e8221039e 0xfb43fe85bd0f62 0x1e6c3e28a131756 0x16042ba42218462) (w 0x8c634581c1038e 0x175a110cc950441 0x1292038c07100d6 0x31643aa449b875a)) (q (w 0x9ce1ec82728c33 0x12942518af1147d 0xe945c2463d88d2 0x1e6e0fe82c88c97) (w 0xd34185838f06fd 0x2a5a457c65f0ca6 0x11444b449018482 0x25c603483829263))) (q (q (w 0x15aa351c6a30a55 0x219a1d5c4f70756 0xa2415144f789ce 0x2dd44f64973850a) (w 0x11ac252497d948a 0x285619a849e9427 0x2a5e0fe8b1710e5 0x2ce14280b30541)) (q (w 0x2a9a56ec57d0e89 0x20cc24c4af180ce 0x2c5e20984949067 0x5162e885f70289) (w 0xbb617682f107e9 0x24aa2fbc30f1105 0x1944954b8580ce 0x32665e38aae9757))))) (q (q (q (q (w 0x326422d8bc5155d 0xd0401a4aaf962e 0x1bd41c987008683 0xfac1c24b17968a) (w 0x21bc429892b0cca 0x2ed65da874c968b 0xf8462c80e30e0d 0x32c603a818a9933)) (q (w 0x5bc3294cb381ba 0x234e0e888d2996f 0x74465cc30f10b5 0x32f61c988529977) (w 0x2c5c4294cbf8ec2 0x115454f86529983 0x214c4b488690716 0x6e41514cc38c1a))) (q (q (w 0x1d7465c875e8373 0x116422a86529973 0x116657c82a688ab 0x2be65878b1d141d) (w 0x24ac30680d108b1 0x330c206865288b3 0xe3c1c585e30f1a 0x1e545a2886f0272)) (q (w 0x1d43e487c10eda 0x18123c6c2870e9e 0x7f455d46058276 0x2d1658e8aba8f2b) (w 0x330e25f84bb0b39 0x3176003800d18b9 0x53e0a8814f123d 0x3ca0dcc1bd0371)))) (q (q (q (w 0x187411340f38be2 0x17c62798558837b 0x2f2a30ec9570539 0xf7c096495783a2) (w 0xc3c26a4bcb87b2 0x1fac28d87ec89ab 0x331e4178178998b 0x2c003800d0cf5)) (q (w 0x1c006866a9993 0x1f742854ccb8016 0x2532285c78b1026 0x192242ac8550d9a) (w 0x67c3984ccd876a 0x33460e88bc0999f 0x622669c0750fd5 0x1ff266ac19f0276))) (q (q (w 0x213a0c8c6f70322 0x1d466a4cd78826 0x1f3c3f5875f0e82 0x206c605882099ab) (w 0x336e1718c0099b3 0x33760cf81a50dcd 0x1d8a60acc150ec1 0x6443f04cdf977e)) (q (w 0x337457a86e88323 0x1d040cf8c6a95eb 0x1d3a670c7eb0ebe 0x1d82671c7c300ea) (w 0x21b63a7876310da 0x317a2e7c5cf0fa1 0x1ff439b87e108b6 0x317e06881050ff6))))))) (q (q (q (q (q (q (w 0x33963f682490de9 0x317e0828c5f0ea9 0x2c94673c4c51321 0x33ae0cf89b499d3) (w 0x2fba5d7cbaf0f55 0x212460f4ced898a 0x1ff465786f6983f 0x1ce2657c7fb0e6e)) (q (w 0x4ec3734cef833a 0x32343e24cf18de6 0x33ce09d8aba991b 0x1c125d5cbab0ded) (w 0x1c9a67ac1a3033e 0x33de67a87070352 0x3222665c8151995 0x1c52644c7e1191a))) (q (q (w 0x10943724cf9884a 0x125424b8cf9072a 0x21a42f7812099f7 0x1c5c0d686f68243) (w 0x33fe37d8c5c99fb 0x314438281ad0dcd 0x30d40d48cc898a3 0x340e21287249a03)) (q (w 0x1d8a682c4250e21 0x1dd2659c7251966 0x1fba683c715163a 0x62a684c73508b6) (w 0x116c3a14d0b80ca 0x95c6654d0d904a 0x342e06e8d0a9a1f 0x6243ba80650dc9)))) (q (q (q (w 0x1bdc63a87549a23 0x1ff465987ee98eb 0x33e41c9883a9967 0x344e2458495092e) (w 0x34560d281ad0e0d 0x345437481a30dc9 0x345e20a871e9a2b 0x1e4268cccc50fdd)) (q (w 0x34761558d1b9206 0x340461a81a90e79 0x1ff41f685ac9a03 0x7660f481d88b5b) (w 0x1b7450786711371 0x1ae42b249b981ba 0x26e268fc59d09ca 0x68c4dc4d2188a2))) (q (q (w 0x24c620a81a31262 0x26e629d852d17dd 0x2382691ca1f115a 0x34961538409005a) (w 0x146c1c98c9d179d 0x1ff43f087f90ff6 0x1d458e4bcf8916 0x32f2693c18b030e)) (q (w 0x122c3f087fb1726 0x34ae10d88e29a53 0x217a696c2e11739 0x1fbc3f68d09163a) (w 0x217e6708c6b0f86 0x31ae10d8a1113dd 0x68c08c8b0f19f1 0xaac15e8ce19a36))))) (q (q (q (q (w 0x21c2635c0d118d6 0x68c52b8afd1382 0x1f9a438c1c901a2 0x34b457c4d2f961e) (w 0x68c5e7810b1a5e 0x21c401480d11262 0x3382438cc6b0546 0x21c415e82ab01a2)) (q (w 0x2f3e1a1844890e3 0x2e414f897304f1 0xa14152429f90e2 0xf0405e894a90e3) (w 0x21c413c88eb0012 0x2a0414f82a51262 0x33860fe868e98d7 0xaac15e84251a35))) (q (q (w 0x1b7a635cc6b1a5b 0x101443d843d0606 0xa9413c80c10812 0x1fec64387f690f7) (w 0x2092698cb93190f 0xe4c6844d339206 0x21c269ac4950932 0x1d44854871857a)) (q (w 0xaa406088b09217 0x21c443d48b18506 0x86c694848b054e 0x68c498829f18d6) (w 0x2f4458429f8232 0xa7a05ec2830552 0x211c39f429f9a5a 0x7f441142a995ba)))) (q (q (q (w 0x1b3468f48718fa6 0x214c42483890d7a 0x1ff45c98d310afa 0xa7c2dc85930b22) (w 0x24c40d181190916 0xa0c0f08b94853f 0xa0c01682ce9163 0x101456ec4070dc6)) (q (w 0x27bc6978c02972b 0x28c4274c6b8436 0x34463582ab161e 0x10f45634c6b8346) (w 0xbf41818003005a 0x9bc60188eb03ca 0x31ac69689ef054e 0x287c49881190916))) (q (q (w 0x20ca635c21b053e 0x1fec3f080750726 0x300c5ce82a29067 0x42c6968d2f05b2) (w 0x24c406888330226 0x2e7614f8c6b0346 0x300c3f38cbd1029 0xa7c5ce8d2d054a)) (q (w 0x13625cecc6b0346 0x32f461c44d98986 0x2d8c4234c6b9996 0x1cda42bc8570e02) (w 0x1ff44b4845b05b6 0x24c40d18b9d0b26 0x26fa14fc425053e 0x30124dfc6df000e)))))) (q (q (q (q (q (w 0x25725cec00b000e 0xb8c13c495d9092 0x3441728af8980b 0x9e43718aaa9a3f) (w 0x23aa555c2a505c6 0x2aac15e88cb137e 0x287c4b484511a3e 0x68c498829f0436)) (q (w 0x28c2555c29f05ba 0x140428c89a505f6 0x12b422889930712 0x25a44ea885303fa) (w 0xb744dc87c50ff2 0x16442c687f50fee 0x86c55585b90b26 0x109414f89310346))) (q (q (w 0x89c0ec82229557 0x1a1c2eb86210c26 0xe4c48584990692 0x34c06c81fd00ea) (w 0x20cc3e287f90fc2 0x68c3bb87d50ff6 0x1024198843c83b3 0x139c4ae4687880a)) (q (w 0xa7c0d18d1e9067 0x1fec65e87e09217 0xa9c171887a8fc3 0x464245821b0b22) (w 0x164450881d91216 0x24c455584c9053e 0xbf4005487b8522 0xa0c458887d087a)))) (q (q (q (w 0x164424583c1077a 0x135c18180bc887b 0x122c21e84090d0e 0x21ec15e8a1d0b22) (w 0x24c408c829103b2 0x164450884c91556 0x27ba05ec4251216 0x164c10d810b180a)) (q (w 0x34943718c0483b3 0x164c10d81d9054a 0x76415e8c6a83b3 0x24c40d184250fc2) (w 0xb7405e8aab053e 0x2f0c32040bd853e 0xe5452b86e8853f 0x1d8c48188530556))) (q (q (w 0x1d4c65f80bd0ea6 0x2e9467b4409817a 0x109405e81190812 0x10f61728cf68813) (w 0x135e3b083930ea5 0x226c2128499143e 0x46421e80bd10de 0x263c59a47e18812)) (q (w 0x1d7c4908b890a32 0x1d743a7821b1a46 0x91445e8b8090f7 0x160415c864d0382) (w 0xe744ae857b0afe 0x21ec3b084e713da 0x314c4b4845106be 0x10243ac87470ea2))))) (q (q (q (q (w 0x264c42486a7084a 0x2f43f0875d13aa 0x10262048119087a 0x102421ec48b184d) (w 0xb8466540bd817a 0x1d0c14f89328813 0x1f444108409163e 0xb8461b429f904a)) (q (w 0x1bec1708c5c8fc3 0x22f60d28cdd10f7 0x3382485cc8d18e9 0x2c9c61b82410392) (w 0x24c617082eb1742 0x72415280d110bd 0x9041738973050a 0x289450f893105d6))) (q (q (w 0x123c395485f8b22 0x1d0c3a08241148a 0x217c0cf8cdf05d6 0x122c5128a1f1262) (w 0x33a45f7485f8b22 0x155a50ec2e11802 0xf5c05a45f18be2 0x4144628405025e)) (q (w 0x9244328b08816b 0x2aae14289ee90cb 0x2f0e10d8a8111c5 0x1e445ff8c1f17dd) (w 0x16e4602c21b05c2 0x178c557890a983f 0x2bd4424886f0cfa 0x164c2c68c1f1217)))) (q (q (q (w 0x2f4c5d04bc39786 0x27bc1428bd393de 0x317642f821b183f 0x88c03a8b4519c5) (w 0x2c9430681f30c42 0x295c1758a1d0482 0x2f0c62e85b90b1a 0x146c5c04b458436)) (q (w 0x1c0c37f87011787 0x20846038058991b 0x207c528881a997f 0x2bf44394cdd903a) (w 0x183431087e1164e 0x12b466e4ce98482 0x1f84593879118e2 0xbac6748a571a1e))) (q (q (w 0x264c42486cd05c2 0x164c4858ce993aa 0x242e5a28c5d10be 0x116c3e9887119e5) (w 0x1af44b4829f0552 0xaa43a1429f9092 0x212435e829f033e 0x16b422d87fc853f)) (q (w 0x295c14f84130e6e 0x21243668ce91216 0x217c5a28c5d0b26 0x1c9a42fcba5053f) (w 0xa7c3b1885f1836 0xafc15e8c34853f 0x1c1214fc29f017a 0xb9414f485f9836)))))))))) (q (q (q (q (q (w 0x62403a87149217 0x4ec67a886f0bc6 0x1c44383890b0e0a 0x6044ee4b45817a) (w 0x96c0e481fd044e 0x188415282a719aa 0x21bc30680d10bc6 0x1c0f24c5d95f2)) (q (w 0x104c4b484511196 0xb8c6644cd58436 0xafc4858c5c99d3 0x31762c88a11168a) (w 0x1f14629840b10f9 0x3443c68393054e 0x1f443988af90f86 0x86c2c88a1f18ba))) (q (q (w 0x1e365a282bf1216 0x76262ec2e319a9 0xa7c3c68b45057e 0x322462e82a683b3) (w 0x21bc57c85e301a2 0x1e345a282bf1216 0x31aa0ecc1d9053e 0x178c644841305c6)) (q (w 0x348c0ec859310de 0x2d16485829f0436 0x4ec3a084ad0be5 0x2c9c3ca81351252) (w 0x25a422882e3186e 0x7642c98c950826 0x2d144ea899301e2 0x766485829f0f1a)))) (q (q (q (w 0x7640cf873d19d1 0xa7c5f3890b053e 0x34d4686896883b3 0x276214fc8490cfa) (w 0xb6c42f45f38a36 0x2f605e872503b2 0x317c153887d11d5 0xb6414f840b0826)) (q (w 0xafc16d8591143e 0x1cf214fc1d9017a 0x19f459e478d88b6 0x212461c873d0df6) (w 0xb6c52b87910dbe 0x1cf41c98cac8f2b 0x1e4466586df1872 0x27bc137879505b6))) (q (q (w 0x2f415f829f0436 0x2abc0c8479583b2 0xb6c0c8c8490cfa 0x295c0ec87950b26) (w 0x332242fc0bd057e 0x1e34522487d8e7a 0xb6459287911322 0xe7c686478d85b6)) (q (w 0x1af44b4885310ae 0x104c65748579092 0x1e4242bc48b10ae 0x343c66e8c371786) (w 0xb6442b82eb0482 0x212435386cd0f1a 0x76405e82bf05b6 0x1e542c985b9115a))))) (w 0x5ec29f10be 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(21,1108004270019068039),(27,13355909257),(35,792727552393306248),(36,13624279181),(41,128657626120396),(43,16616688715103144019930474951534026758),(44,1666395640982986802),(46,66498447057536491931697290),(56,122406174417886809864421391),(66,1835103),(74,114908562792582),(75,16040321119),(77,6493956555211755569288),(78,62871669684262096637902986),(81,16912392270),(87,13652112894997371207764),(88,66498742214450520209424524),(89,6789226077372994994320),(90,74356907868114624007340185),(94,623977093985826669211045716000),(98,3166841946425577551089311086220187494791651334),(102,123708816728209),(120,3416435),(121,118477903405421912725274630),(122,716158662683549838),(123,9076640358562769608851),(138,963870386017198219),(144,71946372038738822158159953003133673486),(162,163425615864559321056148537350),(163,87421711753363),(164,87421711687819),(167,86322065752142),(177,837756402579759239),(183,123615100178952994481725446),(185,121508115734677),(187,995414277253963912),(194,2089306092920087586909012038434833),(199,7932816107608877383704),(200,623986463087213780928981352480),(215,80273610948643),(220,9076626847211648532614),(221,94018043199622),(222,4722789847075960176654),(223,124804368777350),(224,14905419600110310195234),(225,99515601338502),(227,194620672491619),(230,1612345298024587305),(235,10847144907794660253702),(236,56221802832050350698774575),(241,100067236438150),(242,126455515504774),(243,126456052375686),(255,111834936527295529410248734),(257,163425616307353245215308726278),(258,10994736881380184383498),(259,968376735967305887),(263,102266259726474),(264,128654538793103),(265,128655344099466),(272,117660227911766),(280,8195009587544643838644278230581282),(306,2028404386284037923464322595741730),(310,11289668611578937106450),(313,72846562308902719162286256),(314,102266796671155),(315,100067639189650),(316,102266662445202),(320,15385107005820423782420),(321,9076635854412245549202),(323,11677712430),(327,1139543212648267957),(340,113648325238701975822598172),(344,117570471175457090184601610),(359,609136019426047986247255867526),(367,3187027),(374,1540282755446235158),(379,14794739153262386675778),(395,12027664488512367419398),(396,12027736550504451858438),(409,9076879079033056018598),(410,1026944424662892697),(415,119311374540934),(416,128102769434758),(419,13872528066311206142008),(421,1486230763086635018),(422,1486246156249423882),(435,963850593868234847),(437,138554371817693),(445,264950301752163646343785791502),(465,1026944424327389329),(469,8892402627246401388689),(477,1522263958689046546),(497,4612113908224703791159),(500,454634856505791655805331191643960242651202),(502,138552827355222),(516,16107413616),(539,123159866687640),(541,12215287862),(542,102814941192222),(554,123314123386407213708361757),(556,40877493286877978472031006624707764238),(560,247617025508219547944967749660),(567,125359158263965),(569,76171182144862937690120394),(571,1139536065151606984),(572,8412728726288996737169),(573,1026940026482163865),(574,1026944424931295389),(589,132506252443793),(592,1085492869623152852),(596,8412728728488490205329),(599,1917155),(600,1022418832521035951),(601,16577749207),(602,1058442130840871051),(611,16443408564),(618,13208332681419566997542),(619,1080950778497736734),(620,9076870067985376362694),(624,9076856557736384053414),(630,259998541189180248672323338274),(633,309519165997612314212440637474),(634,13282160193960348811304),(635,4722875446258695798832),(636,1085497266528649392),(637,16108036296),(641,3984978645767281827866),(645,594245071879327059109264850984),(649,1085498367852257450),(660,500916249433730844048614312445708524388418),(661,13429788193594314162220),(666,131957302051020),(667,132506923581645),(668,138554573168844),(692,1085492869623161041),(697,1666395640982986834),(705,76473450493255292292931760),(706,126456052375695),(707,309520375071023889232731373602),(708,972878686729740438),(709,1044962120432017583),(710,16577749175),(716,940945655755223049760129097776),(724,37783212016548400826384464),(726,14020660520781691453526),(731,28455207006),(740,14351864145614343323654),(741,2596428235151942711924780267995153),(742,14499438098204019736582),(743,8855274904080005603375),(744,14647012050793696149510),(745,14315123789751604543522),(746,1693417238075727897),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,128657222615135),(751,13577366650333239574576),(752,2535581007247903430780451618676762),(753,3514655),(754,3547451),(755,15101296841),(758,3514641),(759,3547409),(760,61147084264054562642551900660795047970),(761,38690238436166247341867100),(762,3514649),(763,108202661326189092844003375),(765,3514653),(766,10589007621190972997680),(767,2580767),(769,2744607),(770,38689094481283963267817486),(771,38689094571355955815202833),(772,14499591230488700059682),(773,247614002861602096447494873094),(774,28992077918),(775,229255959691314),(779,16980385993),(780,7896026205551489368087),(782,16624574905800796888285198),(784,3547439),(788,61479147827040502342054075154961858594),(789,1139544862318485724),(791,1071985917487825005),(794,3547447),(796,139104060383445),(797,9335110972568891982024),(798,139103523578009),(801,114852675792886373586575389),(802,80273610948675),(803,14647165200672710262850),(804,2028448957264014187361744988487686),(805,1085492868750647441),(806,14942313105852063088706),(807,711649014735487006),(808,1035908187906162790),(809,15052993570294320398402),(810,279805582334340743224279556113),(812,1053960520640651402),(814,87421241376814),(816,3383631),(817,3481935),(818,3514703),(819,1693481561586597944),(821,1080944184179867760),(823,3383639),(824,3449175),(825,3514711),(827,15973671095),(829,702641815480746012),(831,203418040418354),(832,316947712484917913868309037088),(833,2810167),(834,1053922586415644778),(835,74357203016035198334861462),(836,10551929453568162258970),(839,4722789847626051567654),(840,3449191),(841,8633918497494601515146),(844,3383659),(845,1026944424931434696),(846,125359426871496),(849,2515296122368525333366585419956258),(850,1040456870530523311),(852,4612194984015327526960),(854,3481969),(855,3481963),(856,1108003719927636118),(858,29922832695026112912244742),(859,138549069258782),(860,1711498159119638644),(861,4722762847470307696671),(864,10671595662),(865,129207717478605),(868,623994626362167580666457850057),(869,8892402626697115533488),(871,4722929496602325114974),(872,5111763979158876879377413248221384),(875,508960090381549647),(876,3383667),(877,25569525854),(878,28186771550),(879,15302295731),(880,15101198429),(881,9076834028190153687187),(886,1053958323832209555),(887,14020102025498824941675),(901,684627416971264024),(917,38690238422652149052342320),(918,1053963272775221386),(932,38689906295679433438584857),(933,8301953677456122576942),(946,1711489363026616436),(947,12081020974),(949,819735405792378934),(951,14094540954),(952,10671472667),(954,10551929440923711389721),(956,123709823754385),(958,13872460506818700574776),(960,15101264077),(962,16510755047),(964,76171219038350535755956428),(968,16912908412),(969,2535581007851665260734022372622370),(971,1085495067505197165),(972,1108017465433833646),(973,1414189110826254383),(974,72846451619420630209118346),(975,1053963273446785228),(977,1855545175863656528),(978,1085492869623152855),(979,10671472779),(1008,15704760426),(1043,8264925050529462878257),(1044,12322934001327489499206),(1045,196819561537603),(1046,196819561537571),(1047,125359158403281),(1048,3383655),(1049,4722875446258695864376),(1050,1058470171004715162),(1051,1035951067181686880),(1052,1035951069798907993),(1053,1080987066072694873),(1054,3449209),(1055,3088753),(1056,3481903),(1057,71939757254709658328088714),(1058,279805582297442751477300068377),(1059,1693417239149863000),(1060,27717009502),(1061,3088695),(1062,576512433309761562),(1063,576524530286788664),(1064,4722803383716721328160),(1065,4722803383716452892704),(1066,21140316252),(1067,41875550215046827756028718572559384608),(1068,3481959),(1069,4722848424660931493926),(1070,576524530957926456),(1072,1026940026280878283),(1073,2547999),(1074,38689795660254835544285201),(1075,4722875446808451612720),(1076,3547423),(1077,11142297321521979711530),(1078,41875550106091177529371455989481717774),(1079,28723642462),(1080,9298212957725321977899),(1081,11142315338119512449038),(1082,968376736504078478),(1083,208915598770229),(1084,1108003719860527254),(1085,10537271312),(1086,12080873500),(1087,9335137998015148269772),(1088,125359426863258),(1089,13208332681418425950255),(1090,37782916796577929243131933),(1091,15973802199),(1092,118208171557017),(1093,118208171548814),(1094,716157013415608374),(1095,963850593868234838),(1096,8302003194510626160776),(1097,76168193357941247314985006),(1098,55011991514685236757053486),(1099,1670905838888190044),(1100,86871955701790),(1101,3514721),(1102,132506252411081),(1103,3449143),(1104,3416379),(1105,1134987379708313724),(1106,1008886590141939808),(1107,837749804301860922),(1108,117657408626704),(1109,609136019426047986247255867535),(1110,1884387),(1111,4549806655356813774617112810692846104363941898),(1112,609136321657502876710141509718),(1113,1711436585461702748),(1114,111225787599529898594918417),(1115,14362591327),(1116,125903880405126),(1117,7822338331537795268742),(1118,79171347030047),(1119,123709421101208),(1120,1085464278963937319),(1121,3383607),(1122,968375087236792473),(1123,1544765462205054998),(1124,1292563883072208918),(1125,16980418780),(1126,232759326963731764560974307354),(1127,990879339733221515),(1128,626470204061682465021393207496),(1129,38689426680315922522431502),(1130,824246153252077704),(1131,120960843423946),(1132,139103523545288),(1133,1396148323769171990),(1134,1008923976489705526),(1135,3416445),(1136,9076834030390988685446),(1137,131953744789648),(1138,14362828886),(1139,14362001466),(1140,139103322210458),(1141,14362771542),(1142,14315123807345938333762),(1143,96217939001483),(1144,87421510426771),(1145,102815008759955),(1146,1008893738108371040),(1147,40878588655868441953494042424748990486),(1148,1108004270018576531),(1149,118210050646163),(1150,7932924192900087103622),(1151,2580791),(1152,1085498367649914929),(1153,68725785690168),(1154,172627285434394),(1155,14429708435),(1156,12282224787),(1158,138549069357086),(1159,15033860192),(1160,116009148244110),(1161,1661898639633449068),(1162,1013410532143865992),(1163,26599578080260235488075790),(1164,95668115595310),(1165,76171219020334487710736585),(1166,1612350795918393382),(1167,80273610948686),(1168,1053929181136314398),(1169,1053965465020031072),(1170,139101778206877),(1171,8892402629997127041200),(1172,8486340030308973068315),(1173,4722789838828884639758),(1174,138554573168849),(1175,4612194984016065790026),(1176,4990052174658536320404110407614511),(1177,1414189110826229786),(1178,74659803275195596707946638),(1179,1396148323836420118),(1180,3121529),(1181,972895727079022663),(1182,3449203),(1183,611611899357008754965065351307),(1184,11437445227251558113302),(1185,12416630936),(1186,120960373448851),(1187,1085498363892047977),(1188,12550660238),(1189,128656954572938),(1190,25502392412),(1191,1026938926702100680),(1192,35062464699988652599853078),(1193,37783211948987258784669751),(1194,1666385743700254775),(1195,108202698242195238399959087),(1196,14764630043),(1197,138550948864156),(1198,576517933217022008),(1199,117659421892654),(1200,117661301424274),(1201,10671513742),(1202,5111763979158876879377413248213192),(1203,3984978658961421320218),(1204,4722803383716721393696),(1205,2028404384168011861222355525255174),(1206,2170465435547780508135207559380998),(1207,4280153588489935061074),(1208,100948774286038799349047313),(1209,135252212621478),(1210,100615985512595),(1211,11142315338119445266446),(1212,11476918411),(1213,7896116293487090090123),(1214,8301597846901978095710),(1215,1085498367650955439),(1216,118208171458695),(1217,1072130429748271628052624433194),(1218,1071985919098216587),(1219,120960373448863),(1220,9076626847212990881930),(1221,13356005721448725102666),(1222,123709555384477),(1223,139104060407989),(1224,15302295723),(1225,3416427),(1226,1085498363892015185),(1227,1697927436652413036),(1228,576512433309761578),(1229,1085497268072218825),(1230,1085492869623087313),(1231,8486511180284925698087),(1232,102816283967647),(1233,13355929156956256165935),(1234,72846562344936464721772744),(1235,1107987775264055462),(1236,1026944424662982860),(1237,1670905838283980856),(1238,121506236194840),(1239,4722929481207081533490),(1240,129758144315562),(1241,1026944424931434711),(1242,86441664356061815668711446),(1243,87421510361227),(1244,9335137998015013798062),(1245,129206710386827),(1246,131955757547615),(1247,69521647311513326380761238),(1248,1507377),(1249,1482928),(1250,131953543463056),(1251,138550948790428),(1252,15369683039),(1253,5756068777307792465944),(1254,15503909039),(1255,1139541563380875469),(1256,13577312604388730871887),(1257,106390194929471083222999072),(1258,27918336094),(1259,38690238350587407785787421),(1260,4722929496601989464156),(1261,1855553423610380396),(1262,4722789853673566847002),(1263,4722789852024635015190),(1264,14094164107),(1265,4722789869067065245721),(1266,1441849),(1267,1950088878576943126),(1268,9076834030941080535240),(1269,1108003719927611481),(1270,522479686094930008),(1271,9076834013346746745006),(1272,120960373629133),(1273,130307229155533),(1274,1612350795918622790),(1275,9076870067985376362710),(1276,609139043659274608960014590150),(1277,129207381934285),(1278,96217939026059),(1279,11437373169657520209951),(1280,15101296721),(1281,72846488553456570256195784),(1282,15101239504),(1283,100949475365906288218857546),(1284,10671538315),(1285,10551893412126692425745),(1286,38689094607384752834166809),(1287,4722789838828884672534),(1288,16510705895),(1289,15101198493),(1290,8412728728487953268889),(1291,1108004270018969623),(1292,12618009843415447429145),(1293,8781442908838840983698),(1294,76171182144862935005380765),(1295,16175128759),(1296,16175128791),(1297,4612194984016132948048),(1298,15772475575),(1299,87421241925767),(1300,111225787599529900205940815),(1301,38689094607384752834158606),(1302,9335151511563212128460),(1303,14765670475),(1304,139104060408020),(1305,1080964527561056400),(1306,14462706768234112671750),(1307,9076870067985174044711),(1308,931039717589260245355782144072),(1309,9076770979996205572249),(1310,1139543212648169617),(1311,139104060408025),(1312,13873608931871713525801),(1313,1878071421747232860),(1314,8389378140),(1315,1085494518957662409),(1316,71939757061041129717588127),(1317,1085498367919333552),(1318,1085498367650955409),(1319,9076838534540707905737),(1320,1711438235534499947),(1321,12322848430735546228806),(1322,120960373219485),(1323,16174743697),(1324,12416393270),(1325,15302107275),(1326,10671595670),(1327,1630361895557636173),(1328,12550660246),(1329,129207381475467),(1330,129207381745803),(1331,12323339323644752551950),(1332,15772475607),(1333,1040450275608019079),(1334,12215279762),(1335,842273197286178962),(1336,8412683688093364576391),(1337,120960642089162),(1338,129207717511373),(1339,1026944424864219289),(1340,1107986675685122195),(1341,1139543212648308937),(1342,14765211723),(1343,120956950650963),(1344,16510755051),(1345,1040450275608092807),(1346,10671570959),(1347,74357719601440902302056622),(1348,1040433780786192519),(1349,14765604947),(1350,1040450275608289415),(1351,72846451646456524242059469),(1352,16980386008),(1353,576524530555273298),(1354,8412728728488557330644),(1355,3947868970543292301326),(1356,86441664356074460052430873),(1357,15906521293),(1358,990911229396148426),(1359,67962582286409492337299852447543697422),(1360,1666400588180938805),(1361,1071985919098724522),(1362,11437508292489815449622),(1363,10551929453568162258958),(1364,100067236438159),(1365,9076834013346746769582),(1366,76171219038350535755956427),(1367,7140032149418608024665832702009376),(1368,900817241850847366),(1369,13355924648406880313355),(1370,139104395952333),(1371,9335151511563212128465),(1372,16980386000),(1373,576512433309696026),(1374,1053963273648120012),(1375,10671497355),(1376,100952795824878851417890895),(1377,1085492869623087309),(1378,594276507640440773854356512918),(1379,9076770979995400331402),(1380,9076811512392046551190),(1381,6715330998190666883126),(1382,1071952929722867854),(1383,1058448728715903115),(1384,5866744739803985289270),(1385,123615100291544634567647238),(1386,102816485294234),(1387,1112516116586635318),(1388,203418040549458),(1389,1112521610857103526),(1390,4990042280206309508720936193736854),(1391,1085463728873414798),(1392,71939720181062681064751242),(1393,8892402596457726746766),(1394,12215099446),(1395,1896079222381535320),(1396,12550848566),(1397,819717261098623030),(1398,11142342353119804006414),(1399,716156463526002742),(1400,86441406191729420733243409),(1401,711647911263723535),(1402,711654512695975969),(1403,1139536064144801946),(1404,3772919422484454633838669965025302),(1405,1666395640378646583),(1406,86871082655759),(1407,100949106390486919353589774),(1408,1026944424863801489),(1409,1950085030084952078),(1410,98416425255046),(1411,14020102025498824892461),(1412,111225898279992691517685777),(1413,9076834030389176721542),(1414,842273197621723275),(1415,38689094571364202219560982),(1416,16510754991),(1417,8781438389294415822982),(1418,1396148323836420134),(1419,131951059804241),(1420,12617969311018801094687),(1421,129207717437594),(1422,837756402579128347),(1423,8855274911783164182555),(1424,871548477895258300936769241117),(1425,12322934001327489499150),(1426,9298240007917839073450),(1427,12483723322),(1428,96217938968711),(1429,96217938993287),(1430,10671562899),(1431,6715407572583371096198),(1432,1071982067720781999),(1433,842269349062525062),(1434,12080889886),(1435,1085464278964977830),(1436,972895730300797075),(1437,576512433309802522),(1439,1107986124788457619),(1440,968376735967207559),(1441,1108013067185733798),(1443,6862904952982655254586),(1444,810735354504175674),(1445,968374535870177414),(1446,702645111263797276),(1447,16510673071),(1448,968374535870136454),(1449,118209782210694),(1450,74355800919350063341387911),(1451,71939572589096243238879391),(1452,118208171581587),(1453,968374537145409671),(1454,8744783635362990448843),(1455,7932924197847889485967),(1456,111611907031174),(1457,138548129734672),(1458,819711762869313590),(1459,1035927977034801206),(1460,6899847980176219652230),(1461,15704776851),(1462,8781704148957403857062),(1463,1071982068190544047),(1464,123709823754381),(1465,15101296729),(1466,15100256345),(1467,1071953480082710663),(1468,1711436585663078508),(1469,129207381500043),(1470,12987016787981905813536),(1471,8781704123664945242278),(1472,13577380161132188983344),(1473,231453774987314),(1474,38689094571355955815170065),(1475,16108036313),(1476,13355929156955920621615),(1477,16913268865),(1478,837753099548024890),(1479,16108036305),(1480,5608467799828595417175),(1481,123159664853081),(1482,609136020532996752457189408918),(1483,711652310518538270),(1484,16510705839),(1485,131955691233424),(1486,15302295719),(1487,1071953480082833547),(1488,9076635854963142459558),(1489,114908629901446),(1490,10604486686),(1491,1085492869622997145),(1492,8892344068353730928655),(1493,4340792220601866263133282334138390),(1494,1080963972637270070),(1495,6863008536317665730587),(1496,125359426347162),(1497,1026944424528707788),(1498,819741997224288271),(1499,8154438261760695328822),(1500,87421443252359),(1501,15033810990),(1502,1582191371073917348503010435743750),(1503,9298167905236373741599),(1504,1612347497450889254),(1506,1134986279256858705),(1507,702640713217220636),(1508,16913309813),(1509,995412625906122888),(1510,1071953480081793039),(1511,120960373178443),(1512,101717107916846),(1513,74357424246344298681237678),(1514,132507124932784),(1515,1135033558256771143),(1516,6863017558367844556935),(1517,100615985537171),(1518,8781442908837834277003),(1519,15503646895),(1520,14094123083),(1521,1135035757280157795),(1522,1135033558256984169),(1523,16979836958),(1524,25503178877),(1525,100615985512601),(1526,1612380483001057383),(1527,8781713157805590397102),(1528,1008885488952279121),(1529,96217938968721),(1530,1053968764226060393),(1531,1071982067720773774),(1532,6789226069126792003731),(1533,15436513382),(1534,11745353867),(1535,16912908405),(1536,1859764),(1537,125356876423347),(1538,5111756550611651456282190982922287),(1539,138554572185712),(1540,1612350796187099206),(1541,13872528067961144795192),(1542,12550651934),(1543,74357350463871603470295175),(1544,1107986675684991111),(1545,1058470170803429546),(1546,8855148803289835233310),(1547,10335526995),(1548,4280153588489666617369),(1549,68725987065885),(1550,108207494643366677650391070),(1551,9076834014446325522606),(1552,8781492448984833540251),(1553,711625371812421662),(1554,1008893186338439197),(1555,123157852962846),(1556,511805451389564909778340492988831167217698),(1557,14497218655),(1558,1026944424931418320),(1559,1026942225505452127),(1560,16510083167),(1561,6752224486891466080280),(1562,12080840728),(1563,15704948842),(1564,1474638),(1565,1035927975088218151),(1566,1139536065151566024),(1567,74357830281905344559366318),(1568,1085498364161032367),(1569,132503232184495),(1570,1071953480081825831),(1571,963853886832238615),(1572,8633913996085943459883),(1573,1108004270019067927),(1574,436900847076114464),(1575,47153494062834282639663137),(1576,702645114417979425),(1577,436900846807679008),(1578,71939720181063231424749703),(1579,7896044219949998620695),(1580,963870386016215063),(1581,1008885483583037465),(1584,233104854622302),(1585,87421510344839),(1586,14905496164052754554914),(1587,968367938397724810),(1588,1008859096243494927),(1589,72542190581258370847277088),(1590,8634112112688173015079),(1591,747786514375139103323181146126),(1592,109412398870107956040917039),(1593,37783101309054662545375249),(1594,5801299032739074844463298571927578),(1595,122408351372412926619615298),(1596,563012082741264472),(1597,64683398121143515860746326),(1598,123315045737123898500644930),(1599,1071985919098437771),(1600,15089887043596923011106),(1601,96217939001489),(1602,1914089222441812010),(1603,76171182108822586939605078),(1605,14353233284986410025044),(1606,7464550728467797449364106182524944),(1607,4612194984015730294826),(1608,8892402629996791070865),(1609,1026944420635943057),(1610,16980295766),(1611,1396207703839662130),(1612,6715326495140123959319),(1613,1693417239149862968),(1614,14362583126),(1615,20771215915288153484462606280588328994),(1616,14362738774),(1617,10671595535),(1618,1396146124410445865),(1619,6288294709540321106910483858055195),(1620,4722848419710780194863),(1621,202868284858462),(1624,86441664446142054620454934),(1625,5801393133107538778032735481356320),(1626,2535590912581827700594536016633890),(1627,16617053857906804222867422093791944710),(1628,4746653347429854818777031474724894),(1629,316944992623184707087797510191),(1630,38689795628729638756933664),(1631,111834936554358909220741170),(1632,72540862415685063759560736),(1633,206716776783960),(1634,1080992561818869838),(1635,68916778546300497022845068),(1636,125356406439964),(1637,16107602032),(1638,16617114722467984875198678134427828230),(1639,6862891410292029530143),(1640,13208350699117684908079),(1641,1053900590075338767),(1643,4722888953759043084344),(1644,931003453725894969261518831672),(1645,2072803),(1646,114857251103395490076557414),(1647,9298167906338033598497),(1648,38689574254270711222100006),(1649,837756396002205711),(1650,1080943080641011759),(1651,15906275499),(1653,86441775194167088290963478),(1654,8781708650907428143278),(1655,8264843959342521901073),(1656,6862891436128740794384),(1659,711654513232846881),(1660,83569393999950),(1661,871555732151291876750899511328),(1662,7895891089862395871265),(1663,12080775184),(1664,810733705034997793),(1665,1134990677303369817),(1666,837753100084912186),(1667,5801229708097317846235003473887263),(1668,1134992874514653262),(1669,708130115437943616630119669777),(1671,98967925956720),(1672,5801145523941118382703999138914330),(1673,871582328814471303772095873056),(1674,711652313672720417),(1675,8486186877131357364311),(1676,1135039063197065294),(1677,1135006068452819000),(1678,1135008823003299928),(1680,316941063245309056467870146585),(1681,9335137998012329418926),(1683,5801229708097317585004231766827030),(1685,131953744543791),(1689,9298239938639143043128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513404,get4 s2513404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ffc61b80591019 0x1cf416c8cc8853f 0x2f40cf82db0f1b 0x10f40ec82dd03b2) (w 0x22b460240bd83b2 0x31440c841d98a76 0x10f628c8bee8323 0x2a042c981d90321)) (q (w 0x116c5e34191943e 0x25a442981d9978a 0x340c22d8b4c8f2b 0x19f4628879519f6) (w 0x18443947959092 0x30dc30686210d82 0xb841758241164e 0x64605e81910f2a))) (q (q (w 0x34aa107c979041d 0x30440dc41918322 0x217e35688b48f2b 0x22d60dc81e11311) (w 0x6e2485c10d144d 0x25e65ed890b0292 0x16445c98c790ca1 0x19ac45189790b26)) (q (w 0x122c52b8bdb0292 0x25e605e81911216 0x29e44858abf0371 0x228c60d867a8373) (w 0x2f40dc81909313 0x2d7c08881968373 0x41c55f8988967b 0x79417382850542)))) (q (q (q (w 0x242c4bc81b90b22 0x64605e821b0322 0x64c0cb804b0f29 0x7920dccbdb01fa) (w 0xb8413c82a1004a 0x65c5ed81b90b22 0x29e43ca41b981fa 0x3f40c981970096)) (q (w 0x6e405982e684f3 0x96c426479581fa 0x4d453c82a5114e 0x25e60c981970096) (w 0x16440f28bf91311 0x1e545dc81b912f2 0x3f40c981970096 0x64605e821b0322))) (q (q (w 0x2cfa0dcc04b0111 0x19aa4bcc00503ca 0x228a4c4c6511066 0x6e40cb4b3f9206) (w 0x213a0dcc1110326 0xaac61a8bff084a 0x6460c882bf057a 0x25e4455c8ab032d)) (q (w 0x2524bcc5930222 0x3fc0c74095803a 0x2d1607e8c32831f 0x32625afc1b118c9) (w 0xbf448d4bc38522 0x2bfe2428afe9237 0x33aa1d5c53d0755 0xc0454744838906))))) (q (q (q (q (w 0x2f1e0128bd8951f 0x190a4e9c48113a5 0x170c5c046438b82 0x249e5ea89269703) (w 0x992059c2890165 0x121c4664265836a 0x1a8e25e86a2919b 0x2c3a2e5c5c70b95)) (q (w 0x121465d4b0f8912 0x2d62c980b497b3 0x32e2303c4890c0d 0x121c54f4bdb890a) (w 0x11fe23f8aae890f 0x17c2090c1a10241 0x69c06245f18b7a 0x2a7e17e8ba6818b))) (q (q (w 0x1caa4e9c5c513a5 0x2f54139472b8b7e 0x120624088ae84e7 0x1b7a457c04f12f5) (w 0x190a14fc25b053e 0x1e445ff887d0a36 0x6ea4bdcc371996 0x211a083c10d020e)) (q (w 0x2abe3f687e90146 0x1cb25d3ccbf1039 0x252c1e183d305fe 0x2d140d4867a87a7) (w 0x6540c9897500f2 0x41c5b4472d9216 0x64c4ba8023115e 0x644083c15d032a)))) (q (q (q (w 0x29840c848af817a 0x64605e88af0222 0x3f456248af85ba 0x2b16175840b1726) (w 0x2d1637981ad0e21 0x31aa5b4c2e51a01 0x86c24580bd158a 0xa82562c19105c6)) (q (w 0x18412d82250392 0x18340cb884d0c42 0x340439680fd026a 0x90456288e3164e) (w 0x86c17282eb05c6 0xa860c888af017a 0xafc5c98b6918d5 0x64424582a1057a))) (q (q (w 0x4d454288728543 0x7f43068abb0c42 0xb8c1208b27186e 0x268c328472d85d6) (w 0x3400580070a32 0x114450f88cb0b66 0x27544b4857b1326 0x2c9c4758c3719ae)) (q (w 0xafc5c982bd0556 0xa8410d8d230e5a 0x122c05e8191115e 0x1cb415e82bf16d2) (w 0x2f410d82a11a46 0x32150c8af0322 0x2fc15f86870606 0xb744bc88b114f2)))))) (q (q (q (q (q (w 0x12c171859307c2 0x1a1e0888193032e 0x164c53c8c1111f9 0x4440c981970096) (w 0x64434382a08e5b 0x2f610d848b017a 0x16740c8c4f30b55 0xadc41e88df08ba)) (q (w 0x240c36e89d5148a 0x2c243f142a18afa 0x20dc2ce86c50d5a 0x1be463987e28d0f) (w 0x2894402821b104e 0x86c41386f90d0e 0x62a343c8090afa 0x9b4068862700e2))) (q (q (w 0xee412d827d054a 0x21a41488a930aea 0xaac36e893d0c1a 0xed413084ec904f) (w 0x2a4c2ba85210a46 0x1abc2be84ad1712 0x148636e893d0b6e 0x15f40328a2b0e49)) (q (w 0x1d82457c6b716c6 0x22c639187011a16 0x268e3af86ef0ec5 0x1c14515c0651455) (w 0x28ac3904a858dce 0x1bbc6594ac58dfe 0x22bc45889a3158a 0x212430686cd10d2)))) (q (q (q (w 0x2da6512875c9347 0x28ae37e8a2b0e3d 0x22c44f68b691422 0x268c30688af10d2) (w 0xae402b808a9347 0x47c06c80d3056e 0x21245d589030bd6 0x1bdc3fd80650492)) (q (w 0x1fcc3ea87370eaa 0x268c38b87fd0eee 0x33745158b689347 0x21a42ce88b109ce) (w 0x183445786bd0d9a 0x268c2c88c871092 0x96c16b8b8c9163 0x15dc0f981350276))) (q (q (w 0x24f41f382231a22 0x1b74495884110d2 0x19412485b70c1a 0x1c9439186e50afa) (w 0xf9e20c87050e0e 0x3641cd8cb718e9 0x18345d5812110d2 0x107c21380650492)) (q (w 0x1cdc3aa86f70ff6 0x1c5c3bb87f30faa 0x2f6a090c8b107ce 0x96c15187530392) (w 0x24f43ae89210aea 0x213c1558a1f0dba 0x308c1f9439b9502 0x22c480808c87cf))))) (q (q (q (q (w 0x38408f805715fa 0x16443ae83e701ae 0x1ba415b839b0b72 0x1d1c3a887070e4e) (w 0x330c36e86710bd6 0x1af42ce81f109ca 0x209a046c84f1092 0x2a4c2ba82f1036a)) (q (w 0x28aa1cdc6dd127a 0x2a0456284ad143e 0x3ac495439b8736 0x1894313800100e2) (w 0xbc40da827d04da 0x1b7449e8a930aea 0x185412182048003 0x175c3728227044a))) (q (q (w 0xfcc07580dd0302 0xbcc25684cb099a 0x16445158001036e 0x4dc09c813b0736) (w 0x16740468a851a22 0x21044348671109e 0x183436e88af0d7a 0x48414888490b6e)) (q (w 0x194c22f8a448003 0x103c43785e3090e 0x1c2438d8713082e 0x1c9420c86e500ca) (w 0x420c87050e0e 0x90c09c896a8003 0x178c02b808b18ea 0x364069811f0bda)))) (q (q (q (w 0x24ac43782b70572 0x1f543f987771206 0x22e3aa86f700ca 0x5bc329845f0b59) (w 0x1b3420f842718ea 0x212404580d90bc6 0x1bdc032892b10de 0x1fcc3ea87370eaa)) (q (w 0x438b87fd0eee 0x196611875c8003 0x26d2045c4190e49 0x33843a7408d81ba) (w 0xafc3ca40d98ebe 0x41c4f68b93023f 0x48640388090afa 0x4de05e8687100d))) (q (q (w 0x4e62c88a791169 0x9e209bcb93026d 0x200c2c88137057e 0x48605e821b0242) (w 0x6544ba80791149 0x4de48588f51216 0x16aa121c2d9121d 0x1484402853b087a)) (q (w 0x1f5c10d8b930b3a 0x20242be87f10ef6 0x200c42486cd0d7a 0x22b405e82430f8e) (w 0x484121811f143e 0x47e05e821b026e 0x4862538a050871 0x240a09bc8bf0762))))))) (q (q (q (q (q (q (w 0x1f12136ca4516ea 0x11ac4ad4279971a 0x47c51981370bce 0xae669581070436) (w 0xbaa1cdcb91167d 0xafc48a81970126 0x52409c409381fa 0x19ec32882e105ce)) (q (w 0x19142be82a113da 0x19ac4518b91035e 0x2afc484888f0e16 0xae404981071216) (w 0x10644274139823e 0xf9e61a8bff11d6 0x2afc484839b111d 0x24c09c82ab1216))) (q (q (w 0xd209cc11f0572 0x24540cb801d0126 0x65a049c0fd153e 0x22215cc10d178e) (w 0x179c21c83dd119e 0xe6e360846b0946 0x28141e189e10385 0x6540278448881f)) (q (w 0x10e41e881c302b6 0xe9c2b484178946 0xe6c17381c5081e 0x86c17582b904ae) (w 0xf9a1cdc9090126 0xe6c207c2ab057a 0x47c09c8093020e 0x25744818be4820f)))) (q (q (q (w 0x4e60d086e6823f 0x90a1cdc2ab07cd 0x272c38343e7817a 0x1d8c0cd8744887b) (w 0x1d840cd8742890f 0x291420c8d20899b 0x2cd43c888eb0336 0xb6c16c887d186a)) (q (w 0x28944064521820e 0x146c205881113da 0x11442d584a31602 0x2ffc4248a450d9a) (w 0xb644718ccb0f22 0x86c1f38521057e 0x17ae170890e87cf 0x1c6415085ed8e72))) (q (q (w 0x1dec40488071726 0x1182312c0bd0fae 0x340b284f10c8a 0xb9c66580070016) (w 0x1d44614876082cb 0x1182313c7550e8e 0x3741768d270336 0x1c4c38484f285db)) (q (w 0xd8c25e84f105da 0xe1418482ec88c3 0x11843f6872300ea 0x1fea176c363097a) (w 0xbb43bb87d50be2 0x59413d82e10c4e 0x167418183c503e2 0x179c1c4840b0872))))) (q (q (q (q (w 0x12f41b184a50946 0x9b452285ab08a2 0x1b3435e86a70afa 0x198c36e86711092) (w 0x90443785e30b6e 0x1d1424389b482cb 0x1f4c3c880dd05c2 0x5943b187fd0e4a)) (q (w 0xbaa0b2c86f0bc6 0x594136c9c30736 0x41c1f38625017a 0xbb60cd89b482cb) (w 0x167c0f58c690449 0x1ce422e8c2909e6 0x16ac487827b05c2 0x1d5c403857d129a))) (q (q (w 0x1f5c3bd87f11012 0x212436686bd017a 0xbac12085b71082 0x20342a08a1c86c7) (w 0x146c4238c93186e 0x2c02230cd0f05ce 0x128c2058461038a 0x15f44a685ab08a2)) (q (w 0x129a230c6cd0d7a 0x119c1d18625866a 0x2064313cb0108ca 0x86c1b18a3308c2) (w 0xbac08383e71092 0x17b20b2c165057e 0x37443785e305da 0x1d5c12187190f8e)))) (q (q (q (w 0x69c00042ed8fe2 0x1c1c3748ba50e4e 0x66c09c4363820e 0x41c0008139887a) (w 0x21cc5f78c368003 0x12942ad85611752 0x2c9c120821b08d6 0x41f3c2e11802)) (q (w 0x59412b810706c6 0x16dc42080bd05da 0x613681070a42 0x3442f1819d1369) (w 0xb84059886f0e72 0x90c37c890f0f8e 0x9b615f8a570eae 0x10cc61c8a6714e5))) (q (q (w 0x129425183891752 0x29142db84510cc6 0x1282176c2d90f22 0x12821b1c4a30866) (w 0xd409984330d36 0x71414680b30202 0xbb454f8a5705ce 0x415f80bd04da)) (q (w 0x21041f3810702ca 0x2f413682ed0b6e 0x59400082bf05d6 0x2f44874001820e) (w 0x16c45008556806b 0x28fc25141078a32 0x1a9c083816588d2 0x90401a8ccb1092)))))) (q (q (q (q (q (w 0x41e00082e305d6 0x2c0068a251311 0x5944658535000e 0x30d445f841908d2) (w 0xaac15f8c95121e 0x417180bd020e 0x59623488e8820f 0x30dc0fe8abb026a)) (q (w 0x243c16e8d23164e 0xb8c05e821b020e 0x146c5c040018002 0xbb61cb8afe820f) (w 0xf9e3fc84190e41 0x11865c0883f108d 0x1182290c997108d 0x34ca2adc51b0afa))) (q (q (w 0x12b44b74645823e 0x1b9e2a283328d0f 0x200a0eec59103ba 0x1d46404880718f2) (w 0x1dde3e284130f8d 0x1e563fd84190e45 0x1f563fb84190e3d 0x156a3ebc57d0e49)) (q (w 0x1f4c3e887cd0832 0x156e3e787110f8a 0x1d8c392813b0ee9 0x2e044f6851b07da) (w 0x1fcc2be88228fe7 0x1fce1548cdd13da 0x2e0428d808b0ff9 0x22e3f983e70faa)))) (q (q (q (w 0x1c8c58f87750ec1 0x1b342f1808b0ff6 0x212443786a70d7a 0xc3c3e1408b8ab6) (w 0x211c35e866f07e6 0x1f3462b84190afa 0x1c443e287d30fa2 0x1af45848aae8ab7)) (q (w 0x27b44248b630d4e 0x181c3f4477589ce 0x1dd4494875d0dfa 0x3740c287ec8fe7) (w 0x1c043918b1f0ec2 0x6163f9881d0ff6 0x16b23f9c94d0e49 0x11442d6c7f30832))) (q (q (w 0x1b342ac8389093e 0x102c27388490d4e 0x6143cac7d50f2a 0x150c1048b24830b) (w 0x20f44238bfa8fe7 0x146c20c85ab0da6 0x2ffc3c88ccb186a 0x209e16c8c3711d6)) (q (w 0x146c5c6857d0a41 0x1f143e987d10f9a 0x23435b45218f9e 0x92c30486370576) (w 0x7b41f68b6304fe 0x47c4f68cc30552 0x21bc2f188490d7a 0x1b7434884e7105a))))) (q (q (q (q (w 0x12b41f589f48497 0x10643828707136a 0xfb437787fc8577 0x1b3412583e70576) (w 0x178c36e86911092 0x2343a142bb90de 0xaec3fd87230ec2 0x21bc36685e319ba)) (q (w 0x209c04585211092 0xb643f987668117 0x207c150871e811b 0xaa412587830fb6) (w 0x341a125c8490d7a 0x1c14383813b0c0e 0x1e4a154c4190dca 0x93415b841f084e))) (q (q (w 0x1bdc38b85ab0b3e 0x20b441583ed0ffa 0x92c3ea84e70552 0x1af436686910bc6) (w 0x156c42486dd10de 0x2c7c50687608497 0x61412587fb0e46 0x22e456808b011a)) (q (w 0x2b9a0c2c7f3104d 0x2ffc5fd86d30826 0x239c665890f12f6 0x2eec45682d90fe6) (w 0x2eec5ef82db058a 0x314442b424b8002 0x9365c982510ea2 0x7760ee84c10d49)))) (q (q (q (w 0x1ce43e385e31369 0xaa642b886f0eae 0x2bd437c8cef0ead 0x34407e82a90577) (w 0x77412682e70166 0x150c288424d84a2 0x93612689c68553 0x2ffc5fd841313d9)) (q (w 0x32741708409121e 0xe6a126c24d03ba 0x9344e182eb057e 0x92e0008bbb0496) (w 0x2e02126c001050d 0x1fcc61b851b1226 0x332c12088ad17f6 0x9345ff8bdf05b2))) (q (q (w 0x612126c2d90f22 0xafc5e884b117be 0x616000824d05d6 0x11442f38909082d) (w 0x1b343ba8825129a 0x90417382511092 0xa1c0ee840f0572 0x9360c2824b0002)) (q (w 0x207438f82a10e7d 0x9343c187db103e 0x936000828703ba 0x1dd439f819b0eb9) (w 0x934045843d099a 0xa1c0ee829104a2 0x1e5412582410002 0xa1c0ee82410496)))))))) (q (q (q (q (q (q (q (w 0x2ffc60c408b8002 0x32745fd8c351996 0xa1c0ee808b05c2 0x674507408b8002) (w 0x1c043b08b1f049b 0x4ca150c7750e86 0x93215cc4a71746 0x1cfc37e875d1252)) (q (w 0x3f415c840b0542 0xa3405980d10202 0xafc128824105ce 0x2fec5ff897c8167) (w 0x2cc17084090f22 0x61414381dd0496 0x16b2045c08b0002 0x102c25184510db6))) (q (q (w 0xafc155824b0c8a 0xa1c5ef808b05d6 0x270c620408b8002 0xa1c059c2530a7e) (w 0x22e000808b01fb 0x139c2ac839f17e1 0x61626687228203 0x20120eec46b0945)) (q (w 0x92e403880914a2 0x936268801b0c15 0x2ffc36742a193ea 0x1d422c42b9986e) (w 0xf9e0cd87388737 0x30d461c819b0735 0xb6c16c878d181a 0x22c2c982410e5a)))) (q (q (q (w 0x20dc42e439b85d6 0xfae40388090afa 0x29141f6c4510945 0x34743c8840f8816) (w 0xe6c15582bd07d6 0x48c2ce439b817a 0x17bc41e808f0b3e 0xe5c58486b30d56)) (q (w 0x48e1cd8286811f 0x332a047c4e7011d 0x9045fd8c37020e 0x1d8460e875c820f) (w 0x1a9c16c81068737 0xa8a20bc2eb1092 0x12b426881c91806 0x2094411881f17ca))) (q (q (w 0x1b7434885931032 0x2fea151c08b082e 0x332c5ff859f09ce 0x107e1838a16882f) (w 0xaac42486bd082d 0xa8e1518427857a 0x22c2c981231732 0x10ac067812a8247)) (q (w 0xc016801f158e 0xafc08282a703ca 0x9bc1518b990b26 0xafc46280f705b6) (w 0x3de04585930246 0x41a091c593183d 0x41e3c88ccb1956 0x1344194865b062d))))) (q (q (q (q (w 0x216c5c2806315a6 0x207438087d1095a 0x1b7434887dd1042 0x3312031ca0f1256) (w 0x7962738b811612 0x18e3c5818500c5 0x139c0f28be309a1 0x3441cd806303cb)) (q (w 0x337415281c9191a 0x1cb414282e112e6 0x1b7435386cd0d22 0x164c1f081071092) (w 0x3dc09182510482 0x79464640638116 0x3c43488cdd174e 0x275436e86a70d9a))) (q (q (w 0x96c12882411092 0x41415381c9118a 0x164c175812300c6 0x18e21380f70116) (w 0x27ba083c1fd1305 0x164c17382851732 0x48e07b80630116 0x167c2ac8cb50aa5)) (q (w 0x796273882b105a 0x48a137c4511489 0x128c0804123884e 0x291437d86ad08a2) (w 0x27b45fb840b18c2 0x8bc5ff8bfb0a86 0xb841208bd304a2 0x18c09182eb134e)))) (q (q (q (w 0x18e045859301ee 0x3de08f84251869 0xfac080c40b03b9 0xaac09180f7023e) (w 0x102403182bf057a 0xb843c840638246 0x18e091806301ef 0x47e42486cd0495)) (q (w 0x1ba43a9839710d9 0x48e57e875f182a 0xae2117c13b0595 0x92e0318a2505b2) (w 0xb641758d0f11c5 0xa8c12587908547 0x66c22c424b85b2 0xa8e398871119c6))) (q (q (w 0x18840838cd30449 0x164c06c82a30c1a 0xa144628a11050e 0x92c4d382e70392) (w 0x164c39682eb0482 0x346a06cc0630116 0x1e44155811f081e 0x36414380bd057a)) (q (w 0x22c4e68063144a 0x40448740d980c6 0xb6c06c41019a36 0xaac15e8100820f) (w 0x22c05e85931262 0x284406c8107050e 0x366031808b0b26 0x22a080c1230ec1)))))) (q (q (q (q (q (w 0x18e06c8063139a 0x2d206cca890371 0xa7a05ac2bf085e 0x27a2083c9ef05b2) (w 0x12b4549889d0766 0x30dc5ff8bfb0816 0x47e15582bd1a36 0x90c4ea80f1020e)) (q (w 0x164c54080fd017a 0x2f3a083c0630116 0x2a4c28281350766 0x179425681fd1266) (w 0x9bc4ea89930c1a 0x15f43a7875d0ebe 0x349c0688b948373 0x164c481840b0372))) (q (q (w 0x6e6143886f0bc6 0x4ec0cd8c690311 0x178c38c85ed0f8e 0x2f43ab886f04da) (w 0x9bc3d2424380c6 0x6e2125c75b0ec6 0x4e42c98c1f0556 0xeb413784a48373)) (q (w 0x25e412580b50372 0x90c03185931502 0x41c143808b12f2 0x62403a87ee8373) (w 0x1d14392813b090e 0x178c12581b90fa6 0x90c05a806310de 0x22c083828712f2)))) (q (q (q (w 0x164c08f89308373 0x90c54080630116 0x164c083828712f2 0x287c03181b90116) (w 0x4d455d410780c6 0x47e0fe81110326 0x22c2c98b11020d 0x22e16e806380c6)) (q (w 0x21f403a819b0c09 0x41e61a8c39166a 0x25e401a80b5164e 0x403182e505c6) (w 0x1d4a01ac08b050e 0x1d7438386e9011e 0x23e57e8c150ec2 0x10f439381a70dd1))) (q (q (w 0xc3c61c41398272 0x12b436e869113ea 0x2fec4758c371996 0x14420dcc06305c6) (w 0x1ab45c085191492 0x2fec1208ccb0b6e 0x6e42a182e305d6 0x6e601a8063115a)) (q (w 0x20ca121c1f30591 0x23ac6658bfb0832 0xaac15e82bf186a 0x104c48741b98372) (w 0x2bd4660424b91d6 0xaac17582e504a2 0x332c5fd81b91066 0x18c1718035121e))))) (q (q (q (q (w 0x6e603182e30496 0x21243d183891571 0x904433426d89ce 0x30d41c482bf05d6) (w 0x9b42058419094e 0x23ac5fd84e70372 0x6e603182e31996 0x211c256857f0541)) (q (w 0xe645fd8c3709ce 0x1a443d18393073a 0x1b7442484bf107a 0x2fec66584e713da) (w 0x2e641f082e3121e 0x18c01a81b90b26 0xc1c0e4891c84db 0x41415f8407054e))) (q (q (w 0x72442d426f8b26 0xafc20382a7060e 0x2074410883b020a 0x9ba14fc40b0b26) (w 0x109461a86dd0d22 0xa7c171890f17f6 0x164c5cc826d0816 0x9b603180350372)) (q (w 0x9be5d08bed186d 0x2a4214fc1c915c1 0x9bc155895d0816 0x1b7434884e70b26) (w 0x2e6404582e317f6 0x18c01a81b90b26 0xb8c665408b84da 0x243a045c0630116)))) (q (q (q (w 0x2f403181b985c6 0x86c07e40bd850e 0x30da01ac08b006a 0x64c59e8b49023e) (w 0x4171811101b2 0x18c2c88a11050e 0x2d4083408b806a 0x2f40458b2705ca)) (q (w 0xb74143800105c6 0xd42c88b4f00c6 0xd602a823a8003 0x23e202ac1bb1649) (w 0xe4c57f408b8216 0x2f61a98546816b 0x8344d888350a71 0x2f64568161017a))) (q (q (w 0x31fa06cc5b9054d 0x112a083c5430416 0x102c625410b88ea 0x22e2c9808a823f) (w 0x249a105c5b10b05 0xb3a136c2410a32 0xee4666426f8dc6 0xa8e00288aa8543)) (q (w 0x1c152c5611385 0x12942f3813717de 0x242c00188430886 0x2454041858d1392) (w 0x2140868197003a 0x1fba15ccc310b72 0x4dc2f085e708d2 0x4de04289bd19ca))))))) (q (q (q (q (q (q (w 0x4dc54b826d12cd 0x1f0c3f481fd095a 0x249c28c8966826f 0x2a5c1208249137a) (w 0x1fdc3e284ad03fa 0xae42ee8137090a 0x20c00e895f122a 0x21409a819700c2)) (q (w 0x16e448588a9021a 0x4340c98c310b22 0x118209bc10d14c2 0x4dc45b426d8a36) (w 0xc741d183b0826f 0x14c203849f077a 0x129215cc0851352 0xae417f8a3106de))) (q (q (w 0x164c04284691196 0x1f9a15cc1370226 0x29c215fc75b0912 0x26a40158407077a) (w 0x12243f4431d810a 0x3394136439b8eba 0x1fac3f680a30fde 0x102c3bc81010912)) (q (w 0x2b74015426d810a 0xe6c089859304da 0xc742338b551232 0x1404282b9057e) (w 0xae09b81130b26 0x11342a382d316b5 0xc7417f8a3106d2 0x21423488cb0b76)))) (q (q (q (w 0xac09b81130b26 0x301c4d58ba68057 0x28c02c426d8b6a 0x7fc24487eb0573) (w 0x9b43be86bd0db2 0x2d6c153825b0556 0x164c205879903b6 0x1fb20ffc39b0226)) (q (w 0x1e02136c7610912 0xac15f831d03fe 0x4dc0898593010a 0x20c43a82828057) (w 0x44c2c9800503b6 0x151c33b813683ff 0xae09b802b03fe 0x7fe38384890e29))) (q (q (w 0x44c18e82ff1585 0x21415f81370b26 0x44c15142a78056 0x164c0158b11054e) (w 0x44c1538a61026e 0x14f45c3402b826e 0xc7c25784e309be 0x164c01581e1151a)) (q (w 0xb844df402b826e 0xafc18e8b1b02c6 0x164c089802b010a 0xafc18e4163826e) (w 0xa9e15e89be8547 0x303a06cc30101b2 0x36415383010b26 0x164c08983010b76))))) (q (q (q (q (w 0x44c0b182a3026e 0x2a8a06cc1370b26 0x150c15182830412 0x22b400280d903b6) (w 0x4dc2c981130056 0x36609b85931862 0x13842168a8109f5 0x3640f08a8d063e)) (q (w 0x21409b85930056 0x3662608cec8057 0x44e3278489123d 0x4de3b184890fdd) (w 0x113c22684650785 0xac0894163810a 0x22dc2c9802b1616 0xc1c1d989ea83b7))) (q (q (w 0x20f44fa85730b3a 0x1b3436988310db2 0x78627384ad0b6a 0x14c1de85351461) (w 0x2a141c08508d2 0x11a446582a385c6 0x22ca153c1db010a 0xd4422341e183c2)) (q (w 0xaf604283fb1352 0x1a9c34c84ad1315 0xb4e2da851b0aa6 0xc763af84890fd5) (w 0x111c36c83b30ae5 0xb4c2a983430d4e 0x146c2da84e70afa 0xef44f442d3863a)))) (q (q (q (w 0x127c1c482d286d3 0x4dc136839b010a 0x10260e48b9e87d7 0x76c45b82bd07d5) (w 0x1a1a207c2a7057e 0xfac213c40b0afa 0xac20788e10766 0x4dc13688b70b26)) (q (w 0xfae1cd831d054e 0x11440f0c57d03c1 0xa9c09b831d07d6 0x22dc2c9839b04da) (w 0x14c44d484a2854f 0x11a422680511362 0xa9c15f8353010a 0x127a1f5c8b703b6))) (q (q (w 0x304c13782bd125a 0x111c22680511362 0x22b4015808514ca 0xfac15f83530b26) (w 0x14645b81db054e 0x144137c2bf185d 0x17f40c1440f916e 0x23c2448b1d19ca)) (q (w 0xe241d1813915fa 0x16d4273857d081e 0x4dc136839b057e 0x2464042846b08ca) (w 0x2f4167810501a2 0x11cc2a185930012 0xfac0ed835300a2 0x22dc01582a7115a)))))) (q (q (q (q (q (w 0xf0402788fc80a3 0x2d2c4708199089a 0x142047c5930222 0x1e9c02840bd9212) (w 0x41601580bd06ce 0x4140b1c04f02c5 0xac05e836702b6 0x1440158b5300a2)) (q (w 0x25942618aac80a3 0x1e2426186d0817b 0x130c2628564820b 0x56c0b181948307) (w 0x2120b1c90906ce 0xac0b14199894a 0x164c5854163916e 0xd440b0844c83b7))) (q (q (w 0xaf44d482cf054f 0xafc2c98085093e 0x14fc01581db0226 0x1620edc16300a2) (w 0x16d416b825b112e 0x21461681da84b7 0x58a0edc163057e 0xac5a981db0cee)) (q (w 0x26a41b441db82c6 0x58c2c982bf133a 0x1440ed83a1074e 0x127404742bd810a) (w 0xc8c15e8111080e 0x58c2c981db074e 0x146015808500a2 0x1f0a047c4d913f1)))) (q (q (q (w 0x122458e8ce5152e 0x2bf418e826d0246 0x44c1e089448247 0x12243a741db854e) (w 0x30b40b142a78f86 0x2d4c0cc82bf010a 0x1ba215ec1630056 0x111a167c6f50912)) (q (w 0x22c089805306a6 0xc144d48465077a 0xe9c1d088b7057e 0x22e15e802b010a) (w 0x4040918489029d 0x10a44d483a303b6 0x220425185411232 0x164404285bb139a))) (q (q (w 0x22dc04582bd00a2 0x28fa080c02b057e 0x128c089c9a906de 0xaf404281010247) (w 0xc72080c2bf116e 0x246412486a91422 0xb3c18d83390b16 0x119409b83a3060a)) (q (w 0x404228846908ce 0x21445b82bf04da 0xaf41c480510b22 0xac5a840518116) (w 0xae0b180510222 0xac3a684890f5d 0x13940e484de80a3 0x12f44b689188117))))) (q (q (q (q (w 0x4427f85050a7e 0x111c0ed8343017a 0x9a41d982f1054e 0x1642b9825f04ce) (w 0x20c434c86d9039a 0x4dc2be85a10d7a 0x10b420585b5156a 0x7fc15a82bf1352)) (q (w 0x22dc042849f085e 0xe6c18e84ad00a2 0xecc4d7813680b3 0xdbc15a8447147e) (w 0x10a44d481ff10c2 0x2142da840b085e 0x2f602882bf116e 0xa0a080c9f100a5))) (q (q (w 0x4460428a3113e6 0x168448c885f0d89 0x23c2be82b50a8a 0x109c1fb81ff0736) (w 0x2142da840b085e 0x9b41d98051116e 0x12bc18e83890946 0xef41d182cf133a)) (q (w 0x66415f88b70202 0x44c088414f810a 0xef44ce814f026e 0x66415f88b70202) (w 0x2bf4576414f810a 0x82436389190c42 0x26c415385a103e6 0x15f415a826d059e)))) (q (q (q (w 0x26741d1836f04ce 0x26a405e886103fe 0x16d4205842f0852 0x14415f88b7010a) (w 0x214251814f0332 0xafc09188b6817b 0x66405e8137010a 0x9b4517892e817b)) (q (w 0x127c02c840b07f2 0x2f42c7839b010a 0x9b202cc31d116e 0x40416983bd133a) (w 0xafc04280590712 0x22dc05e858f0736 0x28fc1fc8a9a80b3 0x4420a7c0851352))) (q (q (w 0x4041de8111933a 0x16409b814f093e 0x22dc05e82bf010a 0x26a41fc86c280b3) (w 0x2f402c84a3029f 0x16604288b7057e 0x16ea05ec8cb0245 0x2f0c30c41638b2a)) (q (w 0xa6c045859e83b7 0x1b543698635107a 0x9b420388b301a2 0x16d42c7891b0636) (w 0x14402c8451010a 0x22e09b857d063a 0x22ca0ffc26f00b1 0x206440884171272))))))))) (q (q (q (q (q (q (q (q (w 0x26b2137c1c5102a 0x127415582b502ee 0x119423383050676 0x12bc0454283810a) (w 0x72425589508117 0x22c2a084e108e6 0x10041d9805100b2 0x2462045c1370afa)) (q (w 0x1b1c2a186351282 0x139c18e859f08e6 0x22c1cd88ad03c2 0x34421f857d0506) (w 0x11442da88790802 0x11a409b8051093a 0xcbc19c899d04da 0x1642328467060a))) (q (q (w 0x22e0ff82bf010a 0x167c35f88df1299 0x100c63389ad056a 0x11cc288843f06a6) (w 0x16a428c851b063a 0x163c1cd857d09ce 0xcbc04585b90966 0x4dc4ce830504da)) (q (w 0x11442da82bf00a2 0xe24232846708d2 0x16404281ff093a 0xad44d64051916e) (w 0x16d420583350b42 0x212c49b4059810a 0x4de0878a268117 0x232c31d41e180a2)))) (q (q (q (w 0x2edc3d741ff8852 0x30c4028426d8056 0x414137869a854f 0x119c23484510b6a) (w 0x8ac3654105810a 0x414239879d0a2e 0x64c0ae815b0886 0x12cc2c783fd032e)) (q (w 0x11a415a82a70b72 0x21421789ad00a2 0x22e2082c19904da 0x414615422b920e) (w 0x9be07f8bf2820b 0x1fba15ec4410325 0x106438a42bf890a 0x272434e8198859f))) (q (q (w 0x30aa082c085020a 0x6660428105085a 0x298a02ac1bf00a9 0xafc3fe42d382b6) (w 0xbe402c826c857f 0x290c35f405985fa 0x179c228857d00b2 0x41404285b51856)) (q (w 0x1f0a02cc199057e 0x185c02c419987c6 0x1eba02cc105010a 0x41601587b1090a) (w 0x9b638a84850e2d 0xc763dd89330f55 0x22421a8c8ef00a1 0x214028888b012a))))) (q (q (q (q (w 0xaf4201409580b2 0x164042849d00a2 0x20449f8350857b 0x128a1a8c0510056) (w 0x2121b4c085085e 0xe2432a436f8946 0x1a743d2439b80b2 0xf8e02c8085074e)) (q (w 0x10021f5c3f90201 0x2c3410843f7865e 0x5744a4825b0cd6 0x254c15e87d1021e) (w 0x164228869d065e 0x12b401587bd120e 0xf8c410858f103a 0xdba12dc08500a2))) (q (q (w 0x301c12d83eb87d6 0x96e02c82a707c6 0x96e12d83e31049 0x5744a4821105ad) (w 0x20340e8837b0f96 0x1d2c03482a70b1e 0x9dc1d682530df6 0x1edc408881517aa)) (q (w 0x71417e83010fce 0x16d404b890704b6 0x164028802b010a 0xd561b2835484b7) (w 0x33621bdc8810109 0x1aa43dd87cf0116 0xac2da89c70482 0x15f42a480590712)))) (q (q (q (w 0x113c027894a8117 0xf8e028815d1292 0x22c14186a90f75 0x90422880590712) (w 0xac042846b138e 0xaf406883ff07c6 0x96c02c869d065e 0xfac153858f010a)) (q (w 0x228a045c2a700b2 0xe6c08787a906a2 0xe8c1978703057a 0x16404284650d3a) (w 0x163c40f802b0f7e 0x12b41f58051120e 0x163c0458823103e 0x22e12d8059054e))) (q (q (w 0x14455f81e10455 0x22c17e83010762 0x22e02c825b0a92 0x4041de81130221) (w 0x21404584691196 0x2041b3408b80b2 0x257c4c8823b03be 0x1aa412082491386)) (q (w 0x2dac257859509ba 0x26f44548097054e 0x26741d18339065e 0x17744e482bf0d3a) (w 0x22c1c480510056 0x1194234805908a2 0x2a741b74111810a 0x164080837b088a)))))) (q (q (q (q (q (w 0x22e04589c90222 0x1444239810f16c1 0x14448384b3057a 0xad40cc41018116) (w 0x41415f8221090a 0x24b408041118056 0x16434e899d065e 0x30c404b808508ca)) (q (w 0x714173409780a2 0x11ac08880970203 0xa0204bc9ad010a 0x402063c0c704ba) (w 0x30c40a783f914aa 0x144042811106de 0x30c2080c0970116 0x9b438e836f029e))) (q (q (w 0x22c02880850202 0x26140ca4097812e 0xb5c10681ba8203 0x446045802b14da) (w 0xb5c1d182090111 0x2408480b91392 0x64c0ca80230222 0x57402c808508ca)) (q (w 0x64a05cc08b00a2 0x112c04284a307f6 0x22020a7c05102ba 0x57405c814f1392) (w 0x25e04b8051010a 0x9c0e140b986d2 0x110404a840302e6 0x2cb40cb81930096)))) (q (q (q (w 0x214217805101fe 0x26ea04ac0970172 0x2e6045805102b6 0x4b4098828b02e5) (w 0x2e448f80fb0326 0x119434e83c30676 0x2cb453a83350946 0x14404b808b00b2)) (q (w 0x88424289c9010a 0x33a045c02b012a 0x25609681310516 0x23cc0c980fb0221) (w 0x14404b808b02ba 0x21409180588117 0x22c23488cb0116 0x23fc4824059810a))) (q (q (w 0x121407187c3126e 0x4d40ae8221056a 0x164082826d1102 0x11a446580510056) (w 0x232c31e80850116 0xae045808508d2 0x16f441240519092 0xad439040598b86)) (q (w 0x9c0118406810b 0x1c6462d87568117 0x22f448740979a2a 0x4160878b048173) (w 0x1c0a088c2b511ed 0xac3f78bc512e2 0xac0e881bc8247 0xdb41b98a028263))))) (q (q (q (q (w 0x5ce12b89c2829f 0x1b5c2f985971445 0x129a0ccc02b0726 0x23240c341bd8752) (w 0x14ec52541e18056 0x170c410420d8a5a 0x96e2e2890e8457 0xa1c0fe85c51009)) (q (w 0x10b423b425d8056 0x1cd40cd871484db 0x1bf40e886f08503 0xa2e0818a6a8507) (w 0x1fbc3f58cc50a01 0x1c8c06d8cb0854f 0xaf601587bd0ec2 0xafe40e81d10f79))) (q (q (w 0x1a021a8c8550595 0xac0c343678056 0x62e015818a830f 0x12621b4c02b07dd) (w 0xac24a436f8056 0x626015818886e7 0x125a0c6c02b0319 0xac249437b8056)) (q (w 0xea601583f28737 0xfc21f1c02b07e9 0xac1c143eb8056 0xe1601583848707) (w 0xdfa1c0c02b0701 0xac1c3437f8056 0xfbe015892a870f 0x240a1f8c02b12d1)))) (q (q (q (w 0xac4da43f38056 0xfe6015884487eb 0x278a1fdc02b13bd 0xac42743fd8056) (w 0x1006015860c87ff 0x2752207c02b0db9 0xac43744178056 0x10ae01585b6884f)) (q (w 0x277221ec02b0e91 0xac50744598056 0x12160158a5288c3 0xfa2244c02b1109) (w 0xac14343e98056 0x124e0158852850f 0x216a24ac02b1445 0xac54944978056))) (q (q (w 0x12c601588508933 0x2762259c02b13d9 0xac52244cd8056 0x138601585ca89b3) (w 0x2a62271c02b1099 0xac63944fb8056 0x14c60158c528a43 0x323a29ac02b1899)) (q (w 0xac65445398056 0x15ce015872a8ab7 0x1a3a2c1c02b1331 0xac469458b8056) (w 0x16860158aba8b1b 0x2cea2d4c02b1a25 0xac41945ad8056 0x16de01585f28b6b))))))) (q (q (q (q (q (q (w 0x2c822e5c02b10c9 0xac07e45dd8056 0x1786015895c81fb 0x275a2f6c02b15f1) (w 0xac00045ef8056 0x18e01580628003 0x13da2f9c02b1979 0xac65844f78056)) (q (w 0x17f633983a88057 0x76e62c81db0e99 0x245a302c8c707d5 0x1fbc5eb876300ea) (w 0x2cdc2c2823a8c0f 0x182e033818a8c13 0x194a20fc41f0709 0x129a20ec41d0846))) (q (q (w 0x1d41c2442384e6 0x180e30183848c1b 0x176230bc13b0311 0x1042ec40d381a6) (w 0x18661bd838318fa 0x2b61e480ad0c91 0x104c213889b0735 0x21a420046378b8a)) (q (w 0x2b3a324c18d0c8b 0x245ee465582b2 0x1a060fe84588cef 0x28ec201858f0645) (w 0x19c301860a8d0f 0xf4443f80528c07 0x18e631c84a08d1f 0x1e7a34cc2170599)))) (q (q (q (w 0xe8c252469b88d2 0x1aa60de8c3c8d4b 0x4b2301c0dd0c05 0x227461e40cf819e) (w 0x1ace23488ca8d57 0x180a35fc99d0ac9 0x16343d54603861e 0x1a9a362cc6f0f9a)) (q (w 0x1b2e2ac86c780a2 0xfaa012c025010d 0x105a06ec41901ba 0x1d40c6460f8c1e) (w 0x14ec1298b6e831b 0x1b4612b8ca08d9f 0x32543fe85bf0001 0xb6436887fb0442))) (q (q (w 0x128c20583f28da3 0x1b4636888ea8da7 0x6943aa80f518f5 0x33f437b81ab0e6e) (w 0x88207ac6d10fe2 0x223c0258beb05b6 0x6943aa814701ea 0x33f437b81ab0e6e)) (q (w 0x235207ac6d10fe2 0x52c00e822102e2 0x3d407d8193032e 0x33f40d287370eaa) (w 0x1b4437b87f10356 0x24c02c806281eb 0x6740d387550e2e 0x1bdc64e8c950e6e))))) (q (q (q (q (w 0x882031c0f50da2 0x18e03180f591ca 0x282048c091198d 0x33a0a5c05b074a) (w 0x10aa067c2fb066e 0x1444ed41718d5e 0x8e2110c51b0b7e 0x19f219bc23b0b0a)) (q (w 0x30413b43a580a2 0x1b461cf837a8b0b 0xffa36cc4350379 0x3a40b746db856a) (w 0xe0a0b7c1890316 0xb8c21d46dd8686 0x16f4377c7bf0dc7 0xc1434e8abc8def))) (q (q (w 0x16e41d386c88e2f 0x1cae34e84a28d93 0x7e44b5472d8e2e 0x624166803b0026) (w 0x228421385e308c2 0x1044329403b882e 0x9b451f4737881a 0x170c1a387b88e93)) (q (w 0x1d2e52c82ea868f 0xe361c8838d0ca5 0x2db21c8c6450311 0x158c5c746458b72) (w 0x12c22b1c5b909ba 0x1daa3a8c5c108b6 0x1e9c3b5476782ae 0x16823bec9630eeb)))) (q (q (q (w 0x1efa3c4c1350b7e 0xb643d5878905c6 0x7cc00382530f7a 0x1edc0148b77047e) (w 0x65c0ca877d0b72 0x20c04087668053 0x17f421340298052 0x1efa2fec30f0103)) (q (w 0x1144234876789b2 0xa601487b71102 0x109412a85f30f79 0x1dac38781a916ee) (w 0x1b0405b8aef0e5e 0x1fc6418abf032e 0x1ecc37b87af0b72 0x1bdc24940b78052))) (q (q (w 0x1ebc05b86f1072a 0x1b0212ac0290f66 0x1cbc5968b2b112a 0x86c0d681ab0e1e) (w 0x1dd237bc0290f66 0x1c3c5968b2b112a 0x1bc437b8255084a 0xa43d9821b016e)) (q (w 0x2de04189808053 0x7fa12ac57d0999 0xb6466541ff885a 0x5c60b88504899b) (w 0x10021b5c5b106d5 0x99c22c45b193ce 0x1dd615a86e48def 0x24da2ffc5ff045d)))))) (q (q (q (q (q (w 0x106407183a90d06 0x116022805e8d07 0x240af86ed1295 0xfe61c983f88ddb) (w 0x9ca3bec075070d 0xe4c2b94273905e 0x1e3649188028f13 0x1d4c3b08a290ec5)) (q (w 0x305c1f547958ebe 0x1e66207867107e2 0x1e9e58b8bf1100d 0x1b72154c2090551) (w 0x17143e346dd8cc6 0xe5c1c2425d84ba 0x1ec612882ea8f53 0x10543e2c0e30751))) (q (q (w 0x1f560ac88ee882b 0x332a2ffc5ff07e9 0x1f7617187db8b86 0x16f43c847f180b2) (w 0x20ae5c58000904f 0x30e212dc2e304b5 0x16f4000483185c6 0x209a418c8310fde)) (q (w 0x104c1b9483385b2 0x20de209836e906b 0x20ee17d83bd15ed 0x2ae41ed81131529) (w 0xecc02943db8946 0x2ee455f8684907f 0xbfc5474845965a 0x17762e085dc9093)))) (q (q (q (w 0x1b42238c4711569 0x14ec28946d18b8e 0x9ce5ea82728a27 0x20ea425c2dd1065) (w 0x60c4d2483b8606 0xd9e2e28366909b 0x18220a7c2f9029d 0x68430146098a7e)) (q (w 0x1a0e15a86828c07 0x16da067c33b019d 0x17042f745b78b7e 0x13de2e184f68bdf) (w 0x2fda427c53f16fd 0x3fc34348518a76 0x2b617880ac8d0f 0x662150c2f10541))) (q (q (w 0x16f40f241998b8a 0x18662e0861883cb 0x31a2dac5c30b69 0xc040a740c7855a) (w 0x9562de8254829f 0x44a156c5c70be5 0xb040034113893a 0xd9e2098366893b)) (q (w 0x23e541831f011d 0x11a43a48b5d0899 0x20ac12d80008b8f 0x1d2655582e68be7) (w 0x1b243a482e90ad9 0x246c1b584a7067a 0x11ac00080590be6 0x119440c83050ad2))))) (q (q (q (q (w 0x11a402c85bd08ce 0x1e42174c5f30002 0x11a42de82e905b2 0x292a174c5f30002) (w 0x94c5ea869d06d6 0x11a402c82e90a7e 0x64a174c5f30002 0xd4c22188a3021a)) (q (w 0x181c10789090a2e 0x95c4198703034e 0x2a7c20582730e4a 0x26740598287094e) (w 0x20643a287fd0d3a 0x22b423584650b7a 0x14ec2dd8593143e 0x4234805905d2))) (q (q (w 0x287c02c410d8be6 0x180c39242738002 0x12943fe84330712 0xba640c87a50942) (w 0x129417483ad0e05 0x16f440f883105d3 0x43402c82730946 0x128a19ec5f30002)) (q (w 0x1e9404988bf0e2e 0x4342f385bd1032 0x24e2f9800100b2 0x86c4e1856117dd) (w 0x14ec45680fd0f22 0xcf43b184a50126 0x42de8059021a 0x2202049c2730be6)))) (q (q (q (w 0xba4486433d82ba 0x207c2518093067a 0x1642de881904e6 0x4342f980011062) (w 0x12841d0868e8127 0x1fc4139cab91196 0x17cc04980010946 0x16f43814001821a)) (q (w 0x33fc0338b348127 0x1d74032891c821b 0x1f4a174c7550ec2 0x170c3e8436b8b7a) (w 0xe4c28d84888867 0x228c2ee867a88cb 0x124c0ec83f08913 0x33dc1f3871883b3))) (q (q (w 0xad406d83fa87cf 0x17ce3d987570e32 0x12c60d283950961 0x16a2301cc0b0eb9) (w 0x2c8c5f843a5874a 0x31a43ab45a98706 0x1d8403a87ec8c0f 0xfe615a83f88d1f)) (q (w 0xda2061c0f90185 0xe4c68c46c9861e 0xaea2aac5590aaa 0x339c28b471785c2) (w 0x10b424f45178a1e 0x8a42b14749909a 0x3b43ae42298a1a 0x13a4150450d8f72)))))))) (q (q (q (q (q (q (q (w 0x158e00080f489d3 0x65a415c3930fa1 0xfa200ec0fb003a 0x1432177c35b05de) (w 0xfac1b48b1916ca 0x31f21b4c36900ca 0xdbe1b9836f071e 0x17f21f4c57d0441)) (q (w 0x1c1c3aa81db0832 0x2ecc4d484788a1b 0x1d6c34e40cd819a 0x20c60ce887c88f3) (w 0x30e2429c30f1811 0x6743a04855821a 0x11404f48578dfe 0x1ebc50586f0808b))) (q (q (w 0x216e0fe85a0813f 0xbe417d84c71459 0x2e1c5c784a6898f 0x212642489a890bb) (w 0x1cba126c24d099d 0x1c1638282b50002 0x1be0fd806f0261 0x19bc4618aa507d5)) (q (w 0xd641b084fe90bf 0x7c40f584d086b3 0x1f3c25687cc90c3 0x219e5b387ba90cb) (w 0xe1a249c4130925 0x1854102486d8cca 0x53463186c0840b 0x180e35b86028c2b)))) (q (q (q (w 0x20de3fb88371005 0x1b5a437c67307d5 0x64443ac4530836 0x1af42ce86cd055e) (w 0x9f4118419180a2 0x16ac28d852709e6 0x16740f884f118ee 0x1ccc394873b0966)) (q (w 0x1b3435e84530afa 0x170c207893d00a2 0x4640872e84fb 0x108463e85ab0a4e) (w 0x1cec02886cd04fa 0x15f42e187330e52 0x2bc11081c684fb 0x1af4605840f127a))) (q (q (w 0x23b434582df00a2 0xfcc209842118ee 0x1cec229845704fa 0x1ce42be85c30e66) (w 0x29d43a0427d89b2 0xcd421785ab0a36 0x1b34228873d0946 0x9f42be85c300a2)) (q (w 0xfb426c473389b2 0x1c141f9840b07db 0x1d82382c27d0e66 0x27a2399c763092a) (w 0xb8400643f787ee 0x221668b88028e77 0x6544778083114d 0x1e942b48bb2911f))))) (q (q (q (q (w 0x17c636385f09123 0xd8a363c4130bb9 0x12921b1ca9f0d3a 0x29f459144238846) (w 0x104c1d4489588a2 0x14fc5714897861e 0x22a615a829a913b 0x1f12455c3930ea1)) (q (w 0x82c31547c58832 0x34e069841c8417 0x182220ec5b9080d 0x68430546098abe) (w 0x98c1db85788c57 0x1a7c35085c90c8e 0x7bc2a6852b0d46 0xca401e80170432))) (q (q (w 0x18845e082270b16 0x3c421588590802 0x12b40b8835d082e 0x3c620586da807b) (w 0x4d41d98be90895 0x21a4339818701ba 0x1004213819b0d9a 0x4078872f00a2)) (q (w 0x3c60b3894c81bb 0x1c7431d87d70965 0x1c7c214842d0816 0x53c297874882cf) (w 0x59c391853b133a 0x29a4214871d1352 0x98e124852082cf 0x1c7434e87790dca)))) (q (q (q (w 0x14ae16e8724876f 0x1c8c3868721076e 0x10b42dd89cd0a7a 0x59c38a871d1352) (w 0x14f435f43b78b1e 0x16ac27287230a32 0x15f438e859d0442 0x1b3435e84290816)) (q (w 0x15360b3872100a2 0x1c3c38681fd0ded 0x171c09a8001169e 0x163c390854d0e4a) (w 0x1c740b383b70e22 0x170c3c28722876f 0x1b921dbc58f076e 0x15f4295454d80d2))) (q (q (w 0x1c7c391840b0966 0x7e4280452b876e 0xc2c32985db0a3e 0x21842bf86af13ea) (w 0x12cc215869104fe 0x14ac388840f0bc2 0x1c8c2e184e7095a 0x102c38d87130e12)) (q (w 0x1c8438e89a906ae 0xedc38f871502ce 0xc2e23b8ab482cf 0xc2a1abc2af09d9) (w 0x1c740b389a9085a 0x1c34034858c8617 0x4387824104a6 0x13b435c856c89db)))))) (q (q (q (q (q (w 0x167452b84e50dca 0xffc35e86cd0556 0x1c7c38a840b00a2 0x10a40b3899d076e) (w 0xc2c39285bd0e3a 0x59e18587250afa 0x14436687650945 0x15f439285bd02ce)) (q (w 0x1c74355430b8e4a 0x2c32185c1670616 0x136439243b782b2 0x6f4251845108ee) (w 0x13da276c1670e3a 0x22b43f9870d0492 0x16dc3908a690e3e 0xc2c39287230afa))) (q (q (w 0x129c1c484a308a2 0xb740b384ed0dca 0x19c20f860a89db 0x13de2df84e2883f) (w 0x59c38e82fb0e55 0x21e464b8b4285f7 0xce62c7832f0672 0xe8c19c87810761)) (q (w 0x99c200863505f6 0x13b438881670e3a 0x1c8c000870f0b86 0x270c16142fb8616) (w 0x1564120800105d6 0xe2427380510d4e 0x1c8c2e182fb0e3e 0x59e0b384a70616)))) (q (q (q (w 0x179458a88c10591 0x156a17dc2670c6a 0x2564307430b84ce 0xfea19cc2670dee) (w 0xe8e13385ad02fa 0x13642bb8135182d 0x24f42be82670b5a 0x1c3c16d8711081e)) (q (w 0xb9439285c10002 0x241c38544ed8e32 0x33dc6288abf026e 0x1eba276c71909da) (w 0x33a295c6f100ce 0x165454040cf81f6 0x137441e86668ab3 0x78418386010392))) (q (q (w 0x7861f388cd0d12 0x9ce355846904e5 0x21c42e288051022 0x208a2bbc8210b7a) (w 0x15dc16e85b78b7a 0x15dc2a4822a8aef 0x97610d825c8457 0x65408a80230111)) (q (w 0x10ca2bbc0010326 0x8ac0fe87cb04e6 0x714413443385ba 0x170621988328b7f) (w 0x25b22e1c5bd0fdd 0xdaa2e2c26904be 0x8ac0fe84330b82 0x97416e8b8a8457))))) (q (q (q (q (w 0x16f4392422b8456 0x10ce2de87be84bb 0x10ca2e0c0db02cd 0x16f440f44338002) (w 0x271c17088268b8f 0x99c1b546019096 0xe2457f80f48c8f 0x199e00084a50f4a)) (q (w 0x2ecc07a84ad0bed 0x1a4333856908ce 0x187c34886650b86 0x42e3886b0c36) (w 0x10cc1158b8b0482 0x180412b80930b7e 0x22fc396422b8b6e 0x16fc34e87a506c6))) (q (q (w 0x8ae5c5822b1236 0x232c13945b788d2 0x16de11585b704e7 0x8aa2fbc1e309b9) (w 0x11a4139422b84b6 0x8ae2db822a84e7 0x8ae11580590fba 0xa742dbc2d90c8d)) (q (w 0x224230fc89f0866 0x29a402c87a5029e 0x186c30f80e301ea 0x9740e2822b0002) (w 0x1a42e1414f8866 0x95c049814f044a 0x53e02c89c30482 0xa3e1158469051d)))) (q (q (q (w 0x10e20a7c2e3029d 0x129c502899b14d2 0x10e60e285690456 0x111a2e1c0690fdd) (w 0x38c49b86310dba 0xf4407a83890fde 0x12843d284a3094a 0x10cc15a85bd0002)) (q (w 0x186e12b8c90888f 0xb641b58439088d 0x7442e3825d038a 0x186c04985c30866) (w 0xdae2de822b0a76 0x10e612b83ad0845 0x111e1b582a50949 0x15762ae855f0845))) (q (q (w 0x158425383310241 0x137461f858f1386 0x16dc21941218002 0x1d1409a80c48663) (w 0x18cc2fd846b089e 0xcc430282990766 0x102c07a809301c6 0x42538bb3149a)) (q (w 0x10cc115853b038a 0x114440b87df04ba 0x15740908509054a 0xad41b5852f088e) (w 0x6c40e4821b0b7a 0x72c12e822b0a76 0x10cc0e885c7039e 0x24e3f8828f029e))))))) (w 0xc58fb6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(14,87421443186823),(18,752188008854315146),(20,1112489175263993910),(21,10551893420373096783894),(26,8781564506578871238795),(27,13355909257),(29,1427393350175690775158579862549573200995631122),(30,1427416490872854581979107158318139087715090466),(34,62871669684262096637894792),(35,792727552393306248),(36,13624279181),(40,3383424),(41,128657626120396),(42,76171182144862932320731270),(43,16616688715103144019930474951534026758),(44,16913399937),(46,66498447057536491931697290),(49,14362001441),(50,1035914781552861214),(55,38689426612764127604891659),(56,122406174417886809864421391),(64,576509136654090262),(66,1053925882802413623),(69,1108004270018519175),(70,9298240006267967332398),(71,609139043659274607859764289671),(72,564566249851293671611146838159),(73,1013409432162279471),(74,65289816381322892860866696),(75,1008893188151312417),(77,6493956555211755569288),(78,62871669684262096637902986),(79,86444911365836851571318810),(81,16912392270),(86,2028471242300489109506482273075206),(87,13652112894997371207764),(88,66498742214450520209424524),(89,1974447),(90,100949475365906288218857486),(91,118209245339783),(92,1008905282241437727),(94,1139534415548571857),(97,64987511238522682488291475),(98,1080987615828647983),(99,126034796605192810220724249),(102,1026944424528289937),(103,517519691585268614672229220487),(105,136129065463146919049809389030130734678022),(108,1071985919299895470),(110,4401669159974907956794270645690390),(120,1711436580092354587),(121,118477903405421912725274630),(122,14362787926),(123,16912719996),(126,1974318),(128,8781708649253664145547),(130,968372336846889098),(131,129207784300683),(133,139102315061402),(134,810734804009607183),(136,40878588655868441953494042424681635862),(137,9335079445721696100561),(138,963870386017198219),(143,1108003719926718487),(145,100954603745421208274419759),(152,4722830383870988599310),(155,118208171483271),(156,711654513233231905),(162,163425615864559321056148537350),(163,87421711753363),(164,87421711687819),(165,8892253978219175354504),(177,130857320497334),(178,16980385946),(179,123709487775768),(183,8296213649545309759541139105619982),(184,576519582752784426),(185,16174719121),(187,995414277253963912),(193,132507124932816),(194,8855148809893817745441),(195,1288047087694594070),(196,1288047087694594062),(197,1288047087694561294),(198,10551893420373029634070),(199,968361341193633816),(200,174245343403993950395932294542779195252770),(204,4612194984015663169615),(215,80273610948643),(220,16980377696),(221,94018043199622),(222,123709555286161),(223,124804368777350),(224,14905419600110310195234),(225,99515601338502),(227,194620672491619),(230,1612345298024587305),(235,10847144907794660253702),(236,76168082668461356982403104),(237,963870386419859479),(238,15101264029),(240,1459108630272185119552706228672643398657729807295665356822),(241,100067236438150),(242,62481180615028041070818253816407195695),(243,126456052375686),(255,9335110970919289037015),(257,163425616307353245215308726278),(258,14905446625006609326090),(259,968376735967305887),(261,76473561187231633413800112),(262,1139543212648112304),(263,102266259726495),(264,128654538793103),(265,128655344099466),(272,68727262290027),(276,5010337073743604459551406974951595),(277,15704530991),(279,1414162721943052317),(280,8195009587544643838644278230581282),(289,172634801659954),(293,123159665082457),(294,59485062437019639940397353020015870024),(298,8389492828),(301,16980377729),(305,4612194984014454841361),(306,247607957310063223079140941863),(310,9335079445721964552407),(311,968370137823649937),(313,16980517089),(314,102266796671155),(315,100067639189650),(316,963872585039945786),(318,1008892086827491356),(320,702645109988270111),(321,8486322008206566809616),(323,1425454),(325,1040450275608043655),(335,71939720181062679454105639),(336,247614305056154502556540813318),(337,16980410507),(339,109417084915129649931599914),(340,1062978719843836079),(342,508960090113040416),(344,117570471175457090184601610),(348,13651725580481950498866),(349,1008893188419747873),(350,5801363412875189371982506428325920),(351,8855473083357954695207),(359,83568857112654),(361,129207381516427),(367,3187027),(372,108207716328610264363876382),(374,100949475365900790123339790),(375,55497419007054343252594314072614830150),(379,14794739153262386675778),(381,130875112096656881810341943),(389,576519580135383087),(395,12027664488512367419398),(396,12027736550504451858438),(398,94909310753744476157894682),(409,9076879079033056018598),(410,1026944424662892697),(411,8781686107067412504746),(412,8117143916960140419114),(414,1026944424864080031),(415,119311374540934),(416,128102769434758),(419,113647513365766309310562358),(421,1486230763086635018),(422,1486246156249423882),(424,563000534916022298),(426,128656887865482),(427,2129908049421764597126422304489506),(428,1630361895557537869),(433,132506453811353),(435,4280081524847844720672),(436,103371643899066700337438802),(439,67797767510161627584789409332214644768),(441,12987084341976316444704),(445,12987084341976316379168),(447,1504246261309063238),(448,12322785372643846045710),(449,1504246261309063182),(450,1504246261309030414),(451,1504245711217672206),(454,123314603015258981840576578),(456,576478346570055694),(461,12987084341976316444752),(465,4722632226037676908575),(466,8855121772899199582240),(468,1540279456911376406),(469,1085494517279621265),(475,842273197621764235),(477,1522263958689046546),(489,1053959970884829322),(493,1139545411201802460),(497,1540278906820018198),(499,8264852999535111446559),(500,8389533803),(501,1540279456911474710),(502,15101263997),(503,576478346570022926),(504,576514084792107040),(505,8389328952),(506,10551803340134145040406),(507,9076834030941080535249),(508,34155954870285056608567321),(509,576491542320398358),(510,576508584750628889),(511,70376529526840),(512,3539072),(516,1071953480082612263),(519,3440768),(522,12618009843414642122777),(523,3408000),(526,1076479072627376278),(527,55501070202298671326601762004529307665),(529,1085498367181193392),(531,3506304),(533,3473536),(539,123159866687640),(540,132507124899985),(541,12215287862),(542,4722888948260679376921),(554,123314123386407213708361757),(556,576493191252230170),(560,576478346570055702),(562,37783101309056311812685853),(567,125359158263965),(568,16980517069),(569,76171182144862937690120394),(571,1139536065151606984),(572,1013431425616298014),(573,1026940026482163865),(574,1026944424931295389),(575,871585955739576174885965848608),(576,555396320233986056471815483610283811291146),(577,10551974491763392094230),(578,1504253408134668358),(579,9297870667660967288857),(580,7140032149418681856698464980369440),(585,576514084456497184),(586,563012083009781840),(587,576519583088295974),(588,70376529608786),(589,132506252443793),(590,125356741959815),(592,1085492869623152852),(596,8412728728488490205329),(599,1917155),(600,4722803382616336883729),(601,63779258556504),(602,1058442130840871051),(611,9335133493865228083380),(614,16107659376),(618,13208332681419566997542),(619,1080950778497736734),(620,1024092),(624,34155991763778151360233489),(625,70372704010266),(628,18777475348516194578546800924689514502),(630,1008924524231794712),(633,309519165997612314212440637474),(634,13282160193960348811304),(635,563012079788113946),(636,1085497266528649392),(637,10551803352778528759833),(641,3984978645767281827866),(645,594245071879327059109264850984),(646,529893348768790968095509962782),(649,132506923409578),(651,1071985919098699956),(656,4612194984014454849553),(660,500916249433730844048614312445708524388418),(661,819734300642762767),(664,53332220182560),(666,53332488618016),(667,132506923581645),(668,563012083009732650),(678,5608458760187908653071),(682,7464550728467797377298265874898992),(684,1085496718249345206),(685,576519580135342127),(689,1753174),(692,1085492869623161041),(697,563012083009585200),(699,7895990177304360976528),(705,70372704010282),(706,116010692018355),(707,309520375071023889232731373602),(708,972878686729740438),(709,576487143736950822),(710,4722830383871055749134),(716,940945655755223049760129097776),(720,70372703944730),(724,100953570727747032017616910),(726,70372704051226),(728,576490992228941846),(730,62129319903288),(735,16913309825),(736,8302003190655757836311),(738,2170465435547891206616247550935046),(740,14351864145614343323654),(741,4722875446807444709393),(742,14499438098204019736582),(743,8855274904080005603375),(744,14647012050793696149510),(745,14315123789751604543522),(746,1693417238075727897),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,12987070831177165439005),(751,13577366650333239574576),(752,70375724220472),(753,3514655),(754,3547451),(755,15101296841),(757,15033671776),(758,460561452939996877705229623318),(759,563003285641101341),(760,2596457948432488976775887899197474),(761,67706561224914376659304498),(762,3514649),(763,589329584920792343777581056134),(766,4722830402015615115286),(767,2176940998273362272278),(768,16912875649),(769,931007080355455601385994125342),(771,1008893184392421391),(772,72846525437937515333279914),(773,10551893412126692392977),(774,12322785372643577421855),(775,70376529477682),(778,10671595655),(779,10551803340134145040398),(780,2158003661430264906565246617357488003359393888857611157510),(782,16624574905800796888285198),(784,3547439),(786,1026944424058912921),(787,125359426314385),(788,61479147827040502342054075154961858594),(789,10551893411576533925905),(791,1071985917487825005),(794,3547447),(795,53332488675408),(796,76473450484243694790344921),(797,9335110972568891982024),(798,139103523578009),(801,14020088509751603503133),(802,9113745542284175786150),(804,576477796478664718),(805,1085492868750647441),(806,14942313105852063088706),(807,711649014735487006),(808,1035908187906162790),(809,15052993570294320398402),(810,1058448728715944075),(812,1053960520640651402),(814,87421241376814),(816,3383631),(817,3481935),(818,3514703),(821,1080944184179867760),(823,3383639),(824,3449175),(825,3514711),(827,1071953480082743435),(829,702641815480746012),(831,203418040418354),(832,4722848400468722704410),(833,391851654448078873),(834,1053922586415644778),(835,65289927305007554123473030),(839,1080950779504091151),(840,3449191),(841,8633918497494601515146),(844,1414190210337841178),(845,9335106467319258972364),(846,125359426871496),(850,1026944424864284817),(852,1139536065151565969),(853,1139543212178546904),(854,3481969),(855,3481963),(856,1108003719927636118),(857,16980418785),(858,29922832695026112912244742),(859,138549069258782),(861,4722762847470307696671),(864,10671595662),(865,129207717478605),(866,6125867125761287662362824324538382),(867,12987070831177098330141),(868,12618036865563303231567),(869,576522881690370096),(871,1085496718114906287),(872,12987016787981905428497),(873,123709823098936),(875,508960090381549647),(876,123708548259985),(877,576524529883865113),(879,15302295731),(880,15101198429),(881,16980033590),(883,9076879075184429359270),(886,128655411232915),(887,12214829110),(891,576493191587774490),(898,85770296500252),(901,684627416971264024),(907,1008905832937685025),(921,76171181784504590567866398),(923,123314123386405015691821122),(925,15302107283),(933,11812413494),(936,563003285104230429),(947,138550679666742),(949,819735405792378934),(951,14094540954),(952,10671472667),(954,684626312023171088),(955,1008923976758140986),(956,123709823754385),(958,12322780866295170981919),(960,15101264077),(964,4612194984015663063088),(966,1053968771675086944),(968,16912908412),(969,2535581007851665260734022372622370),(970,911200040096166688525550100510),(971,1085495067505197165),(972,46548366858543641076695062),(973,1414189110826254383),(974,72846451619420630209118346),(975,1053963273446785228),(977,1855545175863656528),(978,1085492869623152855),(979,131956428898385),(980,12322933991431280402446),(984,12349464721),(994,1540278906014588953),(1002,102816082550923),(1006,16980508801),(1008,15704760426),(1016,1966209),(1017,9298240006267967332527),(1043,16912908417),(1044,12322934001327489499206),(1045,8855274878243026100282),(1046,196819561537571),(1047,125359158403281),(1048,810733697048502289),(1050,12987084341976316436512),(1051,871579309156640740424255406112),(1052,1035951069798907993),(1053,139102651064474),(1054,3449209),(1055,128657626071123),(1056,3481903),(1057,71939757254709658328088714),(1058,1053929734247948394),(1059,1693417239149863000),(1060,72846451646456524242100439),(1062,8892402629997126877384),(1063,8892384588107202551974),(1064,8892389114796842541198),(1065,13208377722364716834895),(1066,98966650880015),(1067,8633778867209890963487),(1068,3481959),(1069,576519580135317530),(1070,16108036321),(1071,124825907809688310046449686),(1073,2547999),(1074,1053968769124950074),(1075,1053968768856514614),(1076,3547423),(1077,11142297321521979711530),(1078,1932087675817869326),(1079,1932092624492707862),(1081,11142315338119512449038),(1082,563012082338537551),(1083,208915598770229),(1085,10537271312),(1086,12080873500),(1087,9335137998015148269772),(1088,125359426863258),(1089,13208332681418425950255),(1090,8486511163792654278743),(1091,15973802199),(1092,118208171557017),(1093,118208171548814),(1094,716157013415608374),(1095,6862977012776253407290),(1096,1085492869623111884),(1097,76168193357941247314985006),(1098,100950988043956329078448142),(1099,12618036870511105531926),(1100,86871955701790),(1101,3514721),(1102,1085463728604979342),(1103,3449143),(1104,3416379),(1105,1134987379708313724),(1106,1008886590141939808),(1107,837749804301860922),(1108,1396146123604959254),(1109,4612194978516896579613),(1110,1884387),(1113,1711436585461702748),(1116,125903880405126),(1117,7822338331537795268742),(1119,123709421101208),(1125,16980418780),(1128,626470204061682465021393207496),(1131,120960843423946),(1132,139103523545288),(1133,1396148323769171990),(1134,1008923976489705526),(1135,3416445),(1137,131953744789648),(1141,14362771542),(1142,14315123807345938333762),(1144,87421510426771),(1145,102815008759955),(1146,1008893738108371040),(1149,118210050646163),(1154,172627285434394),(1155,14429708435),(1159,15033860192),(1160,116009148244110),(1165,9298244509318174744777),(1166,1612350795918393382),(1167,80273610948686),(1168,1053929181136314398),(1170,139101778206877),(1172,8486340030308973068315),(1174,138554573168849),(1177,1414189110826229786),(1178,74659803275195596707946638),(1179,1396148323836420118),(1181,972895727079022663),(1182,3449203),(1185,12416630936),(1186,120960373448851),(1187,1085498363892047977),(1188,12550660238),(1189,128656954572938),(1190,25502392412),(1191,1026938926702100680),(1194,1666385743700254775),(1195,108202698242195238399959087),(1197,138550948864156),(1200,117661301424274),(1206,2170465435547780508135207559380998),(1211,11142315338119445266446),(1215,1085498367650955439),(1219,120960373448863),(1221,13356005721448725102666),(1222,123709555384477),(1223,139104060407989),(1224,15302295723),(1225,3416427),(1226,1085498363892015185),(1231,8486511180284925698087),(1232,102816283967647),(1236,1026944424662982860),(1241,1026944424931434711),(1243,87421510361227),(1244,9335137998015013798062),(1248,1507377),(1249,1482928),(1250,131953543463056),(1251,138550948790428),(1254,15503909039),(1255,1139541563380875469),(1256,13577312604388730871887),(1257,1585320400450560032),(1266,1441849),(1268,9076834030941080535240),(1273,130307229155533),(1274,1612350795918622790),(1275,9076870067985376362710),(1277,129207381934285),(1278,96217939026059),(1279,11437373169657520209951),(1283,100949475365906288218857546),(1284,10671538315),(1288,16510705895),(1289,15101198493),(1290,8412728728487953268889),(1292,12618009843415447429145),(1293,8781442908838840983698),(1296,16175128791),(1300,111225787599529900205940815),(1302,9335151511563212128460),(1304,139104060408020),(1306,14462706768234112671750),(1307,9076870067985174044711),(1308,931039717589260245355782144072),(1309,9076770979996205572249),(1310,1139543212648169617),(1311,139104060408025),(1312,13873608931871713525801),(1315,1085494518957662409),(1318,1085498367650955409),(1319,9076838534540707905737),(1323,16174743697),(1324,12416393270),(1325,15302107275),(1326,10671595670),(1327,1630361895557636173),(1332,15772475607),(1333,1040450275608019079),(1335,842273197286178962),(1337,120960642089162),(1338,129207717511373),(1339,1026944424864219289),(1341,1139543212648308937),(1342,14765211723),(1343,120956950650963),(1344,16510755051),(1345,1040450275608092807),(1347,74357719601440902302056622),(1349,14765604947),(1357,15906521293),(1359,132506252288153),(1360,1666400588180938805),(1363,10551929453568162258958),(1364,100067236438159),(1368,900817241850847366),(1369,13355924648406880313355),(1370,139104395952333),(1371,9335151511563212128465),(1372,16980386000),(1375,10671497355),(1376,100952795824878851417890895),(1380,9076811512392046551190),(1381,6715330998190666883126),(1382,1071952929722867854),(1384,5866744739803985289270),(1385,123615100291544634567647238),(1386,102816485294234),(1387,1112516116586635318),(1388,203418040549458),(1389,1112521610857103526),(1391,1085463728873414798),(1394,12215099446),(1396,12550848566),(1397,819717261098623030),(1400,86441406191729420733243409),(1401,711647911263723535),(1403,1139536064144801946),(1405,1666395640378646583),(1406,86871082655759),(1407,12322888959833724805134),(1408,1026944424863801489),(1409,1950085030084952078),(1411,14020102025498824892461),(1414,842273197621723275),(1415,4722722293080878473238),(1416,16510754991),(1417,8781438389294415822982),(1418,1396148323836420134),(1420,12617969311018801094687),(1422,837756402579128347),(1423,8855274911783164182555),(1425,12322934001327489499150),(1426,9298240007917839073450),(1427,12483723322),(1428,96217938968711),(1429,96217938993287),(1430,10671562899),(1431,6715407572583371096198),(1432,1071982067720781999),(1433,842269349062525062),(1434,12080889886),(1435,1085464278964977830),(1436,972895730300797075),(1440,968376735967207559),(1441,1108013067185733798),(1442,6862873421734660751393),(1443,6862904952982655254586),(1444,810735354504175674),(1446,702645111263797276),(1447,16510673071),(1451,71939572589096243238879391),(1452,118208171581587),(1455,1819518574713471015),(1457,138548129734672),(1461,15704776851),(1463,1071982068190544047),(1464,123709823754381),(1465,15101296729),(1466,15100256345),(1468,1711436585663078508),(1469,129207381500043),(1470,12987016787981905813536),(1471,8781704123664945242278),(1473,231453774987314),(1476,13355929156955920621615),(1477,16913268865),(1478,837753099548024890),(1481,123159664853081),(1483,711652310518538270),(1484,16510705839),(1485,131955691233424),(1486,15302295719),(1490,10604486686),(1491,111834936554358917139660850),(1494,1080963972637270070),(1495,6863008536317665730587),(1496,125359426347162),(1497,1026944424528707788),(1498,819741997224288271),(1500,87421443252359),(1502,1582191371073917348503010435743750),(1503,9298167905236373741599),(1504,1612347497450889254),(1508,16913309813),(1509,995412625906122888),(1510,1071953480081793039),(1514,132507124932784),(1516,38689574294818503111663663),(1519,15503646895),(1520,14094123083),(1523,16979836958),(1529,96217938968721),(1530,1053968764226060393),(1531,1071982067720773774),(1533,15436513382),(1534,11745353867),(1535,16912908405),(1536,1859764),(1539,138554572185712),(1542,12550651934),(1545,1058470170803429546),(1546,8855148803289835233310),(1552,8781492448984833540251),(1554,1008893186338439197),(1555,123157852962846),(1556,511805451389564909778340492988831167217698),(1563,15704948842),(1564,1474638),(1565,1035927975088218151),(1567,74357830281905344559366318),(1569,132503232184495),(1570,1071953480081825831),(1571,963853886832238615),(1572,8633913996085943459883),(1575,47153494062834282639663137),(1576,702645114417979425),(1578,71939720181063231424749703),(1590,8634112112688173015079),(1592,109412398870107956040917039),(1595,122408351372412926619615298),(1598,123315045737123898500644930),(1600,15089887043596923011106),(1601,96217939001489),(1602,1914089222441812010),(1605,14353233284986410025044),(1609,1026944420635943057),(1613,1693417239149862968),(1615,20771215915288153484462606280588328994),(1617,10671595535),(1618,1396146124410445865),(1619,6288294709540321106910483858055195),(1637,16107602032),(1639,6862891410292029530143),(1640,13208350699117684908079),(1645,2072803),(1647,9298167906338033598497),(1649,837756396002205711),(1656,6862891436128740794384),(1659,711654513232846881),(1660,83569393999950),(1663,12080775184),(1664,810733705034997793),(1666,837753100084912186),(1668,1134992874514653262),(1671,98967925956720),(1676,1135039063197065294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2513404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c60082dd1371 0x209c04980c50456 0x57417340938126 0x18e435540c5829a) (w 0xb7454f80d908ee 0x14ec049821b0a5a 0x1fc2090c22b0fe2 0x4842df809306c6)) (q (w 0x24c12d8b8a8127 0x4862e08c468127 0x1f720a7c06705d9 0x8ae049828704a6) (w 0x24c1438c430fb9 0x1802115c22b05c6 0xa1c115805904a6 0x3044d040598126))) (q (q (w 0x1d41c840939296 0x6b438540c180b2 0x96e02c84268457 0x187212ec0590d95) (w 0x6d60d981b50362 0x177a147cbf51041 0x18fc28186ad06ee 0x4d40ae8b271266)) (q (w 0x90461b851b032a 0x1e4461c8d0f00c2 0x99c10f85b0854b 0x30ea198c0590dee) (w 0xcc2141c28300d2 0x6540cb813501a2 0x1641b9436b80c2 0xe4602c85a286e7)))) (q (q (q (w 0x167a213c0590b39 0x1642ab443380b2 0x11de02c8552888f 0x16aa281c0590b5d) (w 0x1641bd450980b2 0xe6e02c839a86f7 0xfc21f7c05907dd 0x1641fd43f180b2)) (q (w 0xff602c83fc87f7 0x142297c0590d75 0x1641ff405180b2 0x154e02c8a3887ff) (w 0x103a200c0590801 0x16420b440f80b2 0x10ae02c842a882f 0x116221ec0590879))) (q (q (w 0x164230445980b2 0x125e02c849688c3 0x138a24cc0590931 0x1642ad44e380b2) (w 0x156e02c85828aaf 0x16322aec0590b15 0x164587455f80b2 0x162e02c85a08b07)) (q (w 0x2f6223fc05908fd 0x1642d6458d80b2 0x167e02c85ca8b3b 0x17b22d0c0590bc1) (w 0x16409845a380b2 0x44602c81108263 0x1bda2d5c0590d89 0x16401d45ad80b2))))) (q (q (q (q (w 0x16be02c85fc8077 0x20d20b8c05902e1 0x1643cc45b180b2 0x16f602c86488b6f) (w 0x762040c0590101 0x16430741d980b2 0x170602c8b068b7f 0x14321d2c0590749)) (q (w 0x164340450d80b2 0x171e02c86da8b87 0xdba2e5c0590be5 0x1642aa436f80b2) (w 0x1be02c806e8aab 0x20da2efc05910b5 0x16425845e180b2 0x17b602c85f08963))) (q (q (w 0x6422f8c0590c05 0x164249419180b2 0xf602c803c8927 0x166206ec05901b9) (w 0x164185459980b2 0xce602c83388617 0x7821d1c0590745 0x227c207405980b2)) (q (w 0x94c16e87f283c3 0x5540ac8a1b037e 0x30020dfc2090a86 0x6fe10481bf15aa) (w 0xaa43f984c50d9d 0x6fe5a082dd037e 0x81c5378b0d0125 0x6fe0ae81bf0002)))) (q (q (q (w 0x1672103c1e10539 0x99c1fd45f3826a 0x10ac2568c848bf7 0x18063f487eb0bfb) (w 0x180e3e784970f99 0x1d743af89211711 0x183e2738bc08c0b 0x1f3c3e68cd10f55)) (q (w 0x1f1c15687c28c37 0xab43d7461d8fa2 0x1d040cf875e8c3f 0x170e13385c28c63) (w 0x1daa31cc4410805 0x65c013804b120e 0x6a41f8463f8806 0x1ecc387814d0e5e))) (q (q (w 0x102c228842d0862 0x1edc46c87668c8f 0x110431f864708a2 0x1bc412b874a8c7f) (w 0xfc436b81ab0f7a 0x102c22887b3086e 0x13643df8ab90e5e 0x11443d7863f029a)) (q (w 0xfc221bc7b7105e 0x1d3455c87b3033e 0x4a4175463f8e5e 0x1ef438786f104ae) (w 0xfc436b81a90356 0x11a43d941298816 0x1cbc3d784370252 0x102c3db882f0c7e)))))) (q (q (q (q (q (w 0x114426c87bf08a2 0x1d34446870e8253 0x1ecc1f8819f0352 0x4a426c87bf04da) (w 0xf8420584510f6e 0x6a42f741298e5e 0x18fe28c8508886f 0x1362323c2530ace)) (q (w 0x199e397864988b6 0x18ee17f82f90c75 0x109c22e82b709e5 0x15f426c83f30a12) (w 0x1cbc20587ad0ed2 0x1a0602886cd0d7a 0x1ef434081130f7d 0x59c21484a1094a))) (q (q (w 0x44e3db8129085e 0x1bba250c2ad0f79 0x44c3d9840b086e 0x295c3de44378e5e) (w 0x6ac3788a5915d6 0x111a344c3730736 0x296430f848f1382 0x11c43de8a3f0a32)) (q (w 0x19243df81290d12 0x11ec028867d0d4e 0x44c3d984370e1e 0x44e397840b0f6e) (w 0x1daa094c8d714e5 0x10de5dc8b2d157e 0x6ac3a6870f0de2 0xa1a30fc19f0352)))) (q (q (q (w 0x55c18e876b0106 0x64c19e804b026a 0xc7653a87b7032e 0x129437883ad0f79) (w 0x114422e80571852 0x4d40b6816b0a12 0x47415b811b0326 0x1ed438780d701c2)) (q (w 0x15e06887ad0ed2 0xcd44a684510639 0x17e439787b700ae 0x7c420085e50d9a) (w 0x15f402886bd084e 0x1efc1f9811301ea 0x15e068840b0dc6 0x1eec06bc3e90f79))) (q (q (w 0xcd43db8a7506c6 0x1edc02b81db01c3 0x15e37187bf0226 0x46e37186670f7d) (w 0x1ecc08987b701c1 0x5ae37187bf0236 0x1a6418a813f0159 0xadc34085db09ea)) (q (w 0x1eac34b816b0e1e 0x117c4c386530c9a 0x1ed44a6850908a2 0x1b3439787ad0ed2) (w 0xfcc0f884010bca 0x1af421380810652 0xed41d9857d00a2 0x46c3d9805707d6))))) (q (q (q (q (w 0x1b8c3df825b0ce6 0x5ae08980f50816 0x15c2be80dd0e1d 0x1b8c3df811b0f66) (w 0x5ac3a6811301ea 0x1efc08d87b301c2 0x2b943db81130dc6 0x37617287be80af)) (q (w 0x2c618283710161 0xf7408a809100b9 0x64c05882ff0852 0x11ac2f384a5032a) (w 0xb943974091829a 0x38602b87808163 0x1cbc070861f0f65 0x1b8c4c389c681c3))) (q (q (w 0x1edc25186a507a2 0x10dc38781a90f66 0x9ec2f641138e5e 0xe2408982410876) (w 0x126c25283c50f7a 0x1c3c0d487b30d4a 0x1edc3d68769086e 0x44e39786e30f7e)) (q (w 0x6ac3878a770f65 0x1edc08986f1034e 0x1bc2070c0e10e5e 0x67438787b31602) (w 0x3843a6819b033e 0x1d9a070c72f0f6e 0x2b9407084510dc6 0x1e403e876a81c3)))) (q (q (q (w 0x32c0ba84a880f3 0x16c04c8a148197 0x128a04cc03308fa 0x32c096411380ae) (w 0x136202dc05b066a 0xfb43df40cb88a2 0x118208ac0570dc6 0x11ac089411b826a)) (q (w 0x4b62d385348227 0x1cf20b5c13b0b39 0x5b6400875b033e 0x192c18280330141) (w 0x5d623680a184ae 0x13e20f8c00900be 0x95c17c853306da 0x5b40f883e684f7))) (q (q (w 0x7c623a82bb04f6 0x7c43ab817519ed 0xaec0b6827b00be 0x4ca0bac00908ea) (w 0x2a0f8c49d005e 0xa8c32742b78582 0xa8e1ec83df03e2 0xc1405080330089)) (q (w 0x1d5c67b82a30c96 0x9ec12b816d02ea 0xadc17540338576 0x22940cf867a808b) (w 0x2f2c011809a8547 0x17c151802f0142 0x9ec01983e7008a 0x5d415d816d04ae))))))) (q (q (q (q (q (q (w 0x11d40b6402388ea 0x11620985b48067 0x1f1a02fc3310b79 0x33dc3ab40a1968a) (w 0x11d41718d0082db 0x22920bac4690372 0x9ee09b8abf120e 0xa8e67f81ab10f9)) (q (w 0xc560dc82f985c6 0xc7639881ab0de5 0x65218ac4690629 0x2c3432a8a6f0422) (w 0x2d7c2ba421182b2 0x155c0fa8331838e 0x73c2eb868b0592 0xa740a1814103a2))) (q (q (w 0x18d4133805f07f6 0x103c49e84010bca 0xcf40be859c867b 0xdb634b8552867b) (w 0x1eb43da8c770afa 0x9d6142827486e3 0x1f4a142c57d0879 0xf163df87250d06)) (q (w 0x3843d784a10f65 0xf7649e840e87b3 0x2c541efcc450591 0x77c11f43ed84ce) (w 0x2f545b744298106 0x24a21bc54504a6 0xc840aa86450466 0x130c4fb88b90fe6)))) (q (q (q (w 0x15145988c0105fa 0xb6421b80830faa 0xe5c2b98c368127 0x300467f8ccb0fe6) (w 0x24c12087911872 0x252421b807f05b2 0x16144a5409385ba 0x8ce0008a6e82ab)) (q (w 0x2d1a049c093050d 0x237c20b443782ae 0x32c3c8443d9166 0xce43e5445d838a) (w 0x1e7c28882a903e6 0x131418183010982 0x7145ff845d0b72 0x7f4408445f87c2))) (q (q (w 0x16e43e580d90672 0xfa440840d9850e 0x1419085f688db 0x144416a844b0786) (w 0xbf426080d908da 0x16e426284c30606 0x117c0e282910f22 0xa4422e83e10b2a)) (q (w 0x12ca002c1c517fe 0x1fd42c78bfb16e6 0x11740e28bff000a 0x1400087b6800b) (w 0xa461298286800b 0x15941c48aff00d2 0x16e45ea84c50986 0x10ac33187e70df6))))) (q (q (q (q (w 0xc1c11482868787 0x14441c1837f00d2 0x1304539879f0686 0x16e426283030602) (w 0xf0c40687e70712 0x2f5422e842b0cc6 0x16e42b283ad0df6 0x1440a84c50986)) (q (w 0x6fc143422987c2 0x21ac08687cb06ff 0xd0c0f983830672 0x131426085170a22) (w 0x164c3db87e70b72 0x18840e2858f17f6 0xf0e21586630802 0x12b422fc83f0931))) (q (q (w 0x2fec5ff83c31022 0x90411487f50b1e 0x15945ea83ad0712 0x71422e8005102a) (w 0x16e426284c30602 0x2ee445c40058d66 0xcc1518b2d157e 0xb9440081c51a02)) (q (w 0x1f9a019c8cb000a 0x60c40a822996fa 0x14429a867d0712 0x114400288010b72) (w 0x17f2019c0331196 0xe4c3f342a38a36 0x16e41c48183102a 0x23aa0c1c0051002)))) (q (q (q (w 0x20040e2858f0926 0xb6c3e543c3800a 0x204428881f30672 0xbdc33480af095a) (w 0x115c49e873d0842 0x1d44298845108a6 0x2ffc29a840f0926 0x1f6426284b70982)) (q (w 0x200400087b70b72 0x2fec0198791000a 0x2be0e281830786 0xb6c40a864701b1) (w 0x116c229873d09e6 0x109c4a6850908a2 0xffc41e88df055e 0x1edc125840f082e))) (q (q (w 0x130c2c8858f17fe 0x20042dc87d90efe 0x7140198791000a 0x364000859481b3) (w 0x109c10b83568307 0x115c24683390746 0x14243e5845108a6 0x1f643bf82db129a)) (q (w 0x237c06c8bfb0f22 0x1edc207883d082e 0x2ffc00288010b26 0x2bc0c181c50066) (w 0x185402588ba815f 0x1d6c5ac888b1112 0xc0c18082fd015e 0x103c41e85d50e3a)))))) (q (q (q (q (q (w 0x1440085930f6e 0x60c0e2803317fe 0x2bc324873c815f 0xcc3c880051002) (w 0x15045434005838a 0xce00284c30982 0x20545be8c830629 0x2fea057c4510a7e)) (q (w 0x284428a88151582 0xa1c2ab88111502 0x7cc2dd87e7015e 0x4d409d82c90eb6) (w 0x19f439e85e50cc6 0xb94200842b09c6 0x1304465826700a2 0x1f2c3db8005098a))) (q (q (w 0x714475800105ba 0x1b5c20589e881b3 0x29a428a8815087e 0xa1c2ab88111502) (w 0x7cc2dd87e7015e 0x4d409d82c90eb6 0x10042ce867d0bca 0x131417e84c100a2)) (q (w 0x43db8267000a 0x1cf422882dd0f96 0x2be06c88cb05ca 0x26da06ccb991021) (w 0x2ee447988bb02b2 0x566181830105fa 0x60e028867d0451 0x2fec3298c8103c9)))) (q (q (q (w 0x29a42928527050e 0x22cc40882551732 0x1244125841b0842 0x143ec877f096e) (w 0x1e4424580010f6e 0x1f9a0f2c1c5015e 0x1af435381e50dae 0x103c34880510d9a)) (q (w 0x116c16d873c83cb 0x2bc3c881e50453 0x8a40c141e5838a 0x714057879103ca) (w 0x170464f4183902a 0x2f240cc887709e2 0x1b343ec877f096e 0x1f9c4e8878903de))) (q (q (w 0x1e4428d80510d4e 0x66640a81c5015e 0x1f643bf819107e5 0x2f240e287910f6e) (w 0x20543f38001015e 0x166c3c989d083cb 0x1edc3ec877f055e 0x29040e2879110ea)) (q (w 0x2f2402886a70d7a 0x1f9c1c98001015e 0x7960f28421102a 0x20340e4854109b5) (w 0x18d40f28c9b162a 0x2f2402884010d7a 0x60c3e581991022 0x1426184c1102a))))) (q (q (q (q (w 0x60e05780010f6e 0x15945ea8257075d 0x1314261830105fa 0x12620ccc1830916) (w 0x92c4f484ad0766 0xbf42be83f30816 0x2bc3c8848b000a 0x14f45fd853b1022)) (q (w 0x2be0e281830332 0x1a42b682410abd 0xc0417e86fb075e 0x43db84c50986) (w 0x71429e8bfb0916 0x60c0cc853f0f42 0x295c15580ae8333 0xb0a057c1990306))) (q (q (w 0x1f9a0c1c001038a 0xaac1f640af815e 0x9741bc855e8333 0x7444e084e7123a) (w 0xa1c3db840f0d22 0x1fd20f2c0010fce 0x24744ab83071592 0x60c14d80d109ce)) (q (w 0x18d434881e50556 0x1f9c0028401081e 0x200414387b703a2 0x1eda0c1c001015e) (w 0x1a4a0f2c00119a2 0x99c3e5815d0422 0x12b42be82770aea 0x43db840f127a)))) (q (q (q (w 0x145408b6b1022 0x1acc3c88183102a 0x60e0e280af1002 0x84649b82dd0f95) (w 0x18d43db81c517fe 0x22ea114c0010802 0x64c50485571692 0xbf40e280d1052a)) (q (w 0x43db83030602 0x88410888188497 0x1fd418f824b0452 0x1edc38e82b50f8a) (w 0x100431a840f0ce2 0x72426f83070002 0x84626084c3000a 0x5643c882630df5))) (q (q (w 0x5663f381c505ba 0x43db830b0f95 0xbac15282248443 0xb0c10889c111c6) (w 0x188411082dd02b2 0x205414381c50802 0x20340198811187e 0x426084c30306)) (q (w 0x1b8412a4159800a 0x20541c183890a9e 0x144428a853b0686 0x10ac33184c50982) (w 0x2fec09881f30abe 0x56459a80750066 0x200414387e7038a 0xce00087b7015e)))))))) (q (q (q (q (q (q (q (w 0xe242a8856d1029 0x131426184d30c1a 0x10ac331840f0d22 0x1edc2af824103a2) (w 0x7140ac8b3500ea 0x60e00082870fce 0x71435980330f21 0x15d2019c0af1002)) (q (w 0x13bc2658bff0b8a 0x1f6425b81c503ca 0x103c49e86910f6e 0xb743f383130002) (w 0x4c40c189770f96 0x2cd403a87b703a2 0x100431081c502b2 0x20443f38001050e))) (q (q (w 0xb6c04d41838066 0x90412487cb19fe 0x7c11289770006 0x1d40e481e31552) (w 0x18840e28159166a 0x20443f382870802 0x203461f88150066 0x426084c30306)) (q (w 0x1144459401f800a 0xe2435984a50f22 0x7c26f83070c1a 0x60c4068c3f102a) (w 0x1b3433180331022 0x130c26080510856 0x7140ac8b35000a 0x2bc40082870fce)))) (q (q (q (w 0xce4e6801f8002 0x8dc04d82db0425 0x1e8a04dc01f04a2 0x1ea425386610816) (w 0x26c37d83b1072e 0xc01680270042 0xc0417e83070646 0x2004273854909fa)) (q (w 0x1f9c0198bfb015e 0x1443d14003838a 0xec41cb84a70816 0x200418082fd0df6) (w 0x862a487e7015e 0x22ec03d8047165d 0x2b2407c8103024e 0x843d882510586))) (q (q (w 0xc0417e84e70006 0x7c00080050606 0xcc5fd80af1002 0x145884003838a) (w 0xc40a4021803e 0x7c00280d90042 0x7c0028b988007 0x2bc3598800805b)) (q (w 0xcc21e87908067 0x71421784a308a2 0x2bc4008021102a 0x1f2a016c02d1022) (w 0x4340df81950be6 0x71401682c30f62 0x1f9c00f80010f6e 0x27da001c00300c2))))) (q (q (q (q (w 0x7c00284c10a8a 0x3445f940058006 0x102c29783a90eb6 0x20541768cff094e) (w 0x19c400f87b70042 0x2bfc1c4830f081e 0x714475800517f6 0x200421586630fce)) (q (w 0xb60018001015e 0x129c068840b0b5d 0xbf408683b1032e 0x1f9c05788010602) (w 0x145fd800311d6 0xb40308021038a 0x16740ae87ca805b 0x43db8c83026a))) (q (q (w 0x27d2019c01f005a 0x3b44ff83e30ae2 0x1ec41558033166a 0xc3c0108815005a) (w 0x19c4348800517f6 0x23ac200840f0c6a 0x1edc3f3801f0006 0x7c4001c1c50002)) (q (w 0x1d3c0d18710800b 0x862288534803f 0x2e0a016c4250e41 0x229c256840f04ce) (w 0x296a019c6850ca2 0x13c01a40478006 0x1ee00180cc806b 0x2c0a04dc2570295)))) (q (q (q (w 0x2be2ae84010506 0x33617f834f14e5 0x11ea06cc0030609 0xc44040f98006) (w 0x43600188d88207 0x26a2093c00311a1 0xc4a7414b8006 0x60e001833482b3)) (q (w 0x2a006c0030019 0xc003400b8006 0x716001887e800f 0x11ba0f1c0030f49) (w 0xc36f41e58006 0x8460018af683e3 0x2fda109c0031661 0xc31e42218006))) (q (q (w 0x9260018c928453 0x9b2125c0031321 0xc34e42638006 0x9de001885084db) (w 0x1aaa141c0030d51 0xc5d942a58006 0xbde0018bb085db 0x2e7217ec0030ad1)) (q (w 0xc1ed42ff8006 0xc0e00188488603 0xd8a182c0030e75 0xc105431f8006) (w 0xc8e00188908417 0x189219ac0030c4d 0xc31d43398006 0x2460018090869f)))))) (q (q (q (q (q (w 0x16a04cc0030131 0xc15b405b8006 0xe00189b2856f 0x88c03087710b85) (w 0xa1c0fe84010c42 0x1ecc402824104a6 0x22a21abc7c70002 0x4d42ef436381c6)) (q (w 0xebe18582868747 0xf0e00087b3100a 0x10021edc9c30425 0xf0c00087b305f6) (w 0xbac1ab87c70556 0x34449b435786ae 0xbac12085988787 0xfa440443e38556))) (q (q (w 0xfb640288070372 0xfb412989c3121d 0xffe0b5873887db 0x1f1a21fc2930865) (w 0x19c2d443ff87fe 0x2b62229c7e30df2 0x103c49e82f105e6 0x310a22ec2dd0fbe)) (q (w 0x2552236c25305c2 0x1f041ee82f105e6 0xbce42c842a85e3 0x1eb2178c45d05e1) (w 0x15e2178c2f10002 0xfc21eec4cf1276 0x1de40a5445d884a 0x11d60a682f688df)))) (q (q (q (w 0x684404807b0e05 0x11ee3b184870346 0xbc4060803f0561 0x94c23a89c688fb) (w 0x11a405e8ab888eb 0x121e2738390817b 0x6c40db84d50f05 0x126644287f68923)) (q (w 0xe1c2e6838f1469 0xfbc33280e90706 0x11621c3c2f104b6 0x218c0c3445983e6) (w 0x43de41878532 0x57c2f987d08937 0x1c0224ec0010f7a 0x67c0ce8807066a))) (q (q (w 0x6163a18761030a 0x9d2250c7430bfe 0x7542eb42758002 0x3b44ff829d16be) (w 0x12843b044a985e2 0x12de07683ee8943 0x9c613a82711995 0x16a13ac4ad1041)) (q (w 0x2dc402e405b8132 0x324235817900b6 0x924024405b8012 0x16c0bc80bb0892) (w 0x127425080c908d6 0xff2024c4cd0fa2 0x1c8c3de805b84ce 0x1ef413380ed0092))))) (q (q (q (q (w 0x1d8426687d10002 0x90c11c40498ff6 0x120c182874280bb 0x124403825b0bc6) (w 0x1fec07684cd0fa2 0xefc06c40498ec2 0x2660f2844b019a 0xa1a024c0490935)) (q (w 0x68c15e81798f62 0x1c04155807b100e 0x13ec31583fb0e86 0x178c3b0872301b6) (w 0x9263de826704b6 0x30c0648b1f09c5 0x43de82670492 0x13343e887ed093a))) (q (q (w 0x12602483c104e2 0x1fea061c49d11e2 0x30c391890707fa 0x1f4400087bd04ce) (w 0xd8a024c049099a 0xbc44b640c383a2 0x92617885d08193 0x1762138c2f10bad)) (q (w 0xbc429442bd85e2 0x120e178864c860b 0x194a24dc2f111d9 0xbc42e4449d85e2) (w 0x130617885cc8943 0x13ca261c2f10f25 0xbc42c344c585e2 0x13361788ad28997)))) (q (q (q (w 0x31da101c2f10405 0xbc463e44d385e2 0x1206178848089ab 0xac2038c2f100e1) (w 0xbc413242b185e2 0x1156178845484cb 0x18620a2c2f10289 0xbc401d44db85e2)) (q (w 0x5be178816e8077 0xe3226fc2f10e6d 0xbc45de438d85e2 0xdbe178836e89df) (w 0xf20c8c2f10321 0xbc4069403d85e2 0xbc6178833c81a7 0x2b9219ec10f0325))) (q (q (w 0x457444f38002 0x5b40bd83e689f3 0x7fe00181fe82db 0x23a1f3cc5516fd) (w 0x5ec2d1408f8b1e 0xade15b82ea89f7 0x1d5c39387510ec5 0x145e42f867c8a2b)) (q (w 0x14960ce81dd0e89 0x1c0c0ce898d0e89 0x14a60c18763066a 0x60c3b185250e05) (w 0x149629480d90db2 0x103c338856f1631 0x1ff420c85c707fa 0x1c9423d80010f7e))))))) (q (q (q (q (q (q (w 0x80a23dc7630a4a 0xbcc5e04217842e 0x96c2b7886e85e7 0xad407185c707f6) (w 0x14a609a82f68a4b 0xb2a299c3491565 0x1c7a2a7c2c9007e 0x3a2a8c6fd035a)) (q (w 0xad438a422b8456 0x15761608cfe8aa7 0x412881e70479 0xc3c436825a83cf) (w 0x7cc13382c88ad3 0xd8c51b83908adb 0x19d433786350d7a 0x12bc08883070752))) (q (q (w 0xad42a280e31732 0xad406d81868223 0x1904482418784ce 0xe0c1ad853486c7) (w 0xe4612d86650716 0x1d3a079c4c101e5 0xfcc44c43a9999e 0x38415a8cf70346)) (q (w 0x68e0d18b970002 0x15be5b184250b8d 0x228c212857d0b8d 0xb942b781370292) (w 0x6b400080e116b2 0x17cc0c941498346 0x24dc2b7c0d1035b 0x1d1431a82dd0e62)))) (q (q (q (w 0x2d3415a83f30802 0x3840d481a30292 0xad42fd41498002 0x2c5408e829c8347) (w 0x47631a81d104ce 0xbc600082f101c1 0x526245814909d9 0x1f1a0b3c1670e31)) (q (w 0x59c00080e10346 0x5240a6819301a2 0x9ec37c44ed85b6 0x59c2768739034e) (w 0x98c237427b8292 0x12fc2e942638506 0x7d40fd85750942 0x1002141c1b304ce))) (q (q (w 0x1a145348651023a 0x38448384370b86 0x5240b38001026a 0x68c453411d826e) (w 0x4740c980d10212 0x5240b3800101c2 0x4140c94109826e 0x4160dd815d1342)) (q (w 0x2afc084813711f6 0x1bcc0d387308213 0x1c040d38742823b 0x15c615a85b489db) (w 0x1d022b9c7050e89 0x15cc133834f0aae 0xc542b945858296 0x407085850946))))) (q (q (q (q (w 0x59c084811d04f6 0x136438145738292 0x128c22883150b0b 0x96612c89c6862b) (w 0x99c1a785570dfd 0x69c18a814b04b2 0x407085490ae6 0x42408e827b0436)) (q (w 0xc8a0d3c14902ce 0x13b40f180030f02 0x9ec0a48167034e 0x404840038212) (w 0x9ec001809183ba 0x57419e81048007 0x4140268232820b 0xc47d815d032a))) (q (q (w 0x13612085208007 0x4d431a83c30325 0x47415a859d0802 0x59c00080e10122) (w 0xa1c0df827b0292 0x98c4ad41058006 0x6fc08287b100f6 0xe13d8003050e)) (q (w 0x271a082c1bd04d9 0x47603d810984a2 0x474606819b10f9 0xa24001814902ce) (w 0x69e131807b0f62 0x1dd416d85fb0de5 0x407081a101b6 0x69c09c814902ce)))) (q (q (q (w 0x69c09c8ba50006 0x17ac0b641a78006 0x69e0018149034e 0x6fe00082670b95) (w 0x6fa103c99f040d 0x407081490006 0x1ec0a482db0f8e 0x52c23c8778837f)) (q (w 0x6f423c4259885a 0x6f212cc2590946 0x11bc25141bd885a 0x5b40de826d04c7) (w 0x4e20b6c003037e 0xc0b6809708d6 0x9ee2608656837f 0x13c40e783190082))) (q (q (w 0x2ac1c283830b6a 0x1bd438082990536 0x68406d85bd0dd6 0x96c33282b50b42) (w 0x2d0a055c4010c6a 0xc1c3ae81c90b1e 0x1d4c3d485b5044a 0x2ac3748761182a)) (q (w 0x100427286650c42 0x2bf41f085a104b6 0x78c2058389056a 0x25c0df84a3094a) (w 0xc0d3828702da 0x4070814902ce 0x25e21781dc8007 0x2ae3a287050e85)))))) (q (q (q (q (q (w 0x16120a4c43d10ad 0x13643b1416d833a 0x11a422880ab02da 0xc04b842f0946) (w 0x69c17e84a6834f 0x69e001842f0946 0x17e02f8ce30b79 0x69e0018335034d)) (q (w 0x6fe17582ab07e5 0xb8407b890f091a 0x24da0eec1a705ca 0x5f431a829993ca) (w 0x99c4a683510daa 0xb845d280f7164e 0x77400080e105ca 0xbc459340f785b6))) (q (q (w 0x1c006800b035e 0xa1c16d82e1174a 0x243a005c0f704a2 0x3de43e8b35033e) (w 0x47e1f9811f126d 0x5f60d3800b01ed 0xc0be82c114ad 0x1d840cf8742835f)) (q (w 0x9f466f41dd900e 0x6bc0ee817d05c6 0xffc005819f034e 0x69c005800101c2) (w 0x7760d38c24835f 0x1c9c0ee8be719bd 0x2e0d3800b035e 0x2a0d7cca50c51)))) (q (q (q (w 0x1c5c005c17d05b2 0x2e45d2417d834e 0x69c00580b98576 0xc6c06c400b82fa) (w 0x12c003808882fb 0x2c17188891116 0x2f447a41a78006 0x2cac0068a5d189e)) (q (w 0x222c02580ff034e 0xc00582e31112 0x342ce88a6817b 0xb8c05e813705ba) (w 0x222c025800101c2 0xc0058889026a 0x10c400e8ab0817b 0x270c146812f0256))) (q (q (w 0xb0400580ff1116 0x534173401d8006 0x7406288888257 0xe001800b017a) (w 0xa1a005c5f10ec1 0x123c281401d846e 0x11da05ec4cb08ee 0x2f41ce86370b4e)) (q (w 0x1a9c35e82b3084e 0x105c02885a111be 0x211439040bd8826 0x18c40d586ff0352) (w 0x30da062c7e10e82 0xe543f541a785c6 0x211437f80c50a62 0x3ec1a085648353))))) (q (q (q (q (w 0x4bc09983890a32 0xa343a8845b0a06 0x30dc16082e10e82 0x69c4118845018a) (w 0x1fe20d3c0510d9a 0x8de2c781dd8826 0x12e02580bf0d09 0x3fc51d888914d6)) (q (w 0x102c11b81dd1116 0x2224045804a817f 0x104c3fc888b1476 0x3204219404b8816) (w 0x11dc09684d50a4e 0x1e1c1478421060a 0x208440d80c5101e 0x20841cf86d1079a))) (q (q (w 0x2fc02585b9034e 0x19f435386bd0816 0x1eec06280510352 0x12e42286ff0002) (w 0x208c32487e10e81 0x4b616e87ce817f 0x1eec172874102d6 0x12e025875f0002)) (q (w 0x2fa0b5c2db0f9d 0xb6016804b8096 0xa7205fc0730999 0xfbc31a8061053e) (w 0xd44b041a78802 0xab441082530cee 0x1fac004802d018a 0x44440d40358b72)))) (q (q (q (w 0x1fe407180350b5e 0xb402587210f76 0x208201ac0010fd6 0xb40628b11055a) (w 0x13944bf41118fd6 0x14c42d088210712 0x16e42c7881b07f2 0x31415a80350222)) (q (w 0x12c39080010f76 0x14c201ac7eb005a 0x94441086ff073e 0x1682088c0c504a6) (w 0x6a62a2853f051e 0x208429889950b41 0x31440d81110b6a 0x12c39082b50352))) (q (q (w 0x273401680010f76 0x1f3c0c3875e8223 0x112c4a2813502ae 0x18d449b87ce83bb) (w 0xa1433a882305ba 0x1c8407182b51432 0x8de00087bb0096 0x24d40c380830ebd)) (q (w 0x1d7a041c1350f9e 0x20c0ae815300b2 0x77409a868503be 0x122c11b83b30896) (w 0xad40d48035018a 0x12bc08887f901c6 0x12c390802d169e 0xd9a01ac0010f76))))))))) (q (q (q (q (q (q (q (q (w 0xd422883730a2e 0x38c15a802d018a 0x12c39081110ff2 0x4440b180010f76) (w 0x1c8415a802d0352 0xb600087bb0096 0x1c8400081a30f75 0xd63a0816b0096)) (q (w 0x34406d8a5d0ebd 0x43dd8741006a 0xb3201ac04b0e42 0xb743e7813f03f6) (w 0x115441188a1057a 0xfc42f784170656 0x203c3c385310b42 0xad40168287018a))) (q (q (w 0x35406f8035084a 0x12c39080010f76 0x12c22e8720805b 0x5a44824059818a) (w 0x18b42fa88a1024a 0x208c09689370c66 0xd4016805908b6 0x12c39082b5084a)) (q (w 0xb606280010f76 0x5e00a8017092d 0xd601f804102e1 0x15a2025c19107e5) (w 0xa8403681890082 0x198c242838f0d92 0x14c407588690ce2 0x1004207842b07e2)))) (q (q (q (w 0x184a02cc30f0b5e 0x16f2041c1d704e2 0x1844260806d0286 0x24dc14e82b303ae) (w 0x316200863504ce 0x1bf206ac0ed11b5 0xbba06fc7b915e2 0x2df41c9840d0822)) (q (w 0x1f2430e8a07061e 0x38e3e887cd0f86 0x3ae3f482ad1039 0xbca088c39d0a61) (w 0x7cc0e485fd128e 0x6cc0d88226824b 0x58e089872e825b 0x18720b4c8dd07b1))) (q (q (w 0x139c05e416b8eee 0x1eec23287bc817b 0x14220c3c7af0e5e 0xaf4346419184fe) (w 0xbc05d81168347 0xa1a017c133025e 0x115c1bd41179732 0xf54108412f8716)) (q (w 0x11c410680d90416 0x1994205841e8267 0x100412d853110d2 0xe3c18683808353) (w 0x1a2c13884d300e6 0xecc1a18579038e 0x13f4228844b089a 0x77e269836c83bb))))) (q (q (q (q (w 0x14d2105c45709b1 0x1f0c3e387d10726 0x8de2d887c6841b 0x291c238815900a5) (w 0xe540d44159895e 0x12ec25e89d08353 0xecc2098b1884fb 0x11c40ac80530ac6)) (q (w 0x127420d836e82b3 0xa1a142c12f13a6 0x155c143428d8a8a 0xa7e074818a851f) (w 0xa8623081350b6d 0x2fe1f780bf08c1 0x2fc07480e50579 0xb1e163829c85df))) (q (q (w 0x62c27d807b15f9 0x1ee12d85e302f6 0x9cc1808ab71571 0x5441aa418b88d2) (w 0x129425182f70252 0xfa43e9415188d6 0xc12178c7cf0fa2 0xbf6353841b0842)) (q (w 0x1f24028820d055a 0x8363e887c30726 0x2df44e9841b0609 0x9f613e8393055a) (w 0x8660fc82190a01 0xc361ac851d08ed 0xa1a18ac57d0a11 0xbf429a43198a7e)))) (q (q (q (w 0xc1217ec051055a 0x118a17ac2f506be 0x1f0a182c6790722 0x1cc14f432b9056) (w 0xcf6239844c853f 0x1621a0c9cd050d 0xd0c3be405989be 0xc161e68304869f)) (q (w 0xecc5168a9b0b65 0xd462ba85790af6 0x6dc3c385390f1d 0xc6c13641b38366) (w 0x3440908ac90946 0x6c404141b78b1e 0x2d3c143408383d6 0x6dc03dc58f00f6))) (q (q (w 0x10bc090807a836f 0xcd42a9407b836e 0x18440eb858315fa 0x6c400a81eb0982) (w 0x227c01c814101aa 0xfec20783ef08c2 0x6de076817b04ce 0xcd43888b8d0a49)) (q (w 0xfbc03386f303d7 0x158c0db87c301da 0x128a03dc4c900f6 0x185c2958105820a) (w 0x96c39785e3036f 0x1ec08980570f56 0x14a427d407b8002 0xfb4143435588c2)))))) (q (q (q (q (q (w 0x944171821286b3 0xa3c402435f8a8a 0x79407c89fb07da 0xecc39c84050d62) (w 0x8be133867f045e 0x1d430b82e50e71 0x8bc4048b4f050e 0x34407685630b1e)) (q (w 0x504062422f8f8e 0xa7c11784610056 0x172c2f1893d0bca 0x99c12d840f0802) (w 0x5ec00087c70ef6 0x1ca2015c07b0992 0xd32117c78b08da 0x50c32f83870aae))) (q (q (w 0x4b40608391099a 0x1004310834100ea 0x39407684c904ce 0x139421f428f81d2) (w 0xfc29e8a4d044e 0x136c15e83890656 0x1db43e482850afa 0x43453e434193a6)) (q (w 0xc6e183831b0efa 0x3e430e810d1569 0xc6c203840b0862 0x30409a83410fa6) (w 0x1bcc5a7828719c6 0x19f435e86650c42 0x14412d84010352 0x3a4072807b02f6)))) (q (q (q (w 0xa3c388858f01a2 0x36c01580ed0ac6 0x101c1de817c821b 0x6c4062417d880a) (w 0x227c0398141053a 0x103c1f784610b06 0x1f4a062c4c904ce 0x9a415e828506be)) (q (w 0x94411e81c9053a 0x1cc14386f30a8a 0x227c030806d00ce 0x103c1f785830cfa) (w 0xa3e3b687c900a2 0xa3a0bec58f02f9 0xae015810d018a 0x15d40e381fb0345))) (q (q (w 0x1dcc05185570ab6 0x316207893d04ce 0x170c0fa80710461 0x96c2f185ad0312) (w 0x103c44f8ca5127a 0xb9458e407184ce 0x273414380c500e2 0x3b407280e90ac6)) (q (w 0x1f0c3f284c902f6 0x312038c02b0ee6 0x130430881d705ca 0x50458e82b3002a) (w 0x11841fd829d0072 0x103c44f807107de 0xac3e1877304ce 0xa82015c4c902f6))))) (q (q (q (q (w 0x20c14e40718826 0x20e13389370282 0x95c04d82b7006d 0x183430b8bad0e5e) (w 0x1dac5a78287176a 0x101437883070782 0x29ac0d4817d080e 0x15c3d7817b0b1e)) (q (w 0x412d86650bc6 0xf5c017403781a2 0x28f43cf805314b2 0x11443df86f1156a) (w 0x15241b88389072a 0x23740ed84930b62 0x5ec01b856302d2 0x1af402b87ab0992))) (q (q (w 0x1ecc028867d13a6 0xac00087af00f6 0xa1406e872e805f 0x178c01780bf07ea) (w 0x1ecc028825b0cfa 0x1eac3da87af00f6 0xae000802b0ed2 0x2e2017c0f902f9)) (q (w 0xde17582510e2e 0x99c1fd80538556 0x407080ed02f6 0x24da03dc00300c6) (w 0x944109405380a6 0xa0a04dc2e10172 0x24f41118873038e 0x2e62008621081e)))) (q (q (q (w 0x15d205fc21d0591 0x21cc05c81c704fe 0x72c266868d017e 0x17940da80d5039e) (w 0x50444f893d0c42 0x103c20083fb02fe 0x13240bd826700be 0x18c00080e101da)) (q (w 0x2b205cc02b0006 0xc241888b1906b6 0x96c339852f0dae 0x199459187770082) (w 0x338c3e3805f04b6 0x1f243b687c30fa2 0x384076817b0172 0xac00180630002))) (q (q (w 0x1f4c2be804a815b 0x1ddc0d286f306be 0x1db43e187d10f8e 0xac070800300f6) (w 0x12e05682870002 0x18a03dc5250e21 0x4070800303d6 0x67417b8730815b)) (q (w 0x2e402580ad0de6 0x3b40bd805f026a 0xac070800300c6 0x11c39a405f8002) (w 0x8fc1c48087070a 0xb2420581f3094e 0x724008801b0102 0xaac06a80830f62))))))) (q (q (q (q (q (q (w 0x17940bf813b0286 0x16741fd8665113e 0x5ec12d840f0802 0xa1c001806301da) (w 0x11e00080e104ce 0x20625285e70761 0x12c01584c9008d 0x11e02f82870a8a)) (q (w 0x1cc402fc2e1164d 0x2b437940b9833a 0xac02580470172 0x9c43468330808f) (w 0xb240a084cd03ea 0x99c2ce879b0a9e 0x10042f2840f127a 0xa1c025c1cf0362))) (q (q (w 0x227c15580d5006e 0x3b40bd840f07f6 0x384133800300c6 0x2b6264802b0002) (w 0x1ddc0ac81bf0fa5 0x95c1d581e50ce6 0xc12d81a50de6 0x1f1c1d4800101c2)) (q (w 0x5ec0158047015a 0xf441eb80048173 0x26422580d9114e 0x4d405c8b7b019a) (w 0x3b40f287c3031a 0x14f400f809b050e 0x69437982570756 0xea412d85e3008e)))) (q (q (q (w 0x18c0bd80ad0f8e 0x401580e10006 0x3b402583fa800b 0x103c44f80d504ce) (w 0x4070800300c6 0xa1c129805c803f 0x179406a81c9003e 0x18c2078401113e)) (q (w 0x407082670006 0x11c29e802b0992 0x1cc41d68a128097 0x1c440d0819b0de6) (w 0x11c002805d863e 0xa72002c02b0096 0x1794207889f07be 0x14e43df402b8802))) (q (q (w 0x219c3dd87bd1892 0xb60168804808f 0x2c2023c30b008d 0x5ec0008bb50c2e) (w 0x2df403a83048097 0x74461d82ef01d6 0x50c0d8899f057e 0x99c2e18ca70276)) (q (w 0x14433e81fd0096 0x103c44f825b0bc6 0x11c2d284010c42 0x11e0008005005a) (w 0x38400f81d101a9 0x7e000800300c6 0xa1c207889f008e 0x12e2738a28808f))))) (q (q (q (q (w 0x11c1f6802d0f5e 0x1a9c00087bd0f72 0x43df800500a2 0x409d80b08133) (w 0x137c27084ee815b 0xbcc18681e900b2 0xb2c13085d309d6 0x8040fc84a1057a)) (q (w 0x14435380e70b16 0x105c4c984010bca 0x96c2f181890026 0x107411f401388c2) (w 0xbcc26781c9060e 0x29c130803b09d6 0x158c2c581f309c6 0x86c43380570026))) (q (q (w 0x1da43da80050f72 0x34420786910002 0x96c2f1818900c2 0xb404c80ad08c2) (w 0x43de804707da 0x207c28d83148027 0xee02886cd000a 0x15e42ba83cb0775)) (q (w 0x19b401d84ad0133 0x24f407680e9099a 0x6cc1338141081e 0x147c0fc85fc8077) (w 0x20c256857516be 0x24dc14e801504e2 0x86c0d9803b07de 0x50c207893d113e)))) (q (q (q (w 0x99c5d382670282 0xb4002840f127a 0x1da00ac013008e 0x17a426a8b7d0da2) (w 0x167201dc249057a 0x24a200ac013002a 0x1de002817b05ca 0xd842a584a90499)) (q (w 0x13fc29a8b7d03f2 0xc941a184510a0a 0x844227844b0e52 0xecc25f83cb0216) (w 0x99c25685790aea 0x1a4444f80510cfa 0x105c4c9840f127a 0x4d409d81410286))) (q (q (w 0x29e1728b1e8107 0x16740bd80770106 0xfb40168013002a 0x5ec0294013808e) (w 0x384001806301da 0x103c44f80470002 0x7745be40138026 0x50c09a82670fd2)) (q (w 0x20743c1880b0282 0x96c33280510cfa 0xb9440f840f127a 0x43dc817b1252) (w 0x4c0028803000a 0x10042f2856c802b 0x144568543164a 0xc9c01d40478026)))))) (q (q (q (q (q (w 0xf6459180731052 0x1efc19e83430f5e 0x11c3da87690f7a 0x14412d867d0cca) (w 0x86c0028001115a 0x50c09a80130a86 0xbd429a403b8282 0x16d41e7849b0732)) (q (w 0x247425c82931936 0x196c33683170132 0x9f441682b1099a 0x5040a180e909ce) (w 0x1af4353867d0b4a 0x103c49e869100a2 0xb8c110404784ce 0x13f402383ef00c2))) (q (q (w 0x36419280a70a86 0x540bd85631076 0x22b401d89cf026a 0x560098543000a) (w 0x2c400a80ed00e1 0x5601d813b0002 0x99c2a182431649 0x22b417280010f66)) (q (w 0x10042f2813b0e72 0x560098005002a 0x150c59281f30b15 0x4c00a8005115a) (w 0x13f413e87ae8077 0x1ee43de803b0b4a 0x14433e86a70b3a 0x5400980050002)))) (q (q (q (w 0x11e2ce87b28077 0x5600a80010076 0xee2c18c3b0539 0x7d40f682af0d69) (w 0x744098855f162a 0x1a343368099038e 0x5040c0812d099a 0x188449e84fd0286)) (q (w 0xec07680e90802 0x103c44f82670026 0x40028015050e 0x22545be40538b3a) (w 0x5ec09a87af176a 0x10840884071850e 0x1de06087ae80e7 0x96c33e866500e2))) (q (q (w 0x43de828700a2 0x5400080530f66 0x94443d82ba802b 0x150c00080e10056) (w 0xc03180ed02f6 0x40708267034a 0xa1c0f0801e80a7 0x4c2029c05300e3)) (q (w 0x4a041c1d1058e 0x114a029c01500a6 0x4d4128833d0686 0x150c2ce802b0372) (w 0x22b4133801f050e 0x201c070806301da 0x103c44f825b0cca 0x4c02980010006))))) (q (q (q (q (w 0x18a009c015000a 0x24a200ac003017a 0x19b404c84ad08da 0x3b4074822f099a) (w 0x99c002854902f6 0xa72029c1410276 0x24f402981a70812 0x94c29f840f113e)) (q (w 0x4c016805384ce 0x18422c823a814f 0x29c1b185e30312 0x4c129853f04ce) (w 0x4ec236872e814f 0x178c04f80ad8002 0x4c00080a704b6 0x18422c8ade813f))) (q (q (w 0x14c1b185e30312 0x251c2fe405384ce 0x22740928ade814f 0x13cc397861700c2) (w 0x14c3dc825b0bc6 0x94c29f80050002 0x14e0168013013e 0x5ec0008bb512ed)) (q (w 0x34c079409f850e 0x1efc2c1836f00b2 0x1cbc32f82e50696 0x4ec0a18141099a) (w 0x14433e87690f6a 0x7f43dc85fd06ba 0x74c03b80050002 0x10040b88621013e)))) (q (q (q (w 0x1ee414381fd10ce 0x14c0008005075e 0x9459b4053805a 0x41c16481f30476) (w 0x5ec13382530a76 0x10042f280530026 0xa72012c005115a 0x103c44f83ef179a)) (q (w 0xbec1558a5680b3 0x1004009802504a6 0x940568012804b 0x8ec0f982cc804b) (w 0x178c2f2818900c2 0x94c29d825b0802 0x9601280530026 0xfc204fc5951731))) (q (q (w 0x16fc1dd83c70792 0x7d40f681c104fe 0x744098855f162a 0x19b404c84b9038e) (w 0x4b426682710d1a 0x50c13380e90302 0x103c49e889f0282 0xa1a04cc4010c42)) (q (w 0x3b404c40ad8076 0x13f4207889f015a 0x942ce8267050e 0x266000800500a6) (w 0x146400c834f0a1d 0x160c1428315099a 0x1da43da853b0f5e 0x1efc02886cd0cfa)))))))) (q (q (q (q (q (q (w 0x96c33288ad1372 0x2641438077050e 0x140008053004a 0xfb41d740198026) (w 0x9600087b3005a 0x14442e985190321 0x7cc0fa8b1503da 0x156c366889f0abe)) (q (w 0x14420786070562 0x26e4103899f1012 0x50c39c846d050e 0x1dec3ff817b0276) (w 0x99c00288ad1006 0x9429d80010f66 0x11a012c0130032 0x6601280190002))) (q (q (w 0x14fc012c2530055 0xc03180ed0026 0xebc000801901c2 0x640708267005a) (w 0x3b4012402b8002 0x4070800300c6 0x4070826700e2 0x4c00c802b0a76)) (q (w 0x6612983da8027 0x5141c2832708a9 0x1f0c195861d16fa 0x14433e87c70f92) (w 0x6043e8825b0cca 0x1eac07280e9057a 0x1db43e78865006a 0x13fc1348216804b)))) (q (q (q (w 0xecc1a1857902e2 0x2df4228844b089a 0x19f43e387ab0f86 0x264c207893d00a2) (w 0x5c43287d1082e 0x1f343e7800107de 0xd401280050026 0x1400087cf10ca)) (q (w 0x5e09a821b0026 0x297c15889d30935 0x18745be806d079a 0x1f1c3b687c90f86) (w 0x264c028867d0f9e 0x178c0c487d1082e 0x1eac00b846104b6 0x4c00288650002))) (q (q (w 0x39413d8316802f 0x1f3a012c0ed01d2 0x74420786910c1e 0x143e680010f56) (w 0x4c3e88017050e 0x5417287d2802f 0x5ec3e880170752 0x43d587cd0eda)) (q (w 0x5600280130f8e 0x188c12784550961 0x11f40f78145057a 0x4c42af803503ee) (w 0xca43e18ce30182 0x5ec0e8861b0c06 0x1f1c3e6876d0f92 0x152420786910f9e))))) (q (q (q (q (w 0x3a40028865002a 0x400987ab01ca 0x115402182bc802f 0x146429a85fd09fe) (w 0x13942b585670712 0x7243018bc10652 0x94c2368731109e 0x39400b82870a7e)) (q (w 0x1f343b687c901d2 0x1a443e787c70f56 0x420b8993081e 0x4c0028865002a) (w 0xae0bd8ce2802f 0x7240f980a71781 0x14fc129823d0476 0xfbc030802b050e))) (q (q (w 0x1a443e787cd002e 0x540028013081e 0xae4f2829a802f 0x1bcc143825703a2) (w 0x18c0d280b301da 0x227c00a80170006 0x1eac00287cd081e 0x5600987c70002)) (q (w 0xfc10a82710409 0x3a40c081310abe 0xaf4240401781ca 0xe441e68041007f) (w 0x1f0c30e8b7d1646 0x1f343b687c90302 0x1f4400a84fd0f8e 0x96c33280510cfa)))) (q (q (q (w 0x1eac07280e9000a 0x832021c0010026 0x1b4023c2bd050a 0x1f2402181890f86) (w 0x13f43e387cd0eda 0x178c028867d002a 0x394074800504b6 0x10e00980010f56)) (q (w 0x1b40c480411645 0x16413480468083 0xa1c379854304a2 0x1f0c671860b053e) (w 0x10c23083ef0072 0x1f343b687c902f6 0x5427e87c70f56 0x96c2f180510cfa))) (q (q (w 0xe600280010026 0x1f1c01c805f0751 0x1f4a01cc01302f6 0x5bc09a8133050a) (w 0x14ec3b687c90312 0x270c13b40438e62 0x94c236804300c2 0x19f401c80150f8e)) (q (w 0x1eac12d85e300a2 0x10e00987c30002 0x10c14380170181 0x143e6876d0f86) (w 0x13f400080130f56 0x338c1434017802a 0x5ec00b83ef0086 0x227c01540178026)))))) (q (q (q (w 0xa1c12b81d1081e 0xea404d80ed0de6 0x5c0018063034a 0x5ec00a80390a76) (w 0x43d580050f9a 0x1622009c0130f8e 0x10bc0688b270582 0x1eac09080ed0ac6)) (q (w 0x84a00ac0130002 0x150c3d882510512 0x160c30582870de6 0x96c2f187c3002a) (w 0xcbc59c8094802b 0x1e045cd83b10676 0xcd42178097094e 0x4c07681210ac6))) (w 0x6dc397401781a2 0x400b80570226 0x96c2f180150026 0x57)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1761313),(2,15503671327),(3,1474695),(5,113648325283778657046167582),(6,1474707),(7,657604719695413264),(9,15033909279),(10,1058448170906026015),(11,1080966168841543703),(12,16175186095),(14,792727004046802990),(15,1396148323232260127),(16,121502545084448),(17,9335137991967364071457),(18,193140409412957761349448032266),(20,1112489175263993910),(21,8855495603549745963031),(22,15705309290),(23,1040449725114032278),(25,579425458483032206671180611639),(26,58830448975883),(27,1008907483346092065),(29,6288116484558243265869659035131926),(30,20605244982263295998680271371192549410),(31,3724368744994027469421888431548274521252380678),(32,827030388608137522873677111307),(34,508963389251969080),(36,16107331696),(37,111225787599529900138831951),(38,6530710414176190849041),(40,413),(42,76171182144862932320731270),(43,14564114486),(45,47832715681817),(46,8892344055702636208159),(49,14362001441),(50,1035914781552861214),(55,3800385095994014294027),(56,95661471309855),(57,62128917127200),(59,6714858063050825785370),(60,6715330995445109481526),(61,6862873390947664085047),(64,1080987620392665232),(65,767553956373754371656273543182),(66,1053925882802413623),(69,1108004270018519175),(70,9298240006267967332398),(71,72544330867512609395171463),(72,123705729720472),(73,1040449174217416750),(74,65289816381322892860866696),(78,62871669684262096637902986),(79,1058472370632048815),(80,8264979098125117898785),(81,16912392270),(85,138554572505116),(87,8486322008206633984042),(90,100949475365906288218857486),(91,118209245339783),(96,355810211233259546),(97,11437445244293988343833),(99,126034796605192810220724249),(100,264949393471234821048244518918),(101,1810557),(103,517519691585268614672229220487),(107,1080963974516531254),(111,5801338654073886930349219314401311),(112,12214255649),(113,479173072761853201795305922532036642816032),(117,8855473039376483287072),(120,1711436580092354587),(122,14362787926),(123,1008905283181969441),(126,1974318),(128,8781708649253664145547),(129,15101296794),(130,15101264017),(131,129207784300683),(132,1135009372424077457),(137,123707273224246),(138,15100985398),(139,16510705710),(141,85214298890262),(142,9298172441275756044433),(143,767597181227887846471993065527),(144,1013393482733314071),(145,100954603745421208274419759),(147,76473413581743949532987592),(148,120960843432138),(149,1135009372759646363),(150,166029410197518),(151,12987070831176561827872),(152,463901001343385614),(155,118208171483271),(156,711654513233231905),(162,17530678889124769464139782),(163,87421711753363),(164,579403091805748244500957110303),(165,123709622509772),(167,100949475365900790123454481),(168,128657961697437),(170,8633895980596311834762),(177,123707272380444),(178,16980385946),(179,118207701319704),(180,1080987070234017846),(181,8855446079357342662688),(182,9297807582075705090077),(183,1012721392360838498943123038222),(184,58830449360938),(185,16174719121),(186,139103053217825),(187,995414277253963912),(188,12349218862),(190,1040450275608461462),(193,123709622419609),(194,1080950782457413665),(195,594281947732747460856433262624),(196,1288047087694594062),(197,16980459745),(198,10551893420373029634070),(199,968361341193633816),(204,777520045203722388183267631159),(214,87421241221175),(215,4126059831139103371748062888207307642298007586),(220,16980377696),(221,94018043199622),(222,123709488177297),(224,14905419600110310195234),(225,99515601338502),(226,1139543212648243404),(227,194620672491619),(230,1612345298024587305),(236,9297861653862831292448),(237,963870386419859479),(239,62476251390327445286025562965116911688),(241,132506252443863),(243,8781686103217041162374),(248,1474739),(255,1139539913442271447),(257,17531121683048928624328710),(261,8389402701),(263,102266259726495),(268,13355924648405873598509),(276,16980385945),(277,45944568243219653464956961),(281,102815746965650),(283,106393737105152503318003744),(289,172634801659954),(293,1474731),(298,8389492828),(300,1013428124262735902),(301,428),(302,62129386946608),(305,123709823836305),(306,30225322453892447301099559),(310,15101305032),(311,968370137823649937),(312,1823976541990764550),(313,16980517089),(314,1080992560946405475),(316,963872585039945786),(318,7464798281412341473378472091574304),(320,702645109988270111),(322,123323420671525002857275424),(323,1425454),(325,1040450275608043655),(326,16040910894),(328,16174686254),(332,1396212645467971606),(337,563012083009773610),(338,139104395993304),(339,109417084915129649931599914),(340,1062978719843836079),(342,508960090113040416),(348,13651725580481950498866),(349,1008893188419747873),(351,8855473083357954695207),(359,83568857112654),(361,129207381516427),(367,3187027),(372,108207716328610264363876382),(374,123709488234700),(376,1135039063197696058),(379,15100780698),(380,1139496477296173089),(382,2515298597342020327991738079240224),(383,1474727),(384,139104664428764),(385,8892389116998886039767),(396,16175194158),(398,6862891436133170233377),(399,16175079577),(401,132506252402892),(405,1080966171660525626),(409,9076879079033056018598),(410,15100747921),(411,8781686107067412504746),(412,123709018439833),(415,119311374540934),(419,113647513365766309310562358),(424,111834973447847063887560754),(426,8301872528540660129814),(427,8892384608998594437216),(428,128657893621806),(436,103371643899066700337438802),(437,716104780036300815),(440,62477407509957774138363059908383408182),(447,118210050646062),(449,1504246261309063182),(454,15053052125886106181711),(461,1585320401323098192),(465,85219332284463),(466,1080947479962943520),(475,842273197621764235),(477,1522263958689046546),(481,1396198901572632631),(482,76169189644255761347043398),(489,1053959970884829322),(492,1080987068085764150),(494,7505377983709173423876106913333298),(497,14021182889409192493113),(499,8781704123664945242247),(500,8389533803),(501,1540279456911474710),(502,128657894269024),(503,17594266599438),(504,53332488683552),(505,8389328952),(507,9076834030941080535249),(508,34155954870285056608567321),(510,47832447205401),(512,432),(519,420),(522,12618009843414642122777),(523,416),(529,1085498367181193392),(532,8781690606818346393735),(533,424),(537,206715971502136),(539,837756952268292154),(540,132507124899985),(541,12215287862),(547,1657386792527724592),(554,15052993577442286829597),(559,1053963272774910050),(560,17594266632214),(568,16980517069),(570,9298244504367352111263),(572,1013431425616298014),(573,9298172435226562625569),(575,106394769987741230205427744),(577,1824012830304206920),(579,1693415589211209784),(580,7140032149418681856698464980369440),(584,1612415116274950179),(585,53332153073696),(586,563012083009781840),(587,58830784872486),(588,8486511197880870289497),(589,1747451636638908488),(590,1837523629186318408),(592,1751918947952836614),(599,1917155),(601,63779258556504),(602,1058442130840871051),(603,391843406298734606),(609,309519165997517732022256468002),(610,37783101318067909449646114),(611,9335133493865228083380),(619,1080950778497736734),(620,1024092),(625,3959832602),(628,18777475348516194578546800924689514502),(634,13282160193960348811304),(635,563012079788113946),(636,1531958),(637,6862891382802493988886),(644,208915598835820),(645,594245071879327059109264850984),(646,64684246675877802044678174),(649,132506923409578),(650,76170591488721168286089246),(658,48384350543897),(661,819734300642762767),(664,53332220182560),(665,13355924648407215857675),(666,53332488618016),(667,132506923581645),(678,5608458760187908653071),(679,172627285393419),(680,8486186900221437157409),(681,83568118669367),(682,911200040096166663786538475568),(684,1085496718249345206),(686,101715094405136),(687,463901001410535438),(689,1753174),(694,172634801659959),(695,87415134281751),(696,508963388647727129),(699,7895990177304360976528),(710,3948067150369521066031),(718,3959873562),(719,508963937799495697),(725,747786514375157185341655736334),(727,463919145969901590),(731,5682034072250747191318),(734,17044175241230),(735,7785300018),(737,481917599413035034),(743,8855274904080005603375),(746,1693417238075727897),(749,15089887040847405711394),(750,12987070831177165439005),(752,106393958637285244888809504),(753,3514655),(754,3547451),(755,15101296841),(761,10402357303),(765,32439351566358),(766,59380809392170),(768,1053968763890286634),(770,896339319089276676858792239134),(772,72846525437937515333279914),(773,10551893412126692392977),(775,1612350796187099174),(778,10671595655),(779,10551803340134145040398),(781,886435798775119776134115835951),(782,8855446063957603205152),(784,3547439),(791,1071985917487825005),(794,3547447),(796,8154433776309922652310),(799,208923115102324),(801,14020088509751603503133),(804,8389402653),(808,1035908187906162790),(812,1053960520640651402),(814,87421241376814),(818,3514703),(821,1080944184179867760),(824,3449175),(825,3514711),(831,203418040418354),(834,1053922586415644778),(835,65289927305007554123473030),(839,1080950779504091151),(840,3449191),(845,9335106467319258972364),(855,3481963),(858,29922832695026112912244742),(859,138549069258782),(864,10671595662),(865,129207717478605),(867,12987070831177098330141),(873,123709823098936),(875,508960090381549647),(883,9076879075184429359270),(886,128655411232915),(901,684627416971264024),(921,76171181784504590567866398),(936,563003285104230429),(949,819735405792378934),(951,14094540954),(955,1008923976758140986),(960,15101264077),(966,1053968771675086944),(970,911200040096166688525550100510),(971,1085495067505197165),(973,1414189110826254383),(974,72846451619420630209118346),(979,131956428898385),(980,12322933991431280402446),(984,12349464721),(994,1540278906014588953),(1048,810733697048502289),(1052,1035951069798907993),(1056,3481903),(1057,71939757254709658328088714),(1059,1693417239149863000),(1062,8892402629997126877384),(1063,8892384588107202551974),(1065,13208377722364716834895),(1066,98966650880015),(1068,3481959),(1070,16108036321),(1074,1053968769124950074),(1075,1053968768856514614),(1076,3547423),(1089,13208332681418425950255),(1091,15973802199),(1092,118208171557017),(1095,6862977012776253407290),(1097,76168193357941247314985006),(1099,12618036870511105531926),(1101,3514721),(1103,3449143),(1105,1134987379708313724),(1106,1008886590141939808),(1107,837749804301860922),(1109,4612194978516896579613),(1110,1884387),(1119,123709421101208),(1134,1008923976489705526),(1154,172627285434394),(1155,14429708435),(1160,116009148244110),(1165,9298244509318174744777),(1166,1612350795918393382),(1167,80273610948686),(1168,1053929181136314398),(1170,139101778206877),(1174,138554573168849),(1179,1396148323836420118),(1182,3449203),(1185,12416630936),(1189,128656954572938),(1190,25502392412),(1195,108202698242195238399959087),(1200,117661301424274),(1211,11142315338119445266446),(1221,13356005721448725102666),(1223,139104060407989),(1225,3416427),(1231,8486511180284925698087),(1244,9335137998015013798062),(1249,1482928),(1250,131953543463056),(1251,138550948790428),(1256,13577312604388730871887),(1257,1585320400450560032),(1273,130307229155533),(1274,1612350795918622790),(1278,96217939026059),(1284,10671538315),(1296,16175128791),(1304,139104060408020),(1319,9076838534540707905737),(1323,16174743697),(1327,1630361895557636173),(1332,15772475607),(1335,842273197286178962),(1338,129207717511373),(1341,1139543212648308937),(1343,120956950650963),(1344,16510755051),(1345,1040450275608092807),(1349,14765604947),(1360,1666400588180938805),(1363,10551929453568162258958),(1375,10671497355),(1381,6715330998190666883126),(1382,1071952929722867854),(1384,5866744739803985289270),(1386,102816485294234),(1387,1112516116586635318),(1389,1112521610857103526),(1401,711647911263723535),(1405,1666395640378646583),(1406,86871082655759),(1407,12322888959833724805134),(1414,842273197621723275),(1416,16510754991),(1417,8781438389294415822982),(1420,12617969311018801094687),(1422,837756402579128347),(1426,9298240007917839073450),(1427,12483723322),(1428,96217938968711),(1429,96217938993287),(1430,10671562899),(1433,842269349062525062),(1434,12080889886),(1435,1085464278964977830),(1447,16510673071),(1451,71939572589096243238879391),(1455,1819518574713471015),(1461,15704776851),(1466,15100256345),(1468,1711436585663078508),(1470,12987016787981905813536),(1476,13355929156955920621615),(1481,123159664853081),(1484,16510705839),(1485,131955691233424),(1490,10604486686),(1491,111834936554358917139660850),(1494,1080963972637270070),(1495,6863008536317665730587),(1500,87421443252359),(1503,9298167905236373741599),(1519,15503646895),(1520,14094123083),(1523,16979836958),(1534,11745353867),(1536,1859764),(1539,138554572185712),(1542,12550651934),(1545,1058470170803429546),(1546,8855148803289835233310),(1552,8781492448984833540251),(1555,123157852962846),(1564,1474638),(1565,1035927975088218151),(1575,47153494062834282639663137),(1576,702645114417979425),(1590,8634112112688173015079),(1592,109412398870107956040917039),(1605,14353233284986410025044),(1617,10671595535),(1640,13208350699117684908079),(1645,2072803),(1649,837756396002205711),(1656,6862891436128740794384),(1660,83569393999950),(1666,837753100084912186),(1668,1134992874514653262),(1671,98967925956720),(1676,1135039063197065294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2513404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa740e48243047d 0x1794207889f04ce 0xe61f780610802 0xa1c09d854302c6) (w 0x4c000835508c2 0xae00a802b0087 0x1fa42a982cf090d 0xc8c0ed40478fda)) (q (w 0x10c18f817b0002 0x144568537002a 0x1bca00ac0130056 0x53c015c40b020a) (w 0x1f343e887c30b5e 0x38403180ed0026 0x4001825b0cca 0x27c1434043800a))) (q (q (w 0x18d4021801f00a7 0x400a80030802 0x2c440384059800a 0xc009805d0b2a) (w 0x1640028001002a 0xb04418855c802b 0x11ac19d813902ee 0x129c25187810762)) (q (w 0xf9c0f3405982f6 0x1bcc030805d84a2 0x1f0c00b860b07de 0x1412d85e30f56) (w 0xe202fc001002a 0x4c0898039802e 0x17a036c05f0002 0x17429540398072)))) (q (q (q (w 0xe4397861700c2 0x96c2f1805f00da 0xe60008015000a 0x18d43d882510331) (w 0x17cc224405d8bca 0xecc02e808106ca 0x128c252840b1632 0x17612d86730802)) (q (w 0x614084814908f5 0x1144233846b08d2 0x18c070804300ba 0x4c0bd80390006) (w 0x338a01cc0150002 0x5c1f7803b04ce 0x4200863502f6 0xee01c8287000a))) (q (q (w 0x1ebc397813b0181 0x4c01d87ab0226 0xee01c82870002 0xa1c01d801f0085) (w 0x7e20086350072 0x44c17b80170235 0x42201cc0010026 0x2c740338cf102ca)) (q (w 0x5ec23083ef026a 0x5400f85470026 0xd1a01dc039000a 0x4143d8840b0556) (w 0x1ef439786170a56 0xe401d80170f56 0x14435e825b0bc6 0x7c2a380010026))))) (q (q (q (q (w 0x54200bc005002a 0x5c0018013002a 0x11a42f381268073 0xcd40828109117e) (w 0x5400f85470026 0xe400b8003000a 0xd945458368803f 0x128c25280810816)) (q (w 0x60c02c403b8002 0x7c09c803b08ce 0x5c00180630072 0x4c0bd825b0ce6) (w 0x78c0a84005800a 0x54009800508d6 0x5e12b89c6802b 0x62200fc253138d))) (q (q (w 0x13ec57e8121175e 0x9cc00b801f050e 0x178c002831f02f6 0x54009800104b6) (w 0x4e41398016803f 0x1418f8015003e 0x1c42002c01302f6 0x4e3e687d10ae2)) (q (w 0xb8452b8c011649 0x19245d28726802b 0x99c3cd401f8ec6 0xf601e88828073) (w 0x1d7430284ad03a2 0x105c4c9840f0d22 0x10e0fe87470eb2 0x166133856f0539)))) (q (q (q (w 0x25dc03083a30329 0x26e202ec4010c42 0x3442db405f8032 0xbf2033c1570326) (w 0x7a036c7590b4a 0x145d24071800a 0x1d8426b806d0a2a 0x143ab87530eba)) (q (w 0xcac17e406d89fa 0x1f243e187cd0fa2 0x9bc3d340978b4a 0x33e204cc3a50a6a) (w 0x26e48f865d01f6 0x2ca4328827d0cd5 0x226c04d8425031e 0x86c02886a704b6))) (q (q (w 0x1fc09b8b128137 0x241c04d85310f4e 0x2cac391409b8b2a 0x26a04fc0490cd6) (w 0x40838b990a86 0x26e2d288ad09fa 0x241c328810f0359 0x2df422882d30bc2)) (q (w 0x30ec15f81d10726 0x25c02c809b050e 0x96c200889b0c6a 0x6e403684fd0002) (w 0x241c05b8054812f 0x2e642ca809b8a86 0x22b400080a7820e 0x48a056c09700da)))))) (q (q (q (q (q (w 0x4dc05587a70ea2 0x210c02a83430c2a 0x241c143825b0cca 0x229c0e880588163) (w 0x102c04540b38ca2 0x43c09b819703b2 0x16e4059808b8c2a 0x100431a88ad0162)) (q (w 0x241c0568287012e 0x11441d240b180da 0x2c40ad82d31112 0x1e9c01040b180da) (w 0x2ca010cabf05a6 0x22ac596873f0c2a 0xafc40f80eb0932 0x38c02c81d11876))) (q (q (w 0x2b414380b10ac6 0x226c33284fd0002 0x84200863504b6 0xa1a056c06d012e) (w 0x402c899f014e 0x1f1c2008635115a 0x1b60368097015a 0x1d5a02fc53b00bd)) (q (w 0x22b402f8005003e 0xb9c30a81ba812f 0x41c12989c316ae 0x100a053c53b0002) (w 0x65c2058445004e 0x43c09b81d90326 0xa1c3ce80b30c2a 0x100431a8907014e)))) (q (q (q (w 0x402013c8ad00be 0x14ec01380ad82b6 0x2a040008595115a 0x241c2ca4027812e) (w 0x1644cf8287014e 0x9c3e384010c6a 0x1b4540805f012e 0x1872013c8ad0002)) (q (w 0x1fc566406d9a0a 0x124c443856280ff 0x16da04bc00509ae 0x4d40c980d10826) (w 0x29e2b1816b0b3a 0x2c60c98b29086d 0x173c1a1862f088d 0x10dc030807d0706))) (q (q (w 0x25a03ec193032e 0x9c5348541014e 0x241c0478054812f 0x4fc27b408f8a82) (w 0x4430a82710e72 0xee438c8b2d00aa 0x1a2c047856307fa 0x15d425581c7015a)) (q (w 0x6e4404857d0cfe 0x201c133840f127a 0x25c3ab87c70ef6 0x150426484fd000a) (w 0x336c02f408f804e 0x274c2be81de80bf 0x1f0c3e982370eee 0x96c44d85630f92))))) (q (q (q (q (w 0x2b6a04bc0510d7a 0x29fc33f40a78486 0x114403388a30912 0x96c44d841307e2) (w 0x11fa033c40f127a 0x258205cc615002e 0x26004815b06a6 0x226c13380b900cd)) (q (w 0x158c2a4825b012e 0x29c143406780e2 0x1c40048066814f 0x23c02f8a690992) (w 0x153c1384067804e 0x71c452868b0022 0x1c641dc8575165a 0xff42df85e5127a))) (q (q (w 0x15f43bd8401081e 0x1f1c004801184ce 0x17c03388090eae 0x140478a690ac6) (w 0x9e01384c909fa 0x176a033c4d70925 0x274424e85810a3e 0x73452f8575079a)) (q (w 0xab45be84e700e6 0x1d743b082671242 0x1d643a3874f0ea6 0x144353825b1136) (w 0x264c207893d0d22 0x2c41434071882e 0x1b430780ff03a2 0x1a1a047c7cd0fa2)))) (q (q (q (w 0xab4263870b0816 0x70c48f83b307f2 0x2dc01986510cd6 0xa1c5fe809908a2) (w 0x10042f2808f0072 0xb4038840f0d22 0xf4a019c005004e 0x151c5fe80998be6)) (q (w 0xcc2ca816b0b76 0xb4038800116d6 0x1fa2019c005004e 0x12c32840b98572) (w 0xa1a025c0b71146 0x179402580bd8072 0x2e402886a70802 0x12e207893d04ce))) (q (q (w 0x18441c80830b85 0x65444480d1050e 0x12c0ad8a0917fa 0x99c5d380b9055a) (w 0x100431a8907011e 0x1c4207893d0d22 0xab2025c005005a 0x99c5d380b90826)) (q (w 0x24f4025856302d6 0x9c019802d081e 0x2ff45b580988067 0x17943e18039050e) (w 0xf45c4404b8802 0xa1c4cf81fd18e2 0x201c1f688030f1a 0x43ff87c70ef6))))))) (q (q (q (q (q (q (w 0x264c2078691005a 0xce0138033082e 0x102c444828b086d 0x1d3c30e806d02d6) (w 0x1e6c143403d800a 0x10042f28b4f00db 0x1b9a038c58f04ce 0xe402c82870392)) (q (w 0x10042f28635095e 0xcc038803c8107 0x124a038c027005a 0x7242dc807f0f4e) (w 0xe402c8083050e 0xf420085e50c6a 0x142b18067005a 0xce019802700e2))) (q (q (w 0xcc3e383ed0179 0x9c01684010bca 0x169402180fc8067 0x1d3c3ab803d803e) (w 0x10da021c02d000a 0x19e483888f016e 0x14d42cb845108bd 0x322c24d40718a62)) (q (w 0x14d41e6859714be 0x264c207893d0a62 0x95c3cb4083882e 0xe541ba86f309fe) (w 0x220c27280830712 0x403382870c36 0x105c4c9840f0d22 0x274c43287cd0f92)))) (q (q (q (w 0x20e1f0825b1136 0x4129853f16ad 0xd5c041802c811f 0x2c2041c7c30086) (w 0x163444b828701a2 0x1f0c3e680830ac6 0xd5c12d8673005a 0x94c42740838086)) (q (w 0xe402c82870392 0x18d401680430106 0x92a021c4010bca 0x20e129808f1386) (w 0x10042f2801900d9 0xb4002874f04ce 0x23e1718b2680db 0x1c4404584371111))) (q (q (w 0x1f4c2c7857d0baa 0x13242a4808f012e 0x10c29e806d06ae 0xa1a036c0510d7a) (w 0x179403680390032 0x10c29e802d0802 0x17200cc033004e 0x9e00087c31876)) (q (w 0xce00080291731 0x1ed453482fd0f71 0x169400087bd09fa 0x2eb43d783d911ba) (w 0x10e00080190f66 0x5343b58ad10325 0x22ac010872f0c2a 0x1ef43d787b307b2))))) (q (q (q (q (w 0x1d3402187bf0002 0x8600c8001000a 0x1d340198cdb1371 0x1cba019c001000a) (w 0x43a883831946 0x10ea021c25b0cca 0x10c1ca86f102e6 0x14ec056879d0686)) (q (w 0x143a68a810052 0xdc41f840298002 0x22b42648ad713a6 0x14433e86bd0052) (w 0x152400087b31502 0xcc3df80010f5e 0x8600080190042 0x9840f482190381))) (q (q (w 0x183c1ee825d0906 0x5a456584e700e6 0x1ef402b87690f6a 0xf34207893d0d22) (w 0x105c4c98a5f07b2 0x219c3d98bad0a6a 0xa6000802d0f72 0x2b2c5418a090ed5)) (q (w 0x41ec87b302d2 0x402b8b6b0052 0x4002874d0f56 0x6c13584a08053) (w 0x1344267849b07ba 0xf3452f88dd1596 0x1ed429a853100e2 0x24f434880570ed2)))) (q (q (q (w 0x96c44d89d3081e 0x219c29987b90f66 0xce3d784171326 0x2afc03c82e50139) (w 0xe241ca86f104ae 0x2b2c0be40438002 0x10c298803311ba 0x1ebc3d98b6b08e2)) (q (w 0xa40008057005a 0x84002874d0f56 0x64a014c0010032 0x1ecc1ec814d1596) (w 0x1d343d981870002 0xa43df8021000a 0x1bc2010c0010032 0x14c4155839514ae))) (q (q (w 0x5340c98acb07e6 0x8400086490e5e 0x1ebc3d980290f7e 0x400c80050e9a) (w 0xecc5f081708033 0x86207893d0af2 0x14fc1298001066d 0xa60f981fd050e)) (q (w 0xce23481ff0945 0xc042d985070251 0x1492021c4690946 0x10c2dd40578832) (w 0x10e00080330b2a 0x18d401c8c6d00b1 0x186a02ec4010bca 0x1743e887cd09ce)))))) (q (q (q (q (q (w 0x17620786910002 0x1c82009c2790025 0x2bf42af406d8f8a 0x304c1434071982a) (w 0x22e133835080f3 0xce426183250761 0x1c1c3618b79020a 0xabc1d983c70816)) (q (w 0x19fc42382b3056a 0x1d1c35b82670016 0x1b3435e874f0ec6 0x1d74207893d00a2) (w 0x211a005c0050ec2 0x139c2be859f0056 0x1f4c3e687c3050e 0x26a015c7d100ce))) (q (q (w 0x16e4288406797fa 0x52c176892d07ee 0x207c33f83b30d86 0x19c143820f03a2) (w 0x22b4015826700b2 0x14435e84010c6a 0x19e005840f127a 0x1f343e184e712ad)) (q (w 0x1854067408f8fa2 0xce405989c50762 0xff438f8b2d066a 0x23c133805903a2) (w 0x2453a8b99050e 0x403385630b2a 0x103c34884010c6a 0x2cac02a40678016)))) (q (q (q (w 0x25e5fe8543165a 0x129c31c832f0761 0x10bc44484a30f02 0x1adc57d409981fe) (w 0x26e3a7875d1242 0x11e412c84350a19 0xe5c25284a70dd2 0x1d4c27387330712)) (q (w 0x43b0875d0ebe 0x1a144298650813b 0x2ff4595809f123e 0x103c348805d050e) (w 0x1252056cb2d0232 0x2b42b140b1872e 0x1404e83350132 0x247c05886848167))) (q (q (w 0x2dc273800f1146 0xa1c5d38bfd023a 0x241c015805d04ce 0x103c49e80510d7a) (w 0x13a2015c005013a 0x15e42678345097e 0x7544c585330aea 0x1641e284ad174e)) (q (w 0x100431a800104ce 0x124420b8993127a 0xc3c036840f0d22 0xa1a02ec25b0ce6) (w 0x174023406d84a2 0x1af401585630026 0x2cc002809d00a2 0x206c1f4881e8057))))) (q (q (q (q (w 0x1a1a015c02b103a 0x98c0de81370882 0x11e04c842f1112 0x2132025c04b0fd5) (w 0xa9453d81c50742 0x2cd204cc53b0a5a 0x158a058c2531386 0xe9c57f847903c6)) (q (w 0x157c12084230712 0x10e4058828715fa 0x19943a9875d0a76 0x1c52058c00504b6) (w 0x18d42b180c30a9a 0x144c2af84010646 0x271c143820f0482 0x10e418f809108ea))) (q (q (w 0x9941fe40b38a76 0x9042b180af044a 0x24438f89c70646 0x83c000831f0a26) (w 0x1bf4034880b0f9a 0x18843f4853b0872 0x20c14380b30802 0x103c49e809a80d3)) (q (w 0xa4388409b800a 0x34414d8085056a 0x16ac030821f032e 0x271c00b8241015e) (w 0xc7c23a8091050e 0x26c20086350c42 0xff438340178002 0x99c01982290ac6)))) (q (q (q (w 0xce00280298e9e 0xbb40a58a4f0761 0x20204dc58f04b2 0xff438383350196) (w 0xecc361809b0ac6 0x143a782670b7e 0x1401987630d6e 0x62c1f487628067)) (q (w 0x206002875f0ec2 0x102c09a859d00f5 0x11a411484a30206 0x1f204dca690ac6) (w 0xa1c107838901f6 0x2cb404b833900aa 0x9e403d40af8fa2 0x158c3e180af00f7))) (q (q (w 0x96c332800914ea 0x252057c0510d4e 0xec430a80fb0062 0x60c19c80551736) (w 0x40a018cb2d066a 0x136427b8451026a 0x99c1fe87230e4a 0x240188563015e)) (q (w 0x1504534809b14ea 0x15603d85628063 0xa1a03dc543050d 0x86c04440958412) (w 0x26e11c82868113 0xa1a057c23f050d 0x8b414340b3846a 0x2e625a8286816f)))))))) (q (q (q (q (q (q (q (w 0xa1a05ecb13050d 0x2cac14340bf961a 0x31659b82868187 0xa1a065cc21050d) (w 0xaa414340cd9622 0x34e10d86ec819f 0xa1a06acbdf050d 0x182414340d993fa)) (q (w 0x38e10d857681bb 0xa1a073cb33050d 0xedc14340eb8852 0x3e623a828681e7) (w 0xa1a07fc21b041d 0x27c143407f80fe 0xde01b8286813f 0xa1a041c083050d))) (q (q (w 0x25c143410197fa 0x18e0018062812f 0x1a4408b81d105d1 0xc0008595081e) (w 0x40e00c80050eba 0x8c172898f01ed 0xfa011c0190a5a 0x199405483b501de)) (q (w 0x82c2df85af00de 0x1adc066875304b6 0x1d3c000859504ce 0x13f43ae87590e8e) (w 0x8c00287630826 0x18c00287570206 0xda011c0190006 0x139c02282ab19a2)))) (q (q (q (w 0x1d7c3ae87570ec2 0x64031840f0d22 0x1d3a01fc0050046 0xfc002875f007a) (w 0x8e00287570046 0x64001800100a5 0x1a4402c808e807b 0x18c200840f0c6a)) (q (w 0xf40e880230032 0x2cb45dc8650807b 0x16c38f403f957e 0x1cfa022c7cd00c6) (w 0xfc37e81ab05ca 0x6401e8803008a 0x2ec328403f8046 0x53430a81930896))) (q (q (w 0x114422d82d30e7e 0x207c3f484130dae 0x18c01e8803103a 0xf601f80230032) (w 0x95c4e1812b0325 0xc0008558807f 0x10da01ec03d0032 0x6540cb871101f6)) (q (w 0x2d41878061082a 0x16e3e387d10f86 0x4c0ba84ad0115 0x24f400180ad008a) (w 0x1f32009c063081e 0x3f4009404580b6 0x64011803d005a 0xb0c04180ac8027))))) (q (q (q (q (w 0x403681791386 0x2b402e855080b7 0xd6400180450096 0x16c12d86730cca) (w 0x18c011803d0026 0x313a009c0fd0032 0xf4a022cc510186 0x1f32025c045029a)) (q (w 0x10042f2858d0072 0x8c00c8063004e 0x4e01e802d0026 0x104c1f98be70ec5) (w 0x1d5c01b82ab00c6 0xbfa011c019000a 0xa34036807f1386 0x51c06c88a6804f))) (q (q (w 0x1f1c050831d0186 0x31445968044806f 0x8aa01ec02705ca 0x11440c9844b0176) (w 0x31441cd814d0c2a 0x29c04b87a71726 0xf405c8003022e 0x1794028867d04ce)) (q (w 0x18d402c81c90172 0x8c01380370802 0x229201ec0190026 0xff438c80c3165a) (w 0x1640e480b9007a 0x99c03184010c6a 0x640118027006e 0x2dac02540378026)))) (q (q (q (w 0x8c01381010006 0x4c00c803706b2 0x7c0028be68047 0xb2200fc0050eae) (w 0x24f415781af03ea 0x103c1f986350bca 0x229a013c2670802 0x1f44596807d01f6)) (q (w 0x2402a87c30656 0x96c33280510d4e 0x30e422886d6806f 0xbac1d98d0f0896) (w 0x24dc20982ab07d6 0x138c09a819301a2 0x19c4200863505c6 0x6e401b8267081e))) (q (q (w 0x17c00180ff0a82 0x6400f80630026 0x6e417282f90046 0x185418e403d8032) (w 0x2cb415588a714ae 0x1543e9803707e6 0x8c07f87770f8e 0x7c00980090a82)) (q (w 0xde01e80190006 0x3442fd82ab0029 0x53430a81930112 0x2d7c1e140158d82) (w 0x7d413885750326 0x153c2558135027a 0x18d459284e30592 0x103c49e84010bca)))))) (q (q (q (q (q (w 0x2ac0e781b104ce 0x116200863500b2 0xfc12b80d10531 0x64c09a8904807f) (w 0x31445968c4f01f6 0x179431a8045007e 0xc00480150802 0x44404401581fe)) (q (w 0x13240318037002a 0x242a084fd0046 0x64001801f0026 0x2ee44534009807a) (w 0x185402788a68023 0x42009c9250d82 0x2cb4009831d157e 0x2c9c170831c8023))) (q (q (w 0xfcc15582f114ae 0x1f1c02a80110fa6 0x10042f280390eee 0x24016801f0006) (w 0x62004c0190046 0x26000800901c2 0xcc00440118102 0x1401480088027)) (q (w 0x24058800a802b 0x1d542c7811e8017 0xc7c38383fd056a 0x4c133867f0766) (w 0x103c31a893d0016 0x2400a87630802 0x22005c0050e9e 0x19c00440138086)))) (q (q (q (w 0x26403440138026 0x4e00580090026 0x3e407185f300a9 0x150421c831f14d2) (w 0x4c004803100be 0xa44062400b8016 0x24005818a8027 0x2c00b802a802b)) (q (w 0xfca00bc0150012 0xf8c00cc25516ea 0x1f4c3e787d10a36 0x5402886cd0d4e) (w 0x247a00fc0090016 0x224c342800f009a 0x27c075809b015e 0x9a007c101051a))) (q (q (w 0x1ea433f857d07ca 0x203c41088230dfe 0x3c01c836b0fd6 0x2cb4023833501ea) (w 0x96c33280010232 0x1324207893d0bca 0x1640d881c904ce 0x129a007c4010c6a)) (q (w 0x163c190833f065e 0x3ac42e833309ba 0x31c2624023851a 0x136400c83c90866) (w 0x2440558721010a 0x14435e8417001e 0x99c33f88210362 0x208c2be840f127a))))) (q (q (q (q (w 0x1640e480230072 0x100431a85e5095e 0x5420085e50ada 0x2400580170022) (w 0xc7c004400f803e 0x9b40f180548023 0x5c00a891b0022 0x46004800b001e)) (q (w 0x16401c81c90025 0x10042f286350ada 0x2418f800e8027 0x1c1c15a86d28033) (w 0x7e48d826d0ec6 0x102c411808507e5 0x9b400f84a30026 0x24007891b000a))) (q (q (w 0x4400b800b002a 0x2400081150032 0x2613a881c800b 0x12005c5230a15) (w 0xb74046400f858a 0x12008c8ad000a 0x5bc22a401385ba 0x1200acb7d06fa)) (q (w 0x67c606401785b6 0x1d8c3c780148033 0x5c44fa84bd0f7e 0x12b42fe82a3054e) (w 0x100443480510cfa 0x1cc21586af10b2 0x207c45587e8802b 0x5ba00ac015003f)))) (q (q (q (w 0xa143a8817106ee 0x1fb43b088250012 0x543de878b1026 0x100443480510cfa) (w 0x5c0558019002b 0x140f9802d06b2 0x29401a82028047 0x74030818907de)) (q (w 0x72400d8241042a 0x183c4fa87950aaa 0x14435384ad09ce 0x10ac42c840110d2) (w 0x5600a801f001e 0x2a00cc0190009 0x73412f86430836 0x301c09789d30bba))) (q (q (w 0x20744128009174e 0x19f400a87bd0fda 0x10ac42c80510d9a 0x2ac00c840f127a) (w 0x8c0168359002e 0x552004c0110026 0x1456a82d7017e 0x4616c80048017)) (q (w 0x1200ac0950009 0x57c002401982c2 0x760a980048037 0x1200fc15d0009) (w 0xb44002402385ae 0xa616a8004804f 0x12015c4f90009 0x2fc002402d8466))))))) (q (q (q (q (q (q (w 0xce61380048063 0x51201ac0cb0009 0x3034002400f801e 0xe60678004806f) (w 0x1201ec0d30009 0x234002403f94de 0x11656a80048087 0x12023c0e70009)) (q (w 0x3cc002404b86fe 0x160498004809b 0x2607e80010011 0x1802027c2910069) (w 0x2cc2dd40559a32 0x252c00583d31222 0x165408b804d003e 0x4004804d8096))) (q (q (w 0x5432c80468013 0xfc022800c80b3 0x1160188059007f 0x11a434d89f31461) (w 0x53c42986fe80b3 0x178c04e810501be 0x10ac42c825b0cca 0x164066804900aa)) (q (w 0xefc33983690816 0x11c4a5825b0766 0x3d401881f3002a 0x5600480450b2a) (w 0x165400a81170015 0x440034015808a 0xa400ac015000f 0x1654181849e808b)))) (q (q (q (w 0x10c06680dd0ac2 0xe401a84430026 0x22b4004807b00f2 0xcd400888548073) (w 0x1efa021c1890242 0x118402187bb01ae 0x96c2f181350012 0x5400980450072)) (q (w 0xe40098009013a 0x13a01cc015008a 0x11400a80390632 0x540018052802b) (w 0xf4c4e1800c8073 0x2c2dd8031016e 0x5400185950006 0xcd44a140038072))) (q (q (w 0x114401d400b82f2 0x74055800b02da 0x274031825b0ce6 0x54009803901fa) (w 0x402680030012 0x8c008824a8007 0xa4004c03f004e 0xa3404380bc8017)) (q (w 0x6401a806d0006 0x1c001828d0036 0xc06a80090016 0x1c0258004800f) (w 0x7c401140038006 0x1d461c40058496 0x2631f8510800f 0x2e12f82af052d))))) (q (q (q (q (w 0x13d434a82df0775 0x10cc2df83c7065a 0x72c149829507e6 0x362be80510d7a) (w 0x32415981ef0865 0x340058225044e 0x1600880048017 0x3621588410445)) (q (w 0x1a00ac0770e99 0x96c2f181890022 0x1e00281350006 0x1d8c35b80290011) (w 0x1402886cd000e 0x92004c8ad0a76 0x1dcc259891d064e 0x1fa40e8868f0146))) (q (q (w 0x1184060842b10b2 0x96c2f1818900d6 0xc00281350012 0x1409a80c10f5e) (w 0x96417440118006 0x10ac42c803300e2 0x443ae874d03a2 0x1d5a004c0030012)) (q (w 0x4c004401184b2 0x15d413480c88013 0x2a84098857d039a 0x10ac42c840f127a) (w 0x5c3a887268033 0x6457983790022 0x74424b83130eb2 0x1d4c03280f50006)))) (q (q (q (w 0x1d7c24b87631242 0x1c3ae81d10012 0x4d400a80130006 0x3d2003c003000a) (w 0xdc0038a69096e 0x5c684894c8013 0x4602886cd0fde 0x4438a83350fc5)) (q (w 0x1c53480f500ae 0xc03a801315fa 0xc7c38a40098012 0x3d436380570fc6) (w 0x2600480368023 0x1ad41c683490705 0x16fc2c0857f0bb6 0x91c12282950042))) (q (q (w 0x7cc1d9800d044e 0xf4017802d0ede 0x1884096825b0cca 0x1c9406880030802) (w 0x3944118817104a 0x3a006c0e901b6 0x19942f188ab0082 0xa5433f400f84b6)) (q (w 0x1dbc0f983b3044e 0x188401e802f005a 0xc207893d0802 0x3c06d816701a2) (w 0x3942008621025a 0x62409a83ef01d2 0x3e001825b0bc6 0x204c4108c070015)))))) (q (q (q (q (w 0x1af431a800d001e 0x100431084c900a2 0x3d41f780e901ca 0x178c0c48135154e) (w 0x1422005c00304b6 0x363f78d190146 0x2e02886cd0016 0x1c00580750019)) (q (w 0xc02886cd0026 0x288407a40098012 0x2e12d85e3154e 0x1fbc39a8a210021) (w 0x240058075002e 0x96c44d8013000e 0x401580370006 0x1f8c078818c800f))) (q (q (w 0x5c5df80ab033e 0x178c07080ed0026 0x18c02886cd04b6 0x1c0a004c003000e) (w 0x1c52005c725066a 0x16f40c68afd066a 0x66c0ce800b01e2 0x2400980170156)) (q (w 0x96c02885e30d9a 0x1c03180e101da 0x270c07b40098006 0x2e00b82bb04ae) (w 0xc7c14080750b79 0x18c07080ed003a 0x2400581350006 0xdc0008007000a)))) (w 0x400f80048003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h57 h59 h60 h61 h80 h84 h86 h94 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2513404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4134,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R Z2217 u111 111),Z3463⟩,⟨Z340,(R Z1311 u30 30),(R u63 Z2390 63),Z3760⟩,⟨Z546,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z735,Z1980,(R u60 (R u57 Z2969 57) 60),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R u60 Z2240 60),Z3543⟩,⟨(R Z405 u80 80),(R Z1388 u95 95),(R (R Z2483 u80 80) u111 111),Z3813⟩,⟨Z574,(R (R Z1794 u97 97) u103 103),Z2761,Z3935⟩,⟨Z782,Z2051,(R u60 (R Z3094 u59 59) 60),Z4027⟩⟩,⟨⟨(R u1 Z212 1),Z1182,(R u109 Z2309 109),Z3595⟩,⟨(R u65 Z452 65),(R u96 Z1432 96),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z630,(R u98 Z1841 98),(R u127 Z2843 127),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2103 109),(R u63 Z3267 63),Z4051⟩⟩,⟨⟨Z300,(R u57 Z1242 57),(R Z2351 u45 45),Z3680⟩,⟨Z521,(R u96 (R u94 Z1538 94) 96),Z2645,Z3885⟩,⟨(R u109 Z664 109),(R u34 Z1917 34),Z2901,Z3977⟩,⟨Z963,Z2170,Z3335,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R Z2222 u111 111),Z3488⟩,⟨(R Z349 u103 103),(R u94 (R u82 Z1325 82) 94),(R u63 Z2402 63),Z3765⟩,⟨Z551,Z1751,Z2732,Z3920⟩,⟨(R Z748 u31 31),Z2011,(R u60 Z2978 60),Z4008⟩⟩,⟨⟨(R u65 Z128 65),Z1156,Z2250,Z3564⟩,⟨(R u1 Z421 1),(R Z1393 u95 95),(R (R Z2487 u80 80) u128 128),Z3827⟩,⟨Z601,(R u34 Z1802 34),Z2778,Z3941⟩,⟨Z790,Z2055,(R Z3198 u61 61),Z4033⟩⟩,⟨⟨(R u65 Z227 65),Z1192,(R (R u109 Z2324 109) u111 111),Z3632⟩,⟨Z486,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2594,Z3866⟩,⟨Z646,Z1868,Z2859,Z3962⟩,⟨Z917,(R u34 Z2122 34),Z3317,Z4057⟩⟩,⟨⟨Z310,(R u57 Z1251 57),(R u109 Z2358 109),Z3703⟩,⟨Z529,(R u96 (R u94 Z1643 94) 96),Z2653,Z3897⟩,⟨Z678,(R u98 Z1937 98),(R Z2909 u128 128),Z3983⟩,⟨(R u18 Z971 18),Z2177,Z3385,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4144,Z88,Z88⟩,(R Z1072 u86 86),Z2228,Z3500⟩,⟨Z383,Z1341,Z2453,Z3787⟩,⟨Z557,Z1764,(R Z2748 u125 125),Z3924⟩,⟨(R (R Z772 u80 80) u111 111),Z2017,(R u127 Z3062 127),Z4016⟩⟩,⟨⟨Z176,Z1165,Z2258,Z3577⟩,⟨(R u65 Z434 65),Z1402,(R Z2537 u97 97),Z3831⟩,⟨(R Z616 u80 80),(R u98 Z1827 98),Z2787,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2060 u103 103),(R u94 Z3223 94),Z4039⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1216 96),Z2329,Z3639⟩,⟨Z512,(R u94 Z1478 94),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u109 Z653 109),(R u109 Z1887 109),Z2878,Z3967⟩,⟨Z935,(R u98 Z2145 98),Z3321,Z4061⟩⟩,⟨⟨Z317,Z1267,(R u109 Z2363 109),Z3719⟩,⟨Z534,(R u34 (R u1 Z1668 1) 34),(R u60 Z2664 60),Z3901⟩,⟨(R u94 Z703 94),(R u98 Z1944 98),(R u57 Z2932 57),Z3991⟩,⟨(R u18 Z985 18),(R Z2193 u59 59),Z3424,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u60 Z2233 60),Z3538⟩,⟨Z392,(R (R Z1364 u31 31) u59 59),Z2460,Z3801⟩,⟨Z565,Z1770,Z2753,Z3931⟩,⟨(R (R Z776 u95 95) u111 111),Z2025,(R u60 Z3086 60),(R Z4022 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1177 u95 95),(R Z2273 u124 124),Z3589⟩,⟨(R u65 Z446 65),(R u60 Z1414 60),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z620,(R u98 Z1837 98),(R Z2805 u86 86),Z3952⟩,⟨(R u82 (R u65 Z859 65) 82),(R u57 Z2080 57),(R u127 Z3257 127),Z4044⟩⟩,⟨⟨Z261,(R (R Z1231 u84 84) u86 86),Z2344,Z3647⟩,⟨Z517,(R u96 (R u94 Z1527 94) 96),Z2641,Z3881⟩,⟨Z658,(R u34 Z1906 34),(R Z2884 u55 55),Z3973⟩,⟨Z941,(R u98 Z2154 98),Z3327,Z4088⟩⟩,⟨⟨Z328,(R Z1286 u121 121),Z2368,Z3749⟩,⟨Z542,(R u98 Z1735 98),(R (R Z2697 u84 84) u124 124),Z3909⟩,⟨(R Z719 u80 80),Z1965,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3996⟩,⟨Z1032,Z2199,Z3451,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,(R Z2218 u111 111),Z3464⟩,⟨Z343,(R u82 Z1316 82),(R u63 Z2392 63),Z3762⟩,⟨Z547,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R Z745 u31 31),(R Z1982 u55 55),(R u57 Z2971 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4161,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),Z2241,Z3545⟩,⟨Z406,(R Z1389 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3817⟩,⟨Z585,(R (R Z1795 u97 97) u103 103),Z2762,Z3936⟩,⟨Z784,Z2052,(R u60 (R Z3096 u59 59) 60),Z4028⟩⟩,⟨⟨(R u1 Z213 1),Z1185,(R u109 Z2311 109),Z3596⟩,⟨Z455,(R (R Z1444 u84 84) u124 124),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z632,Z1852,(R u127 Z2847 127),Z3957⟩,⟨(R u82 Z903 82),(R (R Z2114 u97 97) u121 121),(R u63 (R u60 Z3269 60) 63),(R Z4053 u103 103)⟩⟩,⟨⟨Z305,(R u57 Z1245 57),(R Z2354 u45 45),Z3684⟩,⟨Z522,(R u96 (R u94 Z1539 94) 96),Z2646,Z3886⟩,⟨Z665,(R u34 Z1922 34),Z2904,Z3980⟩,⟨(R Z964 u84 84),Z2171,Z3337,(R Z4105 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4141,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,Z2223,Z3489⟩,⟨Z374,(R u82 Z1328 82),Z2435,Z3773⟩,⟨Z554,Z1752,Z2742,Z3921⟩,⟨(R Z749 u31 31),Z2013,(R (R Z3012 u121 121) u124 124),Z4009⟩⟩,⟨⟨(R u65 Z129 65),Z1158,Z2253,Z3572⟩,⟨(R u1 Z423 1),Z1394,Z2488,Z3828⟩,⟨(R Z612 u80 80),(R u34 Z1811 34),Z2779,Z3942⟩,⟨Z792,Z2056,(R (R Z3199 u30 30) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z231 65),Z1198,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3633⟩,⟨Z498,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2597,Z3868⟩,⟨Z647,(R Z1874 u45 45),Z2871,Z3963⟩,⟨Z922,(R u34 Z2125 34),Z3318,Z4058⟩⟩,⟨⟨Z314,(R u57 Z1254 57),(R u109 Z2359 109),Z3704⟩,⟨Z530,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2654,Z3898⟩,⟨(R Z692 u30 30),(R u98 Z1938 98),(R Z2910 u128 128),Z3984⟩,⟨(R u18 Z972 18),Z2179,Z3392,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4145,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1074 u86 86),(R u60 Z2229 60),Z3505⟩,⟨Z385,Z1349,Z2456,Z3789⟩,⟨Z558,Z1765,(R Z2750 u125 125),Z3926⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2019,(R u127 Z3063 127),Z4017⟩⟩,⟨⟨Z185,Z1167,Z2262,Z3578⟩,⟨(R u65 Z437 65),(R u60 Z1403 60),(R (R Z2538 u97 97) u121 121),Z3832⟩,⟨(R Z617 u80 80),(R u98 Z1828 98),Z2793,Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,(R (R Z3224 u125 125) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1217 96),Z2341,Z3641⟩,⟨Z513,(R u94 Z1479 94),(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨(R u109 Z654 109),(R u109 Z1898 109),(R Z2880 u55 55),(R Z3969 u103 103)⟩,⟨Z936,(R u98 Z2148 98),Z3323,Z4064⟩⟩,⟨⟨Z318,Z1273,(R u109 Z2364 109),Z3722⟩,⟨Z536,(R u34 (R u1 Z1669 1) 34),(R u60 Z2665 60),Z3902⟩,⟨Z704,(R u98 Z1948 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3993 u103 103)⟩,⟨Z1023,(R Z2195 u59 59),Z3427,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u60 Z2235 60),Z3539⟩,⟨(R Z400 u80 80),(R (R Z1366 u31 31) u59 59),Z2461,Z3803⟩,⟨Z568,Z1780,Z2755,Z3932⟩,⟨Z778,Z2027,(R u60 Z3091 60),Z4023⟩⟩,⟨⟨(R u1 Z206 1),(R Z1179 u95 95),(R Z2274 u124 124),Z3591⟩,⟨(R u65 Z447 65),(R Z1415 u32 32),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z621,(R u98 Z1838 98),(R u127 Z2834 127),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2086 u45 45),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4045⟩⟩,⟨⟨Z288,Z1235,Z2345,Z3651⟩,⟨Z518,(R u96 (R u94 Z1529 94) 96),Z2642,Z3882⟩,⟨(R u109 Z659 109),(R u34 Z1910 34),Z2895,Z3974⟩,⟨Z960,(R u98 Z2157 98),Z3328,Z4091⟩⟩,⟨⟨Z329,Z1288,Z2369,Z3756⟩,⟨Z543,(R u98 Z1736 98),(R (R Z2699 u84 84) u124 124),Z3911⟩,⟨Z724,Z1969,Z2965,Z3999⟩,⟨Z1037,Z2200,Z3456,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R Z2219 u111 111),Z3465⟩,⟨Z347,(R u94 (R u82 Z1319 82) 94),(R u63 Z2399 63),Z3763⟩,⟨Z548,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨Z746,(R Z1983 u55 55),(R u57 Z2972 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R u60 Z2242 60),Z3559⟩,⟨(R u1 Z417 1),(R Z1390 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3823⟩,⟨Z588,Z1799,Z2767,Z3939⟩,⟨Z786,Z2053,Z3177,Z4029⟩⟩,⟨⟨(R u65 Z221 65),Z1186,(R u109 Z2320 109),Z3613⟩,⟨Z460,Z1447,(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨(R Z643 u45 45),Z1855,(R u127 Z2850 127),Z3960⟩,⟨(R u82 Z914 82),Z2117,(R u63 (R u60 Z3270 60) 63),Z4054⟩⟩,⟨⟨Z308,Z1247,(R u109 Z2356 109),Z3686⟩,⟨Z524,(R u96 (R u94 Z1542 94) 96),Z2647,Z3895⟩,⟨Z671,(R u98 Z1932 98),(R Z2906 u128 128),Z3981⟩,⟨(R Z966 u84 84),Z2172,Z3339,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,Z2224,Z3495⟩,⟨Z375,(R u94 (R u82 Z1331 82) 94),Z2448,Z3774⟩,⟨Z555,Z1753,Z2745,Z3922⟩,⟨(R Z750 u31 31),Z2014,(R (R Z3015 u121 121) u124 124),Z4010⟩⟩,⟨⟨(R u65 Z130 65),Z1159,Z2254,Z3574⟩,⟨(R u1 Z424 1),Z1397,(R u57 Z2499 57),Z3829⟩,⟨(R Z613 u80 80),(R u34 Z1813 34),Z2781,Z3943⟩,⟨Z795,Z2057,(R (R Z3200 u30 30) u61 61),Z4036⟩⟩,⟨⟨(R u65 Z232 65),Z1201,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3635⟩,⟨(R Z509 u66 66),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2598,Z3873⟩,⟨(R u109 Z648 109),(R Z1877 u45 45),Z2872,Z3964⟩,⟨Z926,(R u34 Z2128 34),Z3319,Z4059⟩⟩,⟨⟨Z315,Z1256,(R u109 Z2361 109),Z3706⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),(R u60 Z2655 60),Z3899⟩,⟨(R Z694 u30 30),(R u98 Z1942 98),(R Z2911 u128 128),Z3985⟩,⟨(R u18 Z981 18),Z2183,Z3397,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4146,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z2230,Z3524⟩,⟨Z386,Z1355,Z2458,Z3793⟩,⟨Z562,Z1766,(R Z2751 u125 125),(R Z3928 u103 103)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2020,(R (R Z3068 u121 121) u124 124),Z4018⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1171,Z2267,Z3579⟩,⟨(R u65 Z440 65),(R u60 Z1404 60),(R (R Z2539 u97 97) u121 121),Z3833⟩,⟨Z618,(R u98 Z1829 98),(R Z2802 u86 86),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u57 Z2067 57),(R u63 Z3235 63),Z4042⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2342,Z3642⟩,⟨Z515,(R u94 Z1481 94),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨Z656,(R (R Z1901 u97 97) u103 103),(R Z2881 u55 55),Z3970⟩,⟨Z937,(R u98 Z2151 98),Z3324,Z4081⟩⟩,⟨⟨Z320,(R Z1283 u121 121),(R u109 Z2365 109),Z3724⟩,⟨Z539,(R u34 Z1719 34),Z2670,(R Z3906 u103 103)⟩,⟨Z715,Z1959,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3994 u103 103)⟩,⟨Z1025,(R Z2196 u59 59),Z3437,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,Z2236,Z3540⟩,⟨(R Z403 u80 80),(R (R Z1367 u31 31) u59 59),Z2472,Z3806⟩,⟨Z571,Z1781,Z2756,Z3933⟩,⟨Z779,Z2028,(R u60 (R Z3092 u59 59) 60),Z4025⟩⟩,⟨⟨(R u1 Z207 1),(R Z1180 u95 95),(R Z2275 u124 124),Z3593⟩,⟨(R u65 Z449 65),(R u96 Z1421 96),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z624,(R u98 Z1839 98),(R u127 Z2837 127),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2091 109),(R u63 (R u60 Z3265 60) 63),Z4046⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1236,Z2348,Z3661⟩,⟨Z519,(R u96 (R u94 Z1530 94) 96),Z2643,Z3883⟩,⟨(R u109 Z660 109),(R u34 Z1911 34),Z2897,Z3975⟩,⟨Z961,(R u98 Z2158 98),Z3331,Z4095⟩⟩,⟨⟨Z331,(R u18 Z1290 18),Z2370,Z3758⟩,⟨Z544,(R u98 Z1737 98),Z2700,Z3912⟩,⟨Z725,Z1971,(R u60 (R u57 Z2966 57) 60),Z4000⟩,⟨Z1038,Z2206,Z3460,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R Z2221 u111 111),Z3467⟩,⟨(R Z348 u103 103),(R u82 Z1322 82),(R u63 Z2401 63),Z3764⟩,⟨Z550,Z1746,Z2729,Z3919⟩,⟨(R Z747 u31 31),(R Z1984 u55 55),(R u60 Z2977 60),Z4007⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1155 u31 31) u55 55),(R u60 Z2243 60),Z3560⟩,⟨(R u1 Z420 1),(R Z1392 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3826⟩,⟨Z599,(R u34 Z1801 34),Z2768,Z3940⟩,⟨Z788,Z2054,Z3194,Z4030⟩⟩,⟨⟨(R u65 Z226 65),Z1189,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3620⟩,⟨Z471,Z1464,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z645,Z1862,(R Z2855 u103 103),Z3961⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u34 Z2119 34),(R u63 Z3272 63),Z4056⟩⟩,⟨⟨Z309,(R u57 Z1248 57),(R u109 Z2357 109),Z3697⟩,⟨Z525,(R u94 (R Z1551 u86 86) 94),(R u60 Z2652 60),Z3896⟩,⟨Z675,(R u98 Z1936 98),(R Z2907 u128 128),Z3982⟩,⟨(R Z967 u84 84),Z2174,Z3341,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4143,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1070 u86 86),(R u60 Z2226 60),Z3496⟩,⟨Z378,(R u94 (R u82 Z1332 82) 94),Z2450,Z3784⟩,⟨Z556,Z1763,(R Z2747 u125 125),Z3923⟩,⟨Z761,Z2016,(R u127 Z3061 127),Z4015⟩⟩,⟨⟨Z172,Z1161,Z2256,Z3575⟩,⟨(R u1 Z426 1),(R u60 Z1398 60),Z2511,Z3830⟩,⟨(R Z614 u80 80),(R u98 Z1826 98),Z2782,Z3944⟩,⟨Z830,(R Z2059 u103 103),(R (R Z3201 u30 30) u61 61),(R Z4038 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1208 u32 32),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3637⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u109 Z651 109),(R u109 Z1886 109),Z2875,Z3965⟩,⟨Z934,(R u34 Z2131 34),Z3320,Z4060⟩⟩,⟨⟨Z316,Z1262,(R u109 Z2362 109),Z3716⟩,⟨Z532,(R u34 (R u1 Z1666 1) 34),(R u60 Z2656 60),Z3900⟩,⟨(R Z695 u30 30),(R u98 Z1943 98),(R u57 Z2922 57),Z3986⟩,⟨(R u18 Z983 18),(R Z2191 u59 59),Z3399,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4151,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u60 Z2231 60),Z3536⟩,⟨Z389,(R (R Z1363 u31 31) u59 59),Z2459,Z3799⟩,⟨Z564,Z1768,(R Z2752 u125 125),Z3929⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2021,(R u60 Z3085 60),Z4020⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1176 u95 95),(R Z2272 u124 124),Z3582⟩,⟨(R u65 Z443 65),(R u60 Z1410 60),Z2541,Z3835⟩,⟨Z619,(R u98 Z1836 98),(R Z2804 u86 86),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 Z2074 57),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4043⟩⟩,⟨⟨Z249,(R u96 Z1228 96),Z2343,Z3644⟩,⟨Z516,(R (R Z1499 u95 95) u125 125),Z2639,Z3880⟩,⟨(R u109 Z657 109),Z1905,(R Z2883 u55 55),Z3972⟩,⟨Z940,(R u98 Z2152 98),Z3325,Z4085⟩⟩,⟨⟨Z323,(R Z1285 u121 121),Z2367,Z3745⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z2679,Z3907⟩,⟨(R u94 Z716 94),Z1962,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3995⟩,⟨Z1027,Z2198,Z3445,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1141,(R u60 Z2239 60),Z3542⟩,⟨(R Z404 u80 80),Z1381,(R (R Z2482 u111 111) u128 128),Z3810⟩,⟨Z573,Z1792,Z2757,Z3934⟩,⟨Z781,Z2031,(R u60 (R Z3093 u59 59) 60),Z4026⟩⟩,⟨⟨(R u1 Z211 1),(R Z1181 u95 95),(R u109 Z2307 109),Z3594⟩,⟨(R u65 Z450 65),(R u96 Z1426 96),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨Z626,(R u98 Z1840 98),(R u127 Z2841 127),Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2097 109),(R u63 Z3266 63),Z4049⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u57 Z1239 57),Z2349,Z3670⟩,⟨Z520,(R u94 Z1533 94),Z2644,Z3884⟩,⟨(R u109 Z663 109),(R u34 Z1916 34),Z2898,Z3976⟩,⟨Z962,(R u98 Z2161 98),Z3333,Z4101⟩⟩,⟨⟨Z334,(R u18 Z1303 18),(R u63 Z2388 63),Z3759⟩,⟨Z545,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z726,(R Z1979 u55 55),(R u60 (R u57 Z2968 57) 60),Z4002⟩,⟨Z1039,Z2212,Z3462,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
