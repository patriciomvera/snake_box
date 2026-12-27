import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132504104607889) (lf 5973385299) (lf 16443482301)) (node (lf 96216999387271) (lf 66524279021593) (lf 6241820701) (lf 3326251)) (node (lf 10330573011789929414664) (lf 5302198343) (lf 1108012517094375590) (lf 3342691)) (node (lf 10846928731713944436742) (lf 43435743043599) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 5973368903) (lf 14167680478939081080896)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3350935)) (node (lf 3959644171) (lf 7047028807) (lf 136355549880550) (lf 3244397)) (node (lf 1400875) (lf 53331750412365) (lf 133605898215603) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 15033213024) (lf 1812062219) (lf 1812062219)) (lf 31339772698647) (lf 5973286937) (lf 3457291)) (node (lf 14161191059) (lf 106115557187741) (lf 1013431976714698912) (lf 3342667)) (node (lf 8117414157133615939732) (lf 58829174317131) (lf 129758144315562) (lf 3309941)) (node (lf 1400973) (lf 101553901350691461298487368) (lf 136355885498580) (lf 12482723875))) (node (node (node (lf 15944059559947) (lf 133056611369066) (lf 15944059559947) (lf 15944059559947)) (lf 1107986675685277846) (lf 1117015867454554264) (lf 3473695)) (node (lf 3691192343) (lf 106115557105825) (lf 1892455) (lf 3359067)) (node (lf 106113677861009) (lf 7315529805) (lf 1974385) (lf 3539327)) (node (lf 96768768655502) (lf 132506252353737) (lf 13872528070709319761976) (lf 15436464230)))) (node (node (node (node (lf 9799024774) (lf 12483076154) (lf 9799024774) (lf 9799024774)) (lf 63225610018867) (lf 7852466261) (lf 15839494332)) (node (lf 927820697673220230) (lf 136901614297241) (lf 123709890928797) (lf 3309875)) (node (lf 101715631349897) (lf 5302181895) (lf 62129454243881) (lf 3457383)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 64329148555347) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 3825639475) (lf 188022394601542) (lf 3260675)) (node (lf 7674638256168252833928) (lf 846779546229620890) (lf 123710025212121) (lf 3506497)) (node (lf 3959644171) (lf 14564270279) (lf 1925227) (lf 3375473)) (node (lf 12550791339) (lf 62127843434569) (lf 9076897096180008894642) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 133055940280416) (lf 5033385995) (lf 5033385995)) (lf 1396146674501730326) (lf 66526963769417) (lf 3490065)) (node (lf 12013756563) (lf 12685107357) (lf 63229100089443) (lf 3457359)) (node (lf 1812127759) (lf 58829174300683) (lf 62129722712141) (lf 3424633)) (node (lf 1941681) (lf 123709085573325) (lf 16577880295) (lf 15435874339))) (node (node (node (lf 13758603405) (lf 136355683172466) (lf 13758603405) (lf 13758603405)) (lf 1515577) (lf 6241804315) (lf 3195173)) (node (lf 3691175955) (lf 106115221553312) (lf 1612345848116297766) (lf 3490139)) (node (lf 864779649611399312) (lf 14832738507) (lf 70926084186193) (lf 9663963152)) (node (lf 62126769446953) (lf 8265082710607389065360) (lf 136905775456473) (lf 16644423800)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 63225610002451) (lf 14832804051) (lf 2023647)) (node (lf 44533509398541) (lf 136351858475160) (lf 14832803997) (lf 3506487)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 66528037642281) (lf 3309929)) (node (lf 126456052375686) (lf 122609439694991) (lf 1666395641519816754) (lf 113259898847256))) (node (node (node (lf 9740205152083657170950) (lf 16643981379) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094107701) (lf 1777753) (lf 3350935)) (node (lf 1812127763) (lf 102816283967642) (lf 123710025179297) (lf 3195205)) (node (lf 1286173) (lf 15638077641) (lf 1630362445917470794) (lf 3506545)) (node (lf 15772115115) (lf 62127843434513) (lf 66528306159701) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 16107044965) (lf 10403029131) (lf 10403029131)) (lf 135802102669491) (lf 123709622493337) (lf 3490073)) (node (lf 46731190542357) (lf 1548445) (lf 133606435250403) (lf 3211601)) (node (lf 19193315342) (lf 129206509461643) (lf 132507057873101) (lf 3219847)) (node (lf 1062952877965000844) (lf 132505178595529) (lf 2039929) (lf 16643981347))) (node (node (lf 1140973575) (lf 35737953558553) (lf 1558296054108602394) (lf 3326245)) (node (lf 188423) (lf 811075) (lf 135805324288167) (lf 3318163)) (node (lf 319523) (lf 15906513101) (lf 13577380161132188991568) (lf 105562780467216)) (node (lf 11879702673) (lf 7718215763) (lf 136904835801273) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (lf 92487031319405306755432466) (lf 14564368533) (lf 8658034753)) (node (lf 97316511015053) (lf 33539064487963) (lf 15034212558) (lf 3391803)) (node (lf 237595) (lf 126457663250566) (lf 136905372803303) (lf 3441003)) (node (lf 3825606697) (lf 999913480378728590) (lf 135806129692883) (lf 128653061865496))) (node (node (node (lf 109960827576454) (lf 128656685744206) (lf 109960827576454) (lf 109960827576454)) (lf 7852236853) (lf 6510288969) (lf 3547567)) (node (lf 5570256915) (lf 33539064504349) (lf 123709890896033) (lf 3342661)) (node (lf 121506840682651) (lf 15638012041) (lf 130307900334283) (lf 3506547)) (node (lf 129205167022219) (lf 62128917192777) (lf 16712114419) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 131956831289446) (lf 13624270987) (lf 13624270987)) (lf 135801968418983) (lf 136904298930329) (lf 3522845)) (node (lf 1237015) (lf 1441222253865304120) (lf 827491) (lf 3424599)) (node (lf 123705863938201) (lf 5436448843) (lf 16175177933) (lf 3408255)) (node (lf 792729753094504590) (lf 132505178595473) (lf 13872528070710125199448) (lf 1425475))) (node (node (lf 5301723143) (lf 66524816023605) (lf 1810525) (lf 3326247)) (node (lf 100615582834823) (lf 1745097) (lf 1108013067185963206) (lf 3514795)) (node (lf 1315106070263562274) (lf 1695823) (lf 132507057856721) (lf 126453501706256)) (node (lf 132503030849681) (lf 7718199315) (lf 1121531562716496056) (lf 128655075131446))))) (node (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 1080969475564880016) (lf 6241820755) (lf 16376496348)) (node (lf 113811198713999) (lf 94298575369917379513745432) (lf 6241755165) (lf 3211569)) (node (lf 10330573028832560988180) (lf 56630151028807) (lf 1908841) (lf 3359079)) (node (lf 10847144904496058220550) (lf 1504246261309063238) (lf 132506990543024) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 102266796662930) (lf 5973368855) (lf 3162371)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 1585337444088905816) (lf 3375425)) (node (lf 221195) (lf 5973352521) (lf 131957033582792) (lf 3309933)) (node (lf 58827831861259) (lf 62127843434573) (lf 1108019665061036242) (lf 11678220316))) (node (node (node (lf 2885804043) (lf 126458870415456) (lf 2885804043) (lf 2885804043)) (lf 30239992635415) (lf 8120901657) (lf 3162383)) (node (lf 10403111059) (lf 12953559227) (lf 1013431976446263456) (lf 3359055)) (node (lf 8117414157133615939724) (lf 7181279307) (lf 1062978719843958954) (lf 3342709)) (node (lf 1941675) (lf 101553310987325458780586000) (lf 16712130803) (lf 12885426211))) (node (node (node (lf 42333143965709) (lf 136355146301546) (lf 42333143965709) (lf 42333143965709)) (lf 9076626847213796245654) (lf 1117012018828214424) (lf 3490079)) (node (lf 204823) (lf 106115490054320) (lf 57731273252903) (lf 3391835)) (node (lf 123705863905425) (lf 5436448781) (lf 70926084186217) (lf 3309953)) (node (lf 96218677297294) (lf 123709085524113) (lf 136905775554793) (lf 15704899690)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 63225878454323) (lf 5973385237) (lf 134156258083004)) (node (lf 1187857) (lf 136902151184537) (lf 15101305037) (lf 3359031)) (node (lf 6789122479188201341064) (lf 56630151012359) (lf 66527500755017) (lf 3506535)) (node (lf 127005875298439) (lf 114912858267791) (lf 64329148424243) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 4094074931) (lf 188022394601494) (lf 3285391)) (node (lf 1204243) (lf 103366643826858) (lf 123710025212113) (lf 3522881)) (node (lf 102814874558611) (lf 15638012103) (lf 59930565173323) (lf 3441009)) (node (lf 11745452171) (lf 44535523123217) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 5033517067) (lf 136354475212896) (lf 5033517067) (lf 5033517067)) (lf 1396146124410372118) (lf 53332287234073) (lf 3178773)) (node (lf 14161240211) (lf 12953559197) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 157231907782670) (lf 7181262859) (lf 1639370194860933196) (lf 3449251)) (node (lf 1548429) (lf 132505178595533) (lf 16577880247) (lf 15704342563))) (node (node (lf 918820095555379338) (lf 35737953558581) (lf 6241738779) (lf 3227941)) (node (lf 188435) (lf 581699) (lf 1612345848116068390) (lf 3539291)) (node (lf 1008894837687255184) (lf 15906480331) (lf 62129722499121) (lf 11678122000)) (node (lf 62126769446929) (lf 8855378520966094717072) (lf 136905641238745) (lf 102266795671606)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 63225878437907) (lf 16443416787) (lf 2015454)) (node (lf 10035244958226898321416) (lf 136352328261784) (lf 14832738461) (lf 3522871)) (node (lf 7969822190145161560200) (lf 113812943986823) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 3288670247) (lf 122609439662223) (lf 1666395641519685682) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 123159127523406) (lf 110511187370119) (lf 110511187370119)) (lf 3825639445) (lf 6510288981) (lf 3449251)) (node (lf 3422740499) (lf 1548349) (lf 123710025113761) (lf 3227973)) (node (lf 10478164980977407000588) (lf 14027399305) (lf 1630362445917470762) (lf 3391859)) (node (lf 102816082649227) (lf 62128917192781) (lf 66528306159669) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 101717107859607) (lf 136903762026649) (lf 3522841)) (node (lf 10182981059645284720658) (lf 1581121) (lf 15705358563) (lf 3244369)) (node (lf 157231907782670) (lf 113263389532298) (lf 15906726093) (lf 3416479)) (node (lf 97318524510375) (lf 114912858284177) (lf 66528306077785) (lf 12215238710))) (node (node (lf 43431850270727) (lf 66524816023607) (lf 190221686292506) (lf 3162407)) (node (lf 450583) (lf 630857) (lf 128108608413863) (lf 3375457)) (node (lf 352291) (lf 15906611405) (lf 13577380161132188991536) (lf 113259361976336)) (node (lf 16174686383) (lf 7718215763) (lf 1121531563521933528) (lf 123157516910646)))) (node (node (node (node (lf 79187223900077411688054791) (lf 12885729344) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 102816619585683) (lf 16443482325) (lf 8657969249)) (node (lf 88520417992841) (lf 33539064422427) (lf 1843297) (lf 3506491)) (node (lf 3959660571) (lf 1646665) (lf 132506789404873) (lf 3457387)) (node (lf 3288670217) (lf 999913480378695822) (lf 135806129692851) (lf 131951596797976))) (node (node (node (lf 109961364447366) (lf 131955220676686) (lf 109961364447366) (lf 109961364447366)) (lf 1499191) (lf 8120967257) (lf 3383707)) (node (lf 10134659219) (lf 35738221977629) (lf 123709622460577) (lf 3162439)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 130307900334251) (lf 3539315)) (node (lf 1053944579064422538) (lf 53331750363153) (lf 136905641320661) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 133056342933606) (lf 11476885643) (lf 11476885643)) (lf 135801968418967) (lf 136903761928345) (lf 3359007)) (node (lf 1677910035) (lf 1441222253865304112) (lf 860261) (lf 3473751)) (node (lf 106113677893777) (lf 6241755211) (lf 1974509) (lf 3441023)) (node (lf 96768768688294) (lf 132506252353741) (lf 13872528070710125199416) (lf 13825851470))) (node (node (lf 9961593089371192508422) (lf 35737953443865) (lf 6510321749) (lf 3162411)) (node (lf 83573018345606) (lf 1745101) (lf 1108013067185963174) (lf 3539297)) (node (lf 1368103) (lf 44535523139655) (lf 132507057856689) (lf 128652524994576)) (node (lf 12953460881) (lf 7718199315) (lf 1121530463204868280) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 113262180548666) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 7852433491) (lf 16376496316)) (node (lf 113811198697611) (lf 106115288719513) (lf 12839366271999003951132) (lf 3162419)) (node (lf 10330573028832560988168) (lf 6912811079) (lf 66528037642343) (lf 3408231)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 132506722107568) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 133053122240658) (lf 5973270551) (lf 3187075)) (node (lf 7674638256168252850316) (lf 103916399583387) (lf 1585337444088905808) (lf 3440961)) (node (lf 483355) (lf 7047094345) (lf 136355080093896) (lf 3342701)) (node (lf 1342104577679573002) (lf 44535523155985) (lf 1108019665061036210) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 128657893703776) (lf 5033287691) (lf 5033287691)) (lf 1396146674501828646) (lf 66526963769429) (lf 3244303)) (node (lf 12013723795) (lf 12685107357) (lf 1013430876934635680) (lf 3408207)) (node (lf 8117414155484147122316) (lf 7181295691) (lf 129207784521898) (lf 3252619)) (node (lf 1548465) (lf 101553901283135817486237712) (lf 16712130791) (lf 13825064995))) (node (node (node (lf 9731940491) (lf 133057014022256) (lf 9731940491) (lf 9731940491)) (lf 1107986675685179542) (lf 1117015867454455960) (lf 3522847)) (node (lf 1677910023) (lf 106115490054304) (lf 56631493189671) (lf 3440987)) (node (lf 123708011454617) (lf 7315628109) (lf 62129722695761) (lf 83572547584016)) (node (lf 1450033) (lf 132505178546321) (lf 136905775554777) (lf 16107552880)))) (node (node (node (node (lf 1006706695) (lf 128655343566906) (lf 1006706695) (lf 1006706695)) (lf 32439284424723) (lf 7852499029) (lf 134156258083004)) (node (lf 44533509398543) (lf 105565532897432) (lf 123709890863261) (lf 3408183)) (node (lf 7969714099905612644488) (lf 6912794631) (lf 66527500754985) (lf 3211625)) (node (lf 100067236438150) (lf 122609573945487) (lf 63228563054643) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 3557187605) (lf 188022394503190) (lf 3293443)) (node (lf 1812111379) (lf 103366643826842) (lf 123710025212065) (lf 3547567)) (node (lf 102814874558603) (lf 13490512009) (lf 59930564976683) (lf 3457393)) (node (lf 15772016811) (lf 62128917192783) (lf 1108019114164240562) (lf 113260167282716))) (node (node (node (lf 80396297311661228071944203) (lf 15435874405) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 101717107957927) (lf 66526963769369) (lf 3375385)) (node (lf 14161436819) (lf 1581245) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 19193348118) (lf 99740291179273090748661770) (lf 1639371844329701452) (lf 3539321)) (node (lf 1941693) (lf 114912858316945) (lf 16577781943) (lf 16107044899))) (node (node (lf 1171471) (lf 66524279136309) (lf 5570650139) (lf 3260709)) (node (lf 3691175955) (lf 614467) (lf 1612345298024710182) (lf 3178845)) (node (lf 1008911880453062800) (lf 13758980237) (lf 70926084153425) (lf 100065222246416)) (node (lf 1369155862660448272) (lf 1728595) (lf 136905641238713) (lf 105565330604086)))) (node (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 92484965266054652776169490) (lf 14832836821) (lf 8658034801)) (node (lf 10035389090457605750792) (lf 1531963) (lf 1008927826794610844) (lf 3211577)) (node (lf 1269787) (lf 113263121064070) (lf 108807751456828358694338600) (lf 3359083)) (node (lf 3825541159) (lf 999913480378728646) (lf 1666395090623021106) (lf 10201374744))) (node (node (node (lf 110511187435657) (lf 13825253454) (lf 110511187435657) (lf 110511187435657)) (lf 7852204085) (lf 8120901717) (lf 3482023)) (node (lf 5570224147) (lf 35738222026805) (lf 123709890961617) (lf 3260741)) (node (lf 10478164998020038606868) (lf 15638143177) (lf 1630362445917274154) (lf 3424627)) (node (lf 129205167055019) (lf 53331750395921) (lf 13724904574675183108148) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 135802102669479) (lf 136904298930377) (lf 3391773)) (node (lf 86321931657363) (lf 35738222010417) (lf 16242229475) (lf 3359063)) (node (lf 88521223381137) (lf 128656552321162) (lf 1941739) (lf 3359103)) (node (lf 97318524510351) (lf 132506252353743) (lf 70926621024345) (lf 12483674170))) (node (node (lf 5301739535) (lf 66524279136281) (lf 190221686226970) (lf 3211559)) (node (lf 3691175943) (lf 11953940565911115726914) (lf 135805190037671) (lf 3440993)) (node (lf 417827) (lf 15906480269) (lf 13577380161132188794928) (lf 123154966773776)) (node (lf 106114751783057) (lf 942163) (lf 1121531563521933496) (lf 12214640694)))) (node (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 133603213631667) (lf 14832803989) (lf 8657969217)) (node (lf 97317584773263) (lf 32439015923739) (lf 53332555800657) (lf 3522875)) (node (lf 3959644179) (lf 5436416071) (lf 136904835915977) (lf 3506539)) (node (lf 7046832169) (lf 999912930287337614) (lf 134706483716307) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 31339772796967) (lf 6510288921) (lf 3424519)) (node (lf 10403094675) (lf 1423171021246464028) (lf 1013431976714764496) (lf 3342663)) (node (lf 121506840682637) (lf 1663051) (lf 129758144512202) (lf 3178869)) (node (lf 1450155) (lf 62127843385361) (lf 16443662549) (lf 1425443))) (node (node (node (lf 13624369291) (lf 136354877866086) (lf 13624369291) (lf 13624369291)) (lf 828762948696850582) (lf 1117015867454554312) (lf 3408159)) (node (lf 1677910035) (lf 1441222253865271344) (lf 893029) (lf 3490135)) (node (lf 123705863938193) (lf 7315497035) (lf 16175177933) (lf 3473791)) (node (lf 792729753094504590) (lf 123709085556881) (lf 13872528070710125068344) (lf 15033811040))) (node (node (lf 96216999387275) (lf 66524816023593) (lf 6510321741) (lf 3244331)) (node (lf 100065692762246) (lf 14228750536) (lf 1044962122311188646) (lf 3162467)) (node (lf 56628540153895) (lf 44535523139599) (lf 132507057660081) (lf 131951059927056)) (node (lf 16174817457) (lf 14228807826) (lf 16443613405) (lf 133053121708086))))) (node (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (lf 32439284441139) (lf 6241853525) (lf 16376365244)) (node (lf 113811198697607) (lf 136902151184567) (lf 15101305045) (lf 3277107)) (node (lf 101715094462613) (lf 6912860231) (lf 62129454243913) (lf 3424615)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 1990771) (lf 11678187544))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 133053390676114) (lf 5570617367) (lf 3227907)) (node (lf 7674638256168252850312) (lf 102816351084699) (lf 1585337444088873040) (lf 3473729)) (node (lf 3959644179) (lf 14027399367) (lf 136355549880520) (lf 3285391)) (node (lf 1342130965958639626) (lf 53331750412361) (lf 1108019665060905138) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 131956428636256) (lf 2885902347) (lf 2885902347)) (lf 1396146674501828630) (lf 53332287332377) (lf 3457297)) (node (lf 14161207443) (lf 1548475) (lf 1859683) (lf 3440975)) (node (lf 8117414157133615890572) (lf 5302214667) (lf 1941613) (lf 3375481)) (node (lf 1450125) (lf 101553901350691461164236816) (lf 16712130743) (lf 15033172003))) (node (node (node (lf 10537279629) (lf 136355548954736) (lf 10537279629) (lf 10537279629)) (lf 1107986125593821334) (lf 6241804363) (lf 3178789)) (node (lf 3691192343) (lf 106115489988768) (lf 1612345848116297798) (lf 3473755)) (node (lf 123708011454609) (lf 14027432139) (lf 62129722695729) (lf 85771570872336)) (node (lf 35737416572945) (lf 132506252353681) (lf 136905775554745) (lf 16241770610)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 14564368595) (lf 3129472)) (node (lf 44531361882121) (lf 136352328261814) (lf 15101304989) (lf 3424567)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3228009)) (node (lf 126455515504774) (lf 113813078204559) (lf 1666395641519816786) (lf 10201096216))) (node (node (node (lf 13745036271623) (lf 16241279043) (lf 13745036271623) (lf 13745036271623)) (lf 7852171315) (lf 188021991850006) (lf 3326211)) (node (lf 3422724115) (lf 103366643761306) (lf 123710025179345) (lf 3178821)) (node (lf 85772310036618) (lf 14564335817) (lf 58830516477995) (lf 3482023)) (node (lf 12550758539) (lf 53331750412305) (lf 2007157) (lf 123155772080156))) (node (node (node (lf 9597722763) (lf 15704342629) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 136904298930389) (lf 3424537)) (node (lf 7748434236364146507923) (lf 12953559197) (lf 106994141370980030466244642) (lf 3178833)) (node (lf 19193348110) (lf 129206509478091) (lf 16175177963) (lf 3187075)) (node (lf 1941645) (lf 123709085573321) (lf 1117028513516142774) (lf 16241279011))) (node (node (lf 1140973579) (lf 35737953558569) (lf 190221686292554) (lf 3309861)) (node (lf 3691175943) (lf 680003) (lf 128108608643239) (lf 3244381)) (node (lf 1008911880453030032) (lf 14832771277) (lf 62129454063665) (lf 102264245534736)) (node (lf 12953460911) (lf 696403) (lf 136905641107641) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 113262583201856) (lf 4764917767) (lf 4764917767)) (lf 92487031301390908245950482) (lf 16443449557) (lf 8658034785)) (node (lf 88520417992845) (lf 33539064487979) (lf 15101321423) (lf 3359035)) (node (lf 3959660571) (lf 126457260597382) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 7046766631) (lf 936862535504150670) (lf 135806129692899) (lf 126454038577176))) (node (node (node (lf 83572548509830) (lf 126457662455886) (lf 83572548509830) (lf 83572548509830)) (lf 4094074901) (lf 5973385241) (lf 3514795)) (node (lf 3422773267) (lf 35738222026781) (lf 123709890961569) (lf 3293509)) (node (lf 10478164998020038606860) (lf 14564270217) (lf 1630361895557480490) (lf 3473779)) (node (lf 129204361715851) (lf 62127843418129) (lf 13724918087123332661300) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 100617327796375) (lf 123709622395033) (lf 3490077)) (node (lf 116558702747794) (lf 1441187618913452080) (lf 16242262243) (lf 3408215)) (node (lf 106113677893785) (lf 1679437) (lf 15906726093) (lf 3383707)) (node (lf 96218744414351) (lf 123709085573265) (lf 66527500640313) (lf 12886327360))) (node (node (lf 5301723147) (lf 35737953542169) (lf 190221015138330) (lf 3309863)) (node (lf 100615582834835) (lf 1679561) (lf 135805189808295) (lf 3490145)) (node (lf 811043) (lf 8707854109071898132620) (lf 13577380161131920359472) (lf 9664503824)) (node (lf 132504104607919) (lf 679955) (lf 1121531563521802424) (lf 126456051843126)))) (node (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 133602945163411) (lf 16443416725) (lf 8657838145)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 12987084341976316444752) (lf 3277117)) (node (lf 221203) (lf 5973286983) (lf 136905372803273) (lf 3178861)) (node (lf 7046897705) (lf 1712209) (lf 134706483716275) (lf 136349643374616))) (node (node (node (lf 2885787659) (lf 136353267253326) (lf 2885787659) (lf 2885787659)) (lf 31339772796951) (lf 8120901705) (lf 3326217)) (node (lf 12013707411) (lf 12953559227) (lf 1013431976714764448) (lf 3162443)) (node (lf 8117288054694580748428) (lf 5302231115) (lf 129758144512170) (lf 3277173)) (node (lf 1548459) (lf 62128917192721) (lf 16712114389) (lf 12214255651))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 1107986675685277862) (lf 1008925627771322520) (lf 3440927)) (node (lf 1677910023) (lf 106115557171361) (lf 958565) (lf 3539287)) (node (lf 123708011454621) (lf 6241787981) (lf 1941709) (lf 3506559)) (node (lf 96768768688270) (lf 132505178579089) (lf 13872496542763149099064) (lf 1425509))) (node (node (lf 113809185431691) (lf 66524816023577) (lf 6510321693) (lf 3309867)) (node (lf 1253401) (lf 1630279) (lf 1108013067185733798) (lf 3309923)) (node (lf 56628540137479) (lf 44535523106831) (lf 132506990739664) (lf 133050571571216)) (node (lf 16174686353) (lf 1744981) (lf 16443613373) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae3b581eb0fad 0x139a436c3ad0705 0x13a2437c2eb05e2 0xbf2438c17102ee) (w 0xc9c1cc4873865e 0x21ac2bb4875873a 0x21e63ab870290ef 0x1a8c32dc7570cb5)) (q (w 0x212a43ec14d10f7 0x1a8a43fc8430a0a 0x21ec16d48818eae 0x2216092814c9107) (w 0x18e435548879026 0x222608a82ac8d57 0x1a94445c74b0e91 0x1d243a5872a911b))) (q (q (w 0x223e09288068e57 0x1bd2448c4d109f1 0x22563a488938e96 0x1bca44bc5050bb1) (w 0x1d5430748998cb6 0x1d5c3a3463b8c76 0x22763ab87549137 0x2286307889f8de6)) (q (w 0x21e43a348a3894e 0x2296282889709ce 0x1de234bc7570d2d 0x19ba453c859077e) (w 0x22a60bc86b70de2 0x18d438448ab85ea 0x1d1a457c4ed115b 0x225c307889d913a)))) (q (q (q (w 0x1a2e44d868a9163 0x21ca459c26904c1 0x22de1cd88b586ce 0x1d5445cc7570e51) (w 0xd5245dc60f0aee 0xf4c17e48bd85ee 0x18e433243cd879a 0x22fe3a2872087a7)) (q (w 0x23060bc854b0cd6 0xbd42a588bf0d65 0x192637c8648917f 0x14f2461c1b503c5) (w 0x45415748c58b3a 0x232610e82aa918f 0x183a465c47f0f6d 0x18e43b048cd8ebe))) (q (q (w 0x199633288cf8c1e 0x1eda468c0f31109 0x36413048d3856e 0x13b40bd826691ab) (w 0x2366092814e91af 0x21da45bc8b70739 0x10ec45148db8a0a 0x175e2eb857691bb)) (q (w 0x1bcc39482dd094e 0x88400448df8d46 0x238e1eb839a91c3 0x85c333874f0d09) (w 0x9cc122468582f2 0xcac279852491cb 0x77c02c854091cf 0x2226159888891d3))))) (q (q (q (q (w 0x23ae0df81c30c09 0x15fa476c6970d45 0x14642c048ef8a9e 0x23ce3a286b291e3) (w 0x200247ac5b90b4d 0x130a47bc2cf0592 0xb2415648f987aa 0x23f637c86f691f7)) (q (w 0x1d7447fc72f0d91 0x130a480c60f070e 0x1be4365490387c2 0x18ce319868e8d97) (w 0x1bcc347c7570dc1 0x241e31b869a920b 0x1ba234cc7530d31 0x187c4034907920e))) (q (q (w 0xf3c17e49099002 0x12fc261848b090e 0x24363ad860e9217 0xbf424583c90981) (w 0x125c485845708a2 0x233e4678692921f 0x122c488c48705f9 0x18240e482e69227)) (q (w 0x76a48bc2cd122b 0xf2417e4919830e 0x247644685dc9237 0x14c248fc205053d) (w 0x1a42490c4d909ba 0x198c12489238c6e 0x249e3a586d8924b 0x24ae21689298cbe)))) (q (q (q (w 0x197a496c7570da9 0xdc4301492f8c66 0x24ce17e89318b82 0x248e33189230495) (w 0xb9a49ac9270d8d 0x24e6166893783de 0x1ffa49dc18704cd 0x1bca49ec7f30876)) (q (w 0x18dc331493f925a 0x198e44086d48c6f 0x1fcc40c82731095 0x250e48787f09283) (w 0x1a1a4a2c92b0295 0x18ae33682190c56 0xb9a4a3c6af05e9 0x18c43384949859a))) (q (q (w 0x8cc454463182f2 0x172c309423385ea 0x22a602a81e28ce3 0xaac064824d0012) (w 0x17da4a5c1a9055e 0x16c155494d8b72 0x7dc171494f855a 0xa7c34c868c92a3)) (q (w 0x16e42d249538496 0x255e268853e92ab 0x1b8a4acc4970c25 0x257636b895b8ea6) (w 0x244c17e83db0979 0x17dc2fc85bf0a3e 0x170c2dc85f292bf 0x185430e882492c3)))))) (q (q (q (q (q (w 0x259647f866092c7 0x186c4254967870e 0x185c41249698c2a 0x1864425496b9032) (w 0x1b6a4b5c96b0c3e 0x7f4173496d915a 0x714174496f859a 0x259c0a8497185ca)) (q (w 0x24ac0a849738fb6 0x25de3a586c692eb 0x78a4bcc18709fd 0xfd442d497b830e) (w 0xb6c440875492fb 0xadc3d9497f8c1e 0xadc40849819016 0x6cc0f149838f72))) (q (q (w 0x261e1fa8822930b 0xaba4c4c50509d5 0x2112454c1b31152 0x4643d7498b8992) (w 0x263e0d981de931b 0x264624982d10289 0x160c2c083310a49 0x265608b87b29327)) (q (w 0x5423afc6f90ebd 0x185c43349978cca 0x9824b4c969108e 0x16124ccc0f70436) (w 0x1cb24cdc32f066a 0x10ec3f4499d8c6a 0x6fc0e68540933f 0x1c563ab87149343)))) (q (q (q (w 0xd524d1c74b0e69 0x26961cd839d06ce 0x269e39987530d19 0xa7a4d4c39f0735) (w 0x188a4d5c2d911da 0x433389ad8e9e 0x16c42ee49af82f2 0x26ce3a987329363)) (q (w 0x1c1639987530e09 0x201cc3370071 0xc5a311c6250c46 0x18961ce8399064e) (w 0x78c399c1bd03c1 0x9c4139879e936b 0x23b647682a0936f 0x26e63e982730fad))) (q (q (w 0x1a724ddc3d105f9 0x1742a246398c72 0x1642a2469d80b6 0x153c29f49bd80ae) (w 0x15dc45c86c2937f 0x18d631a86a69173 0x782353c5af0c05 0x6d40ef49c18056)) (q (w 0x18d631a872c9387 0x16bc4e2c2b30c0d 0x27262a78602938f 0x272e3f985c71095) (w 0x13524e6c20f0b29 0x13524e7c5c50b86 0x163a4e8c5cb0b9a 0x105c2e049d38ba6))))) (q (q (q (q (w 0x275e397871a93ab 0x27660e181c903bd 0x276e0df81c503bd 0x1c5a4eec20f053d) (w 0x151c30447178ea6 0x1c624f0c2b313bf 0x163c29887350e96 0x278e28d857e8e6b)) (q (w 0x1afa4f2c41b0c11 0xf5425e46bf8e9e 0x27a628185e093cf 0x181a4f5c2c30c0d) (w 0x1f924f6c2c30b7e 0x9d441249ef90d6 0x27ce3a5870693e3 0x1b0a4fac41505f9))) (q (q (w 0x15fa44dc5dd1136 0x115417e49f78a4a 0x27ee2a0881e93f3 0x17724fec41105f9) (w 0x132440f49ff8886 0x17ca501c81d1403 0x275c29a4a058a46 0x28261e7891a940f)) (q (w 0x99a505c3d50729 0x26b43574a0d831e 0x26ba357c2f50002 0xb924d6c207041a) (w 0xf8417e4a0f8522 0x284e26385a49423 0x2856261836f097d 0x12fa50bc21d0561)))) (q (q (q (w 0x180a50cc4c1065e 0xefc2534a1b882e 0x1cc637c8730943b 0x287e10e85cb04cd) (w 0x2532510c41b0b45 0x18ac0bc494d8b86 0x53444c84a28c57 0x2896071814c9447)) (q (w 0x1972513c21d0b59 0x22742ee4a298ea6 0x22842514a2b8c1e 0x28be4ad8758945b) (w 0x1aba518c60f08de 0x13fa519c33f068e 0x54251ac331064e 0x180a51bc247125e))) (q (q (w 0x247416c4a39839a 0xa742ca491d8c32 0x16bc2ec429d8a6e 0x125c5054a3b8a06) (w 0x28f628c85849417 0x28fe216893f094d 0x1b8a520c15705c9 0x11d444286e39452)) (q (w 0xdf423a4a29824a 0xbd447986d286fb 0xfbc35748f38786 0x1d743074a4387ee) (w 0x1c24523c72f148b 0x115c22882fc8e13 0x292e28185849493 0x9fc16e85e103ca))))))) (q (q (q (q (q (q (w 0x27e622789f8949b 0x11d2508c3db1421 0x29461a28a4f8232 0x11bc38d872f0dcd) (w 0x6ac004471b8a6e 0x295644c84a694a7 0xea52bc1170299 0x296605480a5003a)) (q (w 0x296e02e80550731 0x241623989050945 0x1ba42c786f90e71 0x18bc35086c094bb) (w 0x14f252fc001069a 0x1bda530c34f0aa6 0x155429f47318e62 0x233e467824694c7))) (q (q (w 0xe24532ca470d91 0x29a615687d494cf 0x91a535c6650299 0x265a497c14d125e) (w 0x8043eb4a6d80ea 0x29c62a787e494df 0x224c2514a738c2a 0x24a40a846d98db2)) (q (w 0x29540a648938856 0x29de1d6857094eb 0x3cc495c92b0299 0x29ee1d384a694f3) (w 0x29f637f84cf09cd 0x168a3acc7590c1d 0x1b44cb4a7f8b7a 0x183c3af86dc9503)))) (q (q (q (w 0xc1c541c42d0ebf 0x2a1e3328884950b 0x11fc544c2c90f45 0x43a546c6071517) (w 0x2a32547c78701b2 0x1ae417a4a8d88f2 0x29061678a408d73 0x139a548c0f31505)) (q (w 0x1f942828a938e12 0x2a5e0b2890e952b 0x17ca54cc5c30c25 0x291c3964a9b8af2) (w 0x1b72523c5710e5b 0x1e40a946dd8df2 0x58c2614a9d81e2 0x2a861838a90953f))) (q (q (w 0x1dac03a80f312e5 0x12fc25e8163073e 0x18e43b049738fb6 0x2a9630782a31547) (w 0x141444b872b0ae1 0x28b2395c7e10fca 0x1ab43494aa788f2 0x39c13a88ce8d27)) (q (w 0x2aae08c87a29553 0xe52556c9730f0d 0x127a557c399004a 0xa242fb4ab19142) (w 0x1f941d6872a9567 0xe6c17f8a908e57 0x2ade0b282e4956b 0x2ab621884431559))))) (q (q (q (q (w 0x281430d89f90fb9 0x2abc18b4ab98fca 0xa41324abb872a 0x9c0c74abd8056) (w 0x53255fc25f04c2 0xdc425e4ac181e6 0x58c3c34ac386e6 0x15cc2f0886b04fe)) (q (w 0x2b163eb87290e8e 0x16d435b86f10e81 0x14142734ac785ea 0x2b2e0b1876a9593) (w 0x181a566c9270855 0x1acc17a4a399472 0x2b3e07982468d67 0x13e427d802b0629))) (q (q (w 0x2b4e29384f895a3 0x17ca56ac52715a1 0x5943c34ad78a32 0x2b663e989b904ea) (w 0x180a56dc0f30855 0xa241324add8b72 0x1f744898adc95bf 0xd3c55d4ae18c36)) (q (w 0x2b9617e8a0915c7 0x18b428386f114f9 0xfdc00780011486 0xe1c214842d068e) (w 0x1c2c36186d510da 0x1bdc37986f90eae 0x29f61d68307093e 0x139a573c15d0ed5)))) (q (q (q (w 0x38c3c34ae9898e 0x11d2576c42d15d7 0x2b9c2624aef824a 0x127a573c39f0762) (w 0x268249fc42d127e 0x16e456e860506d2 0xbd2578c2fd0aaa 0x22742f04af38d6e)) (q (w 0x131c2d1489d8c1e 0x225c27385af15eb 0x1d5c3a587470e0e 0x141430a87550eb6) (w 0x1cac38f854a8eb7 0x168c37e85af0e9e 0x1ef43ec84c7099e 0x185429485870fbe))) (q (q (w 0x11e4301454b8fca 0x1d5c379849f0e57 0x139c45287030b5e 0xeb43f085050c2a) (w 0xc1c2a587038fca 0x26e416c454b8fb6 0x225c2d788ea914b 0x18543aa87570e8e)) (q (w 0x18541a7860f0a82 0xd5c3f0899f0a96 0x183a2a5c7e90fca 0x2a4a3adc6150eb6) (w 0x1adc37886ff099e 0x1d6c21f843505ea 0x1f7424b87db060e 0x1f7c3de87d90a96)))))) (q (q (q (q (q (w 0x18541ab85290b0e 0x1f843f287e90a0a 0x155417e8af10c26 0x13b40cb85168a97) (w 0xf6c4fb419789ce 0x1d6e25882e48d6f 0x49408c8a890fa9 0xfdc1f78a329513)) (q (w 0xe0c214850b002a 0x1b0c36a84e709da 0x1bcc37c87570e16 0x185c24f893f0dee) (w 0x23544dc46c3860e 0x1f5c48e8a3f04d2 0xb3c2d7859f0566 0x11fc3d186030c12))) (q (q (w 0x185c4cf83070d86 0x1f6c29e87dd098e 0xf2c1b38a1106de 0x2bc43f489f7073e) (w 0x15543ef87bd0fb2 0x152e2a582fd0fc2 0x1b243978661029d 0x1bde03a83870dab)) (q (w 0x1ba248ec2db0fad 0x2a8c30746e98df2 0xb6444086e0927f 0xcf43eb811b08ea) (w 0xb1c4d082cd0faa 0xacc2fb87a304d2 0x181423c84150922 0x152c2dd855515ba)))) (q (q (q (w 0x187c16687d68dc3 0x2b7430284870fba 0x152c2aa86e10b76 0x220645887e48dc3) (w 0x1f8251fca950fc1 0x1ca446d48819102 0x1d543c3875702ca 0x1f84440860f0886)) (q (w 0xe7c4f383d70fca 0x1d5e45287d68eab 0x14fc29e805f06a5 0x236e49f829e914b) (w 0x24fe3f08ac90fc9 0x180a383c9770e0d 0x2a4e2de8977890e 0xe1a54ac6170fba))) (q (q (w 0xe7c3b586c900ea 0x1d744fb83e70e5e 0x1fa454a860f147e 0x168c26387028d93) (w 0x1b0a381c7e1060e 0x1f7c3de87d90e56 0x1d7607987d28d87 0x27dc1f481ff1325)) (q (w 0x1b243ee899f0e06 0x1f8417d87db060e 0x1b262d184c70fd2 0x267c54a8aa70c05) (w 0x184c36484970fba 0x15542a586e10fd2 0x1b861838a3e8d93 0x1b22381c0751201))))) (q (q (q (q (w 0x12922a5c54b0b7a 0xb8a364c60f113e 0x131c51f489f8566 0x1c0e18387029203) (w 0x28be3078a2f08e5 0x28fe26084150985 0x15544bb4aa38c22 0x2a2423c8a22954f)) (q (w 0x1f4c07986050c06 0x2a9c3ee899f0b96 0x2a9e2aa854b0b86 0x14f2578c5030b01) (w 0xc1c55683691202 0x1f82480c7e10fb6 0x244c3014aa19542 0x1f4c4808aa095ef))) (q (q (w 0x28444fb4af98fb6 0x15545728af915f7 0x170c3f485cb0c22 0x2be655382fd0a96) (w 0xd3c55d836f0c05 0x1f643958a7d0fb6 0xd5c29487df0f7a 0x1b0a53ec7e10fca)) (q (w 0xd9c3ed853d098e 0x29f44fb839f0796 0xbf457c87dd133e 0x1f842aa8587154e) (w 0x152c2e187e90c22 0x2a9e183838294fb 0x1d2c36387550fb6 0xe7c56c85db0e92)))) (q (q (q (w 0x105c20d84bd097e 0x1f843f285050b5e 0x2b9448088b08eab 0x1f843f2875505fa) (w 0x1fa42e587d30c22 0x14f419e85af0b86 0x152c2aa8a7d0b2e 0x2ab444d83828eab)) (q (w 0x1f6c25f830715b2 0x28441ea84170836 0x1f843aa89f7073e 0x1fa42e587d30c22) (w 0x14f419e85af0b86 0x152c2aa8a7d0b2e 0x226e183886c8eab 0xd3c480c5bd05f9))) (q (q (w 0x1d2c363889b0fb6 0xcf42d788970e92 0x27dc1b389008e93 0x1f744cf87490fca) (w 0x29f42cb853d0eaa 0x170c3f487e10aaa 0x2bec3ee47498a96 0x185430b8a950fca)) (q (w 0x152c2e187e90e92 0x125c4f3454b8aaa 0x267c28185d88e93 0x184a3aac7e915a2) (w 0xe7c25349018b92 0x13442e48a7e93cf 0x6fc3044a7d8a96 0xbf41b48957152b)))))))) (q (q (q (q (q (q (q (w 0x1554268853d14fa 0x14642bf454b8a96 0x2ab62dc87e894fb 0x53a572c17b09d1) (w 0x2bee08c8af980ea 0x2bf6130802704bd 0x1fa257fc2a10fa9 0x1daa570cae10c2a)) (q (w 0x2fc06b4b0180ea 0x25e62e689789607 0x289a4f7c2d313dd 0x171456b4a278b96) (w 0x69e0b981a695af 0x144a44bc615112d 0x137c2da451389b6 0x2c1630f84a68b6b))) (q (q (w 0x14521a6c2ed0699 0x136c28b451589b6 0x16de26f85b68a2f 0x85a10cc1750431) (w 0x5d410a421782ea 0x6060b88180842b 0x6922a6c4dd0a99 0x5c40c141a582e6)) (q (w 0xc3e175830e8307 0x132a266c1770999 0x5dc26744cb82ee 0x1a60348990899f) (w 0x2872485c4971215 0x5d434249918c36 0x28761768a5e8d0b 0x290a519c2ed1465)))) (q (q (q (w 0x186446f4a4385de 0x18b6316800091bf 0x2317c62f0001 0x18a400046278c4e) (w 0x6e31e801a8003 0x5e2026c6410099 0x19a40bc46298cce 0x190633581788c7b)) (q (w 0x5e2333c66d02f1 0x1ac417a41798cde 0xbd635a82f48cd3 0x1882307c7610c1d) (w 0x1d4c32a46218ec6 0x193e3a5864e8cab 0x191a00dc74b0035 0x1cbc02646478e5e))) (q (q (w 0x194637c8650809b 0x194a32bc6f90cad 0x1ab432c46538d5a 0x19ae3a786fc8cb3) (w 0x190a336c74f0d75 0x1d3c33946438e9e 0x19ce3a7867a8cdf 0x19a231ec7510c79)) (q (w 0x1d1438746698ea2 0x189e3a286268cf7 0x1aca320c7450c81 0x1c9c00046ad8e8a) (w 0x199e39386668003 0x18b217ac72705e9 0x1bc4579462d8de2 0x18fe350863e8d63))))) (q (q (q (q (w 0x1a0233cc6a10cf1 0x1a8431746818d42 0x133617884cc8c5f 0x133a265c2f10995) (w 0x136426644cf85e2 0x132e26c84ca899b 0x139a267c4d9099d 0x104c57b46a192da)) (q (w 0x1ace2a5855505fa 0x17cc3f486b7127d 0x10a427384310a06 0x131c486892713e6) (w 0x1acc1f685550b4a 0x1ac235ac7e10a96 0x1f4a35bc43f086a 0xbfc1ca426384c6))) (q (q (w 0x10bc0a483888d77 0x249c47f86f188ee 0x1d644868a4512b6 0x167429e833d0df3) (w 0x3341f685550d6a 0x152c35982fb07fa 0x184c24b87db060e 0x6f429f46b58fc2)) (q (w 0x1b6c45684e7098e 0x99c3e980f3085e 0x160c2bf8503031e 0x1ad457087e507b6) (w 0x1406380cd060e 0x184c24b83fd0fb6 0x1f842a583ed0aaa 0x2bda0c7c6b305f6)))) (q (q (q (w 0x152c2aa818f0b32 0x2a522ccc901031f 0x166424b835306d2 0x13444ab853d00be) (w 0x2a9a0c7c555031e 0x151c57b4599868a 0x1b12359c5050ae2 0x1a6414f46b592b6)) (q (w 0x1c3e2cc87da8dfb 0x88a393c39f07aa 0xb542ed472f849e 0x1d2e0928a248e8b) (w 0xb62359c6b30fc9 0xf24387474f856e 0x256c3ac470f873e 0x1d4e1a28a308ea3))) (q (q (w 0x16923b0c3730b05 0xb723b1c3fd019a 0x15644fb493f84fe 0x142c28688aa92db) (w 0x140638a0c9463 0xab402d812e941b 0xac40df82ac94bf 0x1a8a579c0cb154f)) (q (w 0x1b8c0a74b078c76 0x1a22585c0751613 0x2b843f24b0d8c5a 0x1aca587c37107b6) (w 0x63c3f1839f0e4e 0x2aa2359c5c30fd2 0x16ac3c38b11840a 0x1acc25e840f08a2)))))) (q (q (q (q (q (w 0x291439488ff0b7a 0x1f8426989110c76 0x170c3f485cb0fa6 0x1ace0c7861305fa) (w 0x11dc10283ed0b55 0x18e44ad8345053e 0xf5436686c50fb6 0x1bf432e47278e4e)) (q (w 0x1e1c2d58a25040a 0x2a8c25e8165081e 0x1f543d1811b0e4e 0x181c15982c3059e) (w 0x1f5c3f289130b7a 0x1f8c35986190c2a 0x1fa40c784d30fc2 0x1ace17e86130b86))) (q (q (w 0x1e8c37ec1191581 0x130425e846302b2 0x29141e988ff0e1e 0x1f4c3f089130c1e) (w 0x1acc17d85c30b96 0x1c3e0c787e30c26 0x1c9e30a896d0fc9 0x184c2e187e9161e)) (q (w 0x2882359c70f0d66 0x104c2d6470f8822 0xfb453f44138b4a 0x244618383450df2) (w 0x5ec3f48adf0f0d 0x17643e980d901c6 0xc94548842d09d6 0x1dc03c8a430646)))) (q (q (q (w 0x168c2cc83890b5e 0x1d1c47f88ad0dba 0x18ec52288cd07da 0x244417e83570df2) (w 0x184426987bd0fbe 0x125c3ed8307068a 0x63c3f186b30fc2 0x11dc483829e9223)) (q (w 0xacc1618a890faa 0x241e30c87d70c0e 0x1fa455c855b12ed 0x16f42d183ed120e) (w 0xbf43878413040a 0x1f6c1a2861109a6 0x63c3f186b3092e 0x174439349079222))) (q (q (w 0x288636a83888e4f 0x1dac3d180750232 0x2ab253fc16702be 0x184426985a30e4e) (w 0x241c58786b3031e 0x257423b47279222 0x1f540798125085e 0x3345068af30fa6)) (q (w 0xbec39383ed07fa 0x1f6c1a28307120e 0x1f843598611092e 0xd52359c18f0fc6) (w 0x1c9e1cd839500b2 0x692483c9010d65 0x251c33f8623024e 0xc2418083650d62))))) (q (q (q (q (w 0x14dc23784770086 0x1ba41c283830a62 0x291446688ff13ae 0xd143de87d90fbe) (w 0x28360e686069223 0x21ac2ba4aa392ee 0x18ba556c39f07ae 0x2ae60a880f101d6)) (q (w 0x1aba56fc5bb15ad 0xb9a589c3090602 0x2c041c24b158596 0x2c5e1cf83e71603) (w 0x2bd258cc4431499 0x2bd623b853107da 0x151c3ac895b0e2e 0x16f430389771512))) (q (q (w 0xbf435985c91226 0x241c24b87db068a 0x99258dc18f0fc6 0x574260418b8316) (w 0xb7258ec48d07ba 0x1a8c16d4b1f960e 0x2c8e0cc86849643 0x140c16e888d0bc1)) (q (w 0x2c962c1857f03ca 0x2c9e10283ed0b4d 0xe12594c17b09fd 0x2cae03a86d58daa) (w 0x9d45154b2d9512 0x1d41d886d4965f 0x1a3c38a8af49663 0xacc2ff82d90d46)))) (q (q (q (w 0x1b40a745ff8a8e 0xe7c1ee8b008e2b 0x100c11488aa95eb 0x11dc0cf850f053e) (w 0x28ac2ec87d508ea 0x16bc15982c31512 0x1f643ef8af70c12 0xd1424583570f7a)) (q (w 0x1d644ad86990fd2 0x1f6c58d863b0e8e 0x63c3f18907092e 0x14c42638ad49603) (w 0x10c45808ad58a8e 0x1c5c1a286b30b92 0x241c24b87db0eb2 0x2c063f2818f0fc6))) (q (q (w 0x1e8c599c1191449 0x2cd60b2815f0f0e 0x156457b8a3b0afd 0x2cd426284311602) (w 0x1d1c31b87e90916 0x23343658af50c76 0x1f6c0c787e3068a 0x28ee58d8907092e)) (q (w 0x9e428784031155 0x176423a847704fa 0x18242d78a891456 0x1ef43ec87df15ee) (w 0x1fa41a2848b06ae 0x18ec3a3875912b6 0x241c24b87db1636 0x28ec3eb818f0fc6))))))) (q (q (q (q (q (q (w 0x17242188ad515ef 0x1d6438b83450d66 0x241c3f184970fb6 0x53256ac7e5031e) (w 0x2bdc54484770846 0x18dc3ac895b0c12 0xd14466848b0fca 0x125c3ed818f0fc6)) (q (w 0x2b1257bcb1b120e 0x2b4437f85030d6e 0x151c29884c7099a 0x1f9456a84c515ee) (w 0x13842c387d90fbe 0x122c1ab86b30b92 0x1d6438b863b0fd2 0xd1446686cb15ea))) (q (q (w 0x125c3ed818f0fc6 0x28ee51d8b1b120e 0x1824562c1c50b05 0x28ec57bc55915ab) (w 0x122c46686cb15ea 0x1f8c24b87db068a 0x28ee0c78b1b120e 0xa7c29882051425)) (q (w 0x289432e86990e2e 0x284e15982c30faa 0x1a8c16d81e514b1 0x2894598865b0ed6) (w 0x11643c38a130fae 0xd1435985c9098a 0x63c3f184970fb6 0xacc1b883750a8e)))) (q (q (q (w 0x241c2dc86071512 0x28ec56e85590fca 0x1f5a52ccb1b0916 0x17dc13482df0bfe) (w 0x181c5448a590962 0xd1451d85b915ba 0x122c48384970fb6 0x1acc2e4818f0fc6)) (q (w 0x81445945ff9636 0x25d607189749167 0x28ee32f84431599 0x227a52cc2c30c11) (w 0x1994512489f84d2 0x2b7e2278ade959b 0x2a8e2de84871545 0xb343044af585fa))) (q (q (w 0x1f5c3f285591603 0x17fc57a86190c2a 0x5942624b1b9226 0x2a24509878708b2) (w 0x151c3eb85b90c0e 0x1acc2e48ae10c3a 0x244c2ff8af5161e 0x241c24b87db068a)) (q (w 0x2c6c3f4818f0fc6 0x14642ac857e831f 0x1fa40c787e5120f 0x2bd458786b31636) (w 0xc2c1c3418f8bfe 0xfec519407380e6 0x17fe35a846e8617 0x10aa35ac2ff0705))))) (q (q (q (q (w 0x4645174a1392ba 0xfd43d1847915c3 0x63c3f382fd0912 0x2c6e1fa8ae0961f) (w 0x1c2a59bc5c50c25 0xc1c273846f0dd2 0x2c1c16c4b39868a 0x2cee3718472960f)) (q (w 0x5943c38119144a 0xc18b839a967b 0x2d061aa8b3f80b2 0x198c16e4b439576) (w 0x110c13f80e30856 0x56443587d70f0e 0x2b32331c15d02be 0x58c3c38b458232))) (q (q (w 0xfd45174b4787d6 0x1e8c20f81409693 0x45454481190c0e 0x28cc21f84288283) (w 0x53c07580f10702 0x233436e863714d6 0x2d2e3ac895b08ee 0xffc3de87df0282)) (q (w 0x52a5a7c3f5169b 0x4645a54b519252 0x2d3c3318b538f46 0x1f7c30984970fb6) (w 0x2c3c17e83ff0f7a 0x1f9c1fa87e50fd2 0x2b4c3f04b4f831e 0x2cd40718a3a96ab)))) (q (q (q (w 0x28ee0b2878707ea 0x1ca416d89e11559 0xf5c435863b0d46 0x198c3d18b4713c3) (w 0x28ec3eb8b0f07ea 0x12fc0c787e70fca 0x2c3c5a78611097a 0x8c00446638fd2)) (q (w 0x235610288d4955b 0x2d1e1c2804108ed 0x23345a7c6dd0855 0x2d662188b5781c6) (w 0xfd42288b5b8f0e 0x198c0c787e705fa 0x2d76071842a8cc7 0xbf25afc2b3160d))) (q (q (w 0x2d363ed83f5169a 0x2d325b0c6b10e21 0x224a5a6cb0f0e92 0x1c4a5b1c44301c6) (w 0x2d343f44b658c5e 0x2d36331818f0fce 0x2d625b3c9b30b1d 0x1e1c0c787e707ea)) (q (w 0x2d3617e8b4d08a2 0x2d4a5acc54f1149 0x110c3c38b5382b2 0x2d4a5b4c7bd0fbe) (w 0x17725a9c7bd0fbe 0x1aac3a382d9138e 0x184a5b5c6df125a 0x2dac5ae4b6d8b9a)))))) (q (q (q (q (q (w 0x2d4c3c38b6f84fe 0xfd451d87d716d2 0x5425a9c7490fb6 0xffc5a94b6980ea) (w 0x63c3f38b0f05fa 0x14c44eb86da96a7 0xd1418384c90852 0x2dbc3eb4b7187ea)) (q (w 0x11443c383f51476 0x198c5a68b530862 0x1f9c3f48b0f05fa 0x1d44a24663831e) (w 0xc1c5aa4945860e 0x199457c4b4d85fe 0x198447f8b1696a7 0x1d45b14b1795f2))) (q (q (w 0x2c5c3b54b558f0e 0x45c57c4b1787ce 0x2dce2638b4c96df 0x140c523c547148d) (w 0x27242f986030fca 0x1844262839f0b7e 0x198c2278b0f097e 0x50423b4b7585fa)) (q (w 0x1f8c1a288cd0dd2 0x125c3ed83f516ea 0x2c3c0c787e7097e 0x2dd617e8663089e) (w 0x2dde2df85550c05 0x2dda5bcc0e3132d 0x2dde17e8663161e 0x5743f283a310ed)))) (q (q (q (w 0x1e8c2818519128e 0x47c08c8ad10c46 0x2cd423b87e10246 0x1ba418483070602) (w 0x233437c872907a6 0xd141fa863b0c1e 0x1f7c5bb87e309ae 0xbf41ff87bd0fb2)) (q (w 0x63c3f38b750cc6 0x39c21748778fb6 0xfd44868787124e 0x1f843e9830712e6) (w 0x21dc30885c50b8e 0x198c2278b0f0fb6 0x21de0c787e705fa 0x25ce31786bd061d))) (q (q (w 0x1f5a5bbc5bf1471 0x183c1e98b3513c2 0x125c3a484bd0fca 0x198c2278b0f10ee) (w 0x15da331cb7505fa 0x139a31ac2dd0c6a 0x2dcc1c34877860e 0x23344d186cb0b1e)) (q (w 0x1dac03a86a7121a 0xe7c1ee837107b6 0x198c1fa8913098a 0x27860c787e70fb6) (w 0x1e1a587cafb0ed5 0x5643eb886b127e 0xbec499493f82be 0x2dce0c789338cc6))))) (q (q (q (q (w 0x5740ac8b550ed5 0x256c240847296ab 0x1e8c08c87591696 0x1f7c1fa8b4b96aa) (w 0x1fa43ed8b558f7a 0x27864f0818f0fce 0x12f249fc15d127d 0x2784308848b16e6)) (q (w 0x81415649e18cc6 0x268c3724b73822a 0x297652e846e96eb 0x17645bdc5030afd) (w 0x2df623786e51116 0x24344938b4d0851 0x63c2a9855909ae 0x17043014b4d8cc6))) (q (q (w 0x1f9c1fa8b4c96ff 0x63c17d8b7f031e 0x13025a6c6630916 0x122c5a686111262) (w 0x1f6c33182fb031e 0x1caa498c9e10862 0xbf42de8479141a 0xeb43f38ab1169b)) (q (w 0x10c5214b818fca 0x14dc43683850612 0x1ef43ef83451222 0x1b2c3ac8717075a) (w 0x13443aa4911919a 0x1bfc26689110fc6 0x127c287847b0d62 0x233444588fd0bb2)))) (q (q (q (w 0x1fa43ec87df121a 0x13843ed83ad0fce 0xd5c3f287e91102 0xe125c1c7db1702) (w 0x27bc1a280a500da 0x15d43f187d703ca 0xdd42a98371059e 0x1cac30387a30a8e)) (q (w 0x1ca424f847908fe 0x233431d86cb11fa 0x14f21bac7e5075a 0x16bc1ba49ef86d2) (w 0xdd63ed8b811706 0x1f5c2c081e505b5 0x18243d182b3059e 0x2e062ac847908fe))) (q (q (w 0x2e0424f839f0afd 0x23f430786ab0ab2 0xc142144b81919a 0x19ac1f686b1099a) (w 0x9e431485a302f2 0xb3c29887d7098e 0x1cac30387a30a8e 0x1f7c23c847d08fe)) (q (w 0x2e0e3f387bd0fb2 0x1c3426984e10a25 0xe841f686690b46 0x2e0c24f846f064a) (w 0x2e0417e83ff0b7a 0x23f42ec8503033e 0x249c445895b0e2e 0x24343ac88cd1456))))))))) (q (q (q (q (q (q (q (q (w 0x1f643ef87e3068a 0x2e062b087e70fb6 0x18245c1c2d10f45 0x2df25c2c47908fe) (w 0x1b0a5bec33d06ce 0x16743f089f7073e 0x15543f484c709a2 0x2e145be46c38a96)) (q (w 0xfb436188a50a7a 0x1fa45c085550a96 0x2c4a5bec7e70fb6 0xfb414f8429024e) (w 0x131c20985a3040a 0x14d429882fd0346 0x151c2ac87d50566 0x10343958a8d0c0e))) (q (q (w 0x1f643ef847908fa 0x2c4e1a285af0f7a 0x1c845c0c54d0a61 0xe842d186ad098e) (w 0x127c1f683ef074e 0x1c5c47e8b1308de 0x233431c892712b6 0xd14307890d0eb2)) (q (w 0x16bc2b087d90fbe 0x27be4f788a49627 0x1f8c2aa86c31392 0x1f6c5be85af1626) (w 0xb4430446c38fce 0x27dc1b789c896fb 0xdd22cec4d10b3a 0x2a2c30443758d86)))) (q (q (q (w 0x2a843e94a8b88f2 0xdd4550c5cb0b92 0x26e21bac7db0fce 0xb3c134820504c2) (w 0x1a9c3048a2b0b26 0x249c21580d91346 0x2c43174b87921a 0x14d423b80471713)) (q (w 0x2d1c3174b8b868a 0x16540598b479466 0x2e1c2a38b8b0996 0x1ac435c87a30dfe) (w 0x11e423e847b08fe 0x127c18383010612 0x1b2c47e84290856 0x249c4d1895b0e2e))) (q (q (w 0xeb44868759119a 0x1ef43ec87df0fca 0x1ae25c3c3f50fb6 0xc04184847d1716) (w 0x1c5c214842b08de 0x24343ac892712b6 0xbf43f183ff068a 0x1f7c2a385590a9e)) (q (w 0x10aa5c6c7bd0fb2 0x249c134827f151e 0xb3c3eb890d1456 0x1a9c30487a3083e) (w 0x11e423f872b16fe 0x1fa41fa8b8d0b0e 0x127a547c7dd0fb6 0x23f4214846f06f6))))) (q (q (q (q (w 0x1d64466892712b6 0x2e1c5478b8f921a 0x1fa43ed87dd07ea 0x2ac61d68ab09723) (w 0x28ac2ec819f0a25 0x243444584c90b12 0x1ab438687211702 0xd143a983f30cd2)) (q (w 0x2d1a289c7590e2e 0x1ae42e687d301da 0xc1c18083090fc2 0xeb41fa84290856) (w 0x11f43de87d90fbe 0x256c486892708f6 0x3b646686cb0eb2 0x1f8c1a284c90a61))) (q (q (w 0x1f92386c5470a9e 0x1f6c3ee80ed151e 0x140c4dc85e081db 0x160c2bf85cd0402) (w 0x1dac3f1854f13ee 0xe9c1d083af0a26 0x222c47e849f073e 0x1f643ef890d119a)) (q (w 0x2a3e3f48ab10fca 0x2a3a5a3c3f5171d 0x1f741ba8b9101da 0x124c17e40ed8fb6) (w 0x1e8c30483758922 0x11ba547c1191512 0x13441f6853d067a 0x267c0764b918a96)))) (q (q (q (w 0x10c455840ed8fba 0x1c925c9c7e50fba 0x27343ea47258c62 0x1bfc54687d30996) (w 0x1ae420b85cd1716 0x2e1c18487e10d62 0x10ac282850f08ba 0x1f7c2b883f50852)) (q (w 0xeb421887bd0fb2 0x1b743ee847b08fa 0x24344d188cd0dd2 0x29144ce87590e2e) (w 0x27363ed87e50fd2 0x151c395841716fd 0x1cae23c8587139a 0x1f9c5a682fb08b9))) (q (q (w 0x11763ed8b930e56 0xebc3b581ff0b05 0x23f424f872b873e 0x105450d49cd919a) (w 0x45408d8a689437 0x1f742188a2c94d3 0x2e325c3c0ed169b 0x286c5bf4b8d87ea)) (q (w 0x10c42c38b8d1727 0x1f6c55086c2971b 0x11e45c687e70862 0x1f74076845d170e) (w 0xa7423b40ed8fb6 0x1b0e092847688bb 0x127c1d383a10a25 0x2a861fa858e8a27)))))) (q (q (q (q (q (w 0x1bfc0bc84cb0b66 0x1414288850f0d62 0x24344d183ad0ae2 0x11ec23e8a45133a) (w 0x126c1bc80ec8a23 0x1f5c43588de970f 0x1e8c3c3815702aa 0x1294253847f089a)) (q (w 0x1fa421d8ab0971b 0x2dfc2a38510972b 0x2e345c382f90b0e 0xeb431d88cd11fa) (w 0x1ef43f48b9508f2 0x2e22288c7df0fb2 0xfd421584770082 0xd1443683850026))) (q (q (w 0x11ec35c899f0a22 0x2e1c18d8b9508fa 0x1b7437488fd171a 0xeb4466863b0d96) (w 0x1fa43de87d90fbe 0x27362a789cc8a23 0x267c4e685130fc5 0x1f643ef88cd11fa)) (q (w 0x144e28887e50fd2 0x2dfa4e6c4c70b21 0x29345374b8785f2 0x2e2c3f14a6f8b06) (w 0x1ef43ec85470a9e 0x55453787869713 0x129c1cf83af0ed6 0x1ae45c48b8701da)))) (q (q (q (w 0x10ac21483090602 0x1aac445871707ea 0x1d6436e86e911fa 0x1f7c466860f121a) (w 0x161c24d83790fb2 0x11ec23e84790fd2 0x1f94289847f0f46 0x2292076c99f0a22)) (q (w 0xc9c2bf451185ee 0xcc42c045138656 0xb743eb4a6f8b06 0x13442888b90970f) (w 0x2e2610085848a23 0x188c23a80410711 0x10b427680151466 0x1ac44a386ff099e))) (q (q (w 0x1b2c47e849f0742 0x233449389f312b6 0xfbc1fb890d0eb2 0x29c25c5c307171e) (w 0x3c1c44a71972a 0x290c5c6c309085a 0x127c02383a70742 0x1b2c47e84750a6a)) (q (w 0x2334493895b0e2e 0x1f8c1a2890d0eb2 0x1ef43ef854714e2 0x1f82538c99f171e) (w 0xc6c4528b8b09a2 0x1f7c294854b05ee 0x1f9c1bc87bd0fb2 0x13325c5cb8f07da))))) (q (q (q (q (w 0x11c1c48537060e 0x1bfc5c686230082 0xe9c1d086b1128e 0x1b2c47e8475093e) (w 0x2334493895b0e2e 0x1f8c1a2890d0eb2 0xfdc1f78a711716 0x1ef43ec87df171e)) (q (w 0x1f8a023c99f01da 0x134429e449f9122 0x2e2e0f2897e94e3 0x17642f082350b69) (w 0x10a4233886c971f 0x1334488849e9723 0x1bfc3f387e10b92 0xc1c3ec87df0d62))) (q (q (w 0xbd439f8b8f0a06 0x1b2c5c882ff0602 0x243446689271116 0x11ec23e87d90fbe) (w 0xc6c5898754893f 0x131c26686ff0d62 0x153c3f183450a62 0xde43ec87df0a8e)) (q (w 0x1f9c2e4847b08fa 0x267c24f87e50fc2 0x222c3f480ed008e 0x2df43ac8717121a) (w 0x11c23f87a308f2 0x153c29a87e28eab 0xacc57f49118a8e 0x10c48886091516)))) (q (q (q (w 0xe0c1c483a71486 0x10a42338469171a 0x18e449387170d96 0x183c4868759119a) (w 0x127c3f28755060e 0x11e43f487bd0fbe 0x267c076804708fa 0xd7c1ad8382808f)) (q (w 0x114007862e81db 0x2e3a24fc3870706 0x19ac27c873d0a06 0x1f843f384cd0b92) (w 0x56c173473d898e 0x2bfe1f685a28eab 0x56c589c20105d1 0x15c41b288be9723))) (q (q (w 0xd6c29848bf8a0a 0x19ec3904b9586ca 0x1c862fe857e8cf7 0x2e5e280832b09f5) (w 0xab25ccc2c3055d 0x139a5cdc5a70c02 0x23144e44b7b96f6 0xda445248c58a9e)) (q (w 0xac25cec4d114e2 0xcd44774b9f844a 0x8141234ba1865e 0xaba5d2c6931747) (w 0x2ea60dc8ba7825a 0x13025d5c0d5019d 0xd143614bad9422 0x2ec617f84f8975f))))))) (q (q (q (q (q (q (w 0x2bb2370c6e10fc1 0x290a576c43108ae 0x11cc19f8347153a 0xfd43a94a9d88ea) (w 0x2ed60718b689767 0x24c649884b113c1 0x278618380e71505 0x2bca5dbc3070851)) (q (w 0x17244484bb9819a 0xc1c3f187e11123 0x1d41c28387068a 0xf8c19883270ed6) (w 0x14ec2d54bbb873e 0x2efe0d882ae977b 0x24ce50c89330981 0x11e42478b1b0f45))) (q (q (w 0x1f9c02387dd1266 0x2f062ac8b7e9267 0x1f9c0238b550fb9 0x1352499c9330fd2) (w 0x153c47788a50a36 0x1f8419a84f896ab 0x11e417f8307098a 0x135c1a287530df2)) (q (w 0x18441f08b550fc6 0xfd41bc893105ee 0x1f9c02387dd1266 0x15d448b886a9787) (w 0x10aa435c39f07c6 0x2bae218845715d6 0x2dfc262854710d5 0x2aac239486b85f2)))) (q (q (q (w 0x2bac4358479091e 0x291436e86e9133a 0x24c45e187e5119a 0x1f7449983f506f2) (w 0xfd45a587e7008e 0x1fa43de87df0fce 0x602435c0470fba 0xa0413a80e50cf2)) (q (w 0x1784275842d0e02 0x1b842828307099e 0x1fa429488910fc2 0x27cc493886b0b0e) (w 0xa063f2890d1116 0x19e62e5821d04bd 0x140c3f0830915d1 0x23bc2888a330a7a))) (q (q (w 0xfbc1fb833d0a9e 0x294423984750fc6 0x11e424787a30232 0xc6c1bc87bd0fbe) (w 0x14c2288c18f07c2 0xc1c2a383450e7a 0x2bb42bf87e307de 0xca419a8ba115d6)) (q (w 0x1c5c28884c50862 0x249c4f9888b12b6 0x161c3f4890d0eb2 0x1f74435818f07c2) (w 0x2eec0c74511808e 0x48c03b81528dc3 0x1f8c29885491486 0xc24140873d1466))))) (q (q (q (q (w 0xfbc1fb8427060e 0xcd45758aed0f0e 0x1f7c21884570652 0xc6c2c387e90f7a) (w 0x222c493886b031e 0x18dc3ac8717121a 0x1f7428887e5119a 0x46454e4281808e)) (q (w 0x131423c848f0f46 0x23fc31b86e10502 0x1d6452288cd12b6 0x63c18d87bd0fbe) (w 0xa0602387dd10d6 0x44408980bb01ad 0x4345818b9a8177 0x14014812f07fa))) (q (q (w 0xd419d83190006 0x2c3c3d1402985f2 0x2c643c3815902c6 0x18dc3558b350fae) (w 0x2434466860f1116 0x63c1f082810fd2 0x44e02387dd10d6 0x144651589c705b1)) (q (w 0x2b3457c8acb0f0d 0x1e8c46686370232 0x1f9430786ab127e 0x1f743f482810226) (w 0x25941c24047808e 0xa060ce85148227 0x1906320867d034d 0x63228acb610a29)))) (q (q (q (w 0x1564301467d8056 0x13ec33e84f88dc3 0x1c0611382668cfb 0x1cf613484310bed) (w 0xbf22a8c5510a79 0x147427c486b8a3e 0x13e41948ad09263 0x116c22982fc9267)) (q (w 0x2b2e14582e8953b 0x21ce20a836f10e5 0x146430481c50b01 0x26843044aeb8a9e) (w 0xeb44514aed8aaa 0x17e258cc431161f 0x67428a4b4b8516 0x171428c89328a2b))) (q (q (w 0x1554163860896c3 0xabc06482249737 0x19cc0d24bbb8556 0x268c2c746738c52) (w 0x127c2174bc3921a 0x28cc3f28309075a 0x16542d780b715ae 0x1ef427084cb0b1e)) (q (w 0x1ac437f86b907ea 0x2f163ec87df067e 0x1e8c5e3c55516f9 0x2f125e4c47908fe) (w 0x11cc23784390866 0x1ba44d18bc9168e 0x233448686cb0dba 0x14a43f3804707ea)))))) (q (q (q (q (q (w 0x2f243ee4bc58fba 0x1f9428188ee9797 0x541cf83ad09d6 0xcfc35c8a33093e) (w 0x10bc21c84330162 0xc1c5a3847308de 0x1ef43ec87df07ea 0x233437486dd0d96)) (q (w 0x2d1e3f3890d13e6 0xd9c5e6c1bd0b05 0x2f3e29e88a50a7e 0x2f2c5a34bd18a9e) (w 0x2d1e3ee8bc50fc2 0x2f1617c82fb0cc5 0x14f25e5c1250fa9 0x131c29f4bd389aa))) (q (q (w 0x180c2d7858f037e 0x198c48985530c12 0x155426388a497ab 0x14742f985af0b1e) (w 0x24344d18bd505ee 0x11c5a383790b8a 0x98a5eac7e707ea 0x17b42c982050486)) (q (w 0x90e0bd80d90b5e 0x11bc475833d0a85 0x1554121860308f2 0x171c3ae424387ea) (w 0x140c275824304c7 0x46c19e84768487 0x6fc3d187d50a86 0x15543048bc71736)))) (q (q (q (w 0x11cc53487a28a87 0x150c23c848f0c02 0x17cc2d78593040a 0x10bc121826307ea) (w 0x1b7437489f31346 0x135418388cd121a 0x1f9c1fa8bd50fc2 0x23ba121c047168e)) (q (w 0x2ecc3f342639422 0xfec31745438fc6 0x1ae43ea845d0346 0x1f7c23e847b1516) (w 0x151c29b87bd0fb2 0xc8428a43fb8a62 0xeb443685750ae2 0x1f7c2a3855b0fca))) (q (q (w 0x145627085d10fb2 0x15fc27c839f0d69 0x11f428a8b848d6b 0xfd422e451588f6) (w 0x14c42a38a8b0faa 0x1c5c28a87e10992 0x1ca436586e91346 0x18ec466890d0eb2)) (q (w 0x90c3f183450fce 0x150a22ec0470fba 0x2aaa22ec45d0486 0x2a3c23b451595ce) (w 0x1f8c1a287e707ea 0x2334374855f0486 0x11c28e845d0cc6 0x17142ad86b48a87))))) (q (q (q (q (w 0x14545d883828d6b 0xfd43a9847708f2 0x1ad43f286e90b8a 0x150c3f388cd0d96) (w 0x135c3f1834508ba 0x153222ec0470486 0xd842b281970cf6 0xe0c2738531064a)) (q (w 0x1d6436589f30e2e 0x132418388cd121a 0x1f8c1a2845d0fc2 0x11c2e887df0486) (w 0xfcc18542438fce 0x1e8c168860c8617 0x15c423c847f0a8e 0x1f9439483ad1562))) (q (q (w 0x140c2f585190c76 0x117602382430862 0x2baa28acb190485 0x14543f288ef10e6) (w 0x145622e8243008e 0x24ca2a1c39f0b09 0x171422e851509ae 0x1f74121804706f2)) (q (w 0x14561fa8bb688bb 0x1f842b2c8cd0dba 0x90c3f3843108ba 0xfd422c8b5a88bb) (w 0x1f9c121804708ba 0x1e1c1fa8b568487 0xe7c2c1445d88b2 0x11fc5c186068cf7)))) (q (q (q (w 0x240426946b588f2 0x21b6070814c8ebb 0xab20c5c0f90315 0x283456e4a69843a) (w 0x16e45a68aab88f2 0x1d4a558c0470486 0x2b9e3f184d315fe 0x1b22575c6f30949)) (q (w 0x181257fc7dd075a 0x14645734b198ab6 0x16e42f98aff0fca 0x11c12185c31562) (w 0x1cae2a7872a9563 0x2b9e17e855915b9 0x2284252872b1561 0x2aac3ee8aff0fca))) (q (q (w 0x1cae02382430b72 0x131c3b1c7630b45 0x24344f9830709ce 0x14743f08503178a) (w 0x2ac615f82e29557 0x17ca57fcb35170d 0x170c22a85b91556 0x11c121872b031e)) (q (w 0x90e19e86ba808f 0x2aea35dc5af0be9 0xc3a395c3950652 0x18bc50e86bd05e6) (w 0x11cc00b80490162 0xbce215842908de 0x1af617f84c909cd 0x7b60f6863d0d05)))))))) (q (q (q (q (q (q (q (w 0x1a0e17c85bf1409 0x1afe4a386bf0699 0x163c2ca822f0b6d 0x2d1e2df82fc9557) (w 0x2d36134828b170d 0x19f25abc5550c09 0xbf25adc5f90512 0xacc48e4b8396ee)) (q (w 0x2bac302828b0ad6 0x24762a386a30bee 0x24743c3843d1459 0xecc35f491d8c76) (w 0x11bc2398049094a 0x256c21c84330de6 0x1f943ac8a2d0c76 0xfd402387d90fbe))) (q (q (w 0x14fc2f188ea970b 0x273c5c2854f11de 0xe7c36445e38a52 0x10ba2f1c5e3170b) (w 0x251c311830d01ea 0x11bc10883430696 0x256c21c84330b2a 0x1d6451689271346)) (q (w 0x178c3f184c9121a 0x1ef43ec87df07ea 0x171c3e985c50fc2 0x8463f387dd0c26) (w 0x10ac2148017061d 0xbf42a98b7e861f 0xbce1fa82f28bc7 0x2f4a5c3c0570731)))) (q (q (q (w 0x15425d8c33d09c2 0x22542514551869e 0x2ece0fd82e8912b 0x2eca5e9c2f90929) (w 0x7a43184bb382c2 0x14340be84e897ab 0x2f6616182aa97af 0x28b25edc0f302a1)) (q (w 0x1f741088bdd933e 0xbcc5d8846e8423 0x1a3c496852907ea 0x9a45d989b885e7) (w 0xa1c011818c925b 0x26e614382e4831b 0xe525d8c36913e9 0xd441cc4bb38656))) (q (q (w 0x91407a818297bf 0x18c433b822b048e 0x7a416c86b10d72 0x2bac31985730766) (w 0x243448e86a30e52 0x1ef43ec87df0c76 0x10e42f9850304d2 0x1f4c14587d70866)) (q (w 0x17dc21e87870512 0x17ac3b1491d8862 0x26ee1e589ba95d7 0xbf2571c2f715c5) (w 0x153c5d08be19436 0x2724208854a97c7 0x2f94269870e97cb 0xf2c54d82fd15ba))))) (q (q (q (q (w 0x16e42f9851f15ae 0x2f9619e839c9537 0x1f4c13a892d0f0d 0xacc1618756925b) (w 0x184c2e18bdc8eaf 0x1afa108c7dd0422 0x1a1c10a4be78246 0x184428c8b5a842b)) (q (w 0x11cc1ac8be68d0f 0x1bcc252875108de 0x28b421c84330c76 0x11c3ec87df0a52) (w 0x4c2174be787ea 0x1ae455c862f0292 0x11cc1d9834b023e 0x1b7437484a508de))) (q (q (w 0x10e421986f30c6e 0x1f8c516863b119a 0xfd43de87d90fbe 0x1bca55ccbe70fca) (w 0x17da179c4a305e6 0x13545a68551168e 0x160c28c851f03ca 0x1bcc252839f11de)) (q (w 0x11c3ed863b0d46 0x10f43c3899f0a9e 0x1f642a782f30862 0xbce3f380470f7a) (w 0x1d022a8c2050b29 0x2aac1a18be78d62 0x1d6437489b308de 0x1a1c3f084c9119a)))) (q (q (q (w 0x10e4219843d0f0e 0x28b4218843b133e 0x2ae417987e309ae 0x1f643ef87e707ea) (w 0x1a0c24a42f38c22 0x15044ab82d1069e 0x1554475860515ba 0x28b4218899f0b72)) (q (w 0xbcc02387db0c22 0x1692343c7dd0422 0x3cc12384d3040a 0x24743e9863309c2) (w 0x17dc1348289121a 0x267c21e85b90f0e 0x1f943438a2d0862 0x1f7410882f30c22))) (q (q (w 0x87c1fe854a8d0f 0x17dc1308ba11436 0x1f4c3c380d90512 0x2a245608a25029a) (w 0x24762a785b90c0a 0x272430282d10929 0x23bc28185d90b5e 0x153c17b82f907a2)) (q (w 0x23142ce89fc9573 0xfb4238833d0a7a 0x1fa455c854b151e 0xf4c347888b123a) (w 0x128c37d86f30dea 0x1f7417986870a9e 0x84430880470fb6 0x7943518b4c88e3)))))) (q (q (q (q (q (w 0x1e1c2c185f70cb6 0x10f454d85b9123a 0x153c2388431133e 0xbcc02387db0c22) (w 0x11c634387dd0422 0x1f4c1028633159d 0x9a414485a5121a 0x2b5c2fb878709a6)) (q (w 0x16e45168431087a 0xbcc343847117ba 0x84610886110fba 0xbce2b88731094d) (w 0x14da238c045029d 0xcd4569454b8346 0x2f24108459d89f2 0x19b418746878fba))) (q (q (w 0x1b7439c46f5928e 0x129c1dc86f48e63 0x18ec46686f30dba 0x11c3ec87df0fca) (w 0x16140e4857e8deb 0x247617d8bc0918b 0xb444fec55b0c11 0x1e8c54dc479151f)) (q (w 0x138437a8ab988fe 0x1f74108847b08fa 0x18ba569c7e707ea 0x2cc35c83fb0696) (w 0x10a42ca8017060a 0x1ba438b89b30856 0x132446687590dba 0x1a1c3f18ad30fc2)))) (q (q (q (w 0x11f43de87d90fbe 0xfd43ee821108f6 0x2f2c23b43fb8fce 0x2aac2a3852b1516) (w 0x1ca437489b30ae2 0x1f9431d88cd0eb2 0x1f8c3ee821108f6 0x135c5ad85190a06)) (q (w 0x8443f385c51792 0x26cc555452b8fba 0x1a1c3f184c90eb2 0x1e1c3a0852b0fc2) (w 0x267c21c843d0d62 0xfec218849d0876 0x1f7c23e847b07ea 0x1f9c10887dd0fb2))) (q (q (w 0x14ae188893087f7 0xbf2498c6651581 0x2b744fb4a8b86e2 0xd52569c2fd0ab2) (w 0x2aec5698b3f05f6 0x19ac266853695a7 0xee452189470086 0x29ac0a784a701e2)) (q (w 0x11a431b88fd0e2e 0x1bd4466875908ce 0x1ef43ec87df0fca 0x11ec23e83fb0b0e) (w 0x2ae43f187dd0422 0x1bd63ee821109c2 0x16bc2dc88810fd1 0x2a2448f87d49103))))) (q (q (q (q (w 0x181c54685a50566 0x140c462491f88f2 0x16e444087e90bb2 0x129c1cf891f0b5e) (w 0x1d6447e888b0d32 0x1bd426988cd121a 0x1a1c3ee821107f6 0x1dac49685e08deb)) (q (w 0x24a440c9910a0a 0x290c0188043007e 0x3d40f2850d1222 0x2e3c1e2846701ce) (w 0x1b44214842d0b0a 0x144c195863f0e82 0x1ae4358866905fe 0x2b4c17b831b0e4e))) (q (q (w 0x129c1cf88810fca 0x1b7447e888b0e2e 0x233448687590c92 0x170c3e987e10fd2) (w 0x1bd430885cb0b92 0x1ef43ec87df0d0e 0x161c23c80470fb6 0x84423d847d07f6)) (q (w 0x16e435a40318fba 0xc410883fb133e 0x15bc16e40318fba 0x222c35184a70bc2) (w 0x2334486863b11fa 0x24e1fa842a807f 0xcf407ac3f508ed 0xfd421442118732)))) (q (q (q (w 0x18fe282857687f7 0xab2324c9170fad 0xfd4449468791c2 0x1b45bc46b581c6) (w 0x11bc4ae842e8deb 0x10c422e80308f7b 0x178e48985e288bb 0x115c3c384310d69)) (q (w 0x125c194839b00da 0x1f6c0188bc51412 0xc45e285e3008e 0x842440c7e708ba) (w 0xc45e28a09092e 0x53c03680470fb6 0x130449f87a30232 0x2f1450484971226))) (q (q (w 0x1f9401880470fb6 0x1ba430783d30d56 0x84622e87e9119a 0x84417b83290e4d) (w 0x2f1450484971102 0x1f9c02387db0062 0xb344bf87d68423 0x7942f5860d0566)) (q (w 0x244c2ac85830afe 0x2f14504845513f2 0x117602387db0062 0xc433189131239) (w 0x2e84393445d88ba 0x1174440c2f70652 0x2f1450484970422 0x84602387db0062))))))) (q (q (q (q (w 0x1e8c3f384791635 0x282410884bd091e 0x11c3ed8497178a 0x172c4ac42118062) (w 0x11543f482750fa6 0x22740c784570f0e 0x1c9c44887e10a0a 0x1f6c5e28a09092e)) (q (w 0x10c43f282f7008e 0x11543f48329066a 0x11760188211031e 0x1f4a449c5c312b1) (w 0xf4c4ac85cb0dfa 0x12f424787a30c1e 0x2f14504821108ba 0x11c3ed8031092e))) (q (q (w 0x4bc0658bbc88bb 0xaac15686050372 0x176c3ab82050b5e 0x18cc44586a3048e) (w 0x1bf4079865f0cb6 0x1f520dcc7d30f46 0x1f4c0dc80f31452 0x130c4ac85cb15b2)) (q (w 0x140c25e848f08f2 0x1fa424b8a091102 0xcac505833d0a3e 0x11740c78bc504c6) (w 0xc402387db0422 0x1fa456c8afe8373 0x172c2e186ab07a6 0x17f40f287630c1e)))) (q (q (q (w 0xc44289858509a6 0x12f40dc87270656 0xbdc22e88810986 0x282424b8211031e) (w 0xc402387db178a 0x11e16686048063 0x18243038559168d 0x160a0dcc51f059a)) (q (w 0x1f5c108c55b03fa 0x117630d87e50c3e 0x18143abc41b05f9 0x15e40dc82cd06de) (w 0x7f42c041b98662 0x11740dcc1b90ab6 0x185c3f4861f0fae 0x1f7422ec61b0fca))) (w 0x1e8c1fa8b3c8af3 0x247e08c8b309223 0x57c0b387a30ed6 0x24b6018861d0fae))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(13,127242025229758921382625287),(20,184101253368418386973085177396220970347081341590511761),(24,1425536),(28,119306676412550),(31,38690090848694061415014456),(35,16376496321),(38,128451098641342737766514699),(52,112710479200404),(57,12322888955985366491143),(73,188024206589974),(93,65289816507427531120648328),(118,1504253408134668358),(122,190223229730842),(137,1292577078822649870),(160,990909027688120347),(188,1819509228529057826),(192,1324087979945549830),(193,1324114368224616454),(197,9076838516946373910663),(198,9187347845151943090319),(199,133605763907758),(203,7302553858654636807934968194465862),(210,163831125205002),(211,163834346430474),(220,136905372606657),(246,33853612532238480144875536),(264,16174940353),(266,14757656497436332810258),(267,11289920813158069854226),(268,11289920815357093109778),(281,2028448957264014187374390848798741),(289,999913480377688135),(305,1085496718383653076),(320,13282196222757367775281),(334,7505387856700126030729720984199195),(377,38689795678274732820201552),(378,14794739153262386675778),(389,284756435243643170799032221702),(391,103375185313602399072010312),(422,12175328513094859710474),(442,14832697501),(446,12765561274708250542095),(486,116562259992721),(489,3547423),(509,188024206590022),(521,1108019114164265138),(558,11677999201),(568,157235196149771),(591,8296332496021207130562548075782162),(613,194620672491619),(614,194621209362531),(615,194621209395299),(648,96722182713090044842221624),(649,132506990485703),(650,1540294301392240719),(651,13282196226605859799080),(661,9187586561224451154121),(673,132506721845329),(677,13355924648406880313355),(678,200118633341004),(680,1666430276136091730),(690,576523981134954575),(700,15033811073),(716,1504261106326700111),(718,74962477695182193261486278),(730,1675403390463148084),(731,1675405039931916340),(747,911162559004888571988586995760),(753,9150675060877478756552),(767,184174372339786),(775,3539072),(784,14905550241887463145536),(785,14351864145614343323654),(786,8486502186836680622214),(787,14647012050793696149510),(788,1747451634491129890),(789,282280554242613596177530372114),(790,14942159955973048975366),(791,15089733908562725388294),(792,1842027226665910306),(793,3449143),(794,38689795660247138023440432),(795,3514655),(796,3547451),(797,3383424),(798,1769969632627982370),(799,111225898316026437949849648),(800,32040223802813237847932938),(801,3186959),(803,3481873),(804,120957957308480),(807,3449113),(808,3514649),(809,3547417),(810,3416349),(811,3514653),(812,3547421),(813,3383583),(817,1013422079767593088),(818,2351232),(819,1805998429646946338),(820,14499591248083033849922),(821,3187043),(822,3187015),(823,3186983),(824,16309272759),(825,30225285546889102483537930),(828,1094477526137757862),(829,132506990280785),(830,9076843046387410452654),(832,3350827),(833,9187586566172521988309),(834,34458075451054643992657938),(835,8965964399367460831366),(837,3088695),(839,3383643),(841,3547447),(843,3383611),(844,3416379),(846,129207784136843),(848,1544791853705740358),(851,15839494261),(853,3547457),(854,14647165200672710262850),(855,2028448957264014187361744988487686),(856,14942313105852063088706),(857,1094501168389357742),(858,63227824381966),(859,14942407690241203339330),(860,15052993570294320398402),(861,1121531562716233845),(862,13208765036330985783399),(863,2150183031385254387290908018622474),(865,190221015138363),(868,70375254491216),(869,3514703),(874,360331405865205774),(876,1544805047442571352),(878,3514711),(880,134156593627341),(881,2842911),(884,3514715),(888,104584702473859201766080582),(890,9597616153),(891,360331405596770321),(892,576505837582368838),(894,19193585693),(896,74357866968201516813566098),(897,576517382521610257),(898,3039591),(899,2941263),(900,2941056),(902,109416679073216245231575119),(903,1108019114164330709),(906,19194306586),(907,3416427),(909,3948044635120364765226),(912,1103514415427985616),(914,1643868843061608482),(915,8634076139976448901318),(917,8486502192334641946826),(918,3022976),(919,837771247530205330),(920,3039575),(921,96218744406158),(922,35063092006408789468790858),(926,1121531563520761913),(930,930969599633468175431185702961),(932,1085491220020134095),(933,19193618457),(935,11806492703664504242205),(936,2842752),(937,576519582350196815),(938,869298093987963025),(939,134705007132872),(940,3408000),(941,8302039255196167012536),(942,133606368108766),(943,2809984),(944,1085489020191482032),(945,1108019665061036244),(990,414376250661453846),(1077,1121528814004502732),(1078,157233853972505),(1079,196819561537603),(1080,196819561537571),(1081,14832836817),(1082,999912930287362190),(1083,1612345848116297807),(1084,3383655),(1085,2629919),(1086,21542158358),(1087,9150621011627119288416),(1088,8892330561956252082377),(1089,1292603466162077744),(1090,19193618454),(1091,1288165845353037846),(1092,102816283074587),(1093,3449209),(1094,3088705),(1095,123157785346075),(1096,1094503917638443206),(1097,136905506955471),(1098,1697927434773168216),(1099,13872496542763753201752),(1100,2892063),(1101,12322934004627232383050),(1102,576527279736946744),(1103,106114683740217),(1104,2891904),(1105,70375254458448),(1106,1062978719843991756),(1107,8855473062466563088465),(1108,846779546028261515),(1109,247613398103517356856889901090),(1110,3481959),(1111,1914086473058533414),(1112,4722911482203815600216),(1113,1107986123713880115),(1114,119311240405195),(1115,8191331766408306016398),(1116,12359895052267089952816),(1117,576522881690370096),(1118,128656485195914),(1119,4103511361208363789542352484517682080536657986),(1120,32947139744644019104579618),(1121,1058448728514674830),(1122,16175136976),(1123,103366643761179),(1124,1094478076094898346),(1125,1080949679992873053),(1126,3506304),(1127,576491542320398358),(1128,19193618487),(1129,8855139778499468304443),(1130,1107986675684237335),(1131,886439423818548630703670313030),(1132,19193618446),(1133,576493741612089370),(1134,70376865144912),(1135,124523824041332732282282032),(1136,1094477525801844870),(1137,8302034746099316695182),(1138,11437526296992653131814),(1139,136355079839911),(1140,8707921645472109117579),(1141,1999019),(1142,1445688469694529562),(1143,132506923630800),(1144,1121528814205984944),(1145,2028478670243140771177216585777168),(1146,1121531563454644402),(1147,103914385440826),(1148,8892344075504450134176),(1149,102816283861146),(1150,3514721),(1151,3481935),(1152,16309346526),(1153,8892344075504450085024),(1154,4722803382616941281306),(1155,1121528813870252237),(1156,1008911882130563130),(1157,123709555335328),(1158,3440768),(1159,123708950970521),(1160,68009198580250199282573404),(1161,15101305032),(1162,120959232606368),(1163,14765531296),(1164,1040432131049119914),(1165,1013426478418354376),(1166,1117025764669882573),(1167,508950193568456721),(1168,199018786103370),(1169,1292563332980850710),(1170,1292563883072208918),(1171,3449175),(1172,2810143),(1173,48383209455638),(1174,8301818548022730678346),(1175,252231819058167830),(1176,8590385178),(1177,9076843046387410739406),(1178,2810191),(1179,106115489980576),(1180,12953444512),(1181,9076838516396282732694),(1182,1117015865104736310),(1184,9150593972441799458873),(1185,8301854576272678174774),(1186,3800425639383830544401),(1187,14315123807345938333762),(1188,12953452704),(1189,6936818046562217615494),(1190,136905506881720),(1191,103366643826827),(1192,1085473625686343855),(1193,18136064257745605194104854),(1194,1121531563454775474),(1195,1094504467595583658),(1196,16510623951),(1197,3416411),(1198,2842967),(1199,75264709154586151379206328),(1200,136905507012824),(1201,136352327802993),(1202,2744607),(1203,1292577078822617102),(1204,136355549806721),(1205,136354475802753),(1206,9150670554527931408584),(1207,16174817440),(1208,12953518240),(1209,2068998919981883390543564107759622),(1210,48383209447438),(1211,134156258123989),(1212,1044962120432017583),(1213,1040432130981970062),(1214,133056342835283),(1215,70373106745392),(1216,8486340029205837258813),(1217,8929061886975671803965),(1218,842269348726947979),(1219,133053792542784),(1220,13208413754460270542886),(1221,8634085096041432768608),(1222,123155772080155),(1223,842269899086741643),(1224,1585329197751664657),(1225,1117025214578606256),(1226,1035913683047768091),(1227,8590114830),(1228,9076640358562769608851),(1229,132505715417264),(1230,3481969),(1232,15772238013),(1233,3449203),(1234,8634076139426088599690),(1235,3039543),(1236,999912930018443345),(1237,38688024574646132826062874),(1238,2028404386284037923460473700827142),(1239,247607957051741242705001398278),(1240,113643749955256794804297784),(1241,3416435),(1242,11745411214),(1243,1116976274834137143),(1244,1121502422705299616),(1245,132505379938511),(1246,129207784038539),(1247,132506923581610),(1248,896313094615187591),(1249,1058448728581857422),(1250,16376365117),(1251,14764908605),(1252,134156593750236),(1253,1112512261316673590),(1254,1666456664482406450),(1255,16712130787),(1256,16577749175),(1257,111830102944390724457275474),(1258,136355885498585),(1259,3481963),(1260,15906234510),(1261,12685009038),(1262,11585073225236054728730),(1263,14765490285),(1264,4722830402015078047769),(1265,1085497268072218825),(1266,134706013839548),(1267,1585381976390246488),(1268,13873000952519625211960),(1269,134155184119995),(1270,1121517267790078139),(1271,1062978719844114638),(1272,9150449786876590481433),(1273,3449191),(1274,121510599164104),(1275,9150670557827942711496),(1276,136904298930380),(1277,8707773035480162844736),(1278,16175038652),(1279,13872528070710124806169),(1280,8633940980853356912704),(1281,8634112159971199967296),(1282,75264709168105197135397064),(1283,1914089222441615402),(1284,123709286916303),(1285,1085491219147604166),(1286,16376504540),(1287,9150454358654328242328),(1288,132506252378321),(1289,190771173670934),(1290,1013431976446238880),(1291,1094477526070542490),(1292,1013431976714641568),(1293,15839469781),(1294,262466865186225991416331452422),(1295,1094477526070509718),(1296,355825057190330382),(1297,4722803382616940822550),(1298,19193348121),(1299,1094498968359362743),(1300,50582501416982),(1301,576527280542253112),(1302,70375254491224),(1303,70374918864922),(1304,2454431560583631633390943951290402),(1305,247613398214211335395356065798),(1306,1108012515953549478),(1307,252231819058135054),(1308,1999068),(1309,8301904123565697867891),(1310,1121528813870252208),(1311,1013431976244936864),(1312,106115221397657),(1313,30226207992195121533763590),(1314,3473536),(1315,1067423488015138896),(1316,123709622419609),(1317,132505111232617),(1318,7626978365443625776623451535581209),(1319,190221686226973),(1320,1558304301116940317),(1321,96218744242310),(1322,1292603468309790800),(1323,157234122432534),(1324,129757137608891),(1325,999913480378343563),(1326,4280162592940008030282),(1327,6936818042713121456274),(1328,129207784562893),(1329,15772434602),(1330,2744448),(1331,576504187979350030),(1332,1094478076094898330),(1333,8590147606),(1334,70374045958161),(1335,132506990485680),(1336,1094504467595583690),(1337,1067482315981070457),(1338,4722803380417380696086),(1339,111225898279994892219064399),(1340,48383209693210),(1341,12987084341976047935561),(1342,1121528814205984976),(1343,68009198580250194114854982),(1344,9597616150),(1345,70374650331158),(1346,576517383058481174),(1347,8590417942),(1349,130306356682952),(1351,16175038621),(1352,70374650331191),(1353,133606502310101),(1354,15839494315),(1355,123708951240857),(1356,16712098014),(1357,16174522461),(1358,136903761952921),(1359,8302034751047790174353),(1360,203417436708962),(1361,16309297365),(1362,576493191252230170),(1363,12550815898),(1364,576527276448301081),(1365,112443752355270242096283730),(1366,91819019985034),(1367,999913480378728583),(1368,106115422945456),(1369,9187586568370605449369),(1370,67103057766469779151585335),(1371,1013416031648415897),(1373,8486502187386772472008),(1374,1107994922089635975),(1375,9076834013346746745006),(1376,19193585690),(1377,1067476821644869837),(1378,132506990543037),(1379,289712427268365160154757873716),(1380,13208413754460270772294),(1381,1121502421899804825),(1382,8590147609),(1383,170428060852274),(1384,9076843046387410649288),(1386,132506990641360),(1387,1121530463808970968),(1389,188022394601527),(1390,136905507045596),(1391,9187573055923462873301),(1392,70374918864925),(1393,8671005664617535496397),(1394,1612380482799722594),(1395,9187573055922724569288),(1396,1612413468148555846),(1397,75264709163597748948902100),(1398,15772385482),(1399,190221686227003),(1400,132506990280809),(1401,116011027546259),(1402,133605763940552),(1403,132505916801229),(1404,157235464585233),(1405,157235464609809),(1406,1107986675685277831),(1408,15839494337),(1409,116560246309013),(1410,1585320401054597185),(1411,70373106745400),(1412,23286988814),(1413,190770569232401),(1414,11326598117525976858630),(1415,576522881220673615),(1416,806214710164119577),(1417,1085473625417711761),(1418,106114684551325),(1419,72846082607962562008530970),(1420,16376537276),(1421,70376462450717),(1422,1013431975707648145),(1423,70373106712624),(1424,1855553419583389744),(1425,282280554205729115779860144146),(1426,596758433233332617564522029112),(1427,1108019665059864627),(1428,1108013067185733671),(1429,360331405865205777),(1430,6973652930183140294673),(1431,4722911482202137485337),(1432,508950193568432145),(1433,19193372697),(1434,1288153201439522977),(1435,16711999710),(1436,32342603061383305873735759),(1437,157786093273114),(1439,69521425919072440157798539),(1440,579425459811477041093015068872),(1441,70730646949643193492799688),(1442,8590172185),(1444,70376462450714),(1445,9187586561773535764633),(1447,235851150409750),(1448,188567989174286),(1449,70374045990929),(1450,73148904475788868541055177),(1451,16376488124),(1452,1085496717980844236),(1454,188022394601497),(1455,103912439291960),(1456,9187564043226314383566),(1457,66525956612110),(1458,13318846477486608433158),(1459,1878064824006230098),(1460,157235464552465),(1461,103673506175874162596782136),(1462,15503966391),(1463,1288072928096919569),(1464,4243237584543737905231),(1465,103366642786331),(1466,3039579),(1467,16711909589),(1468,8590139406),(1469,108207753249116707321823302),(1470,15839494301),(1471,1117025764334338260),(1472,110025605532102609328504906),(1473,136903963279560),(1474,114907555831900),(1475,8191291231262544846987),(1476,1085495067505336465),(1477,97315369525308),(1478,12619077197076688879623),(1479,931043344366741608341088960596),(1480,1085473625417687185),(1481,1117025764334338265),(1482,1630361895557636173),(1483,1108012517094400166),(1484,106115422830746),(1485,15772385467),(1486,8966180598543021744334),(1487,8929066404872709161106),(1488,132506923507913),(1489,1396214294534086678),(1490,1950157048700657686),(1491,846779545692643467),(1492,1058449279075721355),(1493,63475173277808086433841299),(1494,8892344075504718610592),(1495,1558304300445851707),(1496,121510599155912),(1497,8597182651829029781705),(1498,157235464577041),(1499,1540287703315791951),(1500,14161502355),(1501,1089974476467519658),(1503,129205234262170),(1505,576524531696156754),(1507,15772385437),(1510,132506990543019),(1511,1085497268340801742),(1512,132506923581646),(1513,1008927826257715356),(1514,123616834470152191827386402),(1515,13208413748962376736809),(1516,106115422896298),(1517,19193585678),(1519,8670969628123867496587),(1520,129756936372424),(1521,132506923507916),(1522,999912930018443339),(1523,13761721485134651785282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c26084551225 0x267e2a98602927f 0x2a264fc85eb096e 0x184c2e283070fc1) (w 0x1dac08c83b10dee 0x24fc0af81670f46 0x18543f485790fb6 0x2a36018861d0fae)) (q (w 0x2ae630185e50c25 0x2b4e4fc887306e2 0x1f8c29e89cf0c25 0xfac19e83451586) (w 0x244c25f8167125a 0x18743eb8ad30fb6 0xc43f286150fd2 0x1f8418386f687d7))) (q (q (w 0x184c3d185c50232 0x38451b4ac382be 0xd142ff8598946f 0x1f8c2aa88a495b3) (w 0x1f9c3f083f515b2 0x184c2e185c5139e 0x1dac56184bf08f2 0x2b4c1f582f707c6)) (q (w 0x1fa43eb8a8d073e 0x1f6c3f286150c3a 0x1a821f5c0310af2 0x1f8c18385150992) (w 0x140c28c8a890fc2 0x63c2ac87e70afe 0x1a86218845513f2 0x244c544c51f1189)))) (q (q (q (w 0x24fc35084bd151b 0x1302350c5790fb6 0x63c48987e71476 0x1fa430c87d7066a) (w 0x1502561c8c50062 0xcf43f18a73179a 0x19744ad847514a2 0x1e8c3b5811915f2)) (q (w 0x12f40af816708f2 0x18643eb8ac30986 0x15e43ed86a10fd2 0x2cb2350c3eb0062) (w 0x181c5f187e3068a 0xf6c1cf87db082e 0xf9c3b58a11090e 0x1664365871c9587))) (q (q (w 0x180c4e4870d0fc6 0x1f6c2df8ad70fc2 0x1f9c5088487073e 0x2c02386c3e1031e) (w 0x2c5c1a287e314e6 0x1f5c0af87a30232 0x12fc38687e90c32 0x1a8450884871586)) (q (w 0xc42bc87db07d6 0x1a865b386d687d7 0x842386c6390541 0x117401841b98372) (w 0x11760af89108423 0x2cd432f892716b9 0x15fc2f586028e3b 0x2b0e3f289118ab2))))) (q (q (q (q (w 0xfd438e87d70c3a 0xf243c387e70982 0x27e422c818f1226 0x1f741f5803108aa) (w 0x1f9a569c4310422 0xf54260818f1476 0x1f5c1f586150fca 0xc456987e90c32)) (q (w 0x220448982110fba 0x1fa430a87e507aa 0x1f741f5803115a6 0x11743f34ad38422) (w 0x11e41f58ad31216 0xfac44982110fba 0x8443ee8ad3097a 0x187454487e49127))) (q (q (w 0x12f448988930fae 0x8443ee803115a6 0x11d4121842c9127 0x197432f895b124e) (w 0x4642218b3501c6 0x18643eb81650f0e 0x123c3d188930fd2 0x242c01884bd08f2)) (q (w 0x8443ee83eb15a6 0x17dc0c685008487 0x254a0c6c5bf0d06 0x1f5415984e5041e) (w 0x27b430387e10fa6 0x131c0c685c50b8e 0xbfc39f839d1556 0x11dc21782f5067a)))) (q (q (q (w 0x256c4d989270882 0x197432f84830e3a 0x2cd422e80e307ea 0xffc25c87d90fbe) (w 0xf3c1e48af50fce 0x282430a87e90b7e 0x1e8c08c81650f0e 0x1f9430e87d702be)) (q (w 0x242c018824307aa 0x8443ee83eb15a6 0x8461e489f8831b 0x1922121c62d0e81) (w 0x12a44fc8ac30c3a 0xc42bc84af0962 0x186432442f5831a 0x12a425882f50fd2))) (q (q (w 0xbd60c680310af2 0xcf41a28aed0fc5 0x1f7424b87db125a 0x245c0c680310c36) (w 0xfae018861d0fae 0x17b422ec1c90c09 0x139616682e705ca 0x1f4c1fa8b3b1581)) (q (w 0x17e42dc82870fce 0x1e8c08c84e50be6 0xfac23c84ad091e 0x187430d87d70fba) (w 0xbd40c686110062 0x1b7437486f087d7 0x1324273870b0d96 0x2f441fa87e3068a)))))) (q (q (q (q (q (w 0x1acc26a83070fce 0x140c28c851f0fc2 0x187c3ee84970fb6 0xfac3f281b90fae) (w 0x2312272c18d0062 0x13942f985bf1422 0x6e43eb861f0fba 0x184401883eb0fca)) (q (w 0x1f821f5c2f5031a 0x4640c789450a36 0x1e8c3f380e30886 0x57c51d87870ed6) (w 0x18643eb816502ce 0x125c3ed86150fca 0xfac3f486170fba 0x1f5c4b7818d0062))) (q (q (w 0x1fa430a87e50c32 0x2c5a272c03107d6 0xbd42628a110282 0x2c0453987e3068a) (w 0x18643eb86150fca 0x185c3ee84970fb6 0x63401883eb0fd2 0xdc00f84fe8283)) (q (w 0xc1c0c7833b0fc2 0x28ec53f87e705fe 0x504259816502ce 0x2c0453987e3068a) (w 0x18643eb82f50c22 0x185c3ee84970fb6 0x63401883eb0fd2 0x2c2c528401f89ca)))) (q (q (q (w 0x1e8c3f1876b0232 0x12ac24788ef1712 0x1f6c272801f08f2 0x1f743eb87e5092e) (w 0x1fa430b86190c2a 0x7e018818d07d6 0x184a018c5e90c25 0x46c23941418b8e)) (q (w 0x63e2e385f8831b 0x2217ac9410bb5 0x1e92063c027018e 0xaba1f5c47f0592) (w 0x102c11944e58366 0x4dc09a819906c6 0xd8e13f87fe8467 0x1512205c1b50561))) (q (q (w 0x484317457989a2 0x48c31645e9823a 0x122417e4649823e 0x1bc625e86b3891a) (w 0xb62385c3610a99 0x2c8238ec2b504ee 0x24123c3c63b056e 0x103c2d147a388fe)) (q (w 0x2040f047d5882e 0x1f860fc81de8fbf 0x77a449c1b5055d 0x103c1fe492d83e6) (w 0x27b60c881e292a7 0x78251dc0451439 0x16ac2e74a7383f2 0x25742144a7f89a6))))) (q (q (q (q (w 0xdac1a94a8988ee 0x1192561c5450a7e 0x2e3a230c46105f2 0xf5c260446597ce) (w 0x7ee0fd8b1495a7 0x233257ac2210559 0x20c0f04aff8c3e 0x2c2e27b81909603)) (q (w 0x2c560a180bd028d 0x71458bc1c90c11 0x24cc19a82fc9643 0xabc06482aa965b) (w 0x2cf608c814e966b 0x2dea5a3c17b03c5 0x1c142c74b4d915a 0x163c4d382488e0b))) (q (q (w 0x17cc2fc85af04d2 0x2d6e0f98992934f 0xb6a5b3c36707d1 0x31400448ed91da) (w 0x2e260d98b9e96f7 0x9925cfc1851369 0xadc16d4bbd830e 0x15140e1853c9783)) (q (w 0x2f261078592978b 0x9125e5c9b30b25 0x13644d74bcd841e 0xb7c1464bdd85e2) (w 0x942804be78bee 0xefc4324be98046 0x2fb628c84fa97d7 0x2822525c39f1495)))) (q (q (q (w 0xf025f7c4c30912 0x18221e0c6690da2 0x84449f4bf18abe 0x2fd6188891297e7) (w 0x26ba5fbc32b062d 0x13242c84bf980c2 0x2ff628f857e97f7 0x1f545ffc5b90ec5)) (q (w 0xb1c30247d58b86 0xec42bb4c018aaa 0x30160da801e9807 0xbce30d83ad05e5) (w 0x301e40781170f6d 0xe22604c3ad0709 0x302e41d8859060e 0x19fa53bc61b14ed))) (q (q (w 0x208a0d2c1a50c5a 0x2ab2606c77f03ea 0x2ab60ef81db00aa 0xabc0d48b350352) (w 0x22608c1a9181f 0x1702609c2af0366 0x182460ac6050836 0x61407c8266982f)) (q (w 0x225644a85dc9833 0xc5260dc5cd0a01 0xc1c40e4315972e 0x155460a8b9a983b) (w 0xbfc2804c15858e 0x30861638bba983f 0x1702611c41107f9 0x23ac0e189e593ca))))))) (q (q (q (q (q (q (w 0x2d6e2ad8b5a984b 0xaba613c1ad14c5 0x20ea614c1a913b6 0x78a615c3af077e) (w 0x28442c24c2d830a 0x201c23f87a6985f 0x30ce2a785809863 0xe1261ac3450705)) (q (w 0x16e43024c37868a 0x30ee18387f09873 0x1fda36cc6d90125 0x6f41574c3d8992) (w 0xd1c19f8a42987f 0x310e0da8ac29883 0x29fa622c1b50a89 0x10c425f4c478b92))) (q (q (w 0x2fa40c481e09893 0xf741f182fc9897 0x8401381e0989b 0x97c628cb7b189f) (w 0x1252629c61104ca 0x106c1ba836f1226 0x70c30488eb18ab 0x6b44df4c57837e)) (q (w 0x17dc19a852298b3 0x7240ed4c5b8bea 0xeb42524c5d8386 0x3186282857298bf) (w 0x318e21489350705 0x1822632c36f0929 0xe1262ac60518aa 0x319e1a288cd0d96)))) (q (q (q (w 0x28b2634c33d1341 0x284425e4c6b8c3e 0x11d2637c5bf18db 0xf9417e4c71868a) (w 0x31d60d0891898e7 0x139a383c70709cd 0xcd429347058e0a 0x11e430445f18be2)) (q (w 0x31e628e82fc98ef 0x125c1eb80830731 0x2ccc44c84a098f7 0x2912250c43d08fe) (w 0x1e2a44cc4c9115e 0x1e22457c8130886 0x63263ec7ff0886 0xcc42934c7f87ea))) (q (q (w 0x320e143818e9903 0x321621d84430f25 0x32143cf843d1095 0x211421e8798990f) (w 0x322e26985ac9913 0x32360f782cd05c5 0x89a02bc05703b5 0x323e132825f018a)) (q (w 0x2092648c1871325 0x23a2649c5c70876 0x15c0f048e9836e 0xbdc524890280af) (w 0x24c3988594992b 0xd5443a473187ea 0xa2c55b4c9785ee 0xabc0d98b7a9933))))) (q (q (q (q (w 0x1a043604c9b855a 0xa2c16082e48d03 0x11e44ef85748d83 0x17142954c9d8e52) (w 0x2c2e0158b0a8a57 0x1b024aac5c312a9 0xf445fe46c182ae 0x32860d6892c993f)) (q (w 0x2f72440c32f1101 0x186c62f4bdd82ee 0x1afe17686be98bf 0x22c20d2c1730349) (w 0x136c51848b18c2a 0x2c9630c8b249463 0x29325b5c61916d5 0x1c5c44a4d8c32))) (q (q (w 0x2d5617b8b549713 0x1ea45fc615117d 0xd52651c6270c8a 0x6143804ca580ba) (w 0x329e0fc8c2e8e03 0x13a2654c37107d1 0xa441714cab8992 0xac2798190995b)) (q (w 0x32be0e181da89e7 0x316a658c9d10c25 0x294a659c5c7030e 0x325c18b4a53843e) (w 0x171c6598264996b 0xbfc19e8a88996f 0x2e5c2934cb98732 0x1a54141452789f6)))) (q (q (q (w 0x1c3c3b142838c7a 0x32ee33a81808d2b 0x21a25dec5cd1779 0x31fa65ec85b0a0a) (w 0xc542804c7f88f2 0xcf41a289fa862b 0x32fe1a2847693f7 0x303a660c3450a6d)) (q (w 0xd140894cc3836a 0x31920a5c14b0227 0x2c62632c5830b7a 0xaaa662c55b13ca) (w 0x1ac0e84cc78386 0x332e59a80089993 0x2ac2666c1b50a7d 0xec441e4ccf83de))) (q (q (w 0x74c1714cd18efe 0x1a7e333869e83a7 0x270604389c10739 0x2cd4157805d025d) (w 0x148c1988bb299a7 0x125c25d872a9767 0x270630889c099ab 0x169a66bc5050bb5)) (q (w 0x9c1304cd98b96 0x1ae266dc21d0cf2 0x6a40ed4cdd97aa 0x3386221809299bf) (w 0x992671c48f025d 0x17e2672c0230042 0x276a673c331065e 0x33a615582b100aa)))))) (q (q (q (q (q (w 0xac2675c1c500ad 0x86c1308ced8186 0x33c6061826099df 0x305a679c21b0555) (w 0x18f465d4cf58392 0x2ce61fa8b3899ef 0x173467cc18704bd 0x33f621d8a2c99f7)) (q (w 0x33fe30084b70bf5 0x2562680c20f048d 0x2ee42d34d038b8a 0x341633288d89773) (w 0x6a459a4d0780ea 0x2ce62648b389a13 0x19f24a8c951003d 0x140c35d467d8a32))) (q (q (w 0x254616689508d77 0x342e2e185b90be9 0x28a2686c3451065 0x6ec6644d0f868a) (w 0x33262f685808377 0x228a688c6170d91 0x4643d34d138c2e 0x345e071878a9a2b)) (q (w 0x346607980e30f11 0x346e3fc8c370fe1 0x172c68ec0f30fd5 0x348607982489a3f) (w 0x248a691c11710d9 0x6c4531492381e6 0x349613882d894c7 0x137c0ca823502f1)))) (q (q (q (w 0x33e63088cf8846b 0x219a5e4c3f51791 0x2922693c61d0c32 0x9cc58f4d29891a) (w 0x34b60fa82e69a57 0x34be155824d03b5 0x118a66cc21d19b1 0xc1c1c34d31882e)) (q (w 0x34d60c38c5c9a67 0x29ea5eacbd50e85 0x161c6474a7b8892 0x33a60d98ce89a6f) (w 0x14ca69cc07d131d 0x2140ef4d3b93ae 0x34fe5f483149a7b 0x188a6a0c0871369))) (q (q (w 0x11642fb41218242 0x35161f385829a87 0x160a386c70d0c1d 0xf5c2614d479376) (w 0x12246264d49892e 0x2c7452484c3097e 0x35360f58c029a97 0x104e2d6841307f9)) (q (w 0x28420dbc1b70a89 0x1b40f04adf95be 0x1b40bd81d89a9f 0x3bc3114d518496) (w 0x7760d081dc9aa7 0x1d526aac3c91491 0x29bc1ba475583ea 0x33726abc55b0c12))))) (q (q (q (q (w 0x18646954d598766 0x356e3718a509a57 0x6426aeca110b05 0x321c5154d5f8046) (w 0x358e23f818c9ac3 0xa7a202c4050b6d 0x147c6174d65822e 0x2eb422784be9acf)) (q (w 0x51e20c81469ad3 0x12fc26084511899 0x35b62dc86069ad7 0x1b226b7c61519ad) (w 0xc8428b4d7188fe 0x17e2190c4e909da 0xdcc17e45178a3a 0x4826b9c5831336))) (q (q (w 0x35d63148121823a 0x23e26a9c0e91aa5 0x27e426148f9892e 0x35de244848d1412) (w 0x1304261848d13f1 0x35e62df89ba891b 0x10162c884050b29 0x11da6bdc0cd0445)) (q (w 0x16f43034d7d808a 0x36062a785829aff 0x12fa6b9c4151ae5 0x187c5834d839226) (w 0x6f40e485409b0b 0x16142ae886a9b0f 0xf7c639455d8b06 0x31422aec55d10d7)))) (q (q (q (w 0x61c5de825f00ae 0x314e02b8c5298a3 0x1832639c4c90b29 0x10242da4d898566) (w 0x15326c5c5db0bc2 0xf942c247258e4a 0x116c0c743e58a36 0x14da22dc2890a3a)) (q (w 0x13246c6c7590e2e 0x14143a28c609b1f 0x27e425f47458c32 0x35ae0b18d6a9b23) (w 0x1e926c9c0591b0d 0x2c3410c4d9584e6 0x2c360c28c528433 0x13fa5d3c1b3174d))) (q (q (w 0x70c1574d9785fe 0x7826cdc1cd1b33 0xbbc2174d9d810e 0x78400f4d9f85d6) (w 0x794036817b1b43 0x5d405b82189b47 0x36960f382dc8433 0x3cc4974da784de)) (q (w 0xaf634f82bc9b53 0x155c2a0469f8456 0x36ae13586288aaf 0x36b60e681c511e1) (w 0x1df26d7c08703c5 0x30ae6158773075a 0x117a511c1191445 0x17dc2fa8415066a)))))))) (q (q (q (q (q (q (q (w 0x36c60f881de88bf 0xd8c3c44db38352 0x27c43c64363936e 0x184457e49b7936e) (w 0x1ba4211847293e3 0x36d6163894e95fb 0x36de433854f10c5 0x29aa663c2c7198d)) (q (w 0x2bf651688cd15fa 0x10aa511c47f1445 0x28b453586dd08d2 0xecc3574db9919a) (w 0x2efe1638bbe9b77 0x1db24fec2c713f9 0x305a6dec78104e6 0xb1c156821d1b36))) (q (q (w 0x2f420f80d69b37 0x107e02a812e817b 0x1c7a6dfc1190f6d 0x356c59e4dc18c46) (w 0x370e15d86309ab7 0x23c26e2c12515f9 0x136c2ec4ca99952 0x9f40bc4dc789be)) (q (w 0x2d9a6e4c6b104f2 0x153c2a08d8114de 0x372e28c85f896cf 0x87466d894f0011) (w 0x2cf26e6c9990c22 0x47c6dd4dcf8c6e 0x10cc21c8afd0d92 0x256c1ac84749b77)))) (q (q (q (w 0x374623e87590d92 0x374e3088cdb0011 0x50a6eac1af055d 0x140974dd780ce) (w 0xb146ea4dd98006 0x23d630888f49bab 0x375a6edc1250fd5 0x124c5f84dd785a2)) (q (w 0xadc3b3449385a2 0x15541688c389bbb 0xbac1768a209bbf 0x253c4f880089bc3) (w 0x378e0958008929f 0x1b4c1e34de5825a 0x83c46d43c78d5a 0x34fe3088d3e8da7))) (q (q (w 0x1814303853b0d29 0x10ec2f04de78c22 0x13b26f4c61f04e6 0x10c3164deb860e) (w 0x36566ca87ba9bdb 0x37be3f88273107d 0x37c621c83a71145 0x37ce10783f50b29)) (q (w 0x22aa6fac61f0f0d 0x37de3e68851105a 0x37e62d18d7b0b49 0x4a43164dfb8c22) (w 0x23dc3d44127824e 0x23de6dd8a2c8253 0x1aba60fc17b183d 0x11fc3d44dbb87e2))))) (q (q (q (q (w 0x37fe23f8a509bfb 0x3806091834b08ed 0x37fe4068dff0f4d 0x53a701c2cd1989) (w 0xd1448f4e05822e 0x203c66b8812923f 0x5845894cd79016 0x381e15f82e49627)) (q (w 0x9844f880f70011 0x38c6dc49f18c22 0xc1c42c4db9887a 0x382e09288129c13) (w 0x1822226c44d1025 0x70c5384c6598ca 0x11343c545798af2 0x29c624d8c86889b))) (q (q (w 0x7ea232c40d08c9 0xebc3bf41fb82b6 0xb345ab4e0d907a 0x383e282889c96af) (w 0x2d5a708c55518ed 0x384e166855513ca 0x1d1c1d983b908c9 0x18ec6898a2d1162)) (q (w 0x10f43cd44658a0a 0x385e21e878a9c2b 0x27c05283330075 0x27e1b48ca48077) (w 0x3462052c1710469 0x4b46ea42358476 0x329630e8d4c8667 0x31826a6c1b91c05)))) (q (q (q (w 0x5cc3394c618c2a 0x19f62e2867c8ce7 0x359a5dcc2211771 0x5546a54d6785f2) (w 0x1c9626e87249a97 0x26b26bbc4971aed 0x17242d149ad82ea 0x172c66d4dd589a2)) (q (w 0x29ee30b8a7a99b7 0x1572628c5cd18a1 0xb446ab455d83fe 0x1e8e08d87a29aaf) (w 0xcea701c55b0b05 0x38c52b4e1985fe 0x94612882aa9c37 0x28fe2618a3f08c5))) (q (q (w 0x51e2448147097d 0x130a244c4791ad5 0x11445d64e1d9492 0x27543034e1f897e) (w 0xec469949d5897e 0x321443f889c9c43 0x389622187989c47 0x225a8c11916a1)) (q (w 0x10ec4034e278436 0x85600082149c53 0x38ae3cd8c071449 0x295c26484251591) (w 0x389422187830f3a 0x38b6628801e9c4b 0x1eca717c2510c25 0x38c640587971c36)))))) (q (q (q (q (q (w 0x1e7c4098e1b0f75 0x38d616589369c67 0x2b920a5c1190295 0x141c455487990f2) (w 0x2c9c0c645078a12 0x1a5e34b868f053e 0x2b9616581ef05c5 0x7a593cbe90111)) (q (w 0x14141794be983de 0x305c0e18e2e85e7 0x19c41618be91562 0x38de646801e9c5f) (w 0x22ba71cc42509cd 0x383c7184e259c4a 0x1de271dce2b1c66 0x23f47118e0f1322))) (q (q (w 0x37da71ecc87119a 0x26c42d988a3076a 0x211c3be850b0a1a 0x227471e885910ca) (w 0x321c486888b1ac2 0x212c4c88780876b 0x38ec0ad83b510ce 0x233447e8637190e)) (q (w 0x38c47128e3a82b7 0x56c0af8e2b1c66 0x27cc71b8269050a 0x38bc466890d0c6e) (w 0x10ec423415b9c26 0x2d4467043b590ce 0x2d4671488129363 0x22ea0adc67102b5)))) (q (q (q (w 0x56c49c4d6183ca 0x5ec4da415b803e 0x38965ad801e9bef 0x27520adcb6d02b6) (w 0x24524eac48f059e 0x326a48ac48f059e 0xaba64dc0fb0186 0x38c60d78e2f858e)) (q (w 0x202a719ce270559 0x2a1c4024e3b950e 0x1fe03f8bde9c7b 0x1fc1cb86bd103d) (w 0x1194587839f102e 0x141440d88151a26 0x33f203fc90d13e6 0x6cc71743979196))) (q (q (w 0x11ec32189468d7b 0x28b44c8807b0772 0x18ec3798b0f1a26 0x3c6e8843b1197) (w 0x205454388d9024a 0x233431b88011036 0x10344554bdf807a 0x383c458827d04f2)) (q (w 0x27cc282886f10e2 0x18ec3a38dc7121a 0x232c0078e3a90e3 0x21c4415880b11b2) (w 0x28b46e383b30772 0x18dc31d87471a26 0x2f546c548ab919a 0xf421d88aa9197))))) (q (q (q (q (w 0x1af40ad8bdf1157 0x296c40b46bd803e 0x11fc688839f075a 0x21c25eac12d0f52) (w 0x344c51683b30772 0x296c41b48718876 0x11fc688839f075a 0x4b45ea88710f66)) (q (w 0x26443b84a5b82b6 0x10ec31d86f300fe 0x17402a88ab103a 0x1fe35e8a5b02b6) (w 0x10a235ec2c71c65 0xe6c17f8ac90b12 0xe7c40b87710106 0x11946898b0f1322))) (q (q (w 0x1b7431d86f31162 0x24344f9886f119a 0x21c421d881b0a0a 0x8145d589808b13) (w 0x53c0218aa50542 0x3c43cb81210c5e 0x100c4a386b901c6 0x10b421480d907da)) (q (w 0x20dc041839b05fe 0xe7c1d983b9114e 0x2c3c31b86dd0c72 0x23343078d13145a) (w 0x2074426882b0f92 0x10ec0ad80ab1016 0x56c35e85890012 0x279a03fc07f003e)))) (q (q (q (w 0xbfc347839b0de6 0x25f2347ca8908ee 0xcf434748718ce2 0x20dc04188710c4a) (w 0x4546898b0f114e 0x7c2c4807f0876 0xb24719407f82b6 0x207c65f88168b13)) (q (w 0x43c01c810a8d1f 0x37c41dd807a8073 0x18bc31386b90c8a 0x2272313c00f01d6) (w 0x1a8c13f871d1462 0x372416e46458c76 0x18ec351808d0776 0x1df40aa8dd6811b))) (q (q (w 0x11ec322879b011a 0x1f345168d1308f2 0xe5c1da8851105a 0x126c09288d91ba2) (w 0x203c046c8cd0c6e 0xe5e0ad88211c62 0x21621ddc0350141 0x2344104397872e)) (q (w 0x2192046c80f02b6 0x232322c3f50ce2 0x1fc42c83970d7a 0x1143228476811b) (w 0x214441687cd0c4e 0x53c3748dd114d6 0x344c23d88cd0c6e 0x126c1da8115145a))))))) (q (q (q (q (q (q (w 0x37b203fc07f011a 0x1fa2046c179001e 0x20c6d9439780fe 0x317c1df883f0f02) (w 0x18ec379847f0d92 0x1af61fa846e8c8b 0x219c32285890f75 0x19161cb807f1c62)) (q (w 0xee4200822919b9 0xb645168dd111b6 0x37d408d8d711ac6 0x18ec35182b708fe) (w 0x228a3f4c8cd0dd2 0x11dc23d84230c4e 0x49446c8dc51ba2 0xf4312833d110e))) (q (q (w 0x204c46686e90c6e 0x2143e8883110aa 0x189e03f8645072e 0x15dc23e847b0a0d) (w 0x189c41f83ad18be 0x20c43e8897f056a 0x1bcc0ad882510aa 0x219c42e863b0e52)) (q (w 0x141e03f86451026 0x1e0403e81ab03bd 0x209428381e503d6 0x1fc433839702b6) (w 0x33c10f8868872f 0xcf423b83ed07ea 0x1e7c03680d50c4a 0x36e409288d901b2)))) (q (q (q (w 0x18dc1cb8009110e 0x1fa43dd88cd0dd2 0x56c41286451026 0x1f44418885510ce) (w 0x3c21740cf80fe 0x317c21984671466 0x37c41838d331136 0x33c41f83ad161e)) (q (w 0x2405588550fa2 0x1b2c31d86f3072e 0x219c42e88cd0dba 0x3c447b40cf80fe) (w 0x215441887d114d6 0x219c09687bb08fe 0x33c01e811500fe 0xee421c88a281ab))) (q (q (w 0x3ac23d86ae825b 0x37444438dc501e2 0x45442a88310fa2 0x4b44668637007a) (w 0x1fc43380d51026 0x11fc57e40d5819e 0x2408a812b0f76 0xe5e067807f01aa)) (q (w 0x2a941fa82b5042d 0x11402184770e1a 0x1ac435c86890c5e 0x2bf446c80f108f6) (w 0x4b431b86e9110e 0x20c43e888cd1ba2 0x204c055811510aa 0x56c41288670476))))) (q (q (q (q (w 0xe5c06780d50012 0xc1c41e407f80fe 0x5d40bb8594819f 0x4b602f8b8681ab) (w 0x1fa10bc3f518e5 0x216a1cbc01f16b6 0x33e049842d019e 0xbf2283c27d1b49)) (q (w 0x6fc662462792da 0xdac4fb4645937e 0x1a26393839505ee 0x189a3f0c7e10efd) (w 0x1442313c2fb0796 0x38ca288c63b0d46 0x2e2c0ef44e589ca 0x21c660e88168fd3))) (q (q (w 0x189244dc3f51af9 0x16b2453c05d00aa 0x3302455c0c90196 0x279e40b88f78992) (w 0xa7a1fcc3f91b75 0x1aa434d82d91166 0x24560af89149167 0x432518c1851a81)) (q (w 0x6a40f14a5b9606 0x2c0e01b833a9513 0x76a5c3c4c90e09 0x334c2a24b8b83ca) (w 0x16e45f38d6c9757 0x104420d85a897ab 0x2f7e0d989ec8b53 0x4325f3cc470b4d)))) (q (q (q (w 0x26dc3f64c4781ae 0x334e3a88c7098e7 0x11ca66eccaf0b05 0x22143718cfd824a) (w 0x3494070887c9a83 0x35c63718c7090fb 0x1d826bec18719b9 0x334c422476186de)) (q (w 0x361c3b04d8b9066 0xf8c2614da586d2 0x1cbe062872e9b77 0x2a7a6e3c15f0919) (w 0x186441f4a9f87c6 0x349c4104dc9902e 0x24940a6496392c6 0xf960fc83e4924b))) (q (q (w 0x29ba693c1f914dd 0xbdc5e94ded8a9e 0x37c613c862897a7 0x37d630d861f1041) (w 0x38be41f86151075 0x38ee431861510bd 0x38fe4198617107d 0x21626ddc1671b75)) (q (w 0x1e02720c85d0c2a 0xa7a721c6150762 0x234c4104e45824a 0x1a5e08d869691a7) (w 0x20dc3f882751c1d 0x21b2723c83f0f22 0x247c3b84e498232 0x1a1e5d386869c97)))))) (q (q (q (q (q (w 0x1f7a726c1a9055d 0x35c40a747df8312 0x29a402d8de29ae3 0x378c3434e4f9192) (w 0xacc6074687974e 0x1dba6f1c2d903ca 0x356c40f4e5180ea 0x378c16e4e538f52)) (q (w 0xb0c52f8bd89bc7 0x29a402d88c894bf 0x9a410289aa97b3 0x26ae0c38bbd04ce) (w 0x95c004802103c5 0x846164e558436 0x395e67588a8985b 0x233272cc11508ed))) (q (q (w 0x6e44324dcf9b9e 0xdac5a04e5b8c36 0x39761ea85831576 0x11d272fc91113f1) (w 0x3986599833d0dc6 0xe6417f806d12e9 0x7245fe4e63872a 0x156c56a4d679ace)) (q (w 0x24aa733c9131ccb 0x9843fe4e6981c6 0x359e6b38e669cd7 0x7a733c55b0c05) (w 0x399a736c06d03be 0x28441f089130b7e 0x11645a54d679ace 0x39be0fb801e9697)))) (q (q (q (w 0xe22738c1f3003d 0x862383c3070e0e 0x27cc5744e7380f2 0x39d6494842e95d3) (w 0x2c0a73bc307085d 0x284454643198632 0x356c3d34a8d890e 0x542581c805101a)) (q (w 0x77a4b2cd3312ca 0x12c42fb4d5b9abe 0x356c0ed4d5f8c22 0x345273cc1ad1ab7) (w 0x2eea73dc14d110a 0x5ec1904e7d8586 0x39f60d48e7c9cff 0x216c668807512c9))) (q (q (w 0x25963bf8865107a 0x2f5625684b117a9 0x59473e85c30c26 0x2eae0da8baa9d03) (w 0x111e223844b0d71 0x38b2225c3db120d 0xb64134890783ca 0xe2c25e4e8385b6)) (q (w 0x6b426b45f18be2 0x7c43ef81db062a 0x2f0443d814e9d0b 0x35cc2614bc1822e) (w 0x241e48382da9ae7 0x3a1e1d0847d0949 0x18ba744c1eb0efd 0x1c07d4e8b81b6))))) (q (q (q (q (w 0x2e43574e8d8006 0x156c56240b98806 0x3a3e2df8ad6958b 0x3a4653e81c91479) (w 0x36c08180ad0299 0x3a4e1ca883c815b 0x131274ac66502a5 0x21a274bc1631492)) (q (w 0x2ada72dc6171cb6 0x2140044ab7850a 0x33b274dcdaf1d33 0x18446774e9d8436) (w 0x76c6c981e299df 0x11da6c9c1b304ae 0x6147134e9f96ea 0x1452750c26504c2))) (q (q (w 0x306a49acd33126a 0xbfc4388ea3830e 0x2eae5d38baa9d4b 0x10ba753ce7502a5) (w 0x18cc493824b183e 0x39c45374c1f8c22 0x160a755cc551d53 0x37d47558ead9ce2)) (q (w 0xe3424c4eab9032 0x6fc757c01f125a 0x2b1475588191bea 0x3aae40c8df51d56) (w 0x187c30e8ead108d 0x24b400f4eb19d56 0x16fc4758eae9d67 0x1874423896b092a)))) (q (q (q (w 0x3ac4755861f06de 0x211456c88329d5f 0x16fc1fa89bf1376 0x2b74301884909aa) (w 0xb4462b88431d5e 0x3aa462a839f1b5a 0x187c4b5861d108e 0x211256cceb11d56)) (q (w 0x2d9c2818307170e 0x36b40df85811086 0x21ac4dd8833038a 0x21242d785bf07ea) (w 0x11e456e86090c06 0x1874423896b15b2 0x2b66755861f1d62 0x36a25b3c06d1b41))) (q (q (w 0x211a62bc20f022e 0x2b6440c861d0ab6 0x3abe1078da89d57 0x184417f84f91839) (w 0x3aac2ad8df49d63 0x14c440f4ad995b2 0x37546208547098e 0xc0456e85b90ec6)) (q (w 0xfb441188710612 0x249c2158093085a 0x184432e865f0e2e 0x125c40b87c31036) (w 0x1b741fd4eab95b2 0x20744388b869d6b 0x49408c8128970f 0x3ade0ed801e8253))))))))) (q (q (q (q (q (q (q (q (w 0x16bc28e83f5170d 0x181c40f8b831046 0x7342aa855f1ada 0x258c2818ad9092e) (w 0x207c0548e4a970f 0xce40e48555039e 0x244c25684ab0f52 0x125c40b8b87091e)) (q (w 0x1bda5c3c82115b2 0x72c0544e4b8762 0x280438241cb838a 0x208c26a83f5114a) (w 0x72c3028c390b5e 0x20744388e4b0ee2 0x1ea428e83390232 0x244c24584ad0956))) (q (q (w 0x2b6424b8817091e 0x258c5c388210a06 0x1a3c63484769403 0x10bc75287d69d73) (w 0x814263826101b2 0x2774722858f0fda 0x1b9431c89271346 0x20041fa8eb90dd6)) (q (w 0x4a42d785ed1046 0x180c56e82b3058e 0x258c5c38a010c12 0x280656c84970c22) (w 0xfd432e895b1d71 0x1dc42de882315f2 0x4a456283e71422 0x125c40b86090c06)))) (q (q (q (w 0x2ba44524b8795b2 0x1d457c8e530cbe 0x1ea408c8497102e 0x349c00f4ae995b2) (w 0x20744388ae90ee2 0x123c489848b0a36 0x2b6424b8b8708f2 0x28042ad8a010a06)) (q (w 0x1e341e98b329403 0x1fb42c782890e76 0x2ba62f989a70b5e 0x12a44fc85ef133d) (w 0x131c2c384d715d2 0x13fc0bd88171d62 0x21c43088a0105fe 0x284a4cfcad9092e))) (q (q (w 0x22442f9868f0862 0x18444cf88230b72 0x125c43882ff1402 0x1164146489195b2) (w 0x16e42d385f3049a 0x22441f683f51046 0x184417f887109fe 0x22465008ad9092e)) (q (w 0x38424cfc4311255 0x256c34784731d72 0x208c1fa842f0dae 0x22444cf85f30b72) (w 0x280456c84970c22 0xa243f648918f52 0x267e07180f30f1a 0x12ac5c348919122))))) (q (q (q (q (w 0x156c5008ad90afe 0x2244574c9631427 0x10bc4ae868e9123 0x208c26b83f51d62) (w 0x280456c8497102e 0x38c7558b3292bb 0x12a422c844f0f1a 0x284c4b185f90862)) (q (w 0x2b6430887a91122 0x124c4fc48919402 0x2e1e30885f91427 0x16e45e3899f12b9) (w 0x18445c38a130be6 0x224456c848f1402 0x3664304489195d2 0x20043d4848f05a2))) (q (q (w 0x224408a81250232 0x3a7c2c9489195b2 0xd146b6886507ea 0x156c42f89631076) (w 0x331c08a8205178e 0x224430e8497055e 0x18240e186070b5e 0x21624aecad9091e)) (q (w 0x132400f87fb1a6a 0x275c4d185311792 0xfd423b86e70dca 0x35b442f8865068a) (w 0x258c41d880f178e 0x151c448861d092e 0x123c30385af0c12 0x203c0928ad912ba)))) (q (q (q (w 0x156c4ae88910c3a 0xb4456c848f0c12 0x11dc0d18a4292bb 0x28062648862933f) (w 0x156c3048ea91225 0x2ba62558ac49427 0x16f42638aa110d1 0x2ba430185af114a)) (q (w 0x2b1450883db092e 0xe141a2886295d3 0x19844d988ff15d2 0x1e0403a8af90cba) (w 0x20fc562839f07ce 0x284c0e68b87892e 0x284e30c87bb0232 0x284a693c6e308ed))) (q (q (w 0x2b64448895d1ace 0x35c403a877c9427 0x7240e7885f0152 0x244c2f983390aaa) (w 0x12a425684ab0bfa 0x125c41d861108f2 0xcb419380a29b33 0x2be427c806d0efa)) (q (w 0x21641e9851d029e 0x1cd423b84c90dd6 0x73c42f84d7068a 0x157c17e85550392) (w 0x16fc2dc886507ea 0x151c6cc8a0d0b5e 0xcb624b883b0c22 0x58c01a82890221)))))) (q (q (q (q (q (w 0x3643cd87fb0efa 0x53459986fd15f2 0x1cd6576885e8abf 0x11cc19e834508f2) (w 0xf742624a0d88ee 0x1df448982fd02c6 0x2ccc57c855f0f36 0x131c29e885e87bb)) (q (w 0x11dc2c7833d068a 0x1e6a2afc95b1366 0x197459983dd08b2 0x16e443283f50abe) (w 0x1bda2afc5af0b7e 0x1df409b82d70122 0x72c32a86a3060e 0x9a432e865b10b2))) (q (q (w 0x17dc1ee851d0672 0x12ac48982b30be6 0x11e424384a9095a 0xcb42af86030c0a) (w 0x36fc3db89631076 0x125c308895d1426 0x246448861d15b2 0xd4a16bcdc10a99)) (q (w 0x171c559454d86d2 0x2576621801e9123 0x2da2509c0910c25 0x5a24b3c07512ce) (w 0x187440c4ab38512 0x181256ccdf5108e 0x26fc56284d50b2e 0x144c3448a6f037a)))) (q (q (q (w 0x2443a4891313c6 0x25644b1896b07aa 0x1864434459792d6 0xfd42d586899046) (w 0x156c2cb4c4387da 0x121c5c1459792c6 0x2b641e783c905fa 0x37062df88ea9b33)) (q (w 0x36662cb8d991376 0x3846421861f1039 0x156428f83551575 0x28f42c18585025a) (w 0x219430e88229c8b 0x3cc1fa8ea69d3f 0x2d92752cc070ff6 0x13b40cb842f002a))) (q (q (w 0x1ce41a588ad0dba 0x13242c7871b0e6e 0x20b4428885f10b2 0x158c69d40158f9a) (w 0x13242c787050e6e 0x5430e881f103a 0x3a7c47585af07ea 0x2418d80ab12c2)) (q (w 0xbfc5578abb17ee 0x1744096872706aa 0x12f424584790342 0x6f46cc8e4515b2) (w 0x1c9a00ac0910b2e 0x122c00a812d97ea 0x36647228ad9097a 0x562cb8091037a))))) (q (q (q (q (w 0x1fb4382c0f31a81 0x1fea38dc4791002 0x1c6c30e880f0e0a 0xfd400f8479036a) (w 0x25642e385c31d3e 0x542cb8091097a 0x370417e470595b2 0x1c1456c83cf0792)) (q (w 0x29f457147058b2e 0x23ac2df89bb05fa 0x165c2a78c9f0122 0x315200ac0150e0a) (w 0x207a382c1c9038a 0x7a571c8450c3e 0x184c2e38b659ab6 0x1c1474780150122))) (q (q (w 0x165c1e883cb05fa 0x156428f8b428e0b 0x36042c18a3d0b0a 0x15ec2f686049687) (w 0x24456288c51686 0x1fb22bdc5970e0a 0x2b52462c7f30c3e 0x2cfc4df835506d2)) (q (w 0x327c53e8abb09aa 0x1c142bd894d0ab6 0x15ee00a85970122 0x6ec02780530731) (w 0x17ec67f85fd03a2 0x130c39389130656 0x6ee25e848f0916 0x17f40e8805100d5)))) (q (q (q (w 0xb1c15785c70bee 0x5410181bb1842 0x24425e848f0916 0x165c4a6857b15b2) (w 0x3a9430e871a8377 0x63c61089ed00da 0xbfc189852b0656 0x540dd87271226)) (q (w 0x3a7c1fa848f0916 0x15ec0488ad9097a 0x6ee2cb894d09ae 0x244c4e7851709a9) (w 0x540dd85550a7e 0x2442bd8ad9097a 0x2acc0ddc597129a 0x2b6425e848f0986))) (q (q (w 0x80e04885970af6 0xc4e2dc85c30b4d 0x11cc1f683f51d3e 0x19746d4895b040a) (w 0x80c3f686fd0232 0x123c23c85970f52 0x15ec56c8091097a 0x203a101c1bb04d2)) (q (w 0x30843fd8e9f18ae 0x284c13485c70b86 0x6ec101861d0f6e 0x165c04884bd091e) (w 0x562bd8ad9002a 0x165a0ddc20f101d 0xf2417e848716ee 0x15ec56c8015079e))))))) (q (q (q (q (q (q (w 0x46469386fc802b 0xfd45518e9e8407 0x34640a843c995b2 0x212430f88228a2f) (w 0x258c22a8ad88a57 0x218c30c881e8af7 0x244440857a8b2f 0x2ab400f45fb802a)) (q (w 0x1c6e0f1801e8e0b 0x2ace3cf86190f19 0x10c422889750f3d 0x160a56ac61900da) (w 0xbf42ac8377038e 0x25d43c643779226 0x10c41bb845115aa 0x1b450582ff002a))) (q (q (w 0xf5404885fb0732 0x112c17e437792d6 0x282e1ea844f1576 0x17ec1bb8e911575) (w 0x2444804ad58122 0x156c6d6860c96ef 0x544dd841710e6 0x90e00b824297eb)) (q (w 0x346428b89290855 0x7c4e0862500da 0x10c42e38a1b0afa 0x2fd44dd83cb153a) (w 0x282c29583f515aa 0x24400a85fb06ee 0x170c2d145179426 0x2fd426985170afb)))) (q (q (q (w 0x26ec5f18417081e 0x541bb8ad50796 0x145e48d8ad886ef 0x10c430e8e630f19) (w 0x113c048851708b2 0x2b642fd8963002a 0x398c3cd492986ee 0x113c22c85171252)) (q (w 0x2441bb896315b2 0xdde2fd80150862 0x258c31383d51681 0x113c56c451792d6) (w 0xd3c5f182fd12c6 0xd3e1bb85fb002a 0xbfc27385630a61 0x1b6c4d288ad13ae))) (q (q (w 0x38c35a842b00da 0x2b7474f83f50992 0x27e43c68b3f06d6 0x2b6441084590422) (w 0x207419e84310122 0x17ec00a83771762 0x39722b1c34f103e 0x7c2fd809103e6)) (q (w 0x27062b18929869e 0x282e59f891106a9 0x541bb8bb10122 0x2b562b1834f0bf6) (w 0x5bc250813f0f51 0x14c453878d1032 0x106422983550006 0x2b541cf88b50796))))) (q (q (q (q (w 0x2ec404885631382 0xd3c2fd801506ee 0x17ec048834f0a2e 0x189c5a0405386ee) (w 0x25ac4b183d5069e 0x4fe1bb85fb0122 0x203c2d782c90c09 0xf4c4d988850b1e)) (q (w 0x38c04986df0dae 0x3a7c1fa84c902d2 0x24a442c879b10be 0x27e449f836b15ba) (w 0x10c40488bb1069e 0x14c30e83770bf6 0x246c09f801508b2 0x4fc2fd8015089e))) (q (q (w 0x2aac06e824282df 0x249c4d1809307f6 0x151c50d40dd87ea 0x132406e87190a62) (w 0x1e4c01e857d0a56 0x105c207845306aa 0x10c445a83cb07fe 0x2b6409f8619067a)) (q (w 0xddc3e388291c22 0xd3c42284d3002a 0x282c0b780530c3e 0x5bc56c8bb1069e) (w 0x17ec00a8091027e 0x2b14303405386ee 0x2ec42ac82fd082e 0x25ac56c8bf514fa)))) (q (q (q (w 0x14c1bb85fb002a 0x1eec30c87a881bb 0x113c7338962827f 0x37400a8417082a) (w 0x2ec457b896282df 0x258c23183d51492 0x3741bb85fb002a 0x1874400401582de)) (q (w 0x18743d4416f901e 0x340c00a42438f6e 0x1e3200ac05301ba 0x3a7a029c79b0c3a) (w 0xdac0368add0d6a 0x39a417f8395116e 0x112c12180530232 0x12f4218844f13f2))) (q (q (w 0x54260816302ba 0xbec23140dd8122 0x278c5f0434f85ee 0xf2e04e88b686ef) (w 0x258c1a7855b06ed 0x13040b184bd01ba 0xd5206ec0150122 0xbe417d8b3f17c6)) (q (w 0x130425e896319aa 0x266a1a7c0dd0122 0xd3c23183290796 0x13040b184bd12c6) (w 0x3a7a1a7c0150122 0x33541b58add07ea 0x289432f89270856 0xbf40ae82430232)))))) (q (q (q (q (q (w 0x14c0718455089e 0x397c218801502c6 0x12f426080dd069e 0x399456c40dd8122) (w 0xf5c56c40dd81ba 0x7a1a7c01507b2 0x2441a78b4303f2 0xdde4b58ad9002a)) (q (w 0x160c289809d0735 0x121c653801e813b 0x122c2a787270656 0x244c4408903013a) (w 0x541a780dd06ee 0x3364146409d8122 0xfd474f85b9129a 0x19744ad847307da))) (q (q (w 0x14c4b18479144a 0x258428e8bb28797 0x28a41fa833d1d3e 0xf2c071816f1a82) (w 0x15ec54f80530232 0x2744b182fd0486 0xddc243848b091e 0x5404880dd08f2)) (q (w 0xcac3934015869e 0x205c30f8832813b 0x2d3436d40dd802a 0xc1c5b885150a8e) (w 0x68c16b434f8992 0x2b64218834e85af 0x1f54295434f81ba 0x1ea21a7c96b069e)))) (q (q (q (w 0x134c1a743778c3e 0x23ba1a7ce1115c6 0x25ac048834f0062 0x240426b403195b2) (w 0x171428c88ef1266 0x25ac00a80910062 0x2d84708403195b2 0x374218854716e2)) (q (w 0x541ef8be315c6 0x103c20b857d0a56 0x25ac56c803110d6 0x2b64018886b1436) (w 0x135c5bb84d2869f 0xc41ef834f17c6 0x7cc56c434f95b2 0x16042f586e087bf))) (q (q (w 0xd3c1f4837107be 0xc4439832f003e 0xc600a896b15b2 0xcbe01889f90b2d) (w 0xc400a89f91b91 0xf7e6b38688869f 0x207430c89f910b9 0x286c5d643e98062)) (q (w 0xc425d84b50122 0x27445f344198ab6 0x1fb2229c5ab0b4e 0x1ffa231c78d01ce) (w 0x118c30c879f01ce 0x1ffc1b1824688c7 0x31cc12344a1904a 0x1a4c25086190fda))))) (q (q (q (q (w 0xc1c231842d0dbe 0x284c2e485cb07d2 0x105c2188453040a 0x2f8c1a78451081e) (w 0xd3e018844f05f6 0x10541a7855b1725 0x31ca1a7c031089e 0x11e4237440f86c6)) (q (w 0x1b5c2a3895b1726 0xd1428a8b7107ea 0x546e4843107d2 0x122c48e43e98b2e) (w 0x1ffc30c87ec88a7 0x1b7c34982490943 0x5ec20784630126 0xca459684fd0b9a))) (q (q (w 0xbf452484d7066a 0x542298be307d2 0xc41ef834f0862 0x12d601889f907d3) (w 0x106425a848b1221 0x20721f4c03107d2 0x2b1225ac85d0c32 0x12ee2ad86090832)) (q (w 0x310a27ecb7707d1 0x10b43de86df174a 0x172c250840f08c6 0x12d418387210ec6) (w 0xcbc1a284fd09a6 0x122c22b8ba1066a 0x372425d84791226 0x10641a783e91ace)))) (q (q (q (w 0xcbe0188431002a 0x2442e1875d17fd 0xc41978963089e 0xb44303434f8a52) (w 0x14c599824307d3 0x113c17e848b08b2 0xc4197857b12c6 0x542e289330bd6)) (q (w 0x216220cc32f12c6 0x166443884638c3a 0xcbc218801518c6 0x2dc0d244a1868a) (w 0x1cc429b829d0022 0x132418384ed0082 0x23fc41688591816 0x26cc36d89d7115a))) (q (q (w 0x10ac36b895b08ee 0x207214ec34507ea 0xa7430e856916e2 0xf4c47f84190942) (w 0x5421586df0db6 0xfd429484d70862 0xa76197834f1d3e 0xa721a7c4631039)) (q (w 0x258c22c805301c6 0x20ea14ec32f0062 0x106600a88170c3a 0x187442f85531571) (w 0x113c17e848b0122 0xa74018857b12c6 0x284a231c32f0832 0x122c2a986030bca)))))))) (q (q (q (q (q (q (q (w 0x15ec4b1844f05fa 0xcbc20c829d103e 0x12fa018c4630062 0x11ca14ec48f02ba) (w 0x256c599878d0912 0x24c36f86d707a6 0xcbe08c809107ea 0x147402988711cd1)) (q (w 0x2b644b18015153e 0x2812231c0910062 0x16e42e18463166e 0x4641978e9f12c2) (w 0xc4048829d0486 0xe12197cad912c6 0x249c47f842b1882 0x197c33083090602))) (q (q (w 0x118e03a815112ce 0x206c19787710762 0x207a197c8210f86 0x564121891f15da) (w 0xbf425e84bf06ce 0x24d41a7845b1226 0x2b6404883b100ea 0x16fc4a68e9f1042)) (q (w 0x38c3c682890bee 0x3cc3f685c70062 0x244a22dc963065e 0x116c3b88d6b153e) (w 0x24419780e30f1a 0xd3a197cad90062 0x15b459b84c709ce 0x1e41c385c317fe)))) (q (q (q (w 0x31fc62084211d3e 0x27cc47f8aef19fa 0x197c330816f12b6 0x14c59983cb0cba) (w 0x244c243831b153e 0x1f0c40d896308f2 0x90c08c832f1042 0x2440188ad9053a)) (q (w 0xf2e19e8aec82df 0xf24347845b88ee 0x2ccc32e895b002a 0x12f46b58c4d00a6) (w 0xa74121811902de 0x5be56c80310122 0x247c59883cb103d 0x5bc3b888210232))) (q (q (w 0x1bbc24284728797 0xcfc51986ad023e 0x12264ad88ff070a 0x197433084210612) (w 0x110421b815112ce 0x90c0ac805301c6 0xc404884bf0796 0x1f0c40d8ad91bea)) (q (w 0x20841d8832f102a 0xf2e0b7877100ea 0x392c59e84211675 0x11e424782430232) (w 0x5bc3b880750796 0x5be4108ad9065e 0xe0a197c979003d 0xf2e18383f50bfe))))) (q (q (q (q (w 0xc241808c411419 0x19844ad88ff070a 0x1d459e86f70cba 0x5643be82431b7e) (w 0x187442887cd1ad6 0x12fc25e839f02de 0x128656c80910062 0x198421084370911)) (q (w 0x4c45b484630cba 0x37d40b480e300ea 0xe7c428882d0f9a 0x24401884bf097a) (w 0xc24250805315b2 0x5bc30e877d0602 0xcf41a287348843 0x2ccc32e895b08ee))) (q (q (w 0x31341218dbf0792 0x5bc30e8421053a 0x2b640488031097a 0x2cca210c4a100a6) (w 0x90c1e480e31cea 0xc425e829d189a 0x259a1e4cad90122 0xf243be848981c6)) (q (w 0xe7c0b7861d0842 0x2b640488031097a 0x65a029c4a100a6 0x168c388834f098e) (w 0xc242dc85c31baa 0x310419f8e9f0d62 0x217c1f683f507de 0x27cc528847308ea)))) (q (q (q (w 0xf7432e865f12b6 0x258c2e880311b7e 0x11e4428882d0f9a 0x1874489831b090e) (w 0x14c247824302de 0x240c6c1405395b2 0x65e003835282df 0x25da121c015179d)) (q (w 0x12e45aa434f8b7e 0x18643b843c99226 0x56409f43dd8f02 0x54459e80e31566) (w 0x2a841ef413f92d6 0x2d6454985af098e 0xd142cb854f1392 0x19844d988ff070a))) (q (q (w 0x12e4508813f0cba 0x5bc00a839f07b6 0x244018805312d6 0x131c43b84b487b7) (w 0x98c5ac8b9d0a06 0x121c00a854f0792 0x4fc32f89f30916 0x25ac0b783db097a)) (q (w 0xf7e048803100a6 0x394c52886190f75 0x19744ad83df0b2e 0x12f423c848f027e) (w 0x14c4b5816f07b6 0x28a09fc0910062 0x160c4898339039e 0xf9c0fc84bd0b0a)))))) (q (q (q (q (q (w 0x1b403a801f07ba 0xc4048896b027e 0x14c6b380a380a6 0x11dc0a4842e827f) (w 0x1b14363895b124e 0xf6e1a283070b32 0xf763ba861f0ee1 0xd142be83cb0a55)) (q (w 0x38446508ae309a6 0x21ac2df8e8f0822 0x14c0518031073e 0x2ce429543cb88f2) (w 0x134c17e84110afa 0x140c28f85fd15c6 0x1d842c18d811c22 0x11e41e58a3d0b0a))) (q (q (w 0xf2e02981f90146 0x14aa1efce0300a5 0xf6c1f683f50afa 0x27247088ae309a6) (w 0xe7c43585bf1d1e 0xf740fc83cb07be 0xc409f8075003e 0x4fe03680a300a6)) (q (w 0x12221e5c51f0b09 0x2a3c02943db860e 0xd14264870687bb 0x14ac26a824315c6) (w 0x1464708855b15ba 0x4fc05180530a06 0x4641bb898c87bf 0x258407a852a86ef)))) (q (q (q (w 0x256c051803107be 0xf741bb814f0cba 0x2bb457143dd827e 0xf761ee833d068a) (w 0x3cc1fa83071ce9 0x14ac2e388c517b6 0x384409f89610be6 0x28c018805315ae)) (q (w 0x11d4634860487bf 0x1974571895b0a9e 0xdd41bb814f1ae2 0x28c02983df0a3e) (w 0xf7e1ee8479027e 0xddc6d28d7115c5 0x4fc029837505fa 0xf7c1ee85bf08f2))) (q (q (w 0xfd452e43778146 0x90c6c384c7067a 0x17f42d784791866 0xf7c2dc852b07ba) (w 0x14c05183770a3e 0x242461f8d568487 0x2b8c6b88115024a 0x18041bb8bd30486)) (q (w 0x14c1ee847907be 0x31bc301413f827e 0x244c5088bfc8487 0x4fc2ad80a3090e) (w 0x2442ad824300a6 0x14c051813f0062 0x49469388d880a7 0x24412140a387ea))))) (q (q (q (q (w 0x546e480dd0062 0x10642ad80530832 0x7cc2c2413f80a6 0x4fc489851f0972) (w 0x374048803102de 0x14c20c80151b92 0x7cc3ed4015803e 0x3a42018c55b11e2)) (q (w 0xc674780311376 0x265a029c55b1d59 0xfd42174091802a 0x54364881881bb) (w 0xe7c1598015160e 0x2e1209fc05307aa 0x1b4c4e5416f802a 0x26ec09285bf0bee))) (q (q (w 0x5bc16388071092 0xacc09f8269129a 0x14c1ea85d1002a 0x201c3a787ae827f) (w 0x31520b7c0151032 0x14c09f83d10ab6 0x90e3328e7a827f 0x4fc23c8d791471)) (q (w 0x153c62a413f80a6 0x14f41b388a486ef 0x9a45af8b1886cf 0x1eb21eec5c70bee) (w 0x1f6c0f98d570e9e 0x30421efc63b0d46 0xb1c3ed841983e6 0xf7e1ef88050843)))) (q (q (q (w 0x156c4df8da51529 0x20cc2238c6a8913 0x209c30484791226 0x1f1413d86310ab6) (w 0xbf41ab883504ee 0x9a40c7851f0b7e 0x5440b83dd07be 0x39fc62944a1827e)) (q (w 0x24343ed89f30c26 0x20e426484a1038a 0x147c38982fd0912 0x9ec13b818f0c62) (w 0x15842e883df04d2 0x171c41b87c5106a 0x16e426a883d0b7e 0x4fc00a881707ba))) (q (q (w 0x5ec64742778062 0x132448689f309d2 0x268c486427b907a 0x108413d43df8b22) (w 0x147c17e84891072 0x1e44144818f0a06 0x16fc2e3883704ee 0x205c1ee85b909aa)) (q (w 0x9de09f80150062 0x1fc448689a31be5 0x9ee00a813f04ee 0xf7609f83f51079) (w 0x2a9a210c2c70c0d 0x11e45a484a1822a 0xf742ca82050842 0x5448689a30b5e))))))) (q (q (q (q (w 0x4fc41e827b100a 0x9ec1fa8bc284f7 0x9ee09f883d002a 0x33458c82c70445) (w 0x16e42e185a30b4a 0x132413d40cd84ee 0x14a426980cd107a 0x336018813f106e)) (q (w 0x4fc0668bd11071 0x9ee15982d884ef 0x13544a68c3904d2 0x33441c854f04ee) (w 0x4fc40b863b0d46 0x2f0a018c0150062 0x33641e83f50d4e 0x13e213bc1b51bc5))) (q (q (w 0x2e2a193cad1064e 0x14ec3f88575030e 0x20f40668df30a8e 0x24344d184c709a2) (w 0x78a1eeca45133a 0x151c62a44218e2a 0x68438685330566 0x18dc4028a350842)) (q (w 0x38bc3ac8717119a 0x25c440b44219072 0x1fc4690826904e6 0xf74210817b030e) (w 0x131c1cf883f1076 0x24343198805024a 0xb6a1eec01f1c5e 0x3134159877303d6)))) (q (q (q (w 0x29645498609102e 0x12ac24b883b0a8e 0x205c1398d208843 0x5ec0c382bf0fe2) (w 0x7940d081db181e 0x1a8c21085750a66 0x18ec3198717133a 0x135c4868759148a)) (q (w 0x38bc41f883b1072 0x12cc1ee84c7073e 0x125c3ed86110956 0x125c30883dd1736) (w 0xc9a1eec4b30956 0x125c30883dd1902 0xe7c71788ba864f 0x20ec19388370a0a))) (q (q (w 0x3321eec497107e 0x2a8c2a3883d0992 0x20e4522899d0ae2 0x1414255839f1c5e) (w 0x20fc41d8327106e 0xd9a066c497189a 0xe7c71780cd148e 0x20ec19388370a0a)) (w 0x66c497107e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(10,1572993),(13,127242025229758921382625287),(15,174),(20,184101253368418386973085177396220970347081341590511761),(24,1121528812863488078),(28,55616491349509745386061958),(29,53198639705774138227523718),(31,38690090848694061415014456),(35,16376496321),(38,128451098641342737766514699),(41,1974480),(43,96768768655499),(52,112710479200404),(57,12322888955985366491143),(63,614090803521227667738425557089),(70,2028404384167974967734208441761807),(72,12885082126),(73,188024206589974),(78,70730757630107635750109385),(79,128657693171867),(81,63226885136398),(82,222109201014823),(86,10552798666439797186579),(92,16617236416925606785221221818539524102),(93,65289816507427531120648328),(94,134700644655253),(99,116009685147786),(102,614090803373667247942897115214),(103,12618662943984819306518),(106,203417369329699),(110,188024206442518),(118,1504253408134668358),(122,190223229730842),(137,1292591922296774670),(144,14351864159359312551942),(147,14942159969718018203654),(148,105565800366107),(150,579425762153675467284199104716),(159,1121528812863611072),(160,16711925943),(163,68010268667061703579771020),(165,3947963563176689319950),(173,1117014766332076160),(183,96722330575308749361905720),(188,1819509228529057826),(192,1324087979945549830),(193,1324114368224616454),(197,9076838516946373910663),(198,1558296054108479517),(199,1121523865061097655),(203,113263389532307),(210,2435231450148756340742),(211,163834346430474),(219,1058470170803429515),(220,16712081601),(221,8855274888140710928435),(229,936852637080494216),(233,7121289990348647784615),(238,792729752825872427),(246,33853612532238480144875536),(253,12953297041),(257,45084943245341),(264,1121520016837714127),(266,1338782651207984607975840436797446),(267,1666395091227172914),(268,282270278373146871828672757766),(281,25942769225122153660684405521167855167062856146970),(282,10200997911),(289,102265051414550),(296,9113538351959217987754),(305,1085496718383653076),(315,96722736381154323641933880),(317,1441255793197850680),(320,13282196222757367775281),(321,247607352773361936419373989912),(334,1013431976445845649),(350,30225396254380090307395612),(363,18611402988577760685609519626504519686),(377,36574175493948582008651855),(378,62478746394127924395127306217507848288),(389,284756435243643170799032221702),(391,103375185313602399072010312),(393,136905506832562),(394,9076838540037661704326),(396,4706088545754927845858888861745286),(400,891425031574052344718489354278),(403,74962256293717613364256846),(406,75264487775642868421361690),(407,127558852591799),(409,12550643851),(422,12175328513094859710474),(423,136905037193429),(433,1116992773347090489),(442,14832697501),(443,1085496716839944380),(446,12765561274708250542095),(459,74961887318280646809354337),(474,1117024664016519257),(477,62871558931738411075223692),(480,2271877492634163252127011237855298),(483,2271877492634163252125911457742864),(484,73148904475798215396540577),(485,1121528812326690992),(486,116562259992721),(489,3547423),(493,463914747386077201),(494,74962256266694915147808816),(495,576524531696156722),(498,1085494517279613073),(500,16376365213),(501,6973711533054597242934),(508,2332724717515814161207132285911046),(509,188024206590022),(514,112443752355270242096021554),(517,1058448728716075162),(519,1116998272919207993),(521,1108019114163978386),(524,132503769145519),(527,85772310036623),(547,123314123386405014953541657),(549,1121528813870391501),(550,9150422813660022513722),(553,1117025764669923533),(557,1558374678451077146),(558,16376103089),(559,75264709168096400438132888),(560,136354476007576),(561,30226392477654105429557265),(562,2596448045215476163395107301294146),(568,157235196149771),(580,132506923581645),(582,9187491980683265704093),(585,1679517),(591,8296332496021207130562548075782162),(592,12550815771),(613,194620672491619),(614,194621209362531),(615,194621209395299),(626,6936818045462168944774),(633,128106460790951),(643,11806492734451232350225),(648,8117143919710865727544),(659,9150693078025170075814),(673,132506721845329),(677,13355924648406880313355),(678,121509860958346),(680,1666430276136091730),(683,129206375235754),(686,136905372631185),(687,5050926654472772825349601643175962),(690,576523981134954575),(700,133606435250378),(702,1121530463943147730),(708,6899906528621179781254),(716,1504261106326700111),(718,74962477695182193261486278),(724,9076892583234197168306),(730,1675403390463148084),(731,1675405039931916340),(747,911162559004888571988586995760),(753,9150675060877478756552),(756,15089733922307694616582),(760,4868355252944976587552792249835663),(775,3539072),(784,14905550241887463145536),(785,14351864145614343323654),(786,8486502186836680622214),(788,1747451634491129890),(789,282280554242613596177530372114),(790,14942159955973048975366),(791,15089733908562725388294),(792,1842027226665910306),(793,3449143),(794,38689795660247138023440432),(795,3514655),(796,3547451),(797,3383424),(798,1769969632627982370),(799,111225898316026437949849648),(800,32040223802813237847932938),(801,3186959),(802,1117025764670005474),(803,3481873),(804,1823994135250690054),(807,3449113),(808,3514649),(809,3547417),(810,3416349),(811,3514653),(812,3547421),(813,3383583),(817,1013422079767593088),(818,2351232),(819,1805998429646946338),(820,14499591248083033849922),(821,3187043),(822,3187015),(823,3186983),(824,16309272759),(825,3689610052110486142986),(828,1094477526137757862),(829,132506990280785),(830,9187564043226314096814),(832,2711851),(833,9187586566172521988309),(834,34458075451054643992657938),(835,8965964399368870273158),(837,3088695),(839,104580717400739001540280346),(841,3547447),(842,1108019665061036253),(843,1022612830390735940022195150877),(844,3416379),(846,129207784136843),(847,30225396254379540551581724),(848,1544798451580813394),(851,15839494261),(853,3547457),(854,14647165200672710262850),(855,2028448957264014187361744988487686),(856,14942313105852063088706),(857,123709890822301),(858,63227824381966),(859,14942407690241203339330),(860,15052993570294320398402),(861,1121531559494459497),(862,190223229878346),(863,262473514573395310948597170186),(864,1121502422637977753),(865,190221015138363),(868,70375254491216),(869,3514703),(873,4722884429816101527578),(874,360331405865205774),(876,4722884450159281504278),(878,3514711),(881,2842911),(884,3514715),(888,8302034751047790559389),(890,9597616153),(891,360331405596770321),(892,576505837582368838),(894,19193585693),(896,609139646203506830684535799943),(897,576517382521610257),(898,96768433021074),(900,2941056),(901,200118633341009),(902,576493741612023834),(903,1108019114164330709),(906,19194306586),(907,3416427),(909,11409866894),(910,11806492703664504217625),(914,4132561606655254790178),(915,8634076139976448901318),(917,8486502192334641946826),(918,3022976),(919,102266997989527),(921,96218744406158),(926,1121531563520761913),(930,7627097171416228316220263823319101),(932,1085491220020134095),(933,19193618457),(935,11806492703664504242205),(936,2842752),(937,576519582350196815),(938,869298093920854161),(939,134705007132872),(940,3408000),(941,8302039255196167012536),(943,2809984),(944,132505983885488),(945,1108019665061036244),(963,576496490391142429),(977,4722803380417515184157),(990,414376250661453846),(1007,1040428282691068039),(1008,73148904205551995882192912),(1012,6457126115808912089148),(1078,157233853972505),(1079,196819561537603),(1080,1035941176878358592),(1081,14832836817),(1082,999912930287362190),(1084,1860078462305099874),(1085,2629919),(1086,4722659249834464329753),(1087,9150621011627119288416),(1088,1085489570551292105),(1089,1292603466162077744),(1090,19193618454),(1091,1288165845353037846),(1092,102816283074587),(1093,3449209),(1094,3088705),(1095,123157785346075),(1096,1121530462130856089),(1097,1058449279075868826),(1098,38690090862204860565749816),(1099,13872496542763753201752),(1100,4722884455657577693222),(1101,1558308694733742091),(1102,576527279736946744),(1103,106114683740217),(1104,2891904),(1105,70375254458448),(1107,8486502186833526481030),(1108,846779546028261515),(1109,1108019114163789971),(1110,3481959),(1111,1116994972370542650),(1112,544999334170386520),(1113,8681480432176134195632561986166810),(1116,12359895052267089952816),(1117,576522881690370096),(1118,128656485195914),(1119,500915750973232424705161973518060919259202),(1120,32947139744644019104579618),(1121,1058448728514674830),(1123,103366643761179),(1124,1094478076094898346),(1125,4192714342002506581849561790602810795084881954),(1126,3506304),(1127,576491542320398358),(1128,19193618487),(1129,8855301932278463569979),(1130,1107986675684237335),(1131,886439423818548630703670313030),(1132,19193618446),(1133,576493741612089370),(1134,70376865144912),(1135,124523824041332732282282032),(1136,1094477525801844870),(1137,8302034746099316695182),(1138,11437526296992653131814),(1139,136355079839911),(1140,1062978716488294539),(1141,1999019),(1142,38688024574646132289126426),(1143,132506923630800),(1144,1121528814205984944),(1145,2028478670243140771177216585777168),(1146,1121529912845025458),(1147,13355960682153647923242),(1148,1085491219751624864),(1149,102816283861146),(1150,3514721),(1151,3481935),(1152,16309346526),(1154,4722803382616941281306),(1155,96722588793695333129920572),(1157,123709555335328),(1158,3440768),(1159,123708950970521),(1160,9187564037178396377293),(1161,15101305032),(1162,15101075613),(1163,14765531296),(1164,1040432131049119914),(1167,508965587066789905),(1168,199018786103370),(1169,157783609983014),(1170,252231818252861462),(1171,3449175),(1173,48383209455638),(1174,132502896590990),(1175,252231819058167830),(1176,8590385178),(1177,9076843046387410739406),(1179,106115489980576),(1180,12953444512),(1181,9076838516396282732694),(1182,1117015865104736310),(1183,1121520017173250208),(1184,9150593972441799458873),(1185,8301854576272678174774),(1186,3800425639383830544401),(1187,14315123807345938333762),(1188,12953452704),(1189,6936818046562217615494),(1190,136905506881720),(1191,67404551261561588951695506),(1192,16174817464),(1193,14564352146),(1194,136905506963634),(1195,1094504467595583658),(1196,16510623951),(1197,3416411),(1198,1058470171071963274),(1199,75264709154586151379206328),(1200,136905507012824),(1202,73148867559781619311984662),(1204,136355549806721),(1206,9150670554527931408584),(1207,16174817440),(1209,2068998919981883390543564107759622),(1210,48383209447438),(1212,1044962120432017583),(1213,1040432130981970062),(1214,133056342835283),(1215,70373106745392),(1216,8486340029205837258813),(1217,8929061886975671803965),(1218,842269348726947979),(1219,133053792542784),(1220,13208413754460270542886),(1221,8634085096041432768608),(1222,123155772080155),(1223,842269899086741643),(1224,1585329197751664657),(1225,1117025214578606256),(1226,1035913683047768091),(1227,8590114830),(1228,9076640358562769608851),(1229,132505715417264),(1230,3481969),(1231,470968576271451606302033225054781954015238),(1232,15772238013),(1233,3449203),(1234,8634076139426088599690),(1235,41377211416037469320923458104017076246),(1236,999912930018443345),(1237,40878446560143557045317038161464352794),(1238,247607957310063223078670909446),(1239,247607957051741242705001398278),(1240,4464629995739455602702),(1241,3416435),(1242,11745411214),(1243,1116998270905163831),(1244,1121502422705299616),(1245,132505379938511),(1246,129207784038539),(1247,132506923581610),(1249,1058448728581857422),(1250,16376365117),(1251,14764908605),(1254,1666456664482406450),(1255,16712130787),(1256,16577749175),(1257,111830102944390724457275474),(1258,74962330053670659157131421),(1259,3481963),(1260,15906234510),(1261,12685009038),(1262,11585073225236054728730),(1263,14765490285),(1264,4722830402015078047769),(1265,1085497268072218825),(1266,1117027414004564156),(1267,896330855206393169521863557162),(1268,13873000952519625211960),(1269,134155184119995),(1270,8486322025257252274310),(1271,1062978719844114638),(1272,8228076619823156764810),(1273,3449191),(1274,121510599164104),(1275,9150670557827942711496),(1276,136904298930380),(1277,8707727987383154073664),(1278,16175038651),(1279,13872528070710124806169),(1280,9150638968851158327395),(1281,8634112159971199967296),(1283,1914089222441615402),(1284,123709286916303),(1287,9150454358654328242328),(1288,132506252378321),(1290,1013431976446238880),(1291,1094477526070542490),(1292,1013431976714641568),(1294,262466865186225991416331452422),(1295,1094477526070509718),(1296,355825057190330382),(1297,576514084523188246),(1298,19193348121),(1299,1094498968359362743),(1300,50582501416982),(1301,576527280542253112),(1302,70375254491224),(1303,70374918864922),(1304,113811735830663),(1305,247613398214211335395356065798),(1306,1108012515953549478),(1307,252231819058159630),(1308,1999068),(1309,262466865186225991416331493382),(1310,1121528813870252208),(1311,74961702850853658038632600),(1312,106115221397657),(1313,30226207992195121533763590),(1314,3473536),(1316,123709622419609),(1317,132502963167313),(1318,931027632500442595834974445593),(1319,190221686226973),(1320,1558304301116940317),(1321,8965941876972687024262),(1322,1292603468309790800),(1323,157234122432534),(1324,129757137608891),(1325,534854176644378894203255701640),(1327,869297544366358674),(1328,129207784562893),(1329,15772434619),(1330,2744448),(1331,576504187979350030),(1332,1094478076094898330),(1333,8590147606),(1334,70374045958161),(1335,132506990485680),(1336,136349643186265),(1337,1085463728604979342),(1338,4722803380417380696086),(1339,13577312604388730871887),(1340,48383209693210),(1341,1585333595798102089),(1342,1121528814205984976),(1343,614092919657974896442501152946),(1344,9597616150),(1345,70374650331158),(1346,576517383058481174),(1347,8590417942),(1348,102816082608270),(1349,130306356682952),(1350,136905372737757),(1351,16175038621),(1352,70374650331191),(1353,133606502310101),(1355,123708951240857),(1356,16712098014),(1357,16174522461),(1358,136903761952921),(1359,8302034751047320412305),(1360,203417436708962),(1362,576493191252230170),(1363,12550815898),(1364,576527276448301081),(1365,112443752355270242096283730),(1366,792729753094414482),(1367,999913480378728583),(1368,106115422945456),(1370,67103057766469779151585335),(1371,1013416031648407705),(1373,8486502187386772472008),(1374,1107994922089635975),(1375,9076834013346746745006),(1376,19193585690),(1377,1058470171071824010),(1378,16174940349),(1379,289712427268365160154757873716),(1380,13208413754460270772294),(1381,1121502421899804825),(1382,8590147609),(1383,170428060852274),(1385,8302034753246746378385),(1389,188022394601527),(1390,136905507045596),(1391,9187573055923462873297),(1392,70374918864925),(1394,106115221545117),(1395,9187573055922724569288),(1396,7505105644457092158930654082867320),(1397,75264709163597748948902100),(1398,15772385482),(1399,190221686227003),(1400,132506990280809),(1401,116011027546259),(1402,1094478076094660755),(1404,157235464585233),(1405,157235464609809),(1406,70375254491162),(1407,28723388481),(1408,932341891634348177),(1409,70729761343769473827946510),(1410,1585320401054597185),(1411,70373106745400),(1412,23286988814),(1413,135803042185383),(1414,8228076619823022727303),(1415,576522881220673615),(1416,806214710164119577),(1417,1085473625417654417),(1418,8117414157133615882380),(1419,14765490353),(1420,16376537276),(1421,70376462450717),(1422,1013431975707648145),(1423,70373106712624),(1424,1802417),(1425,282280554205729115779860144146),(1426,72846488431799447537066040),(1427,74357461319988523205517450),(1428,1108013067185733671),(1429,360331405865205777),(1431,4722911482202137485337),(1432,508950193568432145),(1433,19193372697),(1434,103366643761299),(1435,16711999710),(1437,157786093273114),(1438,19193372686),(1439,69521425919072440157798539),(1442,8590172185),(1443,96218677100583),(1444,70376462450714),(1445,9187586561774139744409),(1447,235851150409750),(1448,1117015865373171770),(1449,70374045990929),(1451,16376488129),(1452,1085496717980844236),(1453,136355616964783),(1454,188022394601497),(1457,66525956612110),(1458,126456052449450),(1459,11812519951),(1460,157235464552465),(1461,12655457293009133510712),(1462,15503966391),(1463,1288072928096919569),(1465,103366642786331),(1466,3039579),(1468,8590139406),(1469,98416425255046),(1470,15839494301),(1471,1117025764334338260),(1472,110025605532102609328504906),(1473,136903963279560),(1475,614091105974057033073039441946),(1476,8929066404873044705419),(1477,96218677297201),(1478,12619077197076688879623),(1479,931043344366741608341088960596),(1480,1085473625417687185),(1481,1117025764334338265),(1482,1630361895557636173),(1483,1108012517094400166),(1484,106115422830746),(1485,15772385467),(1486,8966180598543021744334),(1487,100617059156103),(1488,132506923507913),(1489,1396214294534086678),(1491,846779546028187787),(1492,1058449279075721355),(1493,8670987631525918793867),(1495,1558304300445851707),(1496,121510599155912),(1498,157235464577041),(1499,1540287703315791951),(1500,1108019665060716691),(1501,1089974476467519658),(1502,1040432681274695830),(1503,15772115098),(1504,4722659249284238778382),(1505,576524531696156754),(1506,15772434634),(1507,15772385437),(1508,1666395641519497271),(1509,1878064824006098994),(1510,11437499272096421175334),(1512,132506923581646),(1513,123160135016604),(1514,616568497468156728940770369688),(1515,13208413748962376736809),(1516,1094478076094898315),(1517,19193585678),(1518,3652689535766555082758),(1519,69520134529876093897367686),(1521,132506923507916),(1522,999912930018443339),(1524,1581233),(1525,8929305058264664907793),(1526,9187586566722344992934),(1527,68010268703105896915665053),(1528,14765629628),(1529,9187491980683870068896),(1532,16616688715103144019930474951534026758),(1533,13651113095330943262770),(1536,16376488123),(1537,111225898279992691517685777),(1538,15772115115),(1539,1080966175620202523),(1540,12322934001327489499150),(1542,8929021365024385925136),(1543,846779546095444138),(1544,103366643810479),(1545,6936818041062713081990),(1546,136355684114619),(1547,136355684122812),(1548,9076622340865188372615),(1549,1040455772025577638),(1550,1035933472713662528),(1551,1042415336883305605417190965270),(1552,133053457809578),(1553,14832787602),(1554,136355683729579),(1555,15772434607),(1556,102816082509966),(1557,1080977169931051089),(1558,824254950485975175),(1559,1085495068646342832),(1560,1008908581582118970),(1562,1504261104783188038),(1563,1504261104783187982),(1564,136905507045564),(1565,927841585709244470),(1566,8486321992267675230262),(1567,103366643818650),(1568,30226208005707572233650182),(1570,1058470170803527855),(1571,534854175943384603354314457224),(1572,1013431976714305625),(1573,9076838540035648512135),(1574,123709286916241),(1575,96768768532615),(1576,1040432681274704047),(1577,8228076619823022727334),(1578,129756399468732),(1579,517946396499173405),(1580,132506923581615),(1581,9187586568372216447160),(1582,15906234534),(1583,1585329197751697487),(1584,13577348635934797389872),(1586,606664070385771539620917805212),(1587,576519581544865806),(1590,8892344075504718643412),(1592,1558304301116940314),(1594,1040432131049119787),(1595,15839232093),(1596,1121524415823773900),(1597,1013423729169260689),(1598,1116992773347287094),(1601,1121523865061171383),(1602,123155503849561),(1603,136354475475033),(1604,1053965468308422745),(1605,9076892587632847634610),(1606,12953518255),(1607,9076888057641853968550),(1608,74962293209700666021634215),(1609,9113556364152797864000),(1610,8892344075503443116185),(1611,8634076139426289926282),(1612,1121520015226929305),(1613,6936818041062578905222),(1614,124526295972601400738316336),(1617,193138594659002634868287946758),(1618,13577312602188029632529),(1620,5050916748231932654310808907808912),(1621,13208386729564038815782),(1622,9150454358654328373400),(1623,130303940485286),(1624,15235530935),(1625,75264635363083714307678375),(1626,579425459811472533091179905158),(1627,75264635363083714307678358),(1628,549708249223177143685128798234),(1629,1765440743427858438),(1630,9150675058121249792105),(1631,1558304300445851674),(1632,1630361895557521450),(1633,1058449279075877039),(1634,136355684163772),(1635,15906332850),(1636,9187582063123052830896),(1637,846779545692487814),(1638,1062978719843836079),(1639,106115422945455),(1640,8929151952371149840465),(1641,576519582350172186),(1643,7626800101776549144912080545464376),(1644,1099011913835569335),(1645,1094477526137757831),(1646,1085481871218172070),(1647,102816149790886),(1648,1540297600731914262),(1649,1013431422596300938),(1650,1107986675684991111),(1651,1121531561172869304),(1652,102816284008587),(1653,103915594236043),(1654,842270998262898835),(1655,8228090131172130373779),(1656,9076626847213796155539),(1657,846779546565165203),(1658,136355683729585),(1659,30225137972934863472574470),(1660,8523400165938068603055),(1661,1040432681274720431),(1662,190221686292539),(1664,11437499272096421175318),(1666,8590417934),(1667,70374046261265),(1668,103366643802259),(1669,136905507012792),(1670,1008919573410086987),(1671,481935742965604374),(1672,66526963794000),(1673,66526963761232),(1674,102265050841115),(1675,102264782405655),(1676,12215058455),(1677,100953939941889616323723278),(1678,102266795671575),(1679,1112522711106011159),(1680,170428060852262),(1681,1288061932712206361),(1682,11806492703664571342873),(1684,1013431426757140633),(1685,66524816007216),(1686,869298093920878737),(1687,56826413437437686773571754),(1688,1117027412326547608),(1689,1504258905759932430),(1690,130307631538351),(1691,9076635854963142344819),(1692,842269899086766219),(1693,1914089222441812010),(1694,932341891634380939),(1695,8523413698178970861711),(1696,50583038287894),(1697,9187586568371209437337),(1698,1085497267669303441),(1699,1085497266797142192),(1700,1013428677307007121),(1701,1013431972486389905),(1702,16242319553),(1703,96768768655375),(1704,767576023550124882096065527823),(1705,14351864157160289263626),(1706,1013429227197423769),(1707,16174678173),(1708,153824247165813226898073070772647151149090),(1709,1035927981665935530),(1710,1085497267669598384),(1711,9187577550726460014753),(1712,797207510372909136),(1713,1558298802887548957),(1714,1414163272303001629),(1715,16712081633),(1716,9187564039927511089312),(1717,1013431976714248337),(1718,136905506914492),(1719,13872496542763753201720),(1720,481935742965334030),(1721,72846082666535204345479328),(1722,247607957310049706232072331270),(1723,9187491980133442781341),(1725,116010960470195),(1726,8892371089403418116271),(1727,133605428469948),(1728,132506923434160),(1730,53330676514872),(1731,15772238001),(1732,134156258082877),(1733,70730425516612727025139738),(1734,576519582752784426),(1735,4722884455657577725994),(1736,9187491980684071370912),(1737,71031291808900181231067275),(1738,9150404801458388541468),(1739,1108013067185471559),(1741,136351992701082),(1742,932341891634348167),(1743,22951780374),(1744,11812520078),(1745,3288653839),(1747,11806492703664235683857),(1748,30790016974874),(1749,117269494144199087408611362),(1750,136905372786877),(1751,932341341542989959),(1752,96218677125262),(1753,102816082436238),(1754,12550815883),(1755,1117023007769755754),(1756,8590729241),(1757,8302034751047320739985),(1758,9150404794861318774800),(1759,131951865233435),(1761,123616354697178088592392221),(1762,70375254491195),(1763,9187491980683265974429),(1765,9187586566722344911032),(1766,609139949800043320393824919705),(1767,8590172174),(1768,70375254368282),(1769,73450471631719894493577354),(1771,990879889489084561),(1772,10470252679),(1773,102266795638811),(1774,5756032705081943482384),(1775,136905507037341),(1776,43435205804046),(1778,102814874558598),(1779,9003105611887295299755),(1780,13872496536165609381943),(1781,1612345298024783910),(1782,132506923376816),(1783,9150512902143969075257),(1784,117270269065080568348475426),(1785,1666395090622832695),(1787,11745214503),(1788,9076897096180008698038),(1789,9003105606939492958390),(1790,864776896872423488),(1791,104580717310647218790326330),(1792,190222692925451),(1793,16174940336),(1794,157234122432526),(1795,106115422945440),(1796,1080990361922953287),(1797,136351925075995),(1798,8929151952371149709393),(1799,4722911480553876947000),(1801,136355684114625),(1802,1080947480969617497),(1803,837753100084912186),(1804,8560262142083443261511),(1805,157234122432537),(1806,8302034746649475285145),(1807,8892344075504718184601),(1808,12322934004626023915534),(1809,5030607101829139825210293744304184),(1810,16644972774),(1811,842273747645841542),(1812,1008908579233275962),(1813,10552618576337484054640),(1814,127005942538416),(1815,1117024662808698958),(1816,12550619275),(1817,6936818045460759527558),(1818,106114617442461),(1819,1581240),(1820,13208337187768711716887),(1821,1117024664687747178),(1822,927843786410278934),(1823,1117015866715676750),(1824,1117024664419311718),(1825,9150233649832362909775),(1827,5030607096390080549679124378746958),(1828,157233853997081),(1830,103366643802266),(1831,8965964399369407144070),(1832,837748700830187535),(1833,70729244699792235894931470),(1834,56524034381555443589898378),(1835,102816082608267),(1836,190225914150986),(1837,1089977221353717857),(1840,914281303837458457),(1844,48383209455641),(1845,74357866959191567705718838),(1846,11812552719),(1847,16174817457),(1848,1974449),(1849,2312390309291913598582572380708874),(1850,157785422086166),(1851,1540287702913114134),(1852,1058472368484516015),(1853,157242646298646),(1854,1089977225246589103),(1856,75263934175141380058636449),(1857,11806956639301940027452),(1858,74357867170876145033068689),(1859,1585337444088799309),(1860,8928872712701510950961),(1861,123615100178949695544049670),(1862,10201784459),(1864,136905372786896),(1865,73148203377913578566598734),(1866,70370489188366),(1867,8302025739450220486801),(1868,932341339932188806),(1869,7637740269920173834383),(1870,842273747041968275),(1872,74355837817346210112127114),(1873,1040455772025577647),(1878,16175169744),(1879,517946396499173402),(1881,16174629006),(1882,235852962398278),(1883,11812552870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc0f58939102d 0x12cc1ee87db019a 0x2522066c4971076 0x21e462943678966) (w 0x15dc1348def0e52 0xd9c40b81eb0c6a 0x20dc282839f1c5e 0x131c41f883b064e)) (q (w 0x358424b8773019a 0x20dc282839f1c5e 0xc9c24b883f1076 0x151c5494367803e) (w 0x3134522899d0ae2 0x141406684d506ce 0x20ec1cf8327106e 0x33624b8e2f107e))) (q (q (w 0x9fc0ae82e9102d 0x2ccc44e87ad04d2 0x233431b84970886 0xd9e18284e6864f) (w 0x131421886a7112d 0x15c42a3890d1116 0xf762828a45133a 0x53c23a804500f5)) (q (w 0x190c4c4830d0c92 0x314c314817902f6 0x20d41348def04f2 0x79441f87c5104e) (w 0x181203dc1e90fb6 0x1ec2ed85af04f6 0x1ba431b883f0a0a 0x24344f9888b119a)))) (q (q (q (w 0x151c24b863b0d46 0x1b40a9407b88f2 0x1fc44ed812501e6 0xba415f8285100a) (w 0x1f6c03d881705ce 0x58c46686370116 0x79428283270f22 0x58c1ee8497107e)) (q (w 0x26742b883270f22 0x20fc28281e5148a 0x37bc690407b892e 0x9ee0bd81870fe2) (w 0x125c193c1a90fb5 0xf7446c880487bb 0x9ec0f0806d03b6 0x233431b81e50fb6))) (q (q (w 0x9ee24b890d0c66 0x5ec0c38d210fe1 0x10860b3894887bb 0x1ec41b827b102e) (w 0x205a03dc49703ca 0x1ec1348421163e 0x125c41d8e2f019a 0x10867168dee84f7)) (q (w 0x20da25ac16705d1 0x108624b8b1f0842 0x2e7424385fd0ec5 0x12e626884970c22) (w 0x205c24b8e2f0841 0x33403d827b096a 0x9ee24b883b1c5e 0x9ee13d81f1003d))))) (q (q (q (q (w 0x2e6c5df805d0a99 0x2ccc3c844219b0e 0x123c48987ad0052 0xa624b86110952) (w 0xacc16182db102d 0x9ec28288ba896b 0x38bc41f883b00f6 0xa203dc0cd092e)) (q (w 0x199425680cd0a42 0x1eb408c8b49107a 0x11e424b8e2f091e 0xd0c479402989c2) (w 0x28bc37483ef08ea 0x20f425c8839119a 0x1eb418d81191692 0xa441b848f1226))) (q (q (w 0x38bc41388350936 0x11e403d808b092e 0x23cc18d89128053 0x28bc23a83ef06b2) (w 0x201446681250dd2 0x20d424d84790052 0x22c24b8e2f104e 0x271446d402980f6)) (q (w 0x33641028805024a 0x176406c85af04c2 0x222c13487f1085a 0x243444e8a910dba) (w 0x20f41f68611119a 0x205a13dc49707ea 0xc7413d44bb9bde 0x125c41f8323064a)))) (q (q (q (w 0x169c58887f084f7 0x574262841719b2 0x2ccc57787ad100a 0x184446686370dd2) (w 0x125c1fa883d07da 0x9d45948d20882f 0x1e4422187f11c8e 0xb2453444ed907e)) (q (w 0x131419a84ed09fb 0xbfc08a880502ba 0x10b423a8aef0f5a 0x1b7437486331666) (w 0x1844466890d0c6e 0x1e44071883f0886 0x1e4420b82fd092e 0xd5c1ac835f1d2e))) (q (q (w 0xfbc41e827b11e6 0x209c41a849b07ea 0x9ee0458497107e 0x28ba20bc44316b9) (w 0xc3c09188b1081a 0xf0c367866d0c46 0x3ac078831d11e6 0xd5c218842b0852)) (q (w 0x1e440b18e97098a 0x9ec46686dd082e 0x126c045807b0052 0x20ec3e28827106a) (w 0x33424b8e2f107e 0x1ee037814e8053 0x28bc20689470c46 0xedc3e28827106a)))))) (q (q (q (q (q (w 0x3c40758773077a 0x2012045c6370856 0x22c08a81251b36 0x7a045cadb0fe2) (w 0x28ac41b8269177a 0xacc4bf427b9162 0x20fc045827a877b 0x10ac06c8adb0fe2)) (q (w 0x205a045c8cd092e 0x9ee16184b503d6 0x205c1e1c1eb0ae9 0x182455b8547096b) (w 0xa1425a4513892e 0xd6c50e82610a5a 0x236c23b804b040a 0x20140928cfd0542))) (q (q (w 0x184428982b304f6 0x233437484970f8a 0x29144ce87590d32 0x3ac078863b0d46) (w 0x10ac04587f101b2 0x125c3b9875f15b6 0x2c7c4ce85d68117 0x125c41f827b948a)) (q (w 0x8c431844b583d6 0x1ae458f897f04fa 0x209c41a84b5076e 0x20fc21f84350f8a) (w 0x125c0b2881703d6 0x1dcc0458431098a 0x2b843d6408b892e 0x12d623c8497091e)))) (q (q (q (w 0x145641f8d2b0fe1 0x22a28bc2c3156d 0xacc6e6408b896a 0x2c7c4bf851504d2) (w 0x1dcc308881703d6 0x24c43f844b5892e 0x123c3d681190a2e 0xfd441e84b5092e)) (q (w 0x38bc06680290116 0x34a25ac4971076 0x18c0998137046e 0x1bc3118a430c96) (w 0xc6c59e8e3d001e 0x20d424789130f5a 0xfdc1f787c5104e 0x195c402812508f2))) (q (q (w 0x12d424b88cd0c6e 0xa43c8808b0ee6 0x125c41d8e2f019a 0x25ec0df851280c7) (w 0x14144a38837076e 0x188c39f8b8f0a1e 0x108c3f887db0002 0x2344036800f00de)) (q (w 0x209c41a8b3d1c7a 0xfbc1fa87730f8a 0x233431b880507ee 0x29144ce890d1116) (w 0x124c5244001892e 0x1eb4069c159098a 0x1e44045883f0002 0x20ec71780cd0052))))) (q (q (q (q (w 0x3422000c063092e 0x33a460c800913b6 0x1fc4036821d0fb6 0x29ac31b80f3167a) (w 0x1eb408c8611119a 0x20f4031800101a6 0x20ec3c8808b07ea 0x125c01480cd1c5e)) (q (w 0x13b413a89e88003 0x20f417f84fd0fe2 0x18cc08a8ce1085a 0x243453586dd1116) (w 0x38f45a287ad119a 0x407f844301c6 0x38bc41f883b0c22 0x18dc0a64001892e))) (q (q (w 0x1a040d34029824a 0x11dc025835b069a 0x18e437482a319fa 0x4942ca873b0e72) (w 0x78c616808880c7 0xa240d68e851d1a 0x135c308826719f2 0x22c10787f08117)) (q (w 0x135c2948063040a 0x18e41e83f5098e 0x40318d3f1369 0x1afa031c497100a) (w 0x101c18f835b0a5e 0x11dc1518df30086 0x54c56d842f19fa 0x1b7437486991366)))) (q (q (q (w 0x92c348868d0c6e 0x61c3f880f3041e 0x49441a806302f6 0x125c41e83f5100a) (w 0xd6c26486be80c7 0x37cc0218407063e 0x10bc67e84770546 0x1a644d9815315b6)) (q (w 0x1a3431b86dd0dd2 0x3cc107824b0d22 0x26e2045c3f5024a 0xacc2d782871abe) (w 0x1d6414f8593002a 0x1b944ad86391346 0x12c42fc40cd8dd6 0xacc28182871372))) (q (q (w 0x1d6414f84e9002a 0x1cdc4d98639115a 0x20e426485950e76 0x33423b833d178a) (w 0xfd409280010c22 0x20140bd808b0fe2 0x1e42066c497106a 0xa1c1448015159a)) (q (w 0x2334646801481a7 0x34c13080d90052 0x22c3f880cd040a 0x441a861102f6) (w 0x125c41b8805024a 0x17d422a85228117 0x4de3088c8e819b 0x33630880cd0bed))))))) (q (q (q (q (q (q (w 0x20145e480290e71 0x16bc0664029892e 0x1fc407980010052 0x18c26a808b026e) (w 0x1fc2014c497107a 0xa413480d31d5e 0x20f440281250002 0xb9a014c01f092e)) (q (w 0xb346b6845d095a 0x18e00080150b72 0x16e4166845d05cd 0x4de5f489488117) (w 0x1844143828b17aa 0x35b21a6c0290002 0x12d616c83b78566 0x28943f882890f21))) (q (q (w 0x123c3d644ed9582 0x1a8c16c84b5056e 0x12d613484ed0cb6 0x205a27ec1ad1b61) (w 0x494000834d096a 0xa40318497100a 0x12d60f781e0869b 0x42dc8d5f0115)) (q (w 0x332045c34d0052 0xd3401480010b72 0x196c3518906819b 0x143e43e8a250fe2) (w 0x144e00085b90051 0x12a43c883b70a1d 0x33428985f71a86 0x201409280010c22)))) (q (q (q (w 0x205c00a834d0052 0x17e2014c4970116 0x28943c8845909da 0x22e1e984970c22) (w 0x11642fc826905b1 0x30a43ed40cd8c22 0x38c0a8834d80da 0x22c08a80cd0f22)) (q (w 0x125c30783d30d56 0xb045f482e68117 0x125c59987ad02be 0x2d2c3c840cd8052) (w 0x424b8611019a 0x81419382aa876f 0xa243f880f3119e 0x184422c85f904d2))) (q (q (w 0x9c45674327892e 0x29a415687f1040a 0xc9c3c88a25022a 0xedc40b808b0566) (w 0x430783d30d26 0x22e03184970052 0x13b6308875b0bf1 0x70c17384ad14b1)) (q (w 0x13b41438bbb037a 0x328a276c0150586 0x48c08f830d03d6 0x2894217815105ba) (w 0xb1c193450f81c6 0x209c134850f0f22 0x183c1e986ab0f8a 0x125c41b88cd0dba))))) (q (q (q (q (w 0x24c0718790864f 0x17e2287c43108b2 0xedc40b850f064e 0x183c46683d30dba) (w 0x22c41e83f509da 0x424b883b0c22 0x5ec4d3408b8052 0x184427c84ff098e)) (q (w 0x5ec26384fa864f 0x1a4c4d98d210b1e 0xbfc21786df0dae 0x1fc42d780f3064e) (w 0x184422c82890be6 0x125c41e83f504d2 0xbfc3af842e864f 0x365a1dbc61109f2))) (q (q (w 0x1b743ed842f07ba 0x163c39d87390d26 0x18442d783b7098e 0x28921dbc83d04d2) (w 0x8143ed840b022a 0x135c1e989b30b2a 0x24cc36f86d7098e 0x38c1db85f30a1e)) (q (w 0x13b41fa83270f22 0x424b8611107a 0x254a193c08b0052 0x2b6c3f88cd91772) (w 0x233c3f843b78862 0xfb42d38cd9040a 0x1e44071875f076e 0x125c30884590bde)))) (q (q (q (w 0x18c00082690052 0x22245124063864e 0xede35583d305b2 0x25821eec6dd085d) (w 0x18e000832700c6 0xc9e1fa86a10a1d 0x131c1938d0b1079 0x17e42fa89330b5e)) (q (w 0x125c308808b00c6 0x33440b40638002 0x233c307827107a6 0x52045c49701c6) (w 0x1e44258808b1c0e 0x18442d3820508b2 0x17ac0148cd90fe2 0x22e24b800100c6))) (q (q (w 0x22c4a985a115e5 0x22e000894d0052 0x2534308844f15d5 0x22e03180010116) (w 0x2e0c066c2c717e1 0xa4000851d1226 0x72452c432780c6 0xb0c55882e5095a)) (q (w 0x20dc2648bc3002a 0xfd401485af064e 0x125c41c808b107a 0x102e00a88cc85cb) (w 0x12a428789eb0dba 0x430882e50bee 0x125c045883d0052 0x12c60148a6305cb)))))) (q (q (q (q (q (w 0x135428e89131735 0x404582e50962 0x3002045c0630052 0x18c04580010bda) (w 0x6a400f42e58052 0x1d8c4758c208963 0xc9c269852305f2 0x22c2f680290c22)) (q (w 0x18e17280630002 0x34c4cb81150699 0x1e440718287002a 0xa404580630512) (w 0x374a000c4970002 0xa610e861119e2 0x6840d48cc10fc5 0x87400082c70556))) (q (q (w 0x18e26386e713ae 0x1b2c0a984270711 0x6a463887e28117 0x331c30482ab08f2) (w 0x4540008063058e 0x104a031c21d154e 0x87455380631156 0x342400f40638c22)) (q (w 0x338c30440d3858e 0x34c1638db5198e 0x57c17342e5954e 0xd3625882ae864f) (w 0x2d2443044ed825e 0x13b4718811518e2 0x11e4247875912b6 0x86c16380150002)))) (q (q (q (w 0x1d62031c06305ca 0x2ed43c142e59796 0x13b60b381650ece 0x11dc0a98381085d) (w 0x13e616087548703 0xb4c00a8277003d 0x144e5038a448a1f 0x145664a86b31c3d)) (q (w 0x303a20ec41d01ad 0x145e0d482bf03de 0x922146c28d0bf1 0x1c2427445239b46) (w 0x14be54e894c8a57 0x2a7a29bc3bf0949 0x35ac489853b88ae 0x8ac059862a8ac7))) (q (q (w 0x1a4c16c82450492 0x2c7c30781e90d56 0x15a61d684a6848b 0x11da2b6c0150c75) (w 0x6246d7457b8b1a 0x16bc2a387448313 0x121c28d8c2e8b1b 0x56428a451b9226)) (q (w 0x8f611e83208a2b 0xff2190c3450a25 0xff615685ad1156 0x1a3a289c665029d) (w 0xfd465f4597930e 0x1ff42d0c7f10ff2 0x5448a89688b47 0x184417b809c8b4b))))) (q (q (q (q (w 0x1db45b787a4813b 0xe522d6c16702be 0x11435745d786d2 0x63457780b50802) (w 0x53c00786e91ba2 0x45c53588cd0c6e 0x6363648a2d0646 0xa822eccac91039)) (q (w 0x18dc535814f011a 0x17963ac8699119a 0x17b621984390d71 0x17be35187471499) (w 0xe8e1d483a30d71 0x25fa1d4c1bd05cd 0x8dc4d745f583d6 0x2b4081819b001a))) (q (q (w 0x2b60a8810505ba 0xb6c16c81e71be1 0x17ee52184288337 0xe6c2fec3291761) (w 0x276c69645ff8732 0x5403a877d0fca 0x17f4261460180da 0x41cc839b0982)) (q (w 0x17f603686011076 0x110c300cdbf1cd1 0x28a4407462790ce 0x38c3138c831d02) (w 0x5943cd815f0656 0x12dc23c82ff002a 0x1802313c33d1226 0xbfc31384bd0862)))) (q (q (q (w 0x20ec00083990736 0x1df43cd80750fca 0x17f40b3815f02ca 0x17f60368015073e) (w 0xe52300c48f0981 0x2a5c194879b1cc2 0x11e43db8dbf1226 0x125c26084c30c02)) (q (w 0x36fc23a4601802a 0x1c2c298462788f2 0x1ac442f87230c57 0x11d4432835f09a2) (w 0x36fc26389b107de 0x189c26086110b3a 0x256c38b89270856 0xdec32e865f10b2))) (q (q (w 0x54417f831d060e 0x214441687b712ea 0xe7c2fe86011076 0x1676433844301c6) (w 0x189a31ac9150029 0x13141bd865d12b6 0x110c2ce897502a2 0x17f4300883b01c6)) (q (w 0x16761cf863510ce 0x133c2ea84e710b1 0x2194335842d0972 0xfbc1fa894701e2) (w 0xdec1ac8e3b1882 0x27cc3138c7108e6 0x197432f895b124e 0xc6c22b84c3029e)))))))) (q (q (q (q (q (q (q (w 0x20b423c89131b7e 0x219c2fe88510f9a 0x1e6c48b839f0c6a 0x180441d80150b3a) (w 0x157c02344cf873e 0x5449f8dbf065a 0xe7c300883b0f6e 0x11e4238635099e)) (q (w 0x180c53f85390b55 0xcf42ef86270b5e 0x20ec124839509c6 0x8144ad888b0c66) (w 0x197432f82ff060e 0x2f6c1f68975146e 0x21645b1844304ea 0x24043fd8d190c26))) (q (q (w 0xcb6433879b0ce2 0x1edc43289b110cd 0xcb43cd80e30bfa 0x17f400a815f02ca) (w 0x1344561432d873e 0x133c5c0885e899f 0xf4030804d0342 0x19ac3118723099a)) (q (w 0x1ac4184837b10b2 0x251438b8865128e 0x26c41f783f712ea 0x2d8c221865d0cc2) (w 0xeac57c83a501c6 0x20b424b80011b7e 0xcb43db88510f9a 0x1df40b2879b10ce)))) (q (q (q (w 0x11c0af85fd02ce 0x4ca023c847002a 0x6a099c0d10806 0x40200dc02f02fe) (w 0x3440998401011e 0x740848036805f 0x17e419d839b0136 0x115428e83110986)) (q (w 0x24ea00ec4970b8a 0x1174607408f8b9a 0x13244d185910b5e 0x151400a885f121a) (w 0x219426a805d191a 0x23240048205049a 0x61c42c8b350556 0x2f0a02ec18509ca))) (q (q (w 0x3461fa809b8992 0x17616381a900b9 0x33ca080c2590561 0xef4410410983a6) (w 0x7940f784e5002a 0x1740f181db00aa 0x76a099c1b30006 0x93602e81d3838a)) (q (w 0x94612e825104cd 0x6a40ed81c519e9 0x17450f8ea10b8e 0x231c57c42598266) (w 0x79416e86a30cb6 0x9a400a81db03a6 0x2043be80871076 0x2412c805d1512))))) (q (q (q (q (w 0x145c41081330436 0x74c12841338352 0x1760d4805d0266 0x1a8c056c0ad05b1) (w 0x29ac02086510c6e 0x20b44cb88cd0c76 0x208400a88510f9a 0x74e0e982aa8267)) (q (w 0x174129824f0352 0x78c02a8e5484a3 0x93415582af04ae 0x134c513424d80ba) (w 0x6d433c8187018e 0x3dc64d40c78366 0x1740d980210012 0x208413f813284b3))) (q (q (w 0x56c2d28a5e8267 0x3e43cd84430266 0x96c15680c30012 0x6cc43380d90c22) (w 0x96e12682c700ba 0x4ce3cd84430265 0x97c5bd81ef01f2 0x219c06c81e104b6)) (q (w 0x96402e82510366 0x4ca12cc24d058e 0x61400480f70212 0x219c06c82c704b2) (w 0x93402e82510366 0x31c74e80088213 0x31e128805d19b6 0x4ce02e81a91859)))) (q (q (q (w 0x32cc42c85af01a1 0x4cc5bd825f030e 0x4242e3825100ba 0x31e42f80c710ca) (w 0x6d474e8c2d0011 0x5406340d180ba 0x94466740c781a2 0x543ac40c7818e)) (q (w 0x22a467580c681a3 0x29b43be4109818e 0x364042807d1076 0x4ce00a805d018e) (w 0x714099898f018d 0x95c06381b30556 0x944667810900ba 0x20c2ff8d4880bb))) (q (q (w 0xf5c260849707ae 0x9cc40040c7892e 0x29e43fe41099026 0x293c57787a68267) (w 0x7a126c75912b6 0x2f6c3fe40c7818e 0x966092880e84a3 0x11d212dc5c51b95)) (q (w 0x35344b442ad8ea2 0x32bc3ee4311802a 0xef62c38cc4865b 0x188a201c0f31a01) (w 0x156c4c944cf808a 0x13961078aa489c7 0x7bc0d482bf1a5d 0x2f8c0184539999e)))))) (q (q (q (q (q (w 0x167615a81788abf 0x9ac1378d75029d 0x265c58f83d301de 0x169616980150c1e) (w 0x1e744348a9d04b5 0x96e134827104e6 0x354c14f82b50c51 0x4846d545ab8292)) (q (w 0x26b42d58a6b119e 0xb4c00a860f0c72 0x6de1a881b68b57 0x9bc03b80790b55) (w 0x18ec35182dd0b4a 0x69a1a8c2d3002a 0x38454341a78cfe 0x177e0ac8a188bab))) (q (q (w 0x17f624781590981 0x27d220fc0c9083d 0x42e085810f066e 0x43e22884570bc5) (w 0x395a19bc1f303b5 0x13241ef45e384ae 0x2c340de8c2c87bf 0x93e00f824f1c4e)) (q (w 0x1d92300c98b1085 0x93c0a04627887a 0x2c740ae8d90849f 0xc1c06e46358d66) (w 0x192e02e87e48c87 0x1a0a328cbf31215 0x208a335ca090422 0x122c06646798126)))) (q (q (q (w 0x19fe5fd87b4819b 0x164a340ce15108d 0x178c127459387ea 0x125c328424f803e) (w 0x19462e389588bc7 0xee00180650075 0x2252032c539003d 0x323413485af0c2e)) (q (w 0x11e46468285190e 0x1a5229cc6050c12 0xb3429c46838c22 0x30ac5388d128a73) (w 0x70c0ef855b010a 0x16bc515468983de 0x321c19d83750c0e 0x2241c6839308c2))) (q (q (w 0x185c01b816b0d12 0x156c2908c8d04d2 0x24e40f781c303be 0x11341798804806f) (w 0x34120b5c80b101e 0xdc041816b0c2e 0xa140c281df00da 0x31742ad8d350386)) (q (w 0x151c1668c8d03de 0x295201bc0650a72 0x45c1d6814f14e2 0x7ec04187bb107e) (w 0x29c4451416b80da 0x77c0b58781077e 0x156c0e1896910ce 0xa140f780651026))))) (q (q (q (q (w 0x1d2a0b5c037191a 0x25a425186fb07a6 0x11e43cf80651026 0x5ac3048c87006e) (w 0xde6468285059a 0xdc6ab87610929 0x5ac30286090836 0x323201bc1ef059a)) (q (w 0xde01b816b850e 0x12d40ef81c31921 0xbce699883283f7 0x276c03686651c09) (w 0x7bc57282e30f5e 0x5ac4b48065100e 0x388c425433b806e 0x61c37a84b4889b))) (q (q (w 0x9a41428793089a 0xdc4b488470676 0x7bc0fd428582d6 0x156c6328b1883f7) (w 0xc4618882cd1aae 0x201a19dc3450da9 0x7ec03680651a0a 0xdc0b582850622)) (q (w 0x5ae00f803783de 0x3a42142c1b91c7d 0xec41c3431195be 0x4504848c889b) (w 0x2145bd44618fe2 0x16c4bd88a68a73 0x256401b861280b7 0x18442e3815a806f)))) (q (q (q (w 0x16e422e46898c26 0x1a560af89d48d1f 0x350201bc037003d 0x1e7c23c83f501c6) (w 0x3ada350c969152e 0x2c840e182e304aa 0x21a440986a10c12 0xdc16685cb0c2a)) (q (w 0x197c4938ce084ab 0x1e6c4338e2b01c6 0x9544328969152e 0x25a401b85cb0d2a) (w 0x38da01bc6891c5e 0x50401b4255850e 0x13044408912806f 0x1a2234ac3d51216))) (q (q (w 0x235446d4285850a 0xa1401b468994d6 0x15c26b8b26850b 0x59c70985cd03c2) (w 0x25bc33884e31922 0xa1471b82870ab6 0xa1601b801f03ee 0x135c0f0838b1835)) (q (w 0x138c7098e03030e 0xa1e0fb82870ce2 0x3232350c0830735 0xdc00f8285050e) (w 0x156c28d8608806f 0x5ac0dc82cd09c6 0x5aa142ce6f006e 0x19401b82850002))))))) (q (q (q (q (q (q (w 0x1961278264806f 0x285a127c185003d 0x208a142ca69037e 0x5440f881d07be) (w 0xbf44cd8c6c850f 0x1a9e21d84a287bf 0x1962e3806504bd 0x56a362c087003d)) (q (w 0x396c00a415b82d6 0x15f62dc857c8d8f 0x72018c1b90061 0x186c29b401d879e) (w 0x276198809c8a6f 0xe5a198c61b0ad1 0x58c06345698c2e 0x141e30c8506818f))) (q (q (w 0x2aea34ac4970d29 0x3a0400a46cf967e 0x19060b986408dab 0x43a2afc1b90abd) (w 0x15402d410f88b2 0x1b5e30e8e8280b7 0xfe205cc2ef0171 0x16a41fe43f985de)) (q (w 0xfe30f803e87fb 0x93216bc17305ad 0x1864288424d802a 0xb4c00a82da8a23) (w 0x15a62e885688b53 0x16a30cc6151c1d 0x186c587405b8006 0x1b6e2e689aa8c3f)))) (q (q (q (w 0x10aa370c883029d 0x3cc73b46e596d6 0x1bae6d18d208dcf 0x12fa37ac1e51a9d) (w 0x46c3d7470782be 0x5ac5b68b5a8e13 0x56e4b4815a82d7 0x56e0ad816b003d)) (q (w 0x11a0b5c1c31325 0x18543be47199c86 0x368c4c447218f02 0x1cd60af84ec8e63) (w 0x1cde3b28b450ecd 0x199439acb3d0e69 0xdc39b80750e77 0x56c0b3815f02ca))) (q (q (w 0x120c24086b08e6f 0x38c5b680ce8903 0xde4338879d0886 0x2cf432f8927006e) (w 0x1d1433887b88e8b 0x1c8c266862a8e8b 0xe9401786b10dfe 0x120c49083c71656)) (q (w 0x19541a28a510296 0x193c32e871712b6 0xbe08c8de10cbe 0x215c00f8e6f1af9) (w 0xfbc1808307005e 0x110c071841712ea 0x197c4938615006e 0x7c7378c74805f))))) (q (q (q (q (w 0x290c3cb8061009a 0x120c1d583070612 0x29445958a2108ee 0x1e643ca8765068a) (w 0x256c330802f0f0a 0x126c01b81190cba 0x59c3a287350966 0xdc0ad816502be)) (q (w 0x1bbc2428d70805f 0xe9452186ad0246 0x25d42318b8d0602 0x110c071834507de) (w 0x1d9c3c187b516c6 0xbc3d587a10f62 0x197c330892711fe 0x59424d80370e6a))) (q (q (w 0xbe0ad816702be 0x11c42f80e30295 0xdc017879b0f6e 0x56c0af81650936) (w 0x38c231402f8c2a 0x1e6c42887cd0886 0x2bb2030c6150e42 0x14f44e88613095a)) (q (w 0xe1419e80610a9e 0x56c0b38165006e 0x12b433883c880c3 0x36042a782e10c12) (w 0xdc1bc839f0e32 0xb860ad81670936 0x1b341e98b3d09d9 0x56c0af803700c2)))) (q (q (q (w 0xbe017806185c2 0x36fc023833b10bd 0xbc2c38d4c808f 0xdc30a8061008e) (w 0xbe0ad815f0936 0x1e7c2bc83db1c81 0xcf424d871902ca 0x247c71d81191662)) (q (w 0x59c3c0803710ce 0x56c0af802f0f76 0x219c48f8e3b1c26 0x1eec0b38781006e) (w 0x11e017815b02be 0x18245c38cb116b1 0xde41e4854f08a6 0x57c3dd8119006e))) (q (q (w 0xeac240406182b6 0x4641a28d711656 0x12b4574860885c3 0x36dc43180610ce2) (w 0x11c2b0862105c2 0x1e0459e865d1366 0xbc41888550f76 0x57c24d803705a6)) (q (w 0x56c39d815b02ce 0x7ec390402f806e 0x1b403a876b0e6e 0x56c01b8167005e) (w 0x7bc4ed82e6805f 0x11e2218618806f 0xbe12a802f026d 0x210c42486010a55)))))) (q (q (q (q (q (w 0x1b2c179884280c3 0xbc00a88cd1146 0x12bc218839f1b5a 0x7142c185c70c26) (w 0x171c309838d039a 0x7340e2806d0b06 0x56e00f81bf125a 0x184a0fdc02f0121)) (q (w 0x16ec6a38a110932 0x7342c1815b0bee 0x17da0adc5c7038a 0x18445184310b7e) (w 0x5404483e70aba 0xe7c2c085031b5a 0x9560e681c50b06 0x24b412a838d0c25))) (q (q (w 0x6fc0ed818502f6 0x7340e2801f0b06 0x9841638227000e 0x956017815b0b8e) (w 0x954170c0d90121 0x1b40ad84d50a7e 0x6fc0e6802f125a 0x164a0adcdad003e)) (q (w 0x2c2423942559366 0x1e4c554884a85e7 0x9fc40943018fe6 0x55c71a43098f16) (w 0x18240e48c108677 0x49440243c7858e 0x1e4c2ea880687b7 0x34540a744638fe6)))) (q (q (q (w 0x1c044448191b2 0x4643d244af800a 0x92411482188967 0x199424044cd8496) (w 0x212c43f82f489db 0x1faa17ac969108e 0x9cc43341098212 0x632295c7fb1042)) (q (w 0x9a4088418d88fe 0x212c30f88668af3 0xdb41a94593907e 0x1460e780510a82) (w 0xd4e6b681cd15b9 0x29aa1b6c269160d 0x341c40045bb81b2 0x188600a88170ee2))) (q (q (w 0x233c4cb81231ce5 0x18ae07085d514d6 0x1312327ce9b03c5 0x81404744c593de) (w 0x161c26384d50b2a 0x1ab6704883a8cab 0x2b2366c0f30fed 0x268461c46ef8082)) (q (w 0x32418947198aaa 0x30ec36647218196 0x1cd6215842915b6 0x1822119c3230465) (w 0x1cde1ba82fd0ab2 0x1cee1648cdb1c9d 0x18d624683e30c69 0x37723a2c6e31665))))) (q (q (q (q (w 0x1b4c682862100ea 0x247c3fc4621802a 0x1d6e3fd87a50eda 0x188468280750efd) (w 0x1202310c015024a 0x183c1e986211ca2 0x2092310c0150eb6 0x54410881d0c7e)) (q (w 0x122c2438c788c7f 0x1d7e5f480148ebb 0x1d8e18384c91591 0x38623b5c165122d) (w 0x2542268503005a 0x267432388ff194a 0x3512016c1eb0762 0x9a405d40958ab6))) (q (q (w 0x30443f1464785ba 0x1dce3a78d711606 0xab600a89fb0559 0xab43b98cd30f69) (w 0xabc3d34773802a 0x1dcc08a8119024a 0x72c0e080010a82 0x2642a681cf012a)) (q (w 0x123c23c8497009e 0x13e03684ad0956 0x1e9c04ac2c7187d 0x26608a8119024a) (w 0x706157841f0555 0xab20e5c72f14b5 0x6f416e88170392 0x13c05481e50132)))) (q (q (q (w 0x12ac2478479092e 0x15b43518015095a 0x71c053404f84d2 0x12b4255804f0142) (w 0x12b4243848f0176 0x3642bc404f8952 0x12a42568a6b163e 0x26608c81e5002a)) (q (w 0x1bdc41184b91839 0x1d41d88e531692 0x404c87711042 0x13c2478119002a) (w 0x191a04cce7108f2 0x2643d4856d0d46 0x5425484ad090e 0x90a04cc1e5091e))) (q (q (w 0x12a4256811101b2 0xa3a050c48f002a 0x2792053c62111ea 0x29c144808f1916) (w 0x23ac0d685830002 0x125c30881df0386 0x35c06081070956 0x77c0df8487091e)) (q (w 0x1d3c3f540a7803e 0x94c69087a50fda 0x3684134801502f6 0x197c32d86330d46) (w 0x29c08680d91cf6 0x12b424380a10396 0x264247804f0952 0x29e0d481de8143))))))))) (q (q (q (q (q (q (q (q (w 0x26604c80a1003e 0x311c06c806d0121 0x13c24b8099095e 0x123c24384ad0952) (w 0x1eb45a98766809f 0x49431d86a30e9e 0x246134848f092e 0x2c0c0168263101d)) (q (w 0x26657c80750cc2 0x28608c81250f4d 0x2443b88d07102d 0x1dba048c497002a) (w 0x201440080998132 0xce401a80a10122 0x123c23c84971226 0x13c25484ab090e))) (q (q (w 0xce401a80988123 0x201440089130232 0x123c23c84970f4e 0x13c25484ab090e) (w 0x141c13c86308133 0x1f34433874f0d72 0x1ed2054c7b710a2 0x161447781e51782)) (q (w 0xfbc577833f0152 0x256c01686a305de 0x198432d8d7105e6 0xc6c57c80750cba) (w 0x3cc459876c805b 0x11d451486e901b2 0x310451740a98c22 0xadc68280790152)))) (q (q (q (w 0xb43bb87690ece 0x5425484ab08f2 0xce418d848f024a 0x1e1a016c04f006a) (w 0x1eb4000858503ca 0x12ac2478497005a 0x17e40278339002a 0x13c25486110672)) (q (w 0xb648980990122 0x244c01a8b530ee1 0x264092802d102e 0xb60278015092e) (w 0x244c01980d30011 0x18a01ac04f005a 0x3f44648cc5182a 0x12a4308810b0bf2))) (q (q (w 0x6bc163841d0672 0x122c2568033000e 0x13c0168913091e 0xcc4a5801e80c7) (w 0x13c0168913058e 0x30844b0828e8067 0xd40d780630066 0x244c19c802d0952)) (q (w 0x12b409b402d809e 0x90a016c02d0067 0xd62478033002a 0x1ee4027c11914d5) (w 0x24659d814c80c7 0x1eb43a98bbf0f69 0xfd404881150232 0x11e424b803500c6))))) (q (q (q (q (w 0xd62478033002a 0x38c3ce8b1b0f05 0xb42478479006a 0x70201ac033002a) (w 0x28461482c70352 0x74204cca6b022a 0x2efc0d8842100a2 0x14616384970aaa)) (q (w 0x5404cc099003d 0x123c1fe821d1a32 0xb40198035058e 0x346404c40a98c22) (w 0x366c5ec80288133 0xb1c00a82930132 0xa428e89608053 0x12a424780a909a6))) (q (q (w 0xb401980511226 0x12ac0294029806a 0x1e343a7878280a3 0x183c0718d170d56) (w 0xb4019801514d6 0x14e24780290142 0x3a340d6854d0a81 0xa4c2cf8261157e)) (q (w 0x13442aa8c390c0a 0xc01d83188133 0x2b142a680590a42 0x26448989a1038a) (w 0x125c2aa84c509a2 0x103c30884ad0956 0xd42548269129a 0xd60298033005a)))) (q (q (q (w 0x1ba43c18a510f31 0x453588cd01c6 0xa4050803500a2 0xb4019801508f2) (w 0x18ac3ce4029891e 0x205a016c7fd105e 0x7a019c7ad056e 0x1d442cb403589fa)) (q (w 0x18dc045403b802a 0x276c03684ec80a3 0x13b2029c015003e 0x7247364059802a) (w 0x182402c808b8386 0x1db2029c02900a6 0x3cc31b87f115f2 0x357202cca6b119a))) (q (q (w 0x16bc4584099838a 0x1dac0e48cac8153 0x16e40148609005e 0x28e402982cd00a6) (w 0x9d441f40bb8052 0x1fc43c881b918ae 0x1eb40008805107a 0x2ec029802f092e)) (q (w 0x340444f89dc8003 0x197c319865d0d32 0x85c5ba8bae8183 0xa43b540d387ea) (w 0x34c00040d780a6 0x2eba069c20f01ae 0x1e5c4be886d0dc6 0x1dc03c8a42820f)))))) (q (q (q (q (q (w 0x288410184830882 0x1ee41a28d0f1256 0x34c3ce88530f9e 0x346405d80a1060e) (w 0x35c0008053005e 0x34fc4da801e81a7 0x28424b80d3020e 0x2ec26b80d70002)) (q (w 0x10bc183885681a7 0xfd432f8927183e 0x1e64430886d041e 0xbc68c80a101a6) (w 0x135c06b800100a6 0x1d142d140d38176 0x125c06987890f4a 0x2ec0508053005e))) (q (q (w 0x256c22d40d381ae 0x1e9459983f50cba 0x2f22083c7890ffa 0x26cc34c89dd138e) (w 0xb342aa8608821b 0x14c01480d30223 0xd14576880c81a7 0x1fac1fa8203067a)) (q (w 0x34c09bc8110f4e 0x14c01780bb0052 0x4da069c0d70002 0x14c01780bb0052) (w 0x92a09bc0d70002 0x6be107810d0d1a 0x247c3bf8167122d 0x218443481b910ca)))) (q (q (q (w 0x1ee4492811104ea 0x28401481af0f3a 0x14c0178d190176 0x34c0bd80d70002) (w 0x1b8c2d14001826e 0x43d2810714ae 0x2ec06b8d19026e 0x125c029802f0142)) (q (w 0xbc20540018052 0x18dc24b85a300a7 0xa45e3865d12b6 0x375a05dc1250002) (w 0x2ec44240d382ba 0x15942658bc28177 0x1bfc242840d080e 0xd1c311862d0dda))) (q (q (w 0x2ebc23b8cfd067e 0x4941fa80530dd2 0x1e143c7879d002a 0x38c075802f0f22) (w 0x126c05d8d1901e2 0x14e0008131092e 0x2ee01782cf141d 0x4940a9808b16f9)) (q (w 0x35e014800101c6 0x2ebc1a2808b00a1 0x2f1c16887990c12 0x35c3c881250dd2) (w 0x424b88cd0c6e 0x35b405d40518052 0x22e01482cf02be 0x146045801500a1))))) (q (q (q (q (w 0x2029c00100a6 0xb441e405180a2 0x8ec467820f040e 0x125c4db802d802a) (w 0x22e0288053046a 0x22c167815f141d 0x22e029823b0002 0x2ee11a82690059)) (q (w 0xec06bc2710f39 0xb44d981251792 0x125c5e3823501a2 0x245402880530052) (w 0x35a01dc5af0002 0xb436e86790126 0x2ec2fb8431119a 0x22c48a80150076))) (q (q (w 0x1844029823500a2 0x1dba016c001092e 0x265c08a807501a6 0x2014000802914d6) (w 0xb468b8015092e 0x1c12016c001122a 0x73c0e18143162a 0x401681590392)) (q (w 0x416880290c12 0x2194652877e8003 0x330c00f402d9046 0xbe42e08a388077) (w 0x14e03a814a80a3 0xd1452289d70a61 0x1e92045c015103e 0x1ffa05dcb3d17b6)))) (q (q (q (w 0xec41e140d381e6 0xa41e3800081af 0xa60a08001803e 0x41e42f821710b1) (w 0xbc00a8c110cc5 0x182402881c9019a 0x305a014c029058e 0x14616380010282)) (q (w 0x3361578b35025d 0xabc02a89d9003d 0x123c02881c3019a 0x433882c70052) (w 0x1e9401787a88053 0x62a028c27504fe 0x8b459140cd8b9a 0x4d416c82db015e))) (q (q (w 0x1e0a057c6590d56 0xea4157405180a2 0xd641b085308223 0x67c0ca84e8826b) (w 0xbf44dd83ca826f 0x52e2488d7e8287 0x202a0a9c5c31bf1 0x1fe20c5c80d0992)) (q (w 0x348c3dc419f987a 0x6c66d487f2835f 0x14bc4a689f908bd 0x23ba0e5c5b90b86) (w 0x2344400420386ee 0x8b61fa86c2840f 0x8d600f8a310011 0x7c0c281a91b5d))))))) (q (q (q (q (q (q (w 0x94e13f86188487 0x214a131ca250f39 0xab626f84d91542 0x1d62179c43b0851) (w 0x367400f425584aa 0xc00282348633 0xce60028700846b 0x99412e85cb044d)) (q (w 0xcfe1348abc84bb 0x289c20980cb0509 0x7a065c21d0b96 0x2145ef41b7836e) (w 0x20c00f43478006 0xf0e00085628753 0x7a1e3c37b0a69 0x355425f43cb868e))) (q (q (w 0x38444243fd8982 0x102e03689c2880f 0x1f2a209c5c51ab5 0x10760b981771982) (w 0x4820b5c16b1ab5 0x107e0a8814d00e2 0x10860b981770a65 0x51a193c2cf064d)) (q (w 0x42608c4d00ce 0x3a244114147891e 0x35d2220c15f02ba 0x2cdc42d445b8e3a) (w 0x21a42f1884888bf 0x2122241c6150d8e 0xb3464c448582ce 0x1b1c2428482890f)))) (q (q (q (w 0x124621d8868890b 0x228c23d83a70d71 0x23f47438447145a 0x35cc26044a9919a) (w 0x29ac05a84768957 0x12e646686e9023e 0x3272262cde90ff9 0xefc36386c90c76)) (q (w 0xa6410c44ed83d6 0x91c0208237001a 0x9445608103020a 0x20bc1e986530d26) (w 0x187a006c7fd01e6 0x2db43fe41038876 0x9cc4658d2a820b 0x208c42987cf0a0a))) (q (q (w 0x8de00a863b0e8e 0x214c3e782d51195 0xd861b088c089fb 0x3845358299048d) (w 0x208a290c60f0d26 0x2dec676452f85b6 0x13d4309454d8012 0x29ac28b801489eb)) (q (w 0x158e3f3811501b2 0x34f43bf8b691079 0x15b63f381b31a72 0x81412b824b0ff9) (w 0x208a12bc17b01b2 0xaa415982bf12fe 0x265c03681e304ae 0x18dc349856d03ca))))) (q (q (q (q (w 0x6cc06c88cd0c1e 0x2e6400a42578fce 0x1f9c0d9856304ae 0x95e3f381a90a9a) (w 0x1f9a2a6c5170fcd 0x29ac08a80211852 0x95c06c854d002a 0x13d627a8c5884af)) (q (w 0x14be0f281f70a5d 0xb7e16f8c8d0fcd 0xf4c0f2840b029d 0x130a205c60f12fe) (w 0x1f9a2a6c4970bfe 0x37b41bb452f8a5e 0x15b60f987e68ac7 0x81406c823f1cd5))) (q (q (w 0x31542c1457984d2 0x156c2d1ca6f0b2f 0x15b6386856d0566 0x522e0c5210f39) (w 0x29aa2b6c56d1a9a 0x545528b1f0af2 0x13b442445799046 0x13b441145f78002)) (q (w 0x21242478b2089db 0xa54476898309da 0x540f2856d10ca 0x7c43bf81c51046) (w 0x32f42bb45f98fce 0x1f9c0f785f88bff 0xa2c61281de8bf3 0xacc31b82e30e2a)))) (q (q (q (w 0x1f9c2fc870d119a 0xb8c13485208c43 0x18843ce870d0566 0x14862fc802f0ffa) (w 0x3fc466863704c5 0xa242e3826084c7 0x188456087fc8c43 0x2c7a315c14d01b2)) (q (w 0x8dc27e868504fa 0x2cc3158869197a 0x18dc131879d029a 0x233415a888b040a) (w 0x214c386890d154a 0x8de2b6886510b6 0x132131c5211046 0x26b45fc806d0696))) (q (q (w 0x5fc0be886103c2 0x356c12481ad02f6 0xae410682e304d2 0x18cc15082a30566) (w 0x197432f86610d32 0x1ee43ce80e11a46 0x1ff40af81650efe 0xbc24184851092)) (q (w 0x1f3c13180150d8e 0x21943f38853105e 0x13642d85f90ada 0x21841a4817d1359) (w 0x309c0398b310492 0x1e743bf8cd101c2 0xb9c64c826902ce 0xacc42487fd05c6)))))) (q (q (q (q (q (w 0xa8400a86c7005e 0x1a6431988ff119a 0x197432f86610c6e 0x21943f38853105e) (w 0x6bc3ce4073907a 0x2124145815f02fb 0x5436382e305ce 0x9a414585c0835f)) (q (w 0x17e415981af05c6 0x3bc03b85aa841b 0xd44535814f03d2 0x1f3c0d7820d1046) (w 0x21942fc8853105e 0xacc026883d0ada 0x542dd8620835f 0x7a4342420d805e))) (q (q (w 0x214c535857901b6 0x208c00a856d10ca 0x8343ce87fd005e 0x8ac0d787fd0b8e) (w 0x13540268073040a 0x6be2b685f910b6 0x1ff4193848702f9 0x1b1c017817d9092)) (q (w 0x1cc0d7870d002a 0x15b442d84d50bf2 0x18dc0be404d809a 0x1a6c00a86c7005e) (w 0x17e402682a3154a 0x208c00a8236809b 0x5f6220814680e7 0x260c0d480291841)))) (q (q (q (w 0x2c7c0f5877f02fa 0x5f6159861d0fce 0xe020d7c1f91a89 0x1ca0fcc3f701d6) (w 0x1ff40f0802f030e 0x1f9c0a78ac100da 0x1b1c33280738bf2 0x83640880011092)) (q (w 0x8ae3f381a10352 0x219411bc5f70efd 0x276c49688231b66 0x53c3fe806d005e) (w 0x2334535863701e6 0x442486c70fce 0x3b42f642638456 0x23fc0758425093e))) (q (q (w 0xcc462f8a4514d6 0x214c41787cf075a 0x1b43f042a18d8e 0x19943f3814f15f2) (w 0x212436388a08547 0xa8443242b98002 0x2192150c6c70546 0xbc4ed84ed151e)) (q (w 0x1b402187fd1946 0x3ac07887b908f2 0x6346e28d0501e6 0x83415c82a114d6) (w 0x1f3c11582631022 0x1b1c3f38853105e 0x2042106c0011092 0x5ec266422b824a))))) (q (q (q (q (w 0x1b4020807103c2 0x18cc3f3882f132e 0x7dc5f54071921a 0x98e3f38823181a) (w 0x2042150c4790a21 0x46409287b9058a 0xae62c288648547 0x8aa151c2a30419)) (q (w 0x83415187e71822 0x219411b8822841b 0x8340f981ef03e2 0x2692106c7e70546) (w 0x325a115c39d00be 0x17e18b862500be 0x1f9c0ef806d1a09 0x68403942378d8e))) (q (q (w 0x233431b8237024a 0xb2460840738d8e 0x1ee43f380731022 0x1ce36386c908fe) (w 0x184a11bce8b088d 0x70c6ad42a3841a 0xcc60368250864f 0x1b2403984791641)) (q (w 0x171c75040738d8e 0x9bc13e87fd10d2 0xaf412b82690fce 0x214c3e78131174e) (w 0x25fc11882b30fce 0xe0614a86c7163e 0x28b41c0847f0f71 0x50c43243818d8e)))) (q (q (q (w 0x1dfc70685bf1322 0x71c0e780670c1a 0x32405f8069028a 0x1a62e38261044e) (w 0x1a405fc0d9150d 0xacc039863b0de6 0x28b423c8b1f04d2 0x25fc1c088111306)) (q (w 0x2ad441e40698d8e 0x1ff42d2835100da 0x214c41787cf00d2 0xe044088073073e) (w 0x972034c20d0d8e 0x50e00280f9030a 0x50c2b480bf1779 0x34ac13f87fd0f3a))) (q (q (w 0xe04408806910d2 0x1b1c58f82690fce 0x8340a04069841a 0xecc0188864817f) (w 0x21a431885ed0742 0x1f3c3fe8d2b04de 0x8c40398853105e 0x10c43638b1f12fe)) (q (w 0x2fc248414380d2 0x216a034c0690286 0x5ec17f84f71312 0x1dfc0418b010736) (w 0x1f9c1d683bf107a 0x356a0a1c39f041a 0x8e0eb80230ad2 0xe6c0d083c71079)))))))) (q (q (q (q (q (q (w 0x216c275802303be 0x8343f384f111ce 0x160c2a38a4513ae 0x50c43285850a06) (w 0x1b1c48689f310d2 0x3a4a011c073073e 0xe7c10682ff06f6 0x2db42624145867a)) (q (w 0x14d40a284eb10b6 0x1f9c01181db0342 0x29144eb888b041a 0x360443085830a8e) (w 0x50c43285850a06 0x1b1c48689f310d2 0x1a40f28073073e 0x5ec66e40238546))) (q (q (w 0xa8c0a188650046 0x24344f987e710d2 0x794039839f0d8e 0x1a843bf402380d2) (w 0x1f9c1d683bf107a 0x9420a1c39f041a 0x14d40a284eb1b46 0x218442d8d5b0342)) (q (w 0x160c6c08a3d0a8e 0x275c48689f30fce 0x1b1c4668637148a 0x79405f8073073e) (w 0x5ec275845e817f 0x1dfc17f808303c2 0xeb41df8143107a 0x8343f380bf10ca)))) (q (q (q (w 0x1cc363890d13e6 0x15bc15c40bf83ca 0xe7c01180bf0a06 0x8e03481e500e6) (w 0x1a60c281870ad1 0x20c0f08b0b0c25 0xefc0a1883d0efe 0x1f9c0dc8865075a)) (q (w 0xbc0398263041a 0x380a05fc0231046 0x1cc1cf802304c6 0x1cc41e83ad10ca) (w 0xbfc21d8a908287 0x8343f380830736 0xbc3fe839f0d8e 0x2fc43480231046))) (q (q (w 0xe6a05fc14300e6 0xcc40a2c1e109e6 0x1dfc1df88650b0a 0x98c0178143017e) (w 0x1cc1cf80231046 0x8343f388cd0c6e 0x158c6c040238d8e 0x2fe0a2858480e7)) (q (w 0x21a20a1c4f503b5 0x18dc4684145966e 0x83459b41c7919a 0x18540e38810839f) (w 0x1ff443281cf10d2 0xb1c0e3c20d16da 0x2db43f381b51776 0x50a0e3c1c7041a))))) (q (q (q (q (w 0x1f9c10681ad03e6 0x9a40be4143838e 0x21243f38c510dae 0x23443fe41c78046) (w 0x183c35183d3038e 0x71e16980150c76 0x9cc12d844b10d1 0x233a0e7c0231092)) (q (w 0x545358b070532 0x3cc0e7822785a6 0x83408281c710ca 0x9cc2918d2a820b) (w 0xf4c3fe825101e6 0xb4c00a860f0d26 0x73e0c38cde838f 0x73c128806d014d))) (q (q (w 0x414408860f07a6 0x29e16980150fce 0x41617482df05c5 0x1f9c08b81a91021) (w 0x96e0af8e34839f 0x1b40ef81cf0f72 0x2494348863704a2 0x5ec08282691a42)) (q (w 0x3cc01188490fce 0x29c411802f0ffa 0x29c12d8822839f 0x9463f380231092) (w 0x13ec18a89130be1 0x17146258b970a02 0x59408b82910ada 0x6fc0d482e71022)))) (q (q (q (w 0x50c26b820d020a 0x21240538823005e 0x76c0d081e10046 0x9443dc87e7039e) (w 0x4163f381ef014f 0x1f9c30a86d510d1 0x3ea0e7c0231092 0x95c062898302b2)) (q (w 0x97c60d8bbd157a 0x8c42485cd030e 0x9a44bf84d70fce 0x7944118143163e) (w 0x3160828015014e 0x83406281c70289 0x28fa062c1051046 0x149a07dc3d517da))) (q (q (w 0x212410680fb0bc6 0x17345cb80c50046 0x1f9c0a184d7030e 0xc5419f8b1e81f7) (w 0x208c00a80a703ca 0x61c60d85cd020a 0x50e3f3814309ae 0x8c424890f01f5)) (q (w 0x1d5a07dc143018a 0x130c25f8a1519ce 0x1e742e28d4308b2 0x71c134827110d2) (w 0x31407d87fd163e 0x79408280151046 0x8c424820d014e 0x8c4898848814f)))))) (q (q (q (w 0x25fc1598609018b 0x208a07dc2d3002a 0x7940e480fb03de 0x45c03841058fce) (w 0x14c3dc407194d6 0x18541a7886880a7 0x28241ea8865064e 0x3840388053107a)) (q (w 0x59c3dc879d0efe 0x21243f3815f02ca 0x218411d80a70046 0x1f9a029c105073e) (w 0x278441e40719272 0x14e02980708287 0x11443ce80e7019d 0x10c405383d51422))) (q (w 0x8340118849097e 0x32f4207889c80e3 0x2124227845110d2 0x10c400a80a70046) (w 0x28b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1843423),(6,1072129220748354304698114048025),(10,1572993),(13,8539149479943677134524627072172039),(14,1121523315909451977),(15,174),(17,16241279073),(20,15101026487),(22,911197017781428493072353525839),(23,1581239),(24,136905372663886),(25,7600923335263932358715),(26,15771771022),(27,106114617442446),(28,55616491349509745386061958),(29,129205234262192),(31,4464621025927824416824),(35,544997684231471129),(38,75264561531032931966205978),(39,8590172182),(40,702645112874147868),(41,73148646104273847376035895),(43,96768768655499),(44,927841588461174810),(45,8191286714466965872779),(46,1080966727188471920),(47,579425459811472533093126094982),(48,599233709661082659456545456166),(49,1089956880321495062),(50,1121499123901980838),(52,8191178623677325320289),(56,846824135775608343451799535671),(57,132506923270320),(61,157231907741707),(63,614090803521227667738425557089),(69,8633940977004730507328),(70,2028404384167974967734208441761807),(71,1040432131183337622),(72,50583038017558),(73,188024206589974),(74,12550807706),(76,1085497267669598397),(77,4722888963655520280658),(78,1112517766459023561),(79,128657693171867),(80,12483526683),(81,63226885136398),(82,222109201014823),(83,16242237554),(84,1103448436743397464),(86,29233222134318968871025431756740292259702395551754),(87,589390329467440288004370983481474638127130),(92,2028471242300489109506482273075206),(93,157242377863182),(94,134700644655253),(95,596754201993319784273983955086),(96,710635919714376543991970873366),(98,133055739658354),(99,123708950913169),(101,133605830910135),(102,1040432681274515591),(103,12618662943984819306518),(104,3408064),(105,136351656640535),(106,203417369329699),(107,111225898279994890541080593),(110,188024206442518),(118,1504253408134668358),(122,190223229730842),(125,8929287091146296139824),(128,9113533846159560597658),(129,66528037576783),(130,133054330183794),(131,111834493805477343605424178),(132,9150449853955188408377),(133,66800678634040638034854036),(134,15385575412617666027546),(135,1090000317541195929),(136,869298094726185114),(137,1292591922296774670),(144,14351864159359312551942),(147,14942159969718018203654),(148,105565800366107),(150,579425762153675467284199104716),(153,8929043849485673349146),(154,1630361895557537869),(155,1612345298024603689),(159,1121528812863611072),(160,16711925943),(161,599225243416714156311593803801),(162,73148018932985340976054385),(163,1013413280990077073),(165,133604958503069),(169,9187577560622266007734),(173,1121528811051483319),(181,9150670554526186340527),(183,96722330575308749361905720),(188,1819509228529057826),(190,73148313634990718657732664),(192,1324087979945549830),(193,1324114368224616454),(196,1040445325121503367),(197,8634112156672665083962),(198,38689316013368327199277085),(199,1121523865061097655),(203,113263389532307),(205,7870367246532081557997141132328977),(207,8634112154473641828406),(210,2435231450148756340742),(211,222108462702602),(215,1085497267669295249),(216,8264961052934377193498),(219,129207784562827),(220,16712081601),(221,8855274888140710928435),(224,846779545692635279),(229,1121529912710758584),(231,73146911988712283967471729),(233,842270998598598822),(238,792729752825872427),(246,33853612532238480144875536),(252,12766687287315035013139),(253,12281102350),(257,1085496718383448252),(259,1288135059027001399),(262,16242172018),(264,1121520016837714127),(266,1338782651207984607975840436797446),(267,1666395091227172914),(268,282270278373146871828672757766),(275,292766415130648598),(277,8634076139426088837262),(278,190223229730875),(281,3166841946426044148030950735741819418986127386),(282,13893034119),(283,16617317561419301641822431885672923142),(286,59822521210098784730594229708680224808),(289,113812004331655),(290,21269960407058144679213519958347923490),(294,864793393506254922),(295,12282290311),(297,4464621029226359300121),(298,70376529748018),(300,131953878499355),(315,96722736381154323641933880),(317,38690090848689662831632432),(320,13282196222757367775281),(321,247607352773361936419373989912),(322,133603213631642),(323,73148646198845036336513074),(326,75264709114048804917002392),(334,1013431976445845649),(336,544986688108634168),(337,16510763122),(342,24832262245),(350,30225396254380090307395612),(363,2271899778879121177442568313651206),(368,12886138894),(370,576524531696025650),(377,1540297599524421702),(378,7626800101776549316084055187292256),(384,74961665777190734366769202),(388,9150422813657874776121),(389,284756435243643170799032221702),(391,103375185313602399072010312),(392,1121529914053157089),(393,136905506832562),(396,113811265994887),(400,576520133112619050),(403,1067479567739257007),(406,1067476268801638496),(407,127558852591799),(409,12550643851),(411,132502896591014),(412,74357866968201517417545863),(413,106114617417881),(419,8486434621845811880075),(422,12617998490),(424,247611886577276428050749587490),(425,16712098012),(432,32947139744646767883649058),(433,1116992773347090489),(435,1612345848116297801),(438,101713416036412),(442,14832697501),(443,1085496716839944380),(446,12765561274708250542095),(459,74961887318280646809354337),(465,123314603015258981840576578),(468,13892722831),(474,1117024664016519257),(475,130873119857278282312908825),(477,62871558931738411075223692),(478,136355616620659),(480,2271877492634163252127011237855298),(481,15100747921),(484,73148904475798215396540577),(485,1035941726299537547),(486,116562259992721),(489,3547423),(493,113262180548635),(494,235850747658262),(495,72846082666534654858330288),(498,1085494517279613073),(500,16376365213),(501,6973711533054597242934),(508,284756435243629658348332335110),(509,188024206590022),(510,8302034753246746378393),(513,1396179110363332663),(514,112443752355270242096021554),(515,157234122645529),(517,71031291772843339282874394),(519,1116998272919207993),(521,9187591037882687938730),(523,188024609194009),(524,132503769145519),(526,199027308748835),(527,117578587792402862385053713),(528,199018853261347),(550,12322933991431280402446),(553,1117025764669923533),(557,435582699335138179984660135717740029878278),(558,16376103089),(560,5050914270538022510648064725336118),(561,8264979114618329759840),(562,2596448045215476163395107301294146),(568,157235196149771),(576,157242646298638),(579,136904298733721),(580,132506923581645),(582,9187491980683265704093),(585,1679517),(591,8296332496021207130562548075782162),(592,12550815771),(596,123315156417588339818381337),(597,8892344075503913009312),(599,113259563843727),(600,1532075),(601,100066027552795),(602,106114617491598),(604,8590540819),(605,9150512907648506642489),(613,194620672491619),(615,117570803266390011985125382),(625,136355616964784),(626,4722884429266077171738),(636,869297544165040273),(643,1441218405574451217),(647,1441281085924712504),(648,990858444381102136),(649,8590147598),(650,1085491220153868441),(651,12953542831),(653,1085494518890602672),(659,9150693078025170075814),(661,9150666030035837517881),(663,96722994878766834965692476),(667,1585329197751697425),(668,7637758287066455728262),(669,1013431975439179921),(673,132506721845329),(677,13355924648406880313355),(678,8302030243050049241230),(680,1666430276136091730),(683,129206375235754),(686,136905372631185),(687,1121528814138654798),(690,576523981134954575),(692,8486502173637977514081),(701,12765664867394949373978),(702,136905506963666),(708,6899906528621179781254),(710,7627097208897392872371151748735037),(713,9150666047629634240600),(715,1085497265991680176),(716,1504261106326700111),(718,122105197422659803399127074),(720,104580717400733506196652058),(721,132506990379184),(724,175926223011888),(725,16616688747295328213806331075152134150),(726,708169711669853796233432752182),(730,1675403390463148084),(731,1675405039931916340),(746,70372704051225),(747,8191349778607792300230),(748,886434588447054839993682411584),(751,8302034753246343700633),(753,136904298848416),(754,21269676336945240383417733284783931410),(756,15089733922307694616582),(758,15052993577442018426946),(759,124528251687765581851271193),(762,576522879072960529),(765,6936831699055900621963643819474950),(766,1013431975908974745),(767,7464540825551798430111341952499760),(768,8634112177563386011744),(775,3539072),(780,544997684231733304),(783,62128917250127),(784,1121496924475826326),(785,14351864145614343323654),(786,8486502186836680622214),(787,684626314707804176),(788,1747451634491129890),(790,14942159955973048975366),(791,15089733908562725388294),(792,1842027226665910306),(793,3449143),(794,9187491980680044454033),(795,3514655),(796,3547451),(797,3383424),(798,1769969632627982370),(799,911198831170329078187952701488),(800,3911160132179350323210),(801,1540294301392166934),(802,1117025764670005474),(804,1823994135250690054),(805,131953946189936),(807,932341341542989970),(808,136904298848439),(810,111834013960417611940257874),(811,3514653),(813,3383583),(818,2351232),(819,1805998429646946338),(820,14499591248083033849922),(821,75264709150085300732174543),(822,3187015),(823,3186983),(824,16309272759),(825,3689610052110486142986),(829,132506990280785),(830,9187564043226314096814),(831,916146356987535491015058538524),(832,1080987066072694873),(833,1099011914909606109),(834,34458075451054643992657938),(835,8965964399368870273158),(836,74355727132347923939418138),(837,3088695),(839,136905506652337),(841,3547447),(842,132506252337312),(843,1022612830390735940022195150877),(846,129207784136843),(847,30225396254379540551581724),(851,1585337445699559516),(853,3547457),(854,1080990368231456839),(855,2028448957264014187361744988487686),(856,14942313105852063088706),(857,123709890822301),(858,63227824381966),(859,14942407690241203339330),(860,15052993570294320398402),(861,1121531559494459497),(862,190223229878346),(863,262473514573395310948597170186),(864,1121502422637977753),(865,190221015138363),(866,13892706439),(868,70375254491216),(869,3514703),(870,126456051843095),(871,8486502187386772455563),(873,4722884429816101527578),(875,11806956639300933394492),(876,4722884450159281504278),(877,4685689757393953524971057843757082),(878,3514711),(880,4722659249833994567694),(882,66495384587232293868208150),(883,1540287702913114167),(884,3514715),(885,1396146674501820431),(887,239478555724340992991440336951216474191483124073021455),(888,8302034751047790559389),(890,96218407903247),(892,576505837582368838),(894,19193585693),(897,576517382521610257),(899,8302034753247350628509),(900,1008892084880891931),(901,200118633341009),(902,576493741612023834),(903,1108019114164330709),(907,3416427),(908,136905507037386),(909,11409866894),(912,136905506381971),(914,4132561606655254790178),(915,8634076139976448901318),(917,8486502192334641946826),(918,3022976),(920,108203325476538536287412239),(921,96218744406158),(922,12618608887593540714578),(923,1085484071852146845),(925,1094477526137757853),(926,1121531563520761913),(932,1085491220020134095),(933,19193618457),(935,11806492703664504242205),(937,576519582350196815),(938,869298093920854161),(940,3408000),(941,72544183072845150305247286),(942,1121524415823880413),(943,1450113),(944,132505983885488),(945,108203325485551235583762511),(963,576496490391142429),(977,4722803380417515184157),(990,414376250661453846),(1007,1040428282691068039),(1012,6457126115808912089148),(1078,157233853972505),(1079,196819561537603),(1080,1035941176878358592),(1081,14832836817),(1082,999912930287362190),(1085,2629919),(1087,9150621011627119288416),(1090,19193618454),(1091,1288165845353037846),(1092,102816283074587),(1093,3449209),(1094,3088705),(1095,123157785346075),(1096,1121530462130856089),(1097,1058449279075868826),(1100,4722884455657577693222),(1101,1558308694733742091),(1102,576527279736946744),(1105,70375254458448),(1110,3481959),(1111,1116994972370542650),(1112,544999334170386520),(1116,12359895052267089952816),(1118,128656485195914),(1119,500915750973232424705161973518060919259202),(1121,1058448728514674830),(1124,1094478076094898346),(1126,3506304),(1127,576491542320398358),(1128,19193618487),(1129,8855301932278463569979),(1131,886439423818548630703670313030),(1133,576493741612089370),(1134,70376865144912),(1135,124523824041332732282282032),(1136,1094477525801844870),(1137,8302034746099316695182),(1138,11437526296992653131814),(1140,1062978716488294539),(1141,1999019),(1143,132506923630800),(1144,1121528814205984944),(1147,13355960682153647923242),(1148,1085491219751624864),(1149,102816283861146),(1150,3514721),(1151,3481935),(1152,16309346526),(1154,4722803382616941281306),(1158,3440768),(1160,9187564037178396377293),(1161,15101305032),(1162,15101075613),(1164,1040432131049119914),(1167,508965587066789905),(1169,157783609983014),(1170,252231818252861462),(1171,3449175),(1175,252231819058167830),(1176,8590385178),(1179,106115489980576),(1180,12953444512),(1182,1117015865104736310),(1183,1121520017173250208),(1184,9150593972441799458873),(1185,8301854576272678174774),(1187,14315123807345938333762),(1189,6936818046562217615494),(1190,136905506881720),(1191,67404551261561588951695506),(1192,16174817464),(1194,136905506963634),(1195,1094504467595583658),(1196,16510623951),(1197,3416411),(1198,1058470171071963274),(1199,75264709154586151379206328),(1200,136905507012824),(1202,73148867559781619311984662),(1204,136355549806721),(1206,9150670554527931408584),(1207,16174817440),(1209,2068998919981883390543564107759622),(1212,1044962120432017583),(1213,1040432130981970062),(1215,70373106745392),(1216,8486340029205837258813),(1217,8929061886975671803965),(1218,842269348726947979),(1220,13208413754460270542886),(1222,123155772080155),(1224,1585329197751664657),(1226,1035913683047768091),(1227,8590114830),(1228,9076640358562769608851),(1229,132505715417264),(1231,470968576271451606302033225054781954015238),(1232,15772238013),(1233,3449203),(1234,8634076139426088599690),(1236,999912930018443345),(1241,3416435),(1242,11745411214),(1245,132505379938511),(1246,129207784038539),(1247,132506923581610),(1250,16376365117),(1254,1666456664482406450),(1255,16712130787),(1257,111830102944390724457275474),(1259,3481963),(1261,12685009038),(1262,11585073225236054728730),(1263,14765490285),(1265,1085497268072218825),(1267,896330855206393169521863557162),(1270,8486322025257252274310),(1272,8228076619823156764810),(1273,3449191),(1275,9150670557827942711496),(1276,136904298930380),(1278,16175038651),(1279,13872528070710124806169),(1280,9150638968851158327395),(1281,8634112159971199967296),(1288,132506252378321),(1291,1094477526070542490),(1292,1013431976714641568),(1295,1094477526070509718),(1297,576514084523188246),(1298,19193348121),(1301,576527280542253112),(1302,70375254491224),(1303,70374918864922),(1304,113811735830663),(1305,247613398214211335395356065798),(1306,1108012515953549478),(1308,1999068),(1309,262466865186225991416331493382),(1312,106115221397657),(1313,30226207992195121533763590),(1314,3473536),(1316,123709622419609),(1317,132502963167313),(1320,1558304301116940317),(1321,8965941876972687024262),(1323,157234122432534),(1328,129207784562893),(1330,2744448),(1331,576504187979350030),(1333,8590147606),(1334,70374045958161),(1335,132506990485680),(1337,1085463728604979342),(1338,4722803380417380696086),(1339,13577312604388730871887),(1340,48383209693210),(1341,1585333595798102089),(1342,1121528814205984976),(1344,9597616150),(1345,70374650331158),(1346,576517383058481174),(1347,8590417942),(1349,130306356682952),(1350,136905372737757),(1351,16175038621),(1352,70374650331191),(1353,133606502310101),(1355,123708951240857),(1356,16712098014),(1357,16174522461),(1358,136903761952921),(1360,203417436708962),(1362,576493191252230170),(1365,112443752355270242096283730),(1366,792729753094414482),(1367,999913480378728583),(1373,8486502187386772472008),(1376,19193585690),(1378,16174940349),(1379,289712427268365160154757873716),(1380,13208413754460270772294),(1381,1121502421899804825),(1383,170428060852274),(1385,8302034753246746378385),(1389,188022394601527),(1390,136905507045596),(1395,9187573055922724569288),(1399,190221686227003),(1400,132506990280809),(1402,1094478076094660755),(1404,157235464585233),(1405,157235464609809),(1406,70375254491162),(1407,28723388481),(1408,932341891634348177),(1410,1585320401054597185),(1411,70373106745400),(1417,1085473625417654417),(1419,14765490353),(1420,16376537276),(1423,70373106712624),(1426,72846488431799447537066040),(1431,4722911482202137485337),(1434,103366643761299),(1435,16711999710),(1438,19193372686),(1443,96218677100583),(1444,70376462450714),(1447,235851150409750),(1448,1117015865373171770),(1449,70374045990929),(1451,16376488129),(1452,1085496717980844236),(1453,136355616964783),(1458,126456052449450),(1459,11812519951),(1460,157235464552465),(1462,15503966391),(1465,103366642786331),(1468,8590139406),(1471,1117025764334338260),(1472,110025605532102609328504906),(1473,136903963279560),(1476,8929066404873044705419),(1477,96218677297201),(1480,1085473625417687185),(1481,1117025764334338265),(1482,1630361895557636173),(1484,106115422830746),(1487,100617059156103),(1488,132506923507913),(1489,1396214294534086678),(1492,1058449279075721355),(1493,8670987631525918793867),(1495,1558304300445851707),(1496,121510599155912),(1499,1540287703315791951),(1501,1089974476467519658),(1502,1040432681274695830),(1505,576524531696156754),(1506,15772434634),(1507,15772385437),(1510,11437499272096421175334),(1512,132506923581646),(1513,123160135016604),(1515,13208413748962376736809),(1517,19193585678),(1518,3652689535766555082758),(1521,132506923507916),(1522,999912930018443339),(1527,68010268703105896915665053),(1537,111225898279992691517685777),(1538,15772115115),(1539,1080966175620202523),(1540,12322934001327489499150),(1543,846779546095444138),(1544,103366643810479),(1545,6936818041062713081990),(1546,136355684114619),(1547,136355684122812),(1552,133053457809578),(1553,14832787602),(1555,15772434607),(1556,102816082509966),(1560,1008908581582118970),(1562,1504261104783188038),(1563,1504261104783187982),(1564,136905507045564),(1570,1058470170803527855),(1572,1013431976714305625),(1573,9076838540035648512135),(1574,123709286916241),(1575,96768768532615),(1576,1040432681274704047),(1581,9187586568372216447160),(1583,1585329197751697487),(1584,13577348635934797389872),(1587,576519581544865806),(1590,8892344075504718643412),(1595,15839232093),(1597,1013423729169260689),(1598,1116992773347287094),(1602,123155503849561),(1603,136354475475033),(1604,1053965468308422745),(1609,9113556364152797864000),(1611,8634076139426289926282),(1617,193138594659002634868287946758),(1620,5050916748231932654310808907808912),(1621,13208386729564038815782),(1623,130303940485286),(1626,579425459811472533091179905158),(1627,75264635363083714307678358),(1628,549708249223177143685128798234),(1629,1765440743427858438),(1632,1630361895557521450),(1633,1058449279075877039),(1636,9187582063123052830896),(1637,846779545692487814),(1638,1062978719843836079),(1643,7626800101776549144912080545464376),(1644,1099011913835569335),(1646,1085481871218172070),(1648,1540297600731914262),(1650,1107986675684991111),(1655,8228090131172130373779),(1657,846779546565165203),(1659,30225137972934863472574470),(1661,1040432681274720431),(1664,11437499272096421175318),(1666,8590417934),(1668,103366643802259),(1669,136905507012792),(1670,1008919573410086987),(1672,66526963794000),(1673,66526963761232),(1676,12215058455),(1677,100953939941889616323723278),(1678,102266795671575),(1679,1112522711106011159),(1680,170428060852262),(1681,1288061932712206361),(1682,11806492703664571342873),(1684,1013431426757140633),(1685,66524816007216),(1688,1117027412326547608),(1689,1504258905759932430),(1691,9076635854963142344819),(1693,1914089222441812010),(1694,932341891634380939),(1696,50583038287894),(1701,1013431972486389905),(1704,767576023550124882096065527823),(1705,14351864157160289263626),(1707,16174678173),(1708,153824247165813226898073070772647151149090),(1709,1035927981665935530),(1713,1558298802887548957),(1714,1414163272303001629),(1715,16712081633),(1716,9187564039927511089312),(1717,1013431976714248337),(1718,136905506914492),(1719,13872496542763753201720),(1723,9187491980133442781341),(1725,116010960470195),(1726,8892371089403418116271),(1728,132506923434160),(1730,53330676514872),(1731,15772238001),(1732,134156258082877),(1733,70730425516612727025139738),(1734,576519582752784426),(1735,4722884455657577725994),(1737,71031291808900181231067275),(1738,9150404801458388541468),(1743,22951780374),(1745,3288653839),(1747,11806492703664235683857),(1748,30790016974874),(1750,136905372786877),(1753,102816082436238),(1756,8590729241),(1757,8302034751047320739985),(1758,9150404794861318774800),(1761,123616354697178088592392221),(1762,70375254491195),(1763,9187491980683265974429),(1767,8590172174),(1768,70375254368282),(1772,10470252679),(1773,102266795638811),(1775,136905507037341),(1778,102814874558598),(1779,9003105611887295299755),(1781,1612345298024783910),(1785,1666395090622832695),(1787,11745214503),(1789,9003105606939492958390),(1790,864776896872423488),(1791,104580717310647218790326330),(1792,190222692925451),(1794,157234122432526),(1797,136351925075995),(1803,837753100084912186),(1805,157234122432537),(1806,8302034746649475285145),(1808,12322934004626023915534),(1810,16644972774),(1811,842273747645841542),(1812,1008908579233275962),(1816,12550619275),(1817,6936818045460759527558),(1820,13208337187768711716887),(1828,157233853997081),(1830,103366643802266),(1831,8965964399369407144070),(1836,190225914150986),(1848,1974449),(1850,157785422086166),(1852,1058472368484516015),(1853,157242646298646),(1854,1089977225246589103),(1859,1585337444088799309),(1864,136905372786896),(1866,70370489188366),(1868,932341339932188806),(1873,1040455772025577647),(1878,16175169744),(1879,517946396499173402),(1881,16174629006),(1882,235852962398278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc43bf81eb01f5 0x21940a282fd189a 0x83448984bf00e2 0x208c11d80231092) (w 0x14c00a88cd0dba 0x7ac19380fa80e3 0x8ec05387e70efe 0x14c4118865020a)) (q (w 0x20441598b7281f7 0x9c46918d25119e 0x1ee43ce80e110da 0x8c424815d02c6) (w 0x183c1e9863b0d46 0x384536883c820b 0x2bec3dc41458f3a 0xf5441e81450a2a))) (q (q (w 0x1c4082877f01f6 0x54411860f07a6 0x8c424820d00a6 0x540798a6c80a7) (w 0x1e72038c2d30efe 0x34ac138886908b2 0x540118849163e 0x2aec41e40fb85a6)) (q (w 0x14d419e8d6b00e2 0x8ec0538d5b0342 0x151c52289d710c2 0x12f407d81e50b06) (w 0x8341698015018a 0x14c01188490fce 0x1e7455d814280e3 0x68429a833d00e2)))) (q (q (q (w 0x7942c18d5b0a8e 0x31425e843101f6 0xb4c00a8a4513ae 0x8ec053885b041a) (w 0x21243f3805310c2 0x359c29240718046 0x16140118849014e 0x1f9c038882303ee)) (q (w 0x244c25e407180a6 0x8c424820d020b 0xc344cf414380a6 0x13419e895b060a) (w 0x46455d865d0266 0x25941ab88111cf6 0x185443489f9039e 0x1e743dc80e1009e))) (q (q (w 0x1f3c0b2816702be 0x8ec053885b10a6 0x10c4038886510c2 0x14c06284c10286) (w 0x13610680231092 0x21b40a882710ddd 0x1dfc0b1879d01c2 0x1a8c32683d303d6)) (q (w 0x208c31d860f01f6 0x314260804d002a 0x20bc3e781430862 0x8c424820d10a6) (w 0x136038886500a6 0x9c4027c17d160d 0x2124106853b0f3a 0x177a029c04d0046))))) (q (q (q (q (w 0x1bf43dc4071891e 0x9c43ce8071018b 0x14c3bf81eb163e 0x1340118849041a) (w 0x312029c60f07a6 0x32062c60f07a6 0x12f41388d250862 0x31428a848f0f3a)) (q (w 0x1a8c307823b041a 0x14c4328a110c76 0x8c424804d05f2 0x14e0b28e1c801b) (w 0x2184053859910b5 0x20f41cf88cd0d96 0x8c424804d079e 0x123c72487b8818b))) (q (q (w 0x212417b80530f3a 0x18a07dc20d0046 0x8ec260815f1a32 0x3441180c500a6) (w 0x8c424804d05ee 0x208c06280fb041a 0x13430783d3001a 0x1b400d8a42801b)) (q (w 0xd0c1ca887505fe 0x11d441e833d0696 0x197c048895b14a2 0x38472481190cba) (w 0x214c3e781670efe 0x216c0118849041a 0x266a00dc31b014e 0x21a430a886503ee)))) (q (q (q (w 0x8343f384c3127e 0x18e0118849002a 0x10c41948727019d 0x11e432f84bd124e) (w 0x2184053801b1c92 0x1e74070815f0f72 0x8c42482f700a6 0x6e00a8063041a)) (q (w 0xf3c05380e112c9 0x21a4243879d07c6 0x6c1f088650c2a 0x21240068015009a) (w 0xe6c1e4400d8046 0x2e840ea832b18da 0xbe46c089bf11de 0x13613a86188037))) (q (q (w 0x29c26a8c270fcd 0x171c4fb400d801a 0x1354309854f0036 0x171c04e89f68037) (w 0x6c30983d50afe 0x8c42483d50d2a 0x1ff405387e7041a 0x17bc3ce401b801a)) (q (w 0x8c42484311492 0x343fe802f1046 0x6e2ad801a80a7 0x1dfc04181c303bd) (w 0x21a463081e503d6 0x212441189590b8e 0x18ec39487e70046 0x29c42d801b10ca)))))) (q (q (q (q (q (w 0x343fe802f002a 0x94c3ce40638a8e 0x21244fc8a4910d2 0x208c053885b0046) (w 0x10c400687fd005e 0xbec0318b7e8123 0x212410684bd0122 0x50400d88650046)) (q (w 0x24600687fd041a 0x260c08d80af053d 0x18e441188531022 0x1ff401780150c1e) (w 0x78a04ec7b9001a 0x1b459e40af80be 0x2bc04f8100818b 0x90c1cc839b00be))) (q (q (w 0xa8c04e80c5199a 0x24423c848f0f72 0x212426a820d00c6 0x183c1e987e70046) (w 0x1ff40178015014e 0x171c335405f801a 0xf5c3bf81eb0bfe 0x18ec394805f073e)) (q (w 0x8c424801b10ca 0xbc4118015014e 0x144200dc00d0ffa 0x1c0a02fc27f0886) (w 0x6c41e802f002a 0x1ff41cf80a710b6 0x21241f3877f001a 0x1cc469940638046)))) (q (q (q (w 0x1ca436589f30bfe 0x219431d88cd121a 0x171c183886900c6 0xbc00a839f0546) (w 0x6c41e800d0ffa 0x2122031c0a710b6 0x208c00a8023009e 0x13e00687fd005e)) (q (w 0x9fc01683c30f39 0x216c01188490a0a 0x1ff40178823014e 0x158400d883d001a) (w 0x340a087fc8037 0x13c00d8869041a 0xbc00a863b0e52 0x25b200dc00d0ffa))) (q (q (w 0xa404e402d85ee 0x83425e8479091e 0x1ff403180231092 0x17ac6c4404f801a) (w 0x15642c1857f0a5e 0x18c011884913f2 0xbc00a863b0d46 0x2194027800d0ffa)) (q (w 0xb402940918036 0x5431d806310d2 0x29c00687fd005e 0x3600d8865009e) (w 0x3449f84b70121 0x8c424820d009e 0x61c19b400d80c6 0x8e0c381d28037))))) (q (q (q (q (w 0x13fc1c285031171 0xcf43b880250762 0x7146c381f11296 0x230c03685cd002a) (w 0x193c40b81db03ca 0x6c41081870436 0x2200dc02f036a 0x6c5de8ce51b26)) (q (w 0x61c46185cd0436 0x3200dc1b50046 0x72419e89570146 0x25ec0ed806d1b0e) (w 0xbc00d8801030e 0x2994226401b835a 0xbc00d87d68047 0x76c6258a528037))) (q (q (w 0x160a027c1870b9a 0x61c2938ea30716 0x19ec1c340538b9a 0x14c40b8a4511fe) (w 0xbfc0c380150a4e 0x135c2e6806d1d46 0x14e01787d70036 0x18e1448b790f19)) (q (w 0x3144036801500a6 0x754657802f0fae 0x26d401787d7030e 0x14e01787d7030e) (w 0xbc00480f70525 0x36403681fa8123 0xbc3eb805312f6 0x7cc0318526813b)))) (q (q (q (w 0x76c036809d177a 0x5426b805312f6 0x6c3eb81870b9a 0xb840474053805e) (w 0x21c0428009043e 0x18e01787d700a6 0x22604481f300ad 0xd0435c40218042)) (q (w 0x36342f4843f086a 0x131c0058aa5113a 0x76c02781a114a6 0x23c400820503e6) (w 0x542818021143e 0x207c40d88150f86 0x14c03188170036 0xbc41287d7030e))) (q (q (w 0x94044401b84d2 0x1f5c0c3801b12f2 0x314200dc02f00c6 0x28d4654402183e6) (w 0x6c74881f30622 0x1f5c0c385cd0042 0x6e017806300a6 0x32bc2cf81bf0c09)) (q (w 0x246278c4b011e 0x61c2e681db00ae 0x8601780530fae 0x54281872d1805) (w 0x8a012c7711042 0x794012897905fe 0x6c41087d7002a 0xbc3b88063102e))))))) (q (q (q (q (q (q (w 0x6e03184af0042 0x6c010c73312f5 0x6e01787d7030e 0x61c011c06d1369) (w 0xbc3eb801b004b 0xbc0f887d68037 0x6fc61c404f8036 0x23c62880910386)) (q (w 0x15c0298009043e 0x13c3ef818703b6 0x6e01787d70036 0x169a027c11b0f51) (w 0x30d2029c41b0822 0x1d744b0405794ca 0x123c25f406386a6 0x54c5ab84d28113))) (q (q (w 0x24601780630b72 0x27623d847d128d 0x186c3cf81b90f35 0x1d43f8409f8c2e) (w 0x145c00f40a38eda 0x1fec30d87f2814f 0x27e04f8792815f 0x129a062ca2d0601)) (q (w 0x409640cf8c2e 0x3242cd822481f7 0x4b605380148203 0x52099c9010019) (w 0x15642cb409f813e 0x29c048414385ee 0xe62048cd6d096e 0x594148414587aa)))) (q (q (q (w 0x5401782e705c6 0x203c30d880682fb 0x73e347800c838f 0x38409280c1080d) (w 0xfb45a741d3802a 0x7ee189800c83ab 0x7c4b481f70b45 0x5f44b4855b002a)) (q (w 0x5f600a801f03de 0x161c0e98e7d038d 0xbc0dc80af003e 0x2e8c18941d3802a) (w 0x350432f83ed0c66 0x11e409681c7080e 0x3840e9800d1ada 0x6e401780af013e))) (q (q (w 0x5f4171828b04d2 0x5f204fc0150ebe 0x2562048c0150122 0x76c057c8eb0bce) (w 0x203c3b7891f100a 0x3040bd880d0f4e 0x6e40798e7b124a 0x284006816704d2)) (q (w 0xbc17180911cfa 0xb9c04f815f02fa 0x24600a801f0ebe 0x1fc44ac80af0825) (w 0x59c0af80910eb6 0x1d7c17182e7013e 0x5f40dc801f005e 0xda40354091802a))))) (q (q (q (q (w 0x1504304813d012e 0x15540ef81d111d2 0x24449c81ef035a 0x1eea035c015003e) (w 0xb340354091822e 0x2a640064015802a 0x25e0a9800c80d7 0x144a04fc0150cc9)) (q (w 0x2be00a81e300da 0x53c017806d13d9 0x23342058637104a 0x13840028b350566) (w 0x32d44d240c1802a 0x233431b814f00da 0x1c00281150182 0x2092060c01509c2))) (q (q (w 0xacc0178cef06da 0x2bc0c88015166a 0x2b02057c00509c2 0x4b63ff809f813e) (w 0x454057885d011e 0x1ffa057c0c90186 0x30442e808f1262 0x45406180c9015e)) (q (w 0xb6c41240af802a 0x81415582b3057e 0x196c31986a30496 0x2a02060c0150cbe) (w 0x20943f480c3802a 0x4f600a82b3057e 0x19cc2998547182d 0x2eac43184c9026e)))) (q (q (q (w 0x275c6798009007a 0x25fc5228231115a 0x61442e84d5163e 0x77c0f1897b03ca) (w 0xbc412829510aa 0x5409e88c9001a 0x2bc10d82a882a7 0x54c04280870012)) (q (w 0x4f41574085827a 0x5ec060814c827b 0x79408a80850ffe 0x193c09e80af155a) (w 0x216079813d015e 0x2bc158821b0ffe 0x34f40438008815f 0x2bc15781c513b6))) (q (q (w 0x2bc0e28aac810f 0x1ffc4648c168183 0x2ab406081c9010a 0x218a042c0af010e) (w 0x265a043c01518ce 0x5430786931aa2 0x544bf81e501e6 0xac410287ff0566)) (q (w 0xafc4128a17055e 0x2e2c4bf40af855e 0x8940178185104a 0x5400280af0566) (w 0x2942060cccb055e 0xb2430187bb08f2 0x20fc1a285310a8e 0x275c46686e90182)))))) (q (q (q (q (q (w 0x13242c885af148a 0x268c057800d10ba 0x541028085121a 0x734666413d90c6) (w 0x30405784d5027a 0x303a057c2b11c62 0xacc20540c183e2 0x209408a81b50182)) (q (w 0xafc66140c1802a 0x2f6a060c0c103ea 0x5ec0c387ff1246 0xabc05781c503b6) (w 0x1b40da82b1040a 0x4545a9413d9852 0x2143c0813d107e 0x240408015036a))) (q (q (w 0x15609e80550192 0x7940f786e11049 0x21403684af155a 0xaac159813d022a) (w 0x30400a81b500aa 0x1f40044055827a 0x103404d407d8102 0xfcc751875310ba)) (q (w 0x1ffc142800d09ae 0x48c311894701e6 0x2be417f8017022a 0xe9447f86370712) (w 0x233453684b90756 0x21544188087148a 0x5443183450fa2 0x26e02a883f00da)))) (q (q (q (w 0x251c3a984011459 0x5c0918623013a 0x23fc31b8389029e 0x23344cb83a70742) (w 0x20c40368087148a 0x218c1a287d110aa 0x1f4055883f00aa 0x15600a809b0f02)) (q (w 0x1eec0ae82c9028d 0x1e044668637167a 0x26c02a80151096 0x6a4042405580da) (w 0x122c07d405580aa 0x2084469897e80fb 0x2bf2043c015101e 0x1ea400a847f0232))) (q (q (w 0x7a04dc0011032 0xb1c30281c91822 0x3060fa8aca8157 0x3265b480750225) (w 0x265a07dc0151199 0x2f6c6ed4113802a 0x54466863700b2 0x54e08f81f8827b)) (q (w 0x202a0bec5d91041 0x320c2c80f1592 0x170c00641918b96 0x71e2d3800c836b) (w 0x320e8c4d10019 0x161c26b41d391c2 0x7d600a82dc83b7 0x320fcc0150945))))) (q (q (q (q (w 0x16f4006420d8b72 0x89600a85dc8437 0x176a121c0150bc1 0x542ba4251802a) (w 0x95e00a857084a7 0x129212dc0150ae5 0x1724006425d802a 0x98e2c385ce84bf)) (q (w 0x3210ec21d0019 0x87c00642218442 0xa4e00a82d8843f 0x135214cc0150aed) (w 0x54516429f8b0e 0xaa6338800c8547 0x3215cc015119d 0x287c00642bf95ba))) (q (q (w 0xb6e00a8a7485b3 0x241216eca930019 0x5454842df802a 0xb8e00a86f885c3) (w 0x28aa173c0150c75 0x5430742e9802a 0xbe600a890c85ef 0x291217dc0150eb1)) (q (w 0x543a94301802a 0xc4e00a8aa48623 0x29aa18ac70f0019 0x542b24327802a) (w 0xcde2c38b928663 0x2e2219fc0151145 0x5444c434b8b0e 0xda657a800c869f)))) (q (q (q (w 0x2f0a1b6c5871829 0x2554006437b802a 0xe1e00a87868703 0x321c4c0150d91) (w 0x30e4006438b9192 0xe962c38c168743 0x321d5c01513fd 0x342c00643b399b2)) (q (w 0xf2668f800c878f 0x299a1f1c01511b5 0x544bf43f7802a 0x101e6b6800c8803) (w 0x363a205c94d0019 0x546e24413802a 0x111e00a8a228883 0x1c32225c0151ba1))) (q (q (w 0x546d3445f802a 0x121600a86d88907 0x2eea243c0151b71 0x5466b448b8b0e) (w 0x128e6fd800c8923 0x1b4a252cde70019 0x5423244a7802a 0x12be00a87a288cb)) (q (w 0x1fa262c0151139 0x161c322407f802a 0x133600a8a86898f 0x1b6a1cbc015072d) (w 0x1a1c00644d1802a 0x135e727800c89ab 0x32276c6970019 0x5451744f19bbe)))))))) (q (q (q (q (q (q (q (w 0x114e2c3845289e7 0x2d2227ac0151d0d 0x5458f44f7802a 0x13f62be800c89f7) (w 0x3227fc9610019 0x543a7450195ce 0x139600a84e48a27 0x912290c0150bc9)) (q (w 0x542ea4245802a 0x2b600a80ac8a47 0x66a13dc01504f5 0x54542419b802a) (w 0xede00a83b68a4b 0x3632293c0151b9d 0x54190452f802a 0x9de00a82768643))) (q (q (w 0x1a9a0c6c0150319 0x5474a4533802a 0x150600a8a828a77 0x1a222aac6830019) (w 0x161c1434559802a 0xa16142800c850f 0x18600a858700c1 0xb92087c587021d)) (q (w 0x161c61042e5802a 0xd4e1a9800c8ac7 0x1622b2c7210019 0x1c640064059802a) (w 0x15be00a85f48adb 0x35a2b8c015160d 0x5459740d7802a 0x15d600a8d048ae7)))) (q (q (q (w 0x32231c01508c5 0x52c00645778e76 0x72e0e5800c8297 0x9522bcc0151b15) (w 0x161c1564255802a 0x12a600a84a8855b 0x116a19cc5870671 0x32c006445b802a)) (q (w 0x12e600a84b88197 0x322bec01511b9 0x5402b405380a6 0x36031800c80af) (w 0x12fa00ac0150189 0x234c40740638002 0x3ec31b8e7a818b 0x161623f884a8aff))) (q (q (w 0x304a2c3c9e71039 0x256c17d436986d2 0xc042648d3a8b33 0x167e41b88390b37) (w 0x26a22d2c5051955 0xee46ac45a780da 0x1fb410782868b73 0x201c61882a28b77)) (q (w 0x201c30f88048b7b 0x148c3f945c1901e 0x170e30f87fa8a47 0x10022e2c91117c5) (w 0x11fc3d245c98566 0x172c21882a28b97 0x35c1ca87f08b97 0x1fec2a3837106d6))))) (q (q (q (q (w 0x244c3b68453066e 0x116422b8a490786 0xbfc17387290002 0x10c407d86dd07f6) (w 0x24c68c85cb0fe6 0x35e21880fb0dba 0x346454b810f0b41 0x1fb405387eb0236)) (q (w 0x1b74374809301ae 0x1fcc3d2843101f6 0x59468c40d78b96 0x3ec36e809288af) (w 0x173e2188d190b97 0x28c1cf86cb186d 0x17f407d89430ff2 0x56408783c307fa))) (q (q (w 0x35c24780010b9e 0x176649382f88bab 0x182470085530ff1 0x11e404e83eb0c46) (w 0x1fb458282a3063a 0x1efc3fa8a9d0d82 0x1fcc06b84310fde 0x1ba417386f30baa)) (q (w 0x226c0a740d781f6 0xc7404e86230246 0x3ac0788d130546 0x3ec37486370b96) (w 0xfec06b87ff0aa7 0x3ec07880eb0dba 0x1efc3fa83f50b96 0x17543f984310fde)))) (q (q (q (w 0x176e243878881af 0x71a06bc0d70b9d 0x103c05645cf840a 0x48c3f584f90fda) (w 0x110c5128885003e 0x1efc3fa80ff01c6 0x1a8c3c487ff0fde 0x3ec31b82e70c9a)) (q (w 0x3fe68c8112815b 0x2b2221cd190999 0x40ae8d4b0c6a 0x30e68c80c2815b) (w 0x4cc17f83471349 0x1b7403687d3085a 0x13e607d85cb0226 0x4542eec2c51125))) (q (q (w 0x1fac27c83270fa6 0x125c63e8d190886 0x1db403a80fe89f3 0x17863f880ad0bbf) (w 0x2fbc03145e589f2 0xacc4ef82528bcf 0x7ac17384010e52 0x12f43b687ed073e)) (q (w 0x4247829d0e0e 0x3fa2f4c5d50ff6 0x17ae3a480ff8146 0x15d42f7cc450fd5) (w 0x17c61bc80751a36 0x17c43f880c30289 0x1af2061c0fb0d96 0x1ba435e45f1867a)))))) (q (q (q (q (q (w 0x17bc3fc45f581f6 0x1fc405183450aea 0x1b421b86b48bdf 0x17bc1bc81450782) (w 0x17c406185f506b2 0x1fd407d86e90fa6 0x158414f849b0fde 0x12b418d87890eda)) (q (w 0x5642f584790d66 0x30e2f480ad0baa 0x1754061848f00c5 0x428a8d188187) (w 0x1fc4056876d16d2 0x8521e0c0fb0c6e 0x132c2c78595045e 0x5c23686490dfe))) (q (q (w 0x30dc1c280b10246 0x2da457c844d0aea 0x1fbc3df876d0146 0x3ec36586370fe2) (w 0x1db41d882f91346 0xf043fd80ad0fe2 0x13e2058c0c309c2 0x175425f8159166e)) (q (w 0xf3c35984970186 0x7427c43c18162 0x175426186f102b2 0x2c41e084970186) (w 0x371c10885e68163 0x101a061c49702be 0x1fb40f5848f0b92 0x2b43b680b10186)))) (q (q (q (w 0x28c2ba42118ff6 0x84605687eb0422 0x2b409ec0a30279 0x1bc428f828c8783) (w 0x12dc280428d8a2a 0x12341468455089e 0xf0424b80c307aa 0x84605881b50422)) (q (w 0x5641fe8d290bcd 0xf3e24b84f9051b 0x1822108c3c10422 0x416485fd06e2) (w 0x123c10880631492 0x3fa1b8c5e50423 0x7445e240ff9aee 0x38841c287f7067a))) (q (q (w 0x198406488ff0ff2 0x11845b480750762 0x3fc031844f1a32 0x2b43b687fb06e2) (w 0x44a031c2110162 0x123c6b484970146 0x18c10880ad1a32 0x177a031c2110bca)) (q (w 0xf3c3f8806302b2 0x5642f04075815a 0x1d40da895900c6 0x6d44ac40638162) (w 0x2b6160811080eb 0x17b42d484831b85 0x1f443dd88250f02 0x1a8c21d883110aa))))) (q (q (q (q (w 0x138a064c2e70546 0xb1c1d240ff84be 0x23c40f9867c8223 0x97e7388d568423) (w 0xa440b28bd30b2d 0x6e42ad860912a2 0x8ec166896f03fa 0x38a42de41fd84be)) (q (w 0x16143dd42919026 0x13ea160c3890afa 0x6ac69e42cd83ca 0x1c4c11e84048357) (w 0x9bc33386310e7e 0xacc2d1423d84d6 0x1f0411e82cd0ae2 0x27cc2ad85611012))) (q (q (w 0x356a1b8c2f91346 0xe96738801f0352 0x157a1b8c3710476 0xec62448b5906f2) (w 0xf061638419003d 0xec42e883710316 0xf044004371853e 0x20021b8c1fd06e2)) (q (w 0x44408482b30ae2 0x202a1e7c55b077a 0x8ec1e783710782 0xadc253437183fa) (w 0xf064ca87b3103a 0xf3e15b811b13b9 0xff61b882f70c72 0x26fc30285af0b75)))) (q (q (q (w 0x139425381a10566 0x156c11d83fd0236 0x46e1b8829f03fa 0x19fa1fec4c90f69) (w 0x18141de85af0762 0xff411e43b18ab6 0x6fc2b889bf04e6 0x1ea43d883b10566)) (q (w 0x268c1e0811b0f42 0xdc410782f913e6 0x7f412f8561053e 0x36540f288f08237) (w 0x84211ec5710802 0x18141de85af139a 0x25040b743718ab6 0x1aac489816e8763))) (q (q (w 0x244c4a043c185ee 0x8ec23c83890782 0x944139804e8783 0x2441e08a390b5e) (w 0x1604537839f0a06 0x36b40e28ac513ba 0xa5410783710566 0x46c12f855b0476)) (q (w 0x268c44582f70c72 0x2f4a027c1fd05f2 0x76c101860907c2 0x84428c8a7d1b5a) (w 0x97440340918ab6 0x16bc30184790a36 0x1aa444588fd04a2 0x42440082930d4a))))))) (q (q (q (q (q (q (w 0x80e2c085031026 0x846128888d0525 0x2b141cf804f0405 0x4441de82b3038a) (w 0x46c048855b03fa 0x842027c23b04be 0xe7c1c4409184e6 0x156c1a984790b06)) (q (w 0x2442c2823c8223 0x97c11d83891bfa 0xe7c2c0850303fa 0x46e2ad8e250b06) (w 0x46c42580911031 0x7f42ad85810a06 0x156c56283a08237 0x15b40cb82228407))) (q (q (w 0x12541bc84d300a6 0x21cc1b78031012e 0x6d41a9820d0406 0x156c11d811b11e2) (w 0x39c414a804f04be 0x714578809080a7 0x156c4fe86091026 0x2441668af0812f)) (q (w 0x24611d88130212 0x12543b081e50801 0x24416386050836 0x25c0fe825f0ab6) (w 0xd5c064409180a6 0x106c0f281ff092a 0xb1c30486050b46 0x24440088191bfa)))) (q (q (q (w 0x14c0fe825f0ab6 0x71408888068123 0x14c04883a1058e 0x442029c04f0ab6) (w 0x23f412e4091838a 0x160c149839f0d52 0x200440380910212 0x2460e282c70ab6)) (q (w 0x97c2c1839f0581 0x16bc2ad8b19038a 0x1c240d8409780a6 0x71c10280971282) (w 0x160c1b784950822 0x97c04881c501fe 0x2c642ad860308f2 0x7f402780530b5e))) (q (q (w 0x9a420540978476 0x80c351887302de 0x11e404887af09da 0xb1c0da855b0c06) (w 0x71404b81111632 0x8ec02985af1632 0x14e02781fd04be 0x3892048ca8d06a5)) (q (w 0x13c02980910a36 0x26430440919ce2 0x14c2ad82dd0122 0x278c7124053809e) (w 0x13c1d089131422 0xacc30486050836 0x3ab2027c55b00a6 0x106c027849506de))))) (q (q (q (q (w 0x14c15986090c0a 0x1faa027c55b04be 0x147427f40538aea 0x25e21d86188123) (w 0x176a04cc5af0b9d 0x3262ea87f3153a 0x3fe1f8840d06f5 0xc3a088c32506cd)) (q (w 0x154c1fd411b87ea 0xbe406489270ffe 0x1fbc3df87f50862 0x3d2064c5d50fe6) (w 0x5c0758947099e 0x15d423d8125063a 0x249c4ad83fb0b96 0xa8c17c82fb067e))) (q (q (w 0x1fbc3df87f50862 0x3241ab85d50fe6 0x1fca00bc0d70fd6 0x28ca064c7f10b86) (w 0x268c17c40d78872 0x6b60d681da832f 0x30c423f810d0f49 0x43617d84f708f2)) (q (w 0xa4a0d8c6270ee9 0xf7407d41c784e6 0x7fe1cf825683fb 0x15a2101c2690ab1) (w 0x10ec01f42119462 0x16e41c4422384e6 0x20642be8824847b 0x78e11581e284bf)))) (q (q (q (w 0x1fcc160c0f30999 0x145c403802f059b 0x10ac1f681fa85bb 0x3ec15c86dd040a) (w 0xcbc3f941fb81ce 0xbf43c9832903f6 0x9a42188415153a 0x8340da83c70be6)) (q (w 0x7ee20383a106e6 0xbf418a84ef0659 0x6d40fd851d039e 0x6d620383a106e6) (w 0x7f20e7c24109f5 0xacc03941fb81e6 0x9cc0fa81c703ca 0xbbc17686c280e7))) (q (q (w 0xc564f982f8861f 0xbce17782eb05e5 0x7ea187c599061d 0x16520fdc2ef05d6) (w 0x1f425e4197832e 0x3964142407d892e 0xbbc17682fb12b6 0x200a142c1fb0fde)) (q (w 0x65a142c285061e 0x65e14282ef05e2 0x1e3c1448bbd0fb1 0xbcc06c843d1062) (w 0xbbc1758d9f0852 0x3592187c1fb0fde 0xbcc4184325856e 0xbce0fd87ef0b8e)))))) (q (q (q (q (q (w 0x36417782eb03f9 0x27cc17988d68653 0x3ec17c82050dba 0xbac4158329032e) (w 0x7ec3f7882905e2 0xbce5d48e32832f 0x165439c86dd061d 0xa1417782f1040a)) (q (w 0x542194c1971052 0x1aac1e981f50dea 0xcb436f830e865b 0x23c67d80d904d2) (w 0x20a401788150652 0x1f640fd87ef030e 0x174c214408f832e 0xbe436e89f310de))) (q (q (w 0xbc417580fb06f6 0x20c4415828505de 0x7ec5b687ee832f 0xb8c4134197832e) (w 0xbac0cb8285892e 0x50404782ef05da 0xbac14281fb0fde 0x23e04782ef05da)) (q (w 0x53a0cbc2ff05c1 0x1cf20fdc0770246 0xb9415c85cb0b5e 0x14a4501852e850b) (w 0x1e4c070832685cb 0x20dc57c877881c3 0xbb60f584fa85d7 0x201a02ec05d101d)))) (q (q (q (w 0x3462177c2a3099a 0x99630880d904ca 0x219c4108d2b0ff5 0x11fc047823c85e3) (w 0x2b1a11ec1e9057a 0xaf6047847d08f6 0x10408f801312e5 0x44c19381fd0872)) (q (w 0xc3e04783f50b96 0x134c19a8bb10aad 0xf1c20588eb0396 0x72e10683530aaa) (w 0x11dc02080ed0d5d 0x10d451983f708de 0xca604783f5087e 0x5c40bb8deb0f91))) (q (q (w 0xcbe18a84e882ef 0x15c219ac43b019d 0x302101c6110406 0x354c04e40c182c2) (w 0xa8c31b83a703f6 0xd5e04780fb067e 0x127404e831f00ad 0x4546144057811e)) (q (w 0x2f6c560836780da 0x2084062857086df 0x6640468e0486e3 0xdc404386370416) (w 0x3ec19383e308be 0x1edc40788510f9a 0x27a043c08f018a 0x1a2c112408d822a))))) (q (q (q (q (w 0x15041bf833e86e3 0x21e603808686e7 0x2eda1bfc4c910bd 0x1b2c36e838308ce) (w 0x20ec42c86ad01f6 0xef606c83268743 0x1c002812b0b11 0x1e614801e800b)) (q (w 0x172a095c49715a5 0x83c49743c18862 0x39e21e3c80f04b2 0xd145c041ef83de) (w 0x19c1e683ba87bb 0xaf2033c08302aa 0x1bcc11281f9045e 0x197c32d831d1116))) (q (q (w 0x2b0453c82db1b52 0x89604786b682ab 0x18ba15ec08f0c59 0x23c45f42db811e) (w 0xf3604786b08777 0x1ae21f0c08f128d 0x23c33443f1811e 0x1016047862287fb)) (q (w 0x1922203c08f093d 0x23c0d24411811e 0x10560478d52834b 0x862090c08f0241) (w 0x23c0934219811e 0x106e0478464824f 0x148216bc08f05ad 0x23c2d54429811e)))) (q (q (q (w 0xd460478350886b 0xe8a21bc08f0bd9 0x23c0c643a3811e 0x10fe0478ca2831b) (w 0x12a2119c08f0465 0x23c22d444d811e 0x8560478214889f 0x27220fc08f083d)) (q (w 0x23c11b409d811e 0x23e0478552846f 0xae21b4c369003d 0x15c204cc2e90132) (w 0xbc64944559112 0x1186000829c88b7 0x2862232c0010bf9 0x403844898002))) (q (q (w 0x115e017845680e3 0x257a246c02f0b59 0xefc3b744958002 0x12a608b845e893f) (w 0x129e40084a70fd9 0x7ac6de44ad8802 0xbdc35584010526 0x3cc73a8ac0896f)) (q (w 0x132e20283e08987 0x32aa267c1a51981 0x6cc00f4315862a 0x138e07684368367) (w 0xae407d858b169d 0x13b613a80e70ae6 0x2e618e835f0171 0x1c6a1b9c3730225))))))))) (q (q (q (q (q (q (q (q (w 0x196c0a644ef8342 0x2060408a7289f3 0x18a21a4c3490a95 0x8fc19344ff882a) (w 0x3abc407423f87c6 0x10c320450184b2 0x1bc03b83c48a2f 0x2741fe84050da2)) (q (w 0x18a21e2c47b08fa 0x11e427b43fd880a 0x125e24b89a48a3b 0x28ca236c46d0aa1) (w 0x54c17184390866 0x18dc183833107ea 0xb8e07d86e90dba 0x1fea28fc30707ed))) (q (q (w 0x112426541bb8376 0x9741ac804507e6 0x53c5778d6303f2 0x11fc31b86e911fa) (w 0x100432b823283f3 0x2bfc15183891b0a 0x11421f42338232 0x90422a814e84bb)) (q (w 0x3ec31b81cf1b46 0x90606d82bc839f 0x2721acc1251001 0xe14009831f080a) (w 0x7ec08f846b0706 0xd446d1824a8707 0xe1617b8693041e 0x11561f084450545)))) (q (q (q (w 0x10541ab844507c1 0x11ae07d863703f6 0x239415a819303d9 0x7a290c1c71a56) (w 0xb7400f454b8eaa 0xd2e1a5801e8aa3 0x11aa0d3c2bd034d 0xb9c37984cd09ea)) (q (w 0x155e23583268aa7 0x3cc05384cd1019 0x92a2acc02f0ff2 0x44c349806d1bee) (w 0x292c262456d85ee 0x47c1934573867e 0x44009834e8b03 0x162e107824a8b0b))) (q (q (w 0x13dc70b82050941 0x1e4c24e844104aa 0x165e1c48792893b 0x83424e859988f2) (w 0x95a2d1c5af190e 0x1ca426482530502 0x18242a382e706f6 0x2f1c16887111912)) (q (w 0x11fc23e8783079a 0x1e5464283f50b2e 0x12743c984390866 0x168c2d78c87041a) (w 0x3ac21284068503 0x6c41d7859885a3 0x321c01885bf0aba 0x56a0d8c7930862))))) (q (q (q (q (w 0x6c430481c51992 0x1a04027855b0f12 0x1102027cc870502 0x1e4c0278a3908f2) (w 0x13e02780ab0f16 0x1d2c027415b887a 0x16220d8c0fb0c6e 0x289408a898d1c62)) (q (w 0x18dc0278499046a 0x56c0d8880701f6 0x81425080e08503 0x6c41fa8285100e) (w 0x1fcc0738c870c22 0x6c60ad804f0502 0x134a142c20d0155 0xacc0b784f1036a))) (q (q (w 0x155417385710d46 0xd4c205820d04d2 0x6c401788190862 0x201c291815b190e) (w 0x1a027c15b009e 0x3845ed811500da 0x3863f980fb0c6e 0x40ad804f0502)) (q (w 0x3ec36e8093009f 0xa8a0b7c0e302b7 0x11e437241b18542 0x135a0dac3f5090a) (w 0xfb41d942818592 0x1d3420b83ab0b5e 0x9fc10e83b70dbe 0x11cc0728126843b)))) (q (q (q (w 0x16d41f7840d0856 0x87440340e58472 0x18c40bc874301ca 0x1b74374819d0472) (w 0x131417484fb0ae2 0x1f1c0b7804f01f6 0x2064425827f1082 0x2f42072c02f090e)) (q (w 0xdbc00f412783a2 0x3ec0ea8098833b 0x21ec1b740998c22 0x2620e8c01f04ee) (w 0x212c3f9827501ce 0x3940b7804f090e 0x12cc19340e58002 0x8d417940e780c6))) (q (q (w 0x221408a878b0592 0xd8c36f83d3029a 0x1e0c3cf81b50126 0x24e072804f088e) (w 0xdc20dac2350501 0x81425282470b5e 0x55408a88fb055e 0xb240da8789081e)) (q (w 0x1e5404984cd0f16 0x111c3c1878d0f3e 0x2f1a049c0e5009e 0x12bc16f878308f2) (w 0xfd4027878b024a 0x18a20aac36d01ca 0x220dac7850f2a 0x6d4202803d049e)))))) (q (q (q (q (q (w 0x9e41328261043e 0x1e14308826904fa 0x3ac68c80d90f3e 0xa4a0dac0e501e2) (w 0xddc37d82b30d56 0x2c941cf83d1019e 0x6d401f879b0a9e 0x1e343cf804f02aa)) (q (w 0x1e4c24c809301ca 0x110a049c00101ca 0x24c053878b005e 0x23c75a409381ca) (w 0x43c9808f95fe 0x1e7c3c28795009e 0x1012067c0e50f1a 0x1a1431483130346))) (q (q (w 0x49444280eb01e2 0x11fc3c185770f16 0xd8c13e82790c6e 0x2bfc151826904e6) (w 0x1e143ca804f0362 0x1e4c06787990f3e 0x394049878d0002 0xbc68c815a8127)) (q (w 0x520aac093019f 0x86423480ad02be 0x4c1368adb0f06 0x1b7408a81190246) (w 0x44c17080990f16 0x13c26680fb064e 0x55407287890f3e 0x56049802f1a32)))) (q (q (q (w 0xcfc41a87c50171 0x10400983730546 0x1b7421583270226 0x2b62a0809381f6) (w 0xd4c1d9847905dd 0x1b7421583ed041a 0x400a804f01f6 0x20cc049842c8173)) (q (w 0x24e07d85250dba 0x24c41b83731085 0x5bc07180b88127 0x39623c83528173) (w 0x121c070415585de 0x5bc07181550172 0x2e6000804f002a 0xc7408d866d0139))) (q (q (w 0xa8c19f86dd07f6 0x39415140e181f6 0xbc02780a708c6 0x7ba067c015019e) (w 0x55600f811b805e 0x13c24c837901c1 0x138405c87930f2a 0x5be700840482b7)) (q (w 0xc143cc81b5813a 0xe7c09f83fb0b8a 0x3c44ad892708f2 0xbe4151833f01d6) (w 0x1e5400a85cb05f6 0xfd424c87930f0a 0x2e40ad8797009e 0x48c2388476827f))))) (q (q (q (q (w 0xf4c1dc809d080a 0xcfc07580f112b6 0x172c17d82f70546 0x13c1fa813f0f36) (w 0x2e43c987850f2a 0x53c024851e809f 0xe9c5db83f900ee 0xf4c49388ff01da)) (q (w 0xc04151833f01e2 0xc1c29282f705f2 0x2ac220878a827f 0x1e4c106835308f2) (w 0x33c00a804f0172 0x266400440158002 0x1b41348985009f 0x543088151065a))) (q (q (w 0x2614066804e8157 0x2214036826916a2 0x61c00d8151065a 0x13e3088015003e) (w 0x19544da83931d45 0x61c1fa804f01b2 0x30a45a8404f803e 0x2b04468806d022a)) (q (w 0x7c027893d17b6 0x26cc07d863705ee 0x13ea027c49905f6 0x1a4c4a088190dd6) (w 0x3ec31b8bdb05ee 0x6b448c40b98fe6 0x13ec1c981e51d46 0x61c5de8269136a)))) (q (q (q (w 0x2e2066c01f0036 0xbec4d982ad01c2 0xde42e580d9019a 0x13e02784e10932) (w 0xa240c380651a6d 0x13c00a801f0c22 0x60c15e867680cb 0x92c0ba830e819b)) (q (w 0x1a4c6ed89b502f6 0x44c036832705ee 0x4540368c29111e 0x138400f83270226) (w 0x33e24c837900ca 0x112c07a8a3b029d 0x56e07d86e90c6e 0x5246ed85dd0175))) (q (q (w 0x18dc294815b022a 0x1efc07880eb01f6 0xd0c23740bb81e6 0xb6c2028437013a) (w 0x10e405d87f91c02 0x3ac07887bf0fe6 0xab4067842301e6 0x1ba400f849906f2)) (q (w 0x19417d89b301f6 0xe1461488068177 0x1f1c42088330fe6 0x2b408a806d1032) (w 0x19400f83270226 0x7cc2a140ad8176 0x1fcc0648b050a32 0x7c05680f30fda))))))) (q (q (q (q (q (q (w 0x19417386f3009e 0x3843f9404f8176 0xde415685cb01e6 0xbec4d980bb009e) (w 0x82027c4e100ca 0xe444ed4021830e 0x3cc2c540659342 0x1fc4111883a815b)) (q (w 0xb3440340bb907e 0x10fc04e8536819f 0xc340918175880a 0xc9c2c08113063e) (w 0x1bcc36e842f0b96 0x1fac17380fb01e6 0x203c40588090f82 0x309c00f412387ea))) (q (q (w 0x10120c1c04f053e 0xb6a0d6c0eb01e2 0x112c21b80eb01e2 0x38020eac0e1061e) (w 0x49407d81d50dd2 0x1f241fa88571016 0x60c027884d03df 0x389210cc49906f2)) (q (w 0x8144f8421d809e 0x91e00a880d042e 0x163a127cd570f69 0x93c2648cab0d76) (w 0x1ba41fa82471ac6 0x27cc17d89b301f6 0xa2469b817b05f2 0x60c10e8611002a)))) (q (q (q (w 0x7c24c81f30356 0x11e44e241ab8432 0x163c27b82030b5e 0xbec1fa888f1366) (w 0x6ac40c88070c02 0x160a0d5c183009e 0x10640ef81cd071a 0x7c24c81f30352)) (q (w 0x36407c80aa839b 0x6aa055c015003e 0x31dc1c440f9839a 0x70c0df8583073e) (w 0x13c00f81f316ca 0x26cc6f941ab81f2 0x201c3f9860105f6 0x3e40c1804f0356))) (q (q (w 0x5341b381128357 0x1fc20dfc0fb0c6e 0x1fd407987bf027e 0x1b3418741cd81e6) (w 0xd0c1f042198f92 0x16142c084050826 0x2f6c1fa8e010342 0x21443187d101e6)) (q (w 0x3ec3748637127a 0x87617d89b3055a 0x3ac3df81b50ff1 0x109c37486dd15b6) (w 0xa8c1fd8305061a 0x3e41d241b58b96 0xfe207cc04f0356 0xc1c03c81fd01da))))) (q (q (q (q (w 0x20fc3e8885518be 0x1b2c17386f3076a 0x10421c843b01f6 0x2162076c113064e) (w 0x4fa0d5c8370c3e 0x4fe17c89f302ee 0x109416884e318bd 0x20fc3e88855075a)) (q (w 0xb9c37983b501da 0x3b621d80fb0d96 0x27407580f102dd 0x218c3e883f50882) (w 0x10e421d8b51110e 0x62c21284cc82df 0x140c0bd832f09d6 0x5bc144818f1a6e))) (q (q (w 0x18dc00a86110862 0xbe44f980fb0dd2 0xbec4d982ad03de 0x13c0c1849906f2) (w 0x13242d7837a82ef 0x11e44318a3907ea 0x1f2c047881e831f 0x20843e6808e848f)) (q (w 0x22c405285a4849f 0x4441e6824f012e 0x27cc12384c901fe 0xa8c19f835f05f2) (w 0x25e17d89b3055a 0x18842d7820504a9 0x63c052c289196e 0x172c15180d9012e)))) (q (q (q (w 0x5400f81ef02ee 0x26cc24c82ad06f2 0x13c0c180f905f6 0x954102894e81ff) (w 0x22444cc85af058e 0x10c421d80850512 0x4460d480150c22 0x38404b80a50109)) (q (w 0x6a408885cb01b2 0x12641bc82ad01fe 0xbec4d98015003e 0x34da04bc18301f2) (w 0xd3c425817b0512 0x5430883070ec6 0x98413482ec814b 0x380406c8205087e))) (q (q (w 0x85c07580f10aea 0x201c05283f5099a 0x26cc07d86e90c22 0x1f1c17c89f305f6) (w 0x18440558266814b 0x21fc1448c5a8157 0x16bc055817b00c2 0xfd410b837b040a)) (q (w 0x210c4238601014a 0x184404b8819108a 0x3ec31b82f7002a 0x13c07c82fb1366) (w 0x6ec08340618306 0x203204bc2fb1366 0x6b2052c7f911a2 0x133404e8e010f7e)))))) (q (q (q (q (q (w 0xfd40918df30882 0x29410c84c9055a 0x26cc07d86e90c6e 0x18424c837905f6) (w 0x296027818301f2 0x10e4055c3b9067d 0x13c07c8097014a 0x201a04bc0610306)) (q (w 0x25c3f986011be6 0x60c02782fb1366 0x7340d5409780c2 0x3cc0df40938126) (w 0x140c71c81be814b 0xbe44f986110be6 0x16bc55040e18862 0x874052819f01c2))) (q (q (w 0x10e417d89b3003e 0x86404b843b0866 0x18424c818306f2 0xab410c81b5009e) (w 0x3ec36e849906f2 0x60c02782fb1366 0x2943f9404f80c2 0x7c0308097009e)) (q (w 0x3cc321404f8002 0x75444d857480c3 0x1ba43f987eb1bb6 0xbec4d980d501f6) (w 0xc3c447409787ea 0x35404b80f31582 0xbec31b89b3055a 0x32204bc3f501f6)))) (q (q (q (w 0x2b042d040a5927a 0x3cc08687f28193 0x284027802f064e 0x5400f804f0676) (w 0x13e000804f014e 0x3863f5818d0f49 0x3e63fa87bf0fe6 0x3fe050832701e6)) (q (w 0x1bec1e980231679 0x7c0c388130a66 0xef45de4107900e 0x30c43d381070512) (w 0x41e0508015003e 0x26d41c681f31af9 0x3642bf410d830e 0x10ec01f8269177a))) (q (q (w 0x7c04d87b70f76 0x48e15b82028223 0x36427c41118222 0xadc36b84d10d46) (w 0x43408887af108e 0x26c0508499020e 0x87c3274107803e 0xa2467d8c51037a)) (q (w 0x5400f8187020e 0x41e07f804f0932 0x1eec088c43b0835 0x48c3d987b70f62) (w 0x1eba0bbc0a1009e 0xa445ad81770246 0x72a091c0a1003e 0x540918289009e))))) (q (q (q (q (w 0x26e04d810701fe 0x31440f8849f0af9 0x2d4402e803f04d2 0x7c00d88071026) (w 0x61c01185748037 0x6e00f810d0036 0x33ec5de85391369 0x61c00d8289046a)) (q (w 0x17200dc015003e 0x20244098b510836 0x7c02788071016 0x77c0e186088047) (w 0x110423c805d962e 0x41e00f857500da 0x1dd4037850707f9 0x124c0a582fd00ce))) (q (q (w 0x41c3e388411096 0x3c07582b3056a 0x4942ba84cd0406 0x7c5ad8023009e) (w 0x6c17386a3002a 0x2082011c4990136 0x206440e88250222 0x7c5ad80231036)) (q (w 0x8e02784990036 0x13c00a82890395 0x6e24c801b0046 0x4245a880f30131) (w 0x8e02787eb1026 0x172033c273044d 0x1b4220847913b6 0x7c01185750172)))) (q (q (q (w 0x106c3ff40238036 0x24202ec7f70fea 0xd4c2498375153a 0x26c011804f002a) (w 0x13c426984a28123 0x8c048804f041a 0x3fa00dc09b0036 0x7c19d801b005e)) (q (w 0x3a6200dc01b002a 0x8d416c89b501ee 0x8e0278015030e 0x117405e816d0071) (w 0x77c72680fd1b66 0xb1c0c48b350382 0x1264011828f0352 0x8e00a801f0036))) (q (q (w 0x6a4162818909a9 0x7c24c8023009e 0x13c14240238036 0x8e00d80230073) (w 0x32c1c5806509a5 0x4ba027c1a9009e 0x356c04a81c51a12 0x12640d4804f068e)) (q (w 0x196011801b003e 0x182409d81390215 0x9c16280150926 0x393414780090c9e) (w 0x72419982c51a12 0x6a424c804f1ab6 0x7c00d802300ca 0x6c053801b0072)))))))) (q (q (q (q (q (q (w 0x1efc07040018002 0xdf41c440158fea 0x1ec429087ba8037 0x30c423f820f0f42) (w 0x1a4c355801b1bfa 0x841d8801505ee 0x1aac0a78af900da 0xbdc00f895b0c6e)) (q (w 0x2842b080d101f6 0x8e00082a8802b 0x53a00ac01501fe 0x9607d8637004a) (w 0x132a013c00116d9 0x15cc089844500f2 0x13ec53d81e508d6 0x20243e081091026))) (q (q (w 0x49408f8ddb09ea 0x7ec47e888f06b2 0x2a3a01cc0fb0c6e 0x29ec235404f8a3a) (w 0x13d440488130fd6 0x15a032c0fb11fa 0x218c1ab8057882a 0x18dc0fd88550ffe)) (q (w 0xf74427409181f6 0x13a04ac71f09b2 0x13e00a80270072 0x1012032c065100d) (w 0x1fe41f083450972 0x3ec31b81fb0fea 0x154c20a80948133 0x24423d8a7b0132)))) (q (q (q (w 0x107447e84f50036 0x53c03c832703f6 0x1cda00dc0fb0c6e 0x71c1f282b30296) (w 0x206442587f30eea 0xc9c57c80650036 0x542b08b6d0072 0x1aac07d863712b6)) (q (w 0x34438b841d05ee 0x41bc804f024e 0x8c01c4015803e 0x1cc5b687ea8073) (w 0x524196404f8002 0xbfc28a83f70612 0x61c0128ea30142 0x1e2a048c00105ee))) (q (q (w 0x145404ac0f319c2 0x3cc73d40998002 0x2443f580990137 0x13c0ed880d068a) (w 0x1aac07d86dd0c6e 0x200400f881305ee 0x6bc051404f802a 0xde406480730a9e)) (q (w 0x7c0368021024a 0x26607987ec8123 0x7c01080d30122 0x1a8c036895b0c6e) (w 0x13342ba80d101f6 0x13e027801505ce 0xf7a048c0010265 0x146c0a186070436))))) (q (q (q (q (w 0x34ac0e381e50566 0x1aac0008b6d0fd6 0x13c409880105ee 0xd8c289404f802a) (w 0x2e605187a50786 0x8446880630fda 0x13c2ba806d003e 0x3ec17b86370d56)) (q (w 0x41200ac01506f2 0x114c1ea8be313c6 0x96012801e8043 0x1dba027cb51011d) (w 0x1cc3f840bd8786 0x25a039c817107e 0x13842a780730042 0x9c17b86ab002a))) (q (q (w 0x68c21a40218002 0x13945e680ef0326 0x12ec26685751a56 0xf6c41f88390fe2) (w 0x205c41a87c5100a 0x25a039c2f70d26 0x114c39340cb89c2 0x1f421885d5032e)) (q (w 0x8403980cb07aa 0x560008015004e 0xe6a010c0010c25 0x167203ec0011972) (w 0x101415e819b0a0e 0x42eb872681c3 0x400a813281ef 0xae4104823c802b)))) (q (q (q (w 0x111469580650ae2 0x1fac0848807101e 0x1f042e088051026 0x7a427f40fd9012) (w 0x15d426682b50086 0x83c1f1831306a2 0x21543e887ff10ce 0x11241ab40ff824a)) (q (w 0x14ac1e381058aa6 0x3fc3fd87cd10a2 0x5407f8103002a 0x5401380fd0176) (w 0x1dc0f484348177 0x24bc07785751a56 0x21044258847041e 0x20cc3f989410f8e))) (q (q (w 0x5407e81250176 0xf0c04a40bb804e 0xbb436e876f012b 0x1fac084880f01f6) (w 0x14ac28040fd9026 0x5401380ff8ff6 0x3cc05880b88207 0xbdc2ba84cd0d56)) (q (w 0x5405d802701fa 0x7ac1df88de802b 0x42401f88068177 0xde406540fd9026) (w 0x4aa065c027002a 0x1ef4050847902ba 0xbfc1fa80f30986 0x20c63d839b067a)))))) (q (q (q (q (q (w 0x7c176876f07ae 0x32c08187eb0212 0x41e0008015004e 0xadc46880b10f49) (w 0x42e17b84b707a6 0x1f426183c318f9 0x20c47182ff07ea 0x49408583d7003e)) (q (w 0x9c00a8103020e 0x26200ac0010196 0x20041ac84cd004a 0x1f621d85ca804b) (w 0x133200ac0150049 0x540484025820a 0x20e0798226802b 0x1442065c3c30ecd))) (q (q (w 0x3cc0334103915e 0x1ffc1e787ba80cf 0x137453b41059026 0x8fc289410789b6) (w 0xb9c3518117056e 0x43607781508217 0x2de02080b7087d 0x48e4028dff100d)) (q (w 0x218c3e581f90f69 0x343407a4127908a 0x4ac5cf83968257 0xab40758127003e) (w 0x1b405082f91346 0x18dc2408e7b001e 0x5407d86e90246 0x167a093c0f90002)))) (q (q (q (w 0x2a6c15141398642 0x3ec374863702de 0x2f4417c89a3055a 0x211209dc015053e) (w 0x1ba409d888f0256 0x5414f8bd101f6 0x5414f8bd1024e 0x4ae15b84a8824f)) (q (w 0x5409dc29f17a1 0x5cc3d880248287 0x2774272810b0066 0x28409183b1020a) (w 0x1ba417386a30476 0x9617b863901f6 0x71c5eb869f0571 0x424405818b00ca))) (q (q (w 0x20243e088051026 0x27cc17386a30476 0x94098801505f2 0x1ba4092801a804b) (w 0x148200dc23b01f6 0x1f1c420884b15f2 0x83c039801b111e 0xb9c351823b004a)) (q (w 0xbe431980fb0c6e 0x49c0a180d10e2e 0xa7c263401b8ac2 0x8d42b44025802a) (w 0x1ce00088130067 0x1cc0848b510361 0x54409880700e7 0x12e416b41058036))))) (w 0x15d4007852f0a62 0x10b899a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(2,102816619405459),(3,12550619278),(6,1121523315909525618),(10,136354945564858),(11,119309226369078),(13,614091105531249589868458565697),(14,1121523315909451977),(15,174),(16,246),(17,1499250),(18,9150670557275636580467),(19,1892535),(20,15101026487),(22,1117025214175772877),(23,1581239),(24,136905372663886),(25,8486502186835405381729),(26,15771771022),(27,106114617442446),(28,614091105531186536170308362267),(29,129205234262192),(31,4464621025927824416824),(35,544997684231471129),(38,4464621029226359218201),(39,41210611589633878897599338094598242338),(40,702645112874147868),(41,102266795638798),(42,1116995523670302840),(43,17780452924772093397676887344834338826),(44,113261912653850),(45,8191286714466965872779),(46,614087779435304772844225495094),(47,120954399760409),(48,1540294301392166967),(49,123707273224246),(50,614085966194455529570485682199),(51,66524816039991),(52,8191178623677325320289),(53,16711925874),(56,123708548292761),(57,41210733378200938539618407313207468090),(58,136904298848370),(61,157231907741707),(62,66528171794454),(63,74962256289212361784475745),(64,1085463728604979335),(65,35738087784503),(66,9150517408498885935224),(67,72542633564357355266506770),(68,1013431976445870237),(69,8633940977004730507328),(70,1269815),(71,36574249244892780688842786),(72,1892466),(73,594280740356679559737519120472),(74,846818995811395314816171589687),(75,8264979114615846518862),(76,105565330604055),(77,157242646298679),(78,1747451637511462984),(79,450586),(80,12483526683),(81,927841588460568591),(82,9150666047629634748470),(83,1581243),(84,1103448436743397464),(85,62128917250121),(86,1396179110363324454),(87,74961887160650264221007992),(88,1013409982253522998),(91,23575935203518019092471814),(92,53174150426113624603866138546870337551),(93,15200662114420499423249),(94,1013412181007876112),(95,596754201993319784273983955086),(96,1121502421832638609),(97,1121520016166494365),(98,8855301948774091194429),(99,123708950913169),(100,104582635988231160192720922),(101,1013395688333213712),(102,30829084315358019092299782),(103,123157786050656),(104,3408064),(105,136351656640535),(106,203417369329699),(107,2028481147634487301423542430744582),(110,188024206442518),(112,53171574250566331846787305714336481286),(114,16711041117),(115,123707272380438),(118,614090803299794643874397036633),(122,190223229730842),(123,1053963822799904966),(124,1008908583327465526),(125,428),(126,5030592236878516465516953960194106),(127,74962256118055784667832432),(128,1112523810350194843),(129,614084757268500830042704003128),(130,614091105531186536170375356474),(131,1657386792058101839),(132,9150449853955188408377),(133,109411919227735492549754939),(134,157233853874183),(135,1058469622054068339),(136,4464625538324551729249),(137,180238),(141,129208052883631),(144,1751932692922064902),(148,105565800366107),(149,35738087669789),(150,136351656640538),(153,15503966322),(154,1630361895557537869),(155,1612345298024603689),(156,70730646877534465519607850),(157,1085496718249279603),(158,927843790034698294),(159,69517477842903874453307471),(160,16711925943),(162,8892344075503846113422),(163,1013413280990077073),(169,1558433506752323603),(170,15772467393),(173,284758249148876900663958847494),(181,9150670554526186340527),(183,57494912200933245791806054208878944345),(186,479136349998602962802634586470878684463110),(188,1819509228529057826),(190,886437612163876186140134916160),(192,1324087979945549830),(194,886437612163849164542370693178),(197,8634112156672665083962),(200,16577388658),(206,19194667063),(207,8634112154473641828406),(210,261232419095527430),(211,3910903417103307587590),(213,8855473096551423549528),(216,544988887131889720),(217,12550758539),(219,129207784562827),(220,16712081601),(227,1441218405574606903),(231,6899883960038863462423),(232,1058448721131798583),(233,842271545871089778),(238,792729752825872427),(241,70730351734178520023482510),(246,33853612532238480144875536),(250,175926222979120),(253,19193782283),(254,5503500310),(255,1657439569421631592),(259,1288135059027001399),(264,69521425914555644511199329),(266,143617366974359995321851920390),(267,1666395091227172914),(268,8486321992267339669582),(272,102816350888050),(273,544997683828891703),(274,1824024376250146892),(277,8634076139426088837262),(278,190223229730875),(281,30226724573082932893466653),(282,13893034119),(283,2028481147634191950828891317288966),(286,18777373921608059333735831043525976098),(288,14942015835837506338822),(289,1693419987324829752),(290,2312474499490712752606993862410274),(294,864793393506254922),(295,594269251760954075526187458648),(296,1693419988130267192),(297,1657386792527724592),(299,1657386792527921232),(300,131953878499355),(301,1657386792527921200),(302,23576820647228609348624390),(303,1117015865775751232),(305,1117028512710443123),(317,4464621021529241034800),(321,247607352773361936419373989912),(323,70730646814484620961644594),(326,1013431975841865881),(332,1657386792259289136),(334,1013431976445845649),(335,15436898419),(337,6510313560),(342,24831221861),(350,1823976541990764550),(351,136905037152370),(352,483383),(365,1841990940500246534),(366,123158255755360),(368,5906153527),(369,34760417793613067293310982),(370,69520318695538267999698986),(371,413),(373,10552573551335520911386),(374,62126769504273),(376,9150666030035837517872),(378,7626800101776549316084055187292256),(379,432),(380,420),(381,416),(384,424),(388,9150422813657874776121),(389,284756435243643170799032221702),(392,58830046773327),(393,32438948806682),(394,517972787999858726),(396,113811265994887),(402,1414166021082071069),(403,213014),(404,471006293541859172148321316024883532152838),(408,63228831531087),(410,193522167455824),(411,1117022464725688435),(412,74355800919350063341297779),(413,106114617417881),(415,6510280784),(420,13355924648407215857675),(421,842273196212314227),(422,12617998490),(423,517972787932479526),(425,16711909490),(428,105565599039515),(432,32947139744646767883649058),(436,846779544618713202),(445,63779392733266),(447,8855491060922825105507),(448,136904365719666),(449,55501069840784209811172165480463220763),(451,35738087718941),(452,6510313552),(464,72544035606954759007436880),(465,15053052125886106181711),(466,132506587717814),(468,13892722831),(477,61146942257474661218891842470466420808),(480,14563565590),(481,15100747921),(482,18611220422137665523062324834819235846),(484,1112491370192781335),(485,1035941726299537547),(486,1824012830304206920),(489,3547423),(493,113262180548635),(496,1747451636638908488),(497,32989308665882),(500,16376365213),(501,6973711533054597242934),(504,1837523629186318408),(512,4362567728),(513,1396179110363332663),(514,1751918947952836614),(520,222653386547206),(522,1751930493898776586),(525,36574212409954727766007896),(526,199027308748835),(527,14352854951277334020113),(528,199018853261347),(532,247606143921320284288310263826),(538,2028401910403959303157028191551494),(539,1837523630058840140),(543,23575307942155871548686342),(544,6510313531),(549,6510190618),(550,1837523630058758169),(551,6490618680823613076419200657072134),(554,117270269065098162883625032),(555,123708011454487),(557,1112489719784742976),(559,32989308600346),(560,123709554925713),(562,123709018054809),(566,13651396822106863394843),(576,157242646298638),(577,1441187618577784849),(579,794649),(580,123709823721632),(581,846779546498056307),(582,86446498006562399360344118),(584,931005871798895159290219675704),(586,9187586566721942257848),(587,8634089650224970711178),(595,58035302350015978734583834),(597,8892344075503913009312),(598,58035302350015978466050074),(600,1532075),(602,106114617491598),(604,606227),(605,9150512907648506642489),(614,483350),(615,896300930824207665062068961286),(626,517946396431958042),(630,544998782736457753),(631,11141234731),(633,6174687258),(634,193520556695629),(635,7718273050),(637,4362534960),(638,136904365981810),(639,30225174866423010556043274),(643,1441218405574451217),(647,1441281085924712504),(648,990858444381102136),(649,1441187618846343197),(650,1085491220153868441),(651,3911160132179350323215),(659,237582),(661,9150666030035837517881),(663,58830449360938),(665,193522167455836),(667,1585329197751697425),(669,1745010702),(672,5906153494),(677,106115489833105),(678,8302030243050049241230),(680,15033966688),(683,2454419179369075250884158616256538),(684,15705055338),(687,1121528814138654798),(689,102816552403059),(690,136899600736370),(692,8486502173637977514081),(694,96210958827542),(695,62126769537041),(696,4362567736),(698,483342),(700,8634085146068742012954),(701,12765664867394949373978),(702,8120967248),(704,180243),(706,517972787932028935),(707,896338109278166472930401714218),(710,7627097208897392872371151748735037),(713,9150666047629634240600),(717,517973337956999210),(722,108203325485551235583762470),(723,999912930017943567),(731,1675405039931916340),(736,8855446074959296397370),(741,7718240278),(746,1013429225384730678),(748,343),(753,136904298848416),(755,8302034751047723122845),(765,6936831699055900621963643819474950),(768,8634112177563386011744),(780,544997684231733304),(783,62128917250127),(786,8486502186836680622214),(788,1747451634491129890),(792,1842027226665910306),(793,3449143),(794,9187491980680044454033),(795,3514655),(796,3547451),(798,1769969632627982370),(799,911198831170329078187952701488),(801,1540294301392166934),(805,131953946189936),(807,932341341542989970),(808,136904298848439),(823,3186983),(841,3547447),(846,129207784136843),(853,3547457),(863,262473514573395310948597170186),(866,13892706439),(869,3514703),(870,126456051843095),(871,8486502187386772455563),(878,3514711),(883,1540287702913114167),(884,3514715),(901,200118633341009),(907,3416427),(914,4132561606655254790178),(917,8486502192334641946826),(922,12618608887593540714578),(933,19193618457),(938,869298093920854161),(941,72544183072845150305247286),(1080,1035941176878358592),(1091,1288165845353037846),(1095,123157785346075),(1110,3481959),(1118,128656485195914),(1128,19193618487),(1137,8302034746099316695182),(1138,11437526296992653131814),(1143,132506923630800),(1147,13355960682153647923242),(1148,1085491219751624864),(1149,102816283861146),(1161,15101305032),(1162,15101075613),(1179,106115489980576),(1182,1117015865104736310),(1184,9150593972441799458873),(1185,8301854576272678174774),(1196,16510623951),(1198,1058470171071963274),(1216,8486340029205837258813),(1220,13208413754460270542886),(1224,1585329197751664657),(1233,3449203),(1234,8634076139426088599690),(1245,132505379938511),(1246,129207784038539),(1255,16712130787),(1257,111830102944390724457275474),(1259,3481963),(1270,8486322025257252274310),(1273,3449191),(1275,9150670557827942711496),(1280,9150638968851158327395),(1281,8634112159971199967296),(1304,113811735830663),(1309,262466865186225991416331493382),(1312,106115221397657),(1313,30226207992195121533763590),(1323,157234122432534),(1328,129207784562893),(1337,1085463728604979342),(1341,1585333595798102089),(1349,130306356682952),(1360,203417436708962),(1365,112443752355270242096283730),(1367,999913480378728583),(1376,19193585690),(1380,13208413754460270772294),(1383,170428060852274),(1389,188022394601527),(1399,190221686227003),(1404,157235464585233),(1407,28723388481),(1408,932341891634348177),(1417,1085473625417654417),(1434,103366643761299),(1435,16711999710),(1438,19193372686),(1443,96218677100583),(1448,1117015865373171770),(1459,11812519951),(1460,157235464552465),(1473,136903963279560),(1480,1085473625417687185),(1482,1630361895557636173),(1484,106115422830746),(1495,1558304300445851707),(1499,1540287703315791951),(1512,132506923581646),(1515,13208413748962376736809),(1517,19193585678),(1518,3652689535766555082758),(1522,999912930018443339),(1538,15772115115),(1540,12322934001327489499150),(1553,14832787602),(1572,1013431976714305625),(1583,1585329197751697487),(1584,13577348635934797389872),(1595,15839232093),(1597,1013423729169260689),(1611,8634076139426289926282),(1629,1765440743427858438),(1646,1085481871218172070),(1659,30225137972934863472574470),(1664,11437499272096421175318),(1670,1008919573410086987),(1672,66526963794000),(1673,66526963761232),(1676,12215058455),(1678,102266795671575),(1680,170428060852262),(1685,66524816007216),(1688,1117027412326547608),(1709,1035927981665935530),(1719,13872496542763753201720),(1725,116010960470195),(1745,3288653839),(1757,8302034751047320739985),(1772,10470252679),(1773,102266795638811),(1778,102814874558598),(1790,864776896872423488),(1792,190222692925451),(1794,157234122432526),(1797,136351925075995),(1805,157234122432537),(1810,16644972774),(1811,842273747645841542),(1853,157242646298646),(1881,16174629006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe641cf816f067d 0x1ba438b810b067a 0x344225806d0c6e 0x4942ba80fb0992) (w 0x5442a885d10c6 0xcc091c0010ac2 0x414012801b002a 0xd9408540338002)) (q (w 0xf82093c53115de 0x141c28581810cde 0x1dd41ff834f09ce 0xe741ec89bb05fe) (w 0x49c19e83430732 0x1b400789f30e2e 0xbe406886e90d56 0x3ec17b8575099a))) (q (q (w 0x2114420884b1086 0x4c600085610c02 0x344c273846713a5 0xe741cf82ff1a22) (w 0x1c5c085833d0732 0x34422589f31346 0x67c029806d05f2 0xcc3fb8ddb0ff2)) (q (w 0x158400a81310246 0x408280250036 0x1b40ee801e8067 0x19c091410b89ca) (w 0x41401980250036 0x10d4283843e80cf 0x161407481a30d46 0x15d426684e505ce)))) (q (q (q (w 0x1f1c420884b1086 0xcc033888f108a 0x9400d8379002a 0x4108401b820a) (w 0x1f04404804e8067 0x8f2027c8071026 0x71c24884450b66 0x1fac08480fd1a56)) (q (w 0x15d400782e280cf 0x1f4442e883f110e 0x3f607d863710aa 0x93c30f87c5011d) (w 0xbe44d182ad0876 0x5400d80fd020b 0x2edc18383288213 0x133403c80eb07ea))) (q (q (w 0x212c42188330aea 0x1b2c08487c71082 0x5407d86e90dba 0x3c075815a8213) (w 0x221c09285750247 0xde407d86370fa2 0x2abc19e822c8263 0x1ba42b4857d073e)) (q (w 0x13320a1c00101f6 0x1efc6ed85750246 0x494085814e8247 0x34ac47281e502f6) (w 0x4c40a18123041e 0xbe431980fb0c6e 0x28ea085c379002a 0x13dc11680eb06b6))))) (q (q (q (q (w 0x15d42668123801e 0xde4085888f0f8e 0x14a407d86e90212 0x11141dd404f809e) (w 0xeb430f8c5f14f6 0x3f44094109820e 0x3f600d8015020a 0x5400d823500fd)) (q (w 0x203a082c00101fa 0x20243e0881300ce 0x19e17387470d46 0x68c21f84830869) (w 0x15d407780e909ca 0x218c44387ff024a 0xb9c35188550fa2 0x10fa085c0fb0c6e))) (q (q (w 0xe7401e833d0972 0x40368379134a 0x16140a1c2ff0263 0x1efc0cf80531592) (w 0xbe44f987f90fee 0x19c08580ff0176 0xb9c07e8379020a 0x88c00d8015009e)) (q (w 0x414033810b01fe 0x6c02780fd06f2 0xfcc1f04067802a 0xc0c5ca84b9080a) (w 0x15e46868349175e 0x211407d86e91066 0x78a07ec8410f8e 0x5ec07e801f0002)))) (q (q (q (w 0x169417f801900da 0x210c4238ac90aea 0x223c42288071096 0xbe44f980670c02) (w 0x6c02780d10e2e 0x484314401b802a 0x19e019801e809f 0x107a07ec0151c49)) (q (w 0x5743cf878101c6 0x142426084650c52 0x151c129825b073e 0xb543dd848f0c12) (w 0x215415982b7056a 0x3fe00088130fa2 0x1e041e1874b0f3d 0x204c07f840103d6))) (q (q (w 0x3ec31b82e70e52 0x181c2448d3081ff 0xf0c247846102ba 0x144c15987810f76) (w 0x204c07f857105da 0x3f443382e70d46 0x3fe00d801510ba 0x36c227807b0579)) (q (w 0x18a40f6841f01be 0xd8414c407b82f2 0x9e413e82d518c2 0xe8c12e41058a0a) (w 0x95c06f80db049a 0x39ec24084790f16 0x181c1e184610a8e 0x10c43b786310c0a)))))) (q (q (q (q (q (w 0x7a42d785b30b62 0x13ec248861905da 0x1d1c39482b3020a 0x6c07d863705ce) (w 0x203c28287c11012 0x5440580ff01fa 0x7ac05e40db8a52 0x2f62b884010612)) (q (w 0x9cc13c827d19ed 0x602085c7c11012 0x1dbc31e8675012a 0x124417681e90b66) (w 0x61400c810b09f6 0x36c406818b0b4a 0x1f04405880f017a 0x3f407f801b1012))) (q (q (w 0x3ec36e82e70e8e 0x25600a82f913e6 0x1e543c281050f2d 0x22206dc27f0f36) (w 0x1ecc044c10f02b2 0x1ec4082410b8002 0x42c04480c50f42 0x36e000852901b6)) (q (w 0x1ecc3cb848f00bd 0x314023878280bf 0x1e6c286807a808f 0x35bc12887cd10a2) (w 0x11c24786070b5e 0xb9c3a386a300be 0xadc15980fb0c6e 0x32a023c4fb056a)))) (q (q (q (w 0x144202fc0c505da 0x17c24781591892 0x1ca415b80db008e 0x3812023c00105ce) (w 0x3ec31b812b0a2e 0x4162a381fe81b7 0x11840ae83370982 0x1d9406d8051091e)) (q (w 0x1e543cb850503d6 0x9e417387290f36 0x42e000827d04fe 0x32e3db81eb0195) (w 0x10c0078213034d 0x295c702832502e6 0x18e407d86370256 0x224065410f85ee))) (q (q (w 0x15c4200810b021e 0x3f407f8529008e 0x404a801b002a 0x183411280a8808f) (w 0x5e424785470a92 0x1e143cb805118c2 0x2263cc879b0f2a 0x2b2400cc0191975)) (q (w 0x2a626485a50c7a 0x26043da87a10f62 0x9cc17c89f3018a 0x494175410b84fa) (w 0x48600083c3051a 0x96414683a109ed 0x141414c41498002 0xe7c21881210292))))) (q (q (q (q (w 0x123c0ac8465097e 0x9f416a80890216 0x18dc173872904fe 0xad415b82b301f6) (w 0x6427340898002 0x7a42d284c90c7a 0x1ed43d087b10a0a 0x51a00cc0c51302)) (q (w 0x79c03d40c582ba 0x21443cd80c50efa 0x3143bc407b8f9a 0x12f4082860c818b) (w 0x18646b784310b5e 0x1ec17680c50a0a 0x1a8c2018019091e 0x18dc17387470e52))) (q (q (w 0xbe44f9863301f6 0x13ec15a82b70566 0x52200cc0010112 0xe7c09084310c32) (w 0x123c0ac8465097e 0xadc044801900be 0x6600080fb0c6e 0x1e543c280a90f2d)) (q (w 0x213202fc7990f36 0x21c214817b0b4a 0x1b4109801f03b2 0xc9408781730342) (w 0x32c08b812b1c0a 0xbe44f980fb0c6e 0x9f413c82f70c72 0x1ee20081e50ae2)))) (q (q (q (w 0x12fc2288a8b066d 0x123c0ac807108ca 0x9fc13e805f00f6 0x642b881c704f2) (w 0x3fc00d8095008e 0x27cc17386a301fa 0x66000801505f2 0xa0a00dc0010a29)) (q (w 0x12c14d832709fe 0x27cc09b85310b36 0x205a023c23105f2 0x207440d8033027e) (w 0x5e406f82408067 0x11c025829b064e 0x27cc09b85310b36 0x2bba023c23105f2))) (q (q (w 0x11c392836506ba 0x1ba440d87c30462 0x4dc068871701f6 0x10a2023c2f913e6) (w 0xc9c1f180b30416 0x4dc023835900bf 0x1f0c0128a03103e 0x158440e88011036)) (q (w 0x5400c82f913e6 0x143421d8242808f 0x16cc05a82bd02f2 0x53c1438595001e) (w 0x12c14d8297064e 0x206c3e185310b36 0xb9c3a3881d1002 0xbe44d180fb0c6e))))))) (q (q (q (q (q (q (w 0x207c50180d10e2e 0x11141e687228097 0xa8c09a83230e16 0x12c2a38c770712) (w 0x1c5c2b0881b0566 0x12e40f8a0301a2 0xcc22d80d90671 0xd6425383270ad2)) (q (w 0x20940258001003e 0x640128015008e 0x51404588168067 0xcf414d814f00da) (w 0x18dc40e85310b36 0x280c068871701f6 0x161a023c001103e 0x49c19e852d028a))) (q (q (w 0x11c1ac814f00da 0x1ba431b85611002 0x280c068871701f6 0x2064012881f002a) (w 0xce00080190066 0x1b42868b470629 0x53c02f801f0342 0x207c019835908be)) (q (w 0x1f0c07d8637004a 0x207441288011036 0x15d2012c019002a 0xce000839b00da) (w 0xcc023c39f04bd 0x27cc412817d05fe 0xc4a025c81705f2 0xcf40d083590af6)))) (q (q (q (w 0x1ba4400853d0a7e 0x368c0a7407181f6 0xcc17f83591312 0x151c6308257073e) (w 0x42440b804b00e2 0x1414400829f1032 0x1bcc40e88251042 0x3ec31b82e70e52)) (q (w 0x5401282f913e6 0x21c2025c0190a52 0x5440082ff0066 0x53a019c39f0032) (w 0x79407d863716ce 0xcc4c4835902f6 0x20842828c6104ae 0xb9c394881d104a))) (q (q (w 0x5401282f913e6 0xc2c35f40338032 0xc6c1f9804506ba 0x11e448984f315de) (w 0x1ba440d87c30c12 0x14fa038c54701f6 0x1c4159845f0342 0xd64193814f001e)) (q (w 0x14a402580330a8e 0x3ec31b8801053e 0xb92019c0150032 0x13bc000806d17ca) (w 0x53c03682ff10e2 0x5ec07d863706b2 0xbe44f9850509d2 0x5f440f881d1406))))) (q (q (q (q (w 0xbe44f980331406 0x6441280251042 0x2d4420d4019802a 0xe4402402584b2) (w 0x204c039849b0032 0x317a019c49b002a 0x9201cc3ad0706 0x204c404849b0066)) (q (w 0x9600a80191016 0x204c28a83090205 0x181a019c001091e 0x2f415986090b1a) (w 0x201c247803304b2 0xb9c3948747004a 0x28400a88131016 0x20c3f94025824a))) (q (q (w 0xf2430940339282 0x9400c8001064e 0x64011812c8097 0xcac4fb4071804a) (w 0x112c53d85fa80e7 0xc1c03b87f3127a 0x1fd43df87f10786 0x346456080590d9a)) (q (w 0x3c36e82e70de6 0xc9c07d8637029e 0x1ee00a80190046 0x23ba043c06f01c1) (w 0xf12039c54f00e6 0x14cc19a86cf0636 0x1fcc039802d06aa 0xf6406383990736)))) (q (q (q (w 0x1fd43df80870eda 0x1ec68c8ac101d6 0x18dc0a7806d001e 0x3ec19386a30de6) (w 0x542b0802305ce 0x8a016c0010032 0x18c05c40738032 0xb9c3518ac10fe6)) (q (w 0x1ee07d8637029e 0x1ec24d8ac10149 0xb403980fb0c6e 0x1ce012804b00e2) (w 0x19e00a807100ce 0x210404380350ee9 0x1b417386a30f8e 0x3ac007819112b2))) (q (q (w 0xc9c07d8637029e 0xc5c01e88bc806b 0x28c4098843f0c4a 0x7c000806d06f2) (w 0x1a8c3e38841010e 0x18dc0a7800f05ce 0x256419380eb01f6 0x540c88067006a)) (q (w 0x9402580710032 0x1743fd403580e6 0xb400c8ac10876 0x18dc012804b00e2) (w 0xb600a803501f6 0x1efc04381630ed9 0x3ac01989430fea 0x3c0168d191582)))))) (q (q (q (q (q (w 0xc9c3518637029e 0xde401a82e701f6 0x1c4025802500e6 0x13340118098804b) (w 0x6600c80251002 0x54c32180f10651 0x1b2c31b8331060e 0x9607d86e90dba)) (q (w 0xb60008b370031 0x7d2019c001166d 0x43201ac26f03d2 0x1b74321403d80f2) (w 0x3c4171404b81f6 0x1f0440588050096 0x40a0404b9012 0x2b02038c01900cf))) (q (q (w 0x203c3f585c10072 0x1bcc40487c1100a 0x3ec365863705ce 0x35406b87f080e7) (w 0x3d4049843301d6 0x3c15683f501e6 0x1cc2668575024a 0xbe437489a30276)) (q (w 0x1ce038802d01f6 0x4039806b0031 0x18dc09280c880e7 0xb402580fb0dd2) (w 0x10b2025c07300e2 0xb6c18380f3086e 0x12e427a81fb007a 0xd1437986370dba)))) (q (q (q (w 0x1fac40682e701f6 0x20243e0880b100a 0x1e4072844080f3 0xb400c80730096) (w 0xb603880cf00e2 0xa72025c00100d5 0x2da4266876f0782 0x3cc5608e7b07b6)) (q (w 0x1c600080fb0c6e 0x28c25f8dbb1225 0x1fc43f58481091a 0x18dc03880b10baa) (w 0x4cc000802f01f6 0x5c406640718002 0x3043c54073832a 0x7c16d876f089a))) (q (q (w 0x1f04404858116d2 0x3cc07d863703f6 0xb044038805007a 0x1e607d863700e2) (w 0x1604202809d08a9 0x13d401e81fb00ca 0x204c403880514f6 0x1e416088090f82)) (q (w 0xb9c07d86f30c6e 0x28a032c071005e 0x3e42ba82cb0a96 0x1c4032802f0fd6) (w 0x474039824a80cb 0x13b43c5820f1a02 0x179c06e84310026 0x3ec36e815f051a))))) (q (q (q (q (w 0x28402082f90c66 0x223a038c0011c16 0x382c038832700fa 0x1942708113064e) (w 0x169c19f407181e6 0x1c2039c0010226 0x250a038c001166e 0x3464017809702ca)) (q (w 0xbc032837909c2 0xbfc039407980e2 0x1fcc49e80738a82 0x1e452b87a500c6) (w 0x19407d86370fd6 0x290203dc02f00e2 0x10f4039407d8516 0x18c3f9807d0f12))) (q (q (w 0x1ec03c8a570f4a 0x1c43f580fb0c6e 0xc9a032c065005e 0x19409940719bb6) (w 0x55c49b40658002 0x264403782370f12 0x3c16787550eda 0x14c266844b0de6)) (q (w 0x7c16e82e701f2 0x376c3fd87bf0fea 0x2622037c2c1005e 0x3bc0bf81130026) (w 0x46a039c2f913e6 0x27c3f9407980ca 0x1f622480aa80f7 0x21e10780f30ad9)))) (q (q (q (w 0xcfa044c02f1bb5 0x5ec1cf834f084a 0x1b405181e1017e 0x18dc0448327029e) (w 0xbc04387f701f6 0x1bc0fb855900ca 0x346403840878002 0xbc08b87a50676)) (q (w 0x7dc035816a80e3 0x21c0328001005e 0x6e43dd406b80de 0x9a45c88b1300a2) (w 0x1b4539817b0492 0x3cc17c81130c66 0xda028c09f022e 0x53c68c806d02c2))) (q (q (w 0xc9c01780fb0c6e 0x1bc035805100e2 0xde00f8079003e 0xbc03d4051911e) (w 0x347201bc051006e 0x2902028c037005e 0x124604406b84d2 0x12d2024c077029e)) (q (w 0x922037c06d02f6 0x18dc73d806f00d6 0xbe4319811301f6 0x14401780370fd6) (w 0x144243878a80a3 0xde00f8037100e 0x12aa028c06502a9 0x2012035c3e70402)))))))) (q (q (q (q (q (q (q (w 0x1be2ec880b0c86 0x356a035c00100d5 0x7dc66e80bf03ae 0xdc1ea8065005e) (w 0x204a038c01f0002 0x202c407878b009a 0x8ac00189ec809b 0x7c000802f092e)) (q (w 0x134092853b00da 0x3cc21882e105fe 0x57c061828d0bce 0x19401b802f00c6) (w 0x3462001c00100a2 0xbc193809f1286 0xc0508379006e 0x28422b8326809b))) (q (q (w 0xe001804d006e 0x27a026c915006d 0x346203bc04d0142 0x39c01780798786) (w 0x1ee01b802f00ee 0x1ec03b875b0fe1 0x1340018051005e 0xc03580368007)) (q (w 0x15341c7872a80d7 0xf5447c84c101ee 0xbc02c40778002 0xc03b804d0142) (w 0x1ac0328051006e 0xe038800280a3 0x59c001809f0279 0xbc02680a100a2)))) (q (q (q (w 0x35ec27e4003806e 0x41ca40378702 0x146000839a809b 0x15a2032c001192d) (w 0x403f406b8002 0x1de00089a480e3 0x18d202dc00100b5 0x4034407b8002)) (q (w 0x600088e280d3 0x7a03fcb01003d 0x16c00f408798f6 0x226327801e80b7) (w 0x7a045c0af003d 0x21400f405580aa 0x1a6034801e810b 0x6200fc081003d))) (q (q (w 0xc10340818006 0x2da04ac2f707a6 0x2b045ed8acf02fe 0xf4c405880f05da) (w 0x100c0b882f70d26 0xde417b86931a42 0x7f40098174812f 0x172c21c811f07ea)) (q (w 0x2b045ed80f30082 0x1f044048807101e 0xbdc1e982e70de6 0xbdc1e988d106f2) (w 0xb2009c0810096 0x4e009802d8006 0x10626f84d90b21 0x9c43c581590135))))) (q (q (q (q (w 0x178c17b83d3012e 0xb040098081012a 0x4c079806e8027 0x440b8804e8027) (w 0x9ac5ed80ad1582 0xbdc34983d30106 0xbe44d1820f0082 0x254009808304de)) (q (w 0x1ea008c0810096 0x29842af401382ba 0xa7c040801106f2 0x13e02580808083) (w 0x2f4400840418082 0x204025829f0082 0x10600180150023 0x1be17c89a31541))) (q (q (w 0x4602080330021 0x161420887410b6d 0x2b041048adb0812 0x85c1fa806f17b6) (w 0x3ec36e82f707a6 0x1f042e882f91346 0x44406818b1016 0x215a020c2c10102)) (q (w 0x217c43188390212 0xb9c39486f3108a 0x1ee1bf885880df 0x20e0b988f70f89) (w 0x5204ac22f06f5 0x10401980410006 0x5411d8036802b 0xdc04884d2806f)))) (q (q (q (w 0x4600a80110102 0x53a00ac43b0361 0x1ba46ed83270246 0x1efc3f98aff0c6e) (w 0x4400187ed0fd6 0x20201bc52906f2 0xde01b804180ce 0x380455582db0e85)) (q (w 0x11041fa80eb08f6 0x161426682f91346 0x1efc3f585d100a6 0x1ba40cf87f90fe6) (w 0xdc04087f701f6 0x4dc02f40378022 0x12c020803680a7 0xde04080330102))) (q (q (w 0x443f5810f0fd9 0x8a406d40978006 0x10041f1857103d2 0x1d204cc117056e) (w 0xc2948019012e 0x4401b80630f4a 0x159c27340758082 0x419e82ff0a62)) (q (w 0x7ac3b680870752 0xbec1c389f30e2e 0x1e943fb84c905f2 0x12c00c400180c6) (w 0x1fac3fd87f90002 0xdc03a80030fda 0x194404040018022 0xc5a000c001006e)))))) (q (q (q (q (q (w 0x17a032c07700ca 0xc3f684ad03d2 0x443fa87bf0fd6 0xdac043816880bf) (w 0x3415f8b8308b2 0x17c00e85e31226 0x1fec0008019022e 0xdc03187a5056e)) (q (w 0x443f580030fda 0x17344ac8036801b 0xc2000c001001a 0xc00c8011002e) (w 0x41bc80190096 0x604080670006 0xb2006cc2306a5 0x132402940178002))) (q (q (w 0x45c28982b7115a 0x1e9418086a30132 0x1fd403187f705ce 0xc3f687eb0f7e) (w 0x5c04080670022 0x4403387fa8033 0xcc02780190102 0x1a400f40198102)) (q (w 0xa2424a401d80d6 0x4400187ed0b8e 0x7b200fc4590032 0xf4c0cc822915f2) (w 0xbdc2b8840107c6 0x1fc43d28117056e 0x443f587bf0fea 0xb600c85610002)))) (q (q (q (w 0x7c00c801b00ce 0x1dc200cc081002e 0x386c5b487a90026 0x20417b83d301c6) (w 0x1e3440b8801002e 0x600180010032 0x5c00880630059 0x15f2000c0410002)) (q (w 0x218c41c877b075e 0x4614a80008007 0x742009c0a70001 0x416987fb0a56) (w 0xbfc023804c802f 0x280c172817d067a 0xc04456881f104a 0xd7415d87248033))) (q (q (w 0x2f5c2cd81c70a5e 0x219c3db885f00f6 0x1a8c3fd87cd10b2 0x6e18088ad05ce) (w 0x200fc2630041 0x74c000402d980a 0xce15380008063 0x201bc2ab0001)) (q (w 0xb240004041855e 0x1361588000808f 0x2027c4b10001 0xb0c00040538366) (w 0x1a6110800080bf 0x203ac2c70001 0xfac000407b854a 0x21e59a80008103))))) (q (q (q (q (w 0x204bc34b0001 0x440d240999732 0x27e4ae80008137 0x2003c0070001) (w 0xd3400040a19bca 0x29624580008147 0x2053c0110489 0xec00040a98c96)) (q (w 0x2ae28780008077 0x2056c5630001 0xf2c00040298052 0x2c60088214815f) (w 0x2045c08b0001 0x214000405580aa 0x2ce1d28000810b 0x205ac3690001))) (q (q (w 0x67400040b79c4e 0x1600280008173 0x2008c011099d 0x73c00040bd91f6) (w 0x1fec2b7876c8003 0x2b043fd40bf8fda 0x10e021809a8183 0x30e4a085711031)) (q (w 0x1b9c41f40c58aa2 0x1cd449e843b10ba 0x32e500885c818f 0xc64066c02b00ed) (w 0x3a421f40cf8d8a 0x2cf423a8327008a 0x1ea403981290a6e 0x1fb43e1881d1bfa)))) (q (q (q (w 0xb9c37982f707a6 0x8ca068c0fb0dd2 0x1efc3fa87a50102 0xacc02380d1038e) (w 0x172068c2f70d56 0x1dc17f843b05c2 0xde406880b50d8a 0x5205ac013015e)) (q (w 0x4c05a88210a56 0x11fc1194015805a 0x215415980470f76 0x5441280a30fa2) (w 0x79403f40158026 0x29c27d877502f6 0x1f1c4a0881905da 0x543f988471082))) (q (q (w 0x10200ac01f0026 0x5600a801f80ea 0x317c6fe81c70101 0x1aac159804701a2) (w 0x1fe17386f305ee 0x106c01c84f50aad 0x206c40b87c3103a 0x1bcc17b83d30fda)) (q (w 0x1f407d86cb05ce 0x4c03f80a28103 0x29ec52180c68147 0x20ec0fd84f5007a) (w 0x28c3e688510ff6 0xb9c37982f707a6 0xf600a80fb0dba 0xe462f8057064d))))))) (q (q (q (q (q (q (w 0x1ffc2c9883f0092 0xf442a87d110ce 0x1bc1e986f30d96 0x5417b82e701f6) (w 0x8e45ee403d805a 0x1cc0fd84b9006a 0x210c42587f3018a 0xf4c35585511032)) (q (w 0xb9c3a382f505ee 0x20cc4228d0d0a5e 0xb401e8551108e 0x208200ac0150342) (w 0x1fc35587fb038e 0x208201ac2b305ee 0xd40454017802e 0x30c00a80410132))) (q (q (w 0x5404c80410566 0xf60838834802b 0xc9c564800f0285 0x1efc3fb819f029e) (w 0xc0445682f707a6 0xb9c08a80bb0446 0x7940674073805a 0x1fec00d8d2b0142)) (q (w 0xb40d080af00e6 0x417f834e8037 0x1ffc431832700ee 0x6400d805510ba) (w 0x68405781150026 0x601680150066 0xc9c21d80f300b9 0x45419380c101a6)))) (q (q (q (w 0x400a82f707a6 0x6602f80a48003 0x6404280350149 0x9ec31f40198002) (w 0x1441cf82f1067e 0xc404486c50056 0xec01b808703ca 0x2bc17380350e52)) (q (w 0x400c8155010a 0x22436280cc8037 0xd401b80870062 0x2bc00c801b0026) (w 0x1fc2000c001010a 0x182a00cc7f711ee 0x94468885af08f2 0xb9c3a385670ad6))) (q (q (w 0x23dc41d401b8a8e 0x9cc00d402b90b2 0x23dc41f401b9a56 0x64015801b10ba) (w 0x4c03781390b0e 0x540d0802d00f6 0x66000830113ae 0x2b2015c69d013d)) (q (w 0x4243fb40198032 0x20405584bb04e6 0x1bcc17b86ab0a52 0x1ffa018c2e70e52) (w 0xce17b83d30172 0xcc0098031002d 0xf8200bc0190002 0x111420a843f0682))))) (q (q (q (q (w 0x108429a803f008a 0x275c00d827301d2 0xb9c05d807d0602 0x3c0748043001e) (w 0x3c08887f6801f 0xbdc1e98327029e 0x2041738729007a 0xf4c060806f006a)) (q (w 0x12402b400f85ee 0x164c41f832718be 0xf400787d10ffe 0x1bcc39486cb0182) (w 0xb9c07d806f07a6 0x64000801305ee 0x600a8115002e 0x43f9808d0029))) (q (q (w 0x44c07980be8003 0x1c159806d0752 0x3d2007c02d0082 0x45400ac0fb0dd2) (w 0xb42a2833d001e 0x7f2007c013053e 0x1b403b82ff07ea 0xbdc1e980f317b6)) (q (w 0x81405e87a48027 0x4c3fc82170232 0x4e17c89a3015e 0xfd410b80950161) (w 0x3c43df87f9033e 0x2b040a7804501d6 0xf4c0098015029a 0x86417c89a305ee)))) (q (q (q (w 0x2642007c00f06f2 0x10fc16d844b086e 0x3ac07887bf0ff6 0x534560814f008a) (w 0x1bcc17b83d3002a 0xbe44d182ad05ce 0xde4025800f022a 0xac04b809e801f)) (q (w 0x4e010804b139e 0x132405e846d0a5d 0xbe44d188390f5a 0x11c02088370342) (w 0x1843fd40158f5a 0x35400a803910b2 0x24c06483f50232 0x1b7437489a3055a))) (q (q (w 0xbe41e986f30d96 0x4c17b82e701f6 0x1a40064015801e 0x134c00a838109fa) (w 0x56000800f0026 0xbdc1e981150191 0x3c00980fb0dd2 0x13f42b2800c802f)) (q (w 0x4c2698015002e 0x42000c001001e 0xf4c05c400d8972 0x2cc00087f305ee) (w 0x8d403580848003 0x2dc03a8036801f 0xb40008235036e 0x26f40034011853e)))))) (q (q (q (q (w 0xa7c008809f0056 0x192003c0010046 0x3c035805300aa 0x149c3d7400f846a) (w 0x24032800500da 0x16c0264005846a 0x85c102800500a6 0x211442182f91346)) (q (w 0x160008007001e 0x2640b80ed011d 0x23dc02484b90135 0xbc0418009068a) (w 0x3ec36582f707a6 0x2a401e830113ae 0x1c400582e70e52 0x2421d81aa8013))) (q (q (w 0xd14024800c8013 0xf4c004883f0196 0x275c07d86cb05ee 0x1c400580a90602) (w 0x10ec047400980de 0xc42006c7c5102e 0x10141f8809d07e6 0x7ec53d84b905b6)) (q (w 0x341a2841d09ea 0xbdc1e982ad0006 0xc044eb82e70de6 0x7400582f91346) (w 0x3aca001c02f00d6 0x20fc43188f70342 0xc044eb805510ba 0x1c00080090006)))) (q (q (q (w 0x944194003800a 0x210c42087c71096 0x401180050006 0x7a000c00100ce) (w 0x123c1f44003809e 0x21c01b812f0202 0xc000895900ea 0x192002c02d015e)) (q (w 0x2b0403680631bb2 0x40578115029e 0x1400180fb0c6e 0x16403c8326800b) (w 0x40018115000a 0xc01480008007 0x24402780ac8003 0x80270002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1228,(R u34 Z2119 34),(R u126 Z3222 126)⟩,⟨Z332,Z1414,(R u45 Z2336 45),Z3525⟩,⟨(R Z587 u16 16),(R u43 Z1751 43),(R Z2646 u119 119),Z3774⟩,⟨(R Z938 u23 23),Z1971,(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,(R u43 Z2172 43),(R Z3290 u62 62)⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),(R (R Z2457 u16 16) u47 47),Z3613⟩,⟨(R u15 Z632 15),(R u34 Z1802 34),(R (R Z2695 u84 84) u114 114),Z3813⟩,⟨Z1023,Z2013,Z2958,Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4133,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1349,(R u43 Z2232 43),Z3366⟩,⟨(R u65 Z441 65),Z1529,(R Z2485 u128 128),Z3670⟩,⟨Z720,Z1855,(R (R Z2750 u119 119) u125 125),Z3848⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2032,(R (R Z3015 u90 90) u114 114),Z3985⟩⟩,⟨⟨⟨Z249,Z4159,Z249,Z249⟩,(R Z1390 u95 95),(R Z2272 u107 107),Z3464⟩,⟨(R u15 Z518 15),Z1646,Z2594,Z3733⟩,⟨Z820,(R u34 Z1917 34),Z2859,Z3886⟩,⟨(R (R Z1180 u95 95) u119 119),Z2054,(R Z3096 u59 59),(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4057,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1239,(R u34 Z2131 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R Z348 u79 79),Z1430,Z2368,Z3560⟩,⟨Z608,(R u43 Z1764 43),Z2654,Z3789⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),Z2920,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1290 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3323⟩,⟨Z405,(R Z1494 u95 95),Z2462,Z3618⟩,⟨(R u45 Z638 45),(R u98 Z1827 98),Z2700,Z3826⟩,⟨(R u86 Z1051 86),Z2017,Z2962,Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4138,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3397⟩,⟨(R u65 Z449 65),(R u126 Z1536 126),Z2499,Z3684⟩,⟨(R u15 Z735 15),Z1868,Z2756,Z3860⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2039,(R u127 Z3055 127),Z4005⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4165,(R u86 Z293 86),(R u86 Z293 86)⟩,Z1394,(R u45 Z2283 45),Z3489⟩,⟨(R u15 Z524 15),(R (R Z1657 u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨(R Z824 u79 79),(R u98 Z1936 98),Z2873,Z3898⟩,⟨Z1200,Z2059,Z3105,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1251,(R u98 Z2148 98),(R u127 Z3258 127)⟩,⟨Z369,(R (R Z1444 u84 84) u90 90),(R u126 Z2374 126),Z3578⟩,⟨Z616,Z1778,Z2665,Z3799⟩,⟨(R (R Z967 u81 81) u84 84),Z1999,(R (R Z2934 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4099,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1299 18),Z2223,Z3328⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2468,Z3633⟩,⟨Z671,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3831⟩,⟨(R u86 Z1058 86),Z2021,Z2968,Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4145,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1371,Z2262,Z3437⟩,⟨Z472,(R u126 (R u86 Z1546 86) 126),Z2525,Z3690⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1894,Z2782,Z3868⟩,⟨(R u86 Z1126 86),Z2043,Z3071,Z4013⟩⟩,⟨⟨(R u15 Z305 15),Z1400,(R (R u45 Z2298 45) u47 47),Z3496⟩,⟨(R u43 (R u15 Z530 15) 43),(R u34 (R u1 Z1669 1) 34),Z2629,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R Z2880 u55 55),Z3903⟩,⟨(R u86 Z1211 86),(R u43 Z2067 43),Z3117,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1260,(R u98 Z2158 98),(R u63 Z3271 63)⟩,⟨Z382,Z1453,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3591⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1798 u97 97) u107 107),Z2678,Z3805⟩,⟨(R u18 Z981 18),(R Z2008 u119 119),Z2941,Z3935⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4109,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z1306 18),(R u43 Z2228 43),Z3339⟩,⟨(R u1 Z424 1),Z1506,Z2476,Z3641⟩,⟨Z701,(R u98 Z1841 98),Z2732,Z3840⟩,⟨Z1069,Z2028,(R u126 Z2992 126),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1382,Z2268,Z3458⟩,⟨Z512,(R (R Z1629 u16 16) u31 31),(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨Z816,(R u34 Z1906 34),(R u126 Z2793 126),Z3882⟩,⟨(R Z1176 u95 95),Z2047,(R Z3092 u59 59),(R Z4020 u23 23)⟩⟩,⟨⟨(R u15 Z318 15),Z1407,Z2329,Z3506⟩,⟨Z546,(R u98 Z1736 98),(R Z2641 u119 119),Z3763⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1958,Z2897,Z3912⟩,⟨Z1218,(R u43 Z2080 43),(R Z3122 u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1233 u84 84),(R u34 Z2122 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z336,Z1415,(R u45 Z2338 45),Z3546⟩,⟨(R Z588 u16 16),Z1752,Z2647,Z3784⟩,⟨(R Z940 u23 23),(R (R Z1979 u47 47) u55 55),(R (R Z2909 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1282 u81 81) u90 90),(R u43 Z2174 43),Z3317⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u16 16) u47 47),Z3614⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1810 34),(R (R Z2696 u84 84) u114 114),Z3816⟩,⟨Z1043,Z2014,(R Z2959 u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4135,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1355,(R u43 Z2233 43),Z3382⟩,⟨(R u65 Z443 65),(R u126 Z1530 126),(R Z2486 u128 128),Z3680⟩,⟨Z721,(R u45 Z1860 45),(R Z2751 u125 125),Z3849⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2033,(R u127 Z3045 127),Z3987⟩⟩,⟨⟨⟨Z262,Z4160,Z262,Z262⟩,Z1391,(R Z2273 u107 107),Z3465⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1654 u95 95) u128 128),Z2604,Z3735⟩,⟨Z821,(R u34 Z1918 34),Z2870,Z3891⟩,⟨(R (R Z1181 u95 95) u119 119),Z2055,Z3099,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1242,(R u34 Z2132 34),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z353,Z1439,(R u126 Z2369 126),Z3572⟩,⟨Z612,Z1765,Z2655,Z3791⟩,⟨Z963,Z1991,Z2922,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1293 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3324⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),Z2463,Z3619⟩,⟨Z650,(R u98 Z1828 98),Z2706,Z3828⟩,⟨(R u86 Z1052 86),Z2018,(R Z2963 u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4139,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3412⟩,⟨(R u65 Z450 65),(R u86 Z1540 86),Z2511,Z3686⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u45 Z1872 45),(R (R Z2778 u22 22) u62 62),Z3861⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2040,(R u127 Z3057 127),Z4007⟩⟩,⟨⟨(R Z295 u66 66),Z1395,(R u45 Z2285 45),Z3491⟩,⟨(R u43 (R u15 Z525 15) 43),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R Z825 u79 79),(R u98 Z1937 98),Z2875,(R Z3900 u23 23)⟩,⟨Z1202,Z2060,Z3111,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1254,(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R Z374 u16 16),(R (R Z1446 u84 84) u90 90),(R u126 Z2375 126),Z3579⟩,⟨Z617,Z1779,Z2670,Z3800⟩,⟨(R u18 Z971 18),Z2002,(R (R Z2935 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨Z176,Z4105,Z176,Z176⟩,(R u18 Z1302 18),(R u43 Z2224 43),Z3333⟩,⟨(R u1 Z420 1),Z1500,Z2470,Z3635⟩,⟨(R Z693 u16 16),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨Z1063,Z2025,Z2969,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1375,Z2265,Z3439⟩,⟨(R Z483 u2 2),Z1606,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3691⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1900 u97 97) u109 109),(R u126 Z2787 126),Z3875⟩,⟨Z1156,Z2044,Z3085,(R Z4017 u23 23)⟩⟩,⟨⟨Z307,Z1401,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3498⟩,⟨(R u43 (R u15 Z531 15) 43),(R u34 Z1719 34),Z2630,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R Z2881 u55 55),Z3906⟩,⟨(R u86 Z1212 86),(R u45 Z2070 45),(R Z3118 u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨Z113,Z4071,Z113,Z113⟩,Z1273,(R u98 Z2160 98),(R u63 Z3272 63)⟩,⟨Z384,Z1455,Z2435,Z3595⟩,⟨(R u45 Z628 45),Z1799,Z2679,Z3806⟩,⟨(R u18 Z982 18),(R Z2009 u119 119),Z2942,Z3936⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4110,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1341,(R u43 Z2229 43),Z3341⟩,⟨(R u65 Z434 65),Z1512,Z2479,Z3642⟩,⟨Z704,Z1850,Z2733,Z3841⟩,⟨(R Z1075 u81 81),Z2029,Z2994,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4155,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1383,Z2269,Z3460⟩,⟨(R u15 Z513 15),(R (R Z1630 u16 16) u31 31),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨Z817,(R u34 Z1910 34),(R u126 (R u86 Z2794 86) 126),Z3883⟩,⟨(R (R Z1177 u95 95) u119 119),Z2051,(R Z3093 u59 59),(R Z4022 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),Z1411,(R u45 Z2330 45),Z3517⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1739 98),(R Z2642 u119 119),Z3764⟩,⟨Z917,Z1959,Z2898,Z3913⟩,⟨(R u86 Z1222 86),(R u45 Z2083 45),(R Z3123 u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R u34 Z2125 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z342,Z1426,(R Z2355 u62 62),Z3553⟩,⟨(R Z590 u16 16),(R u43 Z1754 43),Z2652,Z3786⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),(R (R Z2910 u119 119) u128 128),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1285 u81 81) u90 90),(R u43 Z2179 43),Z3318⟩,⟨Z403,Z1481,(R (R Z2459 u16 16) u47 47),Z3616⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1811 34),(R (R Z2697 u84 84) u114 114),Z3817⟩,⟨(R (R Z1044 u22 22) u23 23),Z2015,(R Z2960 u125 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3385⟩,⟨(R u65 Z446 65),(R u86 Z1534 86),(R Z2487 u128 128),Z3682⟩,⟨Z722,(R u45 Z1866 45),(R (R Z2752 u119 119) u125 125),Z3854⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2034,(R u127 Z3049 127),Z3993⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4162,(R u86 Z276 86),(R u86 Z276 86)⟩,(R Z1392 u95 95),(R Z2274 u107 107),Z3467⟩,⟨(R u43 Z521 43),(R (R Z1655 u95 95) u128 128),Z2610,Z3737⟩,⟨Z822,(R u34 Z1922 34),Z2871,Z3895⟩,⟨Z1182,Z2056,Z3100,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4060,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1247,(R u34 Z2134 34),(R (R u126 Z3229 126) u128 128)⟩,⟨Z363,(R (R Z1441 u84 84) u90 90),Z2370,Z3574⟩,⟨Z613,(R u43 Z1766 43),Z2656,Z3794⟩,⟨(R (R Z964 u81 81) u84 84),Z1993,Z2932,Z3925⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u18 Z1296 18),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3325⟩,⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),Z2465,Z3620⟩,⟨Z652,(R u98 Z1829 98),Z2710,Z3829⟩,⟨(R u86 Z1053 86),Z2019,(R Z2964 u125 125),Z3949⟩⟩,⟨⟨⟨Z218,Z4141,Z218,Z218⟩,Z1369,Z2242,Z3432⟩,⟨(R u65 Z452 65),(R u126 (R u86 Z1541 86) 126),Z2512,Z3688⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1875,(R (R Z2779 u22 22) u62 62),Z3864⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2041,(R u127 Z3062 127),Z4009⟩⟩,⟨⟨Z300,Z1398,(R u45 Z2294 45),Z3493⟩,⟨(R u43 Z528 43),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3742⟩,⟨(R Z827 u79 79),(R u98 Z1938 98),Z2876,Z3901⟩,⟨(R (R Z1205 u22 22) u23 23),Z2064,Z3112,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1256,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨(R Z378 u16 16),Z1447,(R Z2377 u109 109),Z3582⟩,⟨Z618,(R (R Z1794 u97 97) u107 107),Z2671,Z3801⟩,⟨(R u18 Z972 18),(R Z2005 u119 119),(R (R Z2938 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,(R u18 Z1303 18),(R u43 Z2226 43),Z3335⟩,⟨(R u1 Z421 1),Z1501,Z2472,Z3637⟩,⟨(R Z694 u16 16),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨Z1064,Z2026,(R Z2990 u62 62),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1376,Z2266,Z3452⟩,⟨Z486,Z1617,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3716⟩,⟨Z814,(R (R Z1903 u97 97) u109 109),(R u126 (R u86 Z2788 86) 126),Z3880⟩,⟨Z1158,Z2045,Z3088,(R Z4018 u23 23)⟩⟩,⟨⟨(R u15 Z309 15),Z1404,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3500⟩,⟨(R u43 Z532 43),(R u34 (R Z1729 u2 2) 34),Z2635,Z3760⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R Z2883 u55 55),Z3909⟩,⟨Z1216,(R u45 (R u43 Z2076 43) 45),(R Z3119 u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1274,(R u98 Z2161 98),(R u63 Z3273 63)⟩,⟨Z387,Z1464,Z2446,Z3596⟩,⟨(R u15 Z630 15),(R u34 Z1800 34),Z2681,Z3808⟩,⟨(R u18 Z983 18),(R Z2010 u119 119),Z2946,Z3937⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1343,(R u43 Z2230 43),Z3343⟩,⟨(R u65 Z437 65),(R (R Z1525 u22 22) u62 62),(R Z2482 u128 128),Z3651⟩,⟨Z712,Z1852,(R (R Z2747 u119 119) u125 125),Z3842⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2030,(R u126 Z2997 126),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1388 u95 95),(R Z2270 u107 107),Z3462⟩,⟨(R u43 Z516 43),(R (R Z1631 u16 16) u31 31),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨Z818,(R u34 Z1911 34),(R u86 Z2795 86),Z3884⟩,⟨(R Z1178 u119 119),Z2052,(R Z3094 u59 59),(R Z4025 u23 23)⟩⟩,⟨⟨Z329,Z1412,(R u45 Z2331 45),Z3521⟩,⟨(R (R Z564 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2643 u119 119),Z3765⟩,⟨Z926,Z1962,Z2901,Z3914⟩,⟨(R u86 Z1223 86),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u126 Z3220 126),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1236,(R u34 Z2128 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z345,Z1427,(R u126 Z2367 126),Z3559⟩,⟨Z594,(R u43 Z1763 43),Z2653,Z3787⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),Z2912,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1286 u81 81) u90 90),(R u43 Z2185 43),Z3321⟩,⟨Z404,Z1490,(R (R Z2460 u16 16) u47 47),Z3617⟩,⟨(R u45 Z637 45),(R u98 Z1826 98),(R (R Z2699 u84 84) u114 114),Z3823⟩,⟨(R (R Z1046 u22 22) u23 23),Z2016,(R Z2961 u125 125),Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4137,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3395⟩,⟨(R u65 Z447 65),(R u126 (R u86 Z1535 86) 126),Z2488,Z3683⟩,⟨Z723,(R u45 Z1867 45),Z2753,Z3858⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2037,(R u127 Z3051 127),Z3999⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4163,(R u86 Z287 86),(R u86 Z287 86)⟩,(R Z1393 u95 95),(R u45 Z2281 45),Z3488⟩,⟨(R u43 Z522 43),(R (R Z1656 u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z823,(R u98 Z1932 98),Z2872,Z3896⟩,⟨Z1199,Z2057,Z3101,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,(R u98 Z2145 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z366,(R (R Z1442 u84 84) u90 90),(R u126 Z2371 126),Z3575⟩,⟨Z614,Z1769,Z2664,Z3795⟩,⟨(R (R Z966 u81 81) u84 84),Z1997,(R (R Z2933 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨Z146,Z4097,Z146,Z146⟩,(R u18 Z1297 18),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3327⟩,⟨(R u1 Z414 1),(R (R Z1497 u95 95) u125 125),Z2466,Z3632⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1836 98),Z2719,Z3830⟩,⟨(R u86 Z1057 86),Z2020,Z2965,Z3952⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4143,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,Z2261,Z3434⟩,⟨Z455,(R u126 Z1542 126),Z2513,Z3689⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1881,(R u126 Z2781 126),Z3866⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2042,(R Z3068 u107 107),Z4011⟩⟩,⟨⟨(R u15 Z302 15),Z1399,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3495⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1668 1) 34),Z2624,Z3745⟩,⟨(R Z828 u79 79),(R u98 Z1942 98),Z2878,Z3902⟩,⟨(R u86 Z1210 86),(R u45 (R u43 Z2065 43) 45),Z3113,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4067,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1259,(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨Z381,Z1452,(R u127 Z2416 127),Z3589⟩,⟨(R u15 Z621 15),(R (R Z1796 u97 97) u107 107),Z2673,Z3803⟩,⟨(R u18 Z974 18),(R Z2007 u119 119),Z2940,Z3934⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4108,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u18 Z1305 18),(R u43 Z2227 43),Z3337⟩,⟨(R u1 Z423 1),Z1503,Z2474,Z3639⟩,⟨(R Z695 u16 16),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨Z1065,Z2027,(R Z2991 u62 62),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1381,Z2267,Z3456⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1627 u16 16) u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3718⟩,⟨Z815,Z1905,(R u86 Z2789 86),Z3881⟩,⟨Z1167,Z2046,Z3091,(R Z4019 u23 23)⟩⟩,⟨⟨(R u15 Z315 15),Z1406,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3505⟩,⟨Z541,(R u98 Z1735 98),Z2640,Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R Z2884 u55 55),Z3910⟩,⟨Z1217,(R u45 (R u43 Z2077 43) 45),(R Z3120 u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1277,(R u98 Z2163 98),(R u63 Z3274 63)⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),(R Z2456 u47 47),Z3602⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1801 34),Z2690,Z3810⟩,⟨(R u18 Z985 18),Z2011,Z2947,Z3938⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1344,(R u43 Z2231 43),Z3359⟩,⟨(R u65 Z440 65),(R u86 Z1528 86),(R Z2484 u128 128),Z3661⟩,⟨Z719,(R u45 Z1854 45),(R (R Z2748 u119 119) u125 125),Z3847⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2031,(R u126 Z3003 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1389 u95 95),(R Z2271 u107 107),Z3463⟩,⟨(R u15 Z517 15),Z1644,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨Z819,(R u34 Z1916 34),(R u126 (R u86 Z2799 86) 126),Z3885⟩,⟨(R (R Z1179 u95 95) u119 119),Z2053,(R Z3095 u59 59),(R Z4026 u23 23)⟩⟩,⟨⟨Z330,Z1413,(R u45 Z2333 45),Z3524⟩,⟨Z565,Z1746,(R Z2645 u119 119),Z3773⟩,⟨Z937,Z1965,(R (R Z2906 u119 119) u128 128),Z3915⟩,⟨(R u86 Z1224 86),Z2117,(R u126 Z3221 126),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
